/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64Stack

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

open X64Stack
abbrev Words := List Addr

/-- The head of the list is the word addressed by RSP. Old words below
    RSP are deliberately forgotten on pop, so a sibling may overwrite them. -/
structure X64MachineInv (code : ByteArray) (s : State) (pc : Addr) (g : Gprs) (xs : Words) : Prop where
  world : World code s
  rip : s.cpu.rip = pc
  regs : s.cpu.gpr = g
  sp : g.rsp = top xs.length
  bound : xs.length ≤ 512
  stack : StackAt s.proc.mm.mem xs

namespace X64MachineInv
variable {code : ByteArray} {pc q v : Addr} {g f : Gprs} {xs ys : Words} {s t : State}

theorem entry (m : SinterModule) (code : ByteArray) (w : X64.X64ModWitness)
    (args : List UInt64) (ar : Array ArenaView) :
    let start := x64ModuleCallEntry m code w args ar
    X64MachineInv code start (BitVec.ofNat 64 (0x20000 + w.funcs[m.entryFunc.toNat]!.entryOff))
      start.cpu.gpr [0x100] := by
  let start := x64ModuleCallEntry m code w args ar
  refine ⟨World.moduleEntry ..,rfl,rfl,rfl,by decide,?_,trivial⟩
  have rd : readBytes start.proc.mm.mem (top 1) 8 = [0,1,0,0,0,0,0,0] := by rfl
  change word start.proc.mm.mem (top 1) = 0x100
  rw [word,rd]
  decide +kernel

theorem pureStep (h : X64MachineInv code s pc g xs) (post : StateAt s t q f)
    (sp : f.rsp = g.rsp) : X64MachineInv code t q f xs :=
  ⟨h.world.next post,post.rip_eq,post.gprs_eq,sp.trans h.sp,h.bound,by rw [post.proc_eq]; exact h.stack⟩

theorem pushed (h : X64MachineInv code s pc g xs) (room : xs.length < 512)
    (post : Pushed s t q v) :
    X64MachineInv code t q (g.set rsp (g.rsp - 8)) (v :: xs) := by
  have eq : s.cpu.gpr.rsp - 8 = top (xs.length+1) := by rw [top_succ,h.regs,h.sp]
  have bound : (s.cpu.gpr.rsp - 8).toNat + 8 ≤ 0x12000 := by rw [eq,top_nat room]; omega
  refine ⟨h.world.pushed post bound,post.rip,by rw [post.regs,h.regs],?_,room,?_⟩
  · rw [List.length_cons,top_succ,← h.sp]; rfl
  · rw [post.mem,eq]
    exact ⟨readWritten (h.world.stack (by omega) room (.inr rfl)) h.world.priv
      (by rw [top_nat room]; omega) v, h.stack.below h.world.priv v (by omega) room⟩

theorem writable (h : X64MachineInv code s pc g xs) (room : xs.length < 512) :
    Access8 s (s.cpu.gpr.rsp - 8) .write := by
  rw [h.regs,h.sp,← top_succ]
  exact h.world.stack (by omega) room (.inr rfl)

theorem readable (h : X64MachineInv code s pc g (v :: xs)) :
    Access8 s s.cpu.gpr.rsp .read ∧ word s.proc.mm.mem s.cpu.gpr.rsp = v := by
  rw [h.regs,h.sp]
  exact ⟨h.world.stack (by simp) h.bound (.inl rfl),h.stack.1⟩

theorem popped (h : X64MachineInv code s pc g (v :: xs)) (post : StateAt s t q f)
    (sp : f.rsp = g.rsp + 8) : X64MachineInv code t q f xs := by
  have b := h.bound
  rw [List.length_cons] at b
  refine ⟨h.world.next post,post.rip_eq,post.gprs_eq,?_,by omega,by rw [post.proc_eq]; exact h.stack.2⟩
  rw [sp,h.sp,List.length_cons,top_succ,BitVec.sub_add_cancel]

end X64MachineInv

/-- A segment can be used at any oracle cursor and with any previous writes
    below the stack pointer. No endpoint or instruction count is replayed. -/
def Segment (code : ByteArray) (pc : Addr) (g : Gprs) (xs : Words)
    (q : Addr) (f : Gprs) (ys : Words) : Prop :=
  ∀ s, X64MachineInv code s pc g xs → ∀ o k,
    ∃ t, Reach o (s,k) t ∧ X64MachineInv code t.1 q f ys

namespace Segment
variable {code : ByteArray} {pc q z v : Addr} {g f u : Gprs} {xs ys zs : Words}

theorem trans (h : Segment code pc g xs q f ys) (j : Segment code q f ys z u zs) :
    Segment code pc g xs z u zs := by
  intro s inv o k
  obtain ⟨t,r,t'⟩ := h s inv o k
  obtain ⟨p,r',hp⟩ := j t.1 t' o t.2
  exact ⟨p,X.trans r r',hp⟩

theorem data (d : Reg) (i : Data) (ne : d ≠ rsp) (valid : i.valid = true)
    (bs : inText code pc (i.bytes d) = true) :
    Segment code pc g xs (pc.add (i.bytes d).length) (g.set d (i.value g d)) xs := by
  intro s h o k
  obtain ⟨t,r,p⟩ := one (i.run d h.world.tf valid (h.world.fetch h.rip bs)) o k
  rw [h.rip,h.regs] at p
  exact ⟨t,r,h.pureStep p (gprs_get_set_ne _ ne _)⟩

theorem push (r : Reg) (room : xs.length < 512)
    (bs : inText code pc (Trjitt.Emit.X64Encoder.push64 r) = true) :
    Segment code pc g xs (pc.add (Trjitt.Emit.X64Encoder.push64 r).length)
      (g.set rsp (g.rsp - 8)) (g.get r :: xs) := by
  intro s h o k
  obtain ⟨t,run,p⟩ := one (X64Stack.push r h.world.tf h.world.ac
    (h.writable room) (h.world.fetch h.rip bs)) o k
  rw [h.rip,h.regs] at p
  exact ⟨t,run,h.pushed room p⟩

theorem call (d : Int32) (room : xs.length < 512)
    (bs : inText code pc (callRel32 d) = true)
    (can : (pc.add 5 + delta (.inr d)).canonical prof.feat.la57 = true) :
    Segment code pc g xs (pc.add 5 + delta (.inr d))
      (g.set rsp (g.rsp - 8)) (pc.add 5 :: xs) := by
  intro s h o k
  rw [← h.rip] at can
  obtain ⟨t,run,p⟩ := one (X64Stack.call d h.world.tf h.world.ac h.world.sh
    (h.writable room) can (h.world.fetch h.rip bs)) o k
  rw [h.rip] at p
  exact ⟨t,run,h.pushed room p⟩

theorem pop (r : Reg) (ne : r ≠ rsp)
    (bs : inText code pc (Trjitt.Emit.X64Encoder.pop64 r) = true) :
    Segment code pc g (v :: xs) (pc.add (Trjitt.Emit.X64Encoder.pop64 r).length)
      ((g.set rsp (g.rsp + 8)).set r v) xs := by
  intro s h o k
  obtain ⟨t,run,p⟩ := one (X64Stack.pop r h.world.tf h.world.ac
    h.readable.1 (h.world.fetch h.rip bs)) o k
  rw [h.readable.2,h.rip,h.regs] at p
  exact ⟨t,run,h.popped p (gprs_get_set_ne _ ne _)⟩

theorem ret (bs : inText code pc Trjitt.Emit.X64Encoder.ret = true)
    (can : v.canonical prof.feat.la57 = true) :
    Segment code pc g (v :: xs) v (g.set rsp (g.rsp + 8)) xs := by
  intro s h o k
  rw [← h.readable.2] at can
  obtain ⟨t,run,p⟩ := one (returnNear h.world.tf h.world.ac h.world.sh
    h.readable.1 can (h.world.fetch h.rip bs)) o k
  rw [h.readable.2,h.regs] at p
  exact ⟨t,run,h.popped p rfl⟩

theorem jump (d : Rel) (bs : inText code pc (jmp d) = true)
    (can : (pc.add (jmp d).length + delta d).canonical prof.feat.la57 = true) :
    Segment code pc g xs (pc.add (jmp d).length + delta d) g xs := by
  intro s h o k
  rw [← h.rip] at can
  obtain ⟨t,run,p⟩ := one (branch h.world.tf d (h.world.fetch h.rip bs) can) o k
  rw [h.rip,h.regs] at p
  exact ⟨t,run,h.pureStep p rfl⟩

def branchPC (pc : Addr) (nz : Bool) (d : Rel) (x : Addr) : Addr :=
  let next := (pc.add 3).add (jcc (ccOf nz) d).length
  if (x != 0) = nz then next + delta d else next

theorem testBranch (r : Reg) (nz : Bool) (d : Rel)
    (test : inText code pc (test64rr r r) = true)
    (bs : inText code (pc.add 3) (jcc (ccOf nz) d) = true)
    (can : ((pc.add 3).add (jcc (ccOf nz) d).length + delta d).canonical prof.feat.la57 = true) :
    Segment code pc g xs (branchPC pc nz d (g.get r)) g xs := by
  intro s h o k
  obtain ⟨t,run,p,flag⟩ := one (testReg h.world.tf r (h.world.fetch h.rip test)) o k
  rw [h.rip,h.regs] at p
  have w := h.world.next p
  rw [← p.rip_eq] at can
  obtain ⟨u,step,b⟩ := one (conditional w.tf (ccOf nz) d (w.fetch p.rip_eq bs) can) o t.2
  rw [p.rip_eq,p.gprs_eq] at b
  rw [h.regs] at flag
  refine ⟨u,X.trans run step,h.pureStep (p.trans ?_) rfl⟩
  cases nz <;> simp [ccOf,X64Cond.code,Rflags.cond,flag,branchPC] at b ⊢ <;> exact b

end Segment
end Sinter.Assurance
