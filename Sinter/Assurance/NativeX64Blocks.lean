/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Path
import Sinter.Assurance.NativeCalls

/-! Compose emitted instruction slices at the executable address. Block
endpoints retain the full register file and the saved words of all callers.
A trap leaves those words on the stack. Only a normal return consumes them. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
namespace Sinter.Assurance.Native.Loader
open Sinter.Ir Sinter.Backend Sinter.Cert ZellicX86 Cfg.X Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

def Block (L : Layout) (pc : Addr) (g : Gprs) (xs : List Addr)
    (q : Addr) (f : Gprs) (ys : List Addr) : Prop :=
  ∀ s, Live L s pc g xs → ∀ o, IsaSimulation.X86.Quiet profile o → ∀ k,
    ∃ t j, Path (x86 o) L.vs L.sp (s,k) (t,j) ∧ Live L t q f ys

variable {L : Layout} {pc q z v : Addr} {g f u : Gprs} {xs ys zs : List Addr}

namespace Block

theorem trans (a : Block L pc g xs q f ys) (b : Block L q f ys z u zs) :
    Block L pc g xs z u zs := by
  intro s h o quiet k
  obtain ⟨t,j,p,h'⟩ := a s h o quiet k
  obtain ⟨t',j',p',h''⟩ := b t h' o quiet j
  exact ⟨t',j',p.trans p',h''⟩

theorem mov (d r : Reg) (ne : d ≠ rsp) (bs : bytes L.code pc (mov64rr d r) = true) :
    Block L pc g xs (pc.add (mov64rr d r).length) (g.set d (g.get r)) xs := by
  intro s h o quiet k
  obtain ⟨t,j,p,post⟩ := X.move (vs := L.vs) (top := L.sp) quiet k d r h.world.tf
    (h.world.fetch h.rip bs)
  rw [h.rip,h.regs] at post
  exact ⟨t,j,p,h.next post (gprs_get_set_ne _ ne _)⟩

theorem save (r : Reg) (iso : LogicalRelation.Isolated L.vs)
    (live : 0 < xs.length) (room : 8*xs.length ≤ L.reserve)
    (bs : bytes L.code pc (Trjitt.Emit.X64Encoder.push64 r) = true) :
    Block L pc g xs (pc.add (Trjitt.Emit.X64Encoder.push64 r).length)
      (g.set rsp (g.rsp-8)) (g.get r::xs) := by
  intro s h o quiet k
  obtain ⟨enough,below,perm⟩ := h.room live room
  obtain ⟨t,j,p,post⟩ := X.save (vs := L.vs) quiet k r h.world.tf h.world.ac h.world.pages.priv
    enough below perm (h.world.fetch h.rip bs)
  rw [h.rip,h.regs] at post
  exact ⟨t,j,p,h.push live room post iso⟩

theorem call (d : Int32) (iso : LogicalRelation.Isolated L.vs)
    (live : 0 < xs.length) (room : 8*xs.length ≤ L.reserve)
    (bs : bytes L.code pc (callRel32 d) = true)
    (can : (pc.add 5 + delta (.inr d)).canonical profile.feat.la57 = true) :
    Block L pc g xs (pc.add 5 + delta (.inr d)) (g.set rsp (g.rsp-8)) (pc.add 5 :: xs) := by
  intro s h o quiet k
  obtain ⟨enough,below,perm⟩ := h.room live room
  rw [← h.rip] at can
  obtain ⟨t,j,p,post⟩ := X.call (vs := L.vs) quiet k d h.world.tf h.world.ac h.world.sh
    h.world.pages.priv enough below perm can (h.world.fetch h.rip bs)
  rw [h.rip] at post
  exact ⟨t,j,p,h.push live room post iso⟩

theorem pop (r : Reg) (ne : r ≠ rsp) (bs : bytes L.code pc (Trjitt.Emit.X64Encoder.pop64 r) = true) :
    Block L pc g (v::xs) (pc.add (Trjitt.Emit.X64Encoder.pop64 r).length)
      ((g.set rsp (g.rsp+8)).set r v) xs := by
  intro s h o quiet k
  obtain ⟨t,j,p,post⟩ := X.restore (vs := L.vs) (top := L.sp) quiet k r h.world.tf h.world.ac
    h.read.1 (h.world.fetch h.rip bs)
  rw [h.read.2,h.rip,h.regs] at post
  exact ⟨t,j,p,h.pop post (gprs_get_set_ne _ ne _)⟩

theorem ret (bs : bytes L.code pc Trjitt.Emit.X64Encoder.ret = true)
    (can : v.canonical profile.feat.la57 = true) :
    Block L pc g (v::xs) v (g.set rsp (g.rsp+8)) xs := by
  intro s h o quiet k
  rw [← h.read.2] at can
  obtain ⟨t,j,p,post⟩ := X.ret (vs := L.vs) (top := L.sp) quiet k h.world.tf h.world.ac
    h.world.sh h.read.1 can (h.world.fetch h.rip bs)
  rw [h.read.2,h.regs] at post
  exact ⟨t,j,p,h.pop post rfl⟩

theorem tail (d : Int32) (bs : bytes L.code pc (jmpRel32 d) = true)
    (can : (pc.add 5 + delta (.inr d)).canonical profile.feat.la57 = true) :
    Block L pc g xs (pc.add 5 + delta (.inr d)) g xs := by
  intro s h o quiet k
  rw [← h.rip] at can
  obtain ⟨t,j,p,post⟩ := X.tail (vs := L.vs) (top := L.sp) quiet k d h.world.tf can
    (h.world.fetch h.rip bs)
  rw [h.rip,h.regs] at post
  exact ⟨t,j,p,h.next post rfl⟩

def branch (pc : Addr) (nz : Bool) (d : Rel) (x : Addr) : Addr :=
  let next := (pc.add 3).add (jcc (ccOf nz) d).length
  if (x != 0) = nz then next + delta d else next

theorem testBranch (r : Reg) (nz : Bool) (d : Rel)
    (test : bytes L.code pc (test64rr r r) = true)
    (bs : bytes L.code (pc.add 3) (jcc (ccOf nz) d) = true)
    (can : ((pc.add 3).add (jcc (ccOf nz) d).length + delta d).canonical profile.feat.la57 = true) :
    Block L pc g xs (branch pc nz d (g.get r)) g xs := by
  intro s h o quiet k
  obtain ⟨t,j,p,post,zf⟩ := X.test (vs := L.vs) (top := L.sp) quiet k r h.world.tf
    (h.world.fetch h.rip test)
  rw [h.rip,h.regs] at post
  have w := h.world.next post
  rw [← post.rip_eq] at can
  obtain ⟨t',j',p',jump⟩ := X.jumpIf (vs := L.vs) (top := L.sp) quiet j (ccOf nz) d w.tf
    can (w.fetch post.rip_eq bs)
  rw [post.rip_eq,post.gprs_eq] at jump
  rw [h.regs] at zf
  refine ⟨t',j',p.trans p',h.next (post.trans ?_) rfl⟩
  cases nz <;> simp [ccOf,X64Cond.code,Rflags.cond,zf,branch] at jump ⊢ <;> exact jump

end Block

def Finish (L : Layout) (pc : Addr) (g : Gprs) (xs : List Addr) (out : StepOutcome) :=
  ∀ s, Live L s pc g xs → ∀ o, IsaSimulation.X86.Quiet profile o → ∀ k,
    ∃ t, Path (x86 o) L.vs L.sp (s,k) t ∧ XExit L.state t.1 out

theorem Block.finish {out} (b : Block L pc g xs q f ys) (done : Finish L q f ys out) :
    Finish L pc g xs out := by
  intro s h o quiet k
  obtain ⟨t,j,p,next⟩ := b s h o quiet k
  obtain ⟨t',p',exit⟩ := done t next o quiet j
  exact ⟨t',p.trans p',exit⟩

theorem Finish.trap (bs : bytes L.code pc [0x0f,0x0b] = true) (n : UInt32) (sn : List ObserveSnap) :
    Finish L pc g xs (.trapped n L.vs sn) := by
  intro s h o _ k
  have ok := h.world.fetch h.rip bs
  refine ⟨(s,k),.stop trivial,?_,(ok 1 (by decide)).2.2,h.world.data⟩
  have first := (ok 0 (by decide)).2.2
  simp only [Addr.add,BitVec.add_zero] at first
  exact first

def Returned (L : Layout) (g : Gprs) (x : UInt64) :=
  let a := L.state.cpu.gpr
  g.rax = x.toBitVec ∧ g.rbx = a.rbx ∧ g.rbp = a.rbp ∧ g.r12 = a.r12 ∧
    g.r13 = a.r13 ∧ g.r14 = a.r14 ∧ g.r15 = a.r15

theorem Finish.returned {x : UInt64} (result : Returned L g x) (sn : List ObserveSnap) :
    Finish L 0x100 g [] (.returned x L.vs sn) := by
  intro s h o _ k
  refine ⟨(s,k),.stop trivial,?_⟩
  change XExit L.state s (.returned x L.vs sn)
  simp only [XExit,h.regs]
  refine ⟨result.1,h.rip.trans (L.returnWord h.world.placed).symm,?_,?_⟩
  · rw [h.sp]; simp [top]; rfl
  exact ⟨result.2.1,result.2.2.1,result.2.2.2.1,result.2.2.2.2.1,result.2.2.2.2.2.1,
    result.2.2.2.2.2.2,h.world.data⟩

theorem Finish.execution {out}
    (program : Finish L (BitVec.ofNat 64 (xBase+L.entry)) L.state.cpu.gpr [0x100] out)
    (h : L.Placed) (m : XMapping L.code L.entry L.origin L.img)
    (iso : LogicalRelation.Isolated L.vs) (can : Canonical L) (fit : xBase+L.entry < 2^64) :
    Placement.x64 L.origin L.img L.code L.args L.vs L.reserve L.state.cpu.gpr.rdi L.state.cpu.gpr.rsp ∧
    XExecutionFrom L.origin L.img L.code L.entry L.args L.vs out L.state := by
  obtain ⟨placement,entry⟩ := L.loaded h m iso fit
  exact ⟨placement,XExecutionFrom.of_path entry (program _ (Live.start h m iso can))⟩

/-- Integration with the unbounded source call induction. The local rules
get the emitted certificate and an explicitly initialized machine. They
need no entry, caller chain, projection or budget witness from the client. -/
theorem from_slots {m : SinterModule} {w : X64.X64ModWitness} {fuel out}
    (emit : X64.emitModuleX64 m = some (L.code,w))
    (offset : w.funcs[m.entryFunc.toNat]!.entryOff = L.entry)
    (h : L.Placed) (map : XMapping L.code L.entry L.origin L.img)
    (iso : LogicalRelation.Isolated L.vs) (fit : xBase+L.entry < 2^64)
    (localProof : checkNativeModuleX64 m L.code w = true →
      ∀ o, IsaSimulation.X86.Quiet profile o → ∀ k,
      Entry (x86 o) m L.args L.vs (L.state,k) (fun t => XExit L.state t.1))
    (ev : evalModule fuel m L.args L.vs = some out) :
    Placement.x64 L.origin L.img L.code L.args L.vs L.reserve L.state.cpu.gpr.rdi L.state.cpu.gpr.rsp ∧
    XExecutionFrom L.origin L.img L.code L.entry L.args L.vs out L.state := by
  obtain ⟨placed,entry⟩ := L.loaded h map iso fit
  rw [← offset] at entry ⊢
  exact ⟨placed,x64_from_emission emit entry localProof ev⟩

/-- An entry UD2 needs no stack access. This case includes noncanonical
placements, stack arguments, nonzero entry offsets, and arbitrary reserve.
The source determines the trap code and observations. -/
theorem entry_trap {code origin img entry args vs reserve n sn}
    (map : XMapping code entry origin img)
    (iso : LogicalRelation.Isolated vs)
    (place : ∃ table sp, Placement.x64 origin img code args vs reserve table sp)
    (first : code[entry]? = some 0x0f) (next : code[entry + 1]? = some 0x0b) :
    ∃ s : State, Placement.x64 origin img code args vs reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
      XExecutionFrom origin img code entry args vs (.trapped n vs sn) s := by
  obtain ⟨table,sp,h⟩ := place
  let L : Layout := ⟨origin,img,code,entry,args,vs,reserve,table,sp⟩
  have bound : xBase + code.size ≤ 2^64 := h.2.2.code.1
  have lt := (getElem?_eq_some_iff.mp first).choose
  obtain ⟨placed,entry⟩ := L.loaded h map iso (by dsimp only [L]; omega)
  refine ⟨L.state,placed,XExecutionFrom.of_path entry ?_⟩
  intro o _ k
  refine ⟨(L.state,k),.stop trivial,entry.2.1 _ _ first,?_,entry.2.2.2.1⟩
  have second := entry.2.1 _ _ next
  rw [← Nat.add_assoc,BitVec.ofNat_add] at second
  exact second

end Sinter.Assurance.Native.Loader
