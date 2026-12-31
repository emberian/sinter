/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Call
import Sinter.Assurance.X64Recursive
import Sinter.Assurance.X64Source

/-! A tail transfer followed by recursive calls and resumption. The
induction is on the source argument. Each invocation needs one saved
word, and each nested call adds its own return address. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16384
namespace Sinter.Assurance.Native
open Sinter.Ir Sinter.Backend Sinter.Cert ZellicX86 Cfg.X
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step Trjitt.Tactics.ZellicX86Sim

theorem X.address {s : State} {o : Oracle} {vs : Arenas} {root : Addr}
    (quiet : IsaSimulation.X86.Quiet profile o) (cursor : Nat)
    (d r : Reg) (k : Int32) (tf : s.cpu.rflags.tf = false)
    (bs : BytesAt profile.feat s s.cpu.rip (lea64Disp d r k)) :
    ∃ t j, Path (x86 o) vs root (s,cursor) (t,j) ∧
      StateAt s t (s.cpu.rip.add (lea64Disp d r k).length)
        (s.cpu.gpr.set d (s.cpu.gpr.get r + k.toBitVec.signExtend 64)) := by
  suffices h : ∃ t j, (x86 o).step (s,cursor) (t,j) ∧
      StateAt s t (s.cpu.rip.add (lea64Disp d r k).length)
        (s.cpu.gpr.set d (s.cpu.gpr.get r + k.toBitVec.signExtend 64)) by
    obtain ⟨t,j,next,post⟩ := h
    have eq : XRead t = XRead s := by unfold XRead; rw [post.proc_eq]
    exact ⟨t,j,.one trivial next (.pure eq) trivial,post⟩
  refine X.process quiet cursor tf bs (fun f => decode_lea64Disp _ f d r k) ?_
  dsimp only [exec,Sem.lea,effOffset]
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simp [decode_sext32_64_toNat]

open Loader
variable {L : Layout}

theorem Loader.Block.address {pc : Addr} {g : Gprs} {xs : List Addr}
    (d r : Reg) (k : Int32) (dst : d ≠ rsp)
    (bs : bytes L.code pc (lea64Disp d r k) = true) :
    Block L pc g xs (pc.add (lea64Disp d r k).length)
      (g.set d (g.get r + k.toBitVec.signExtend 64)) xs := by
  intro s h o quiet cursor
  obtain ⟨t,j,p,post⟩ := X.address (vs := L.vs) (root := L.sp) quiet cursor d r k
    h.world.tf (h.world.fetch h.rip bs)
  rw [h.rip,h.regs] at post
  exact ⟨t,j,p,h.next post (gprs_get_set_ne _ dst _)⟩

namespace Recursion
open Example

private def pc (i : Nat) : Addr := BitVec.ofNat 64 (xBase+i)
private def kept (g : Gprs) := (g.rbx,g.rbp,g.r12,g.r13,g.r14)

private theorem wrapper (code : L.code = image) (iso : LogicalRelation.Isolated L.vs)
    (room : 8 ≤ L.reserve) (g : Gprs) :
    ∃ f, Block L (pc 0) g [0x100] (pc 15) f [0x100] ∧ f.rsi = g.rsi ∧
      f.r15 = g.r15 ∧ kept f = kept g := by
  have a := Block.save (L := L) (pc := pc 0) (g := g) (xs := [0x100]) r15 iso
    (by decide) room (by rw [code]; decide +kernel)
  have b := a.trans (Block.mov r15 rdi (by decide) (by rw [code]; decide +kernel))
  have c := b.trans (Block.mov rdi r15 (by decide) (by rw [code]; decide +kernel))
  have d := c.trans (Block.pop r15 (by decide) (by rw [code]; decide +kernel))
  have e := d.trans (Block.tail 0 (by rw [code]; decide +kernel) (by decide +kernel))
  exact ⟨_,e,rfl,rfl,rfl⟩

private theorem splitEntry (code : L.code = image) (iso : LogicalRelation.Isolated L.vs)
    (g : Gprs) (ra : Addr) (xs : List Addr) (room : 8*(xs.length+1) ≤ L.reserve) :
    ∃ f, Block L (pc 15) g (ra::xs) (if g.rsi = 0 then pc 54 else pc 29)
      f (g.r15::ra::xs) ∧ f.rsi = g.rsi ∧ kept f = kept g := by
  have a := Block.save (L := L) (pc := pc 15) (g := g) (xs := ra::xs) r15 iso
    (by simp) room (by rw [code]; decide +kernel)
  have b := a.trans (Block.mov r15 rdi (by decide) (by rw [code]; decide +kernel))
  have c := b.trans (Block.testBranch rsi false (.inr 25)
    (by rw [code]; decide +kernel) (by rw [code]; decide +kernel) (by decide +kernel))
  have eq : Block.branch (pc 20) false (.inr 25) g.rsi =
      (if g.rsi = 0 then pc 54 else pc 29) := by
    simp [Block.branch]
    split <;> decide +kernel
  rw [← eq]
  exact ⟨_,c,rfl,rfl⟩

private theorem descendCall (code : L.code = image) (iso : LogicalRelation.Isolated L.vs)
    (g : Gprs) (xs : List Addr) (live : 0 < xs.length) (room : 8*xs.length ≤ L.reserve) :
    ∃ f, Block L (pc 29) g xs (pc 15) f (pc 41::xs) ∧
      f.rsi = g.rsi-1 ∧ kept f = kept g := by
  have a := Block.address (L := L) (pc := pc 29) (g := g) (xs := xs) rsi rsi (-1)
    (by decide) (by rw [code]; decide +kernel)
  rw [show (-1 : Int32).toBitVec.signExtend 64 = -(1 : Addr) by decide +kernel,
    ← BitVec.sub_eq_add_neg] at a
  have step : Block L (pc 29) g xs (pc 33) (g.set rsi (g.rsi-1)) xs := a
  have b := step.trans (Block.mov rdi r15 (by decide) (by rw [code]; decide +kernel))
  have hop (u : Gprs) : Block L (pc 36) u xs (pc 15) (u.set rsp (u.rsp-8)) (pc 41::xs) := by
    have h := Block.call (L := L) (pc := pc 36) (g := u) (-26) iso live room
      (by rw [code]; decide +kernel) (by decide +kernel)
    rw [show Addr.add (pc 36) 5 + delta (.inr (-26)) = pc 15 by decide +kernel] at h
    exact h
  exact ⟨_,b.trans (hop _),rfl,rfl⟩

private theorem base (code : L.code = image) (g : Gprs) (saved ra : Addr)
    (xs : List Addr) (can : ra.canonical profile.feat.la57 = true) :
    ∃ f, Block L (pc 54) g (saved::ra::xs) ra f xs ∧
      f.rax = g.rsi ∧ f.r15 = saved ∧ kept f = kept g := by
  have a := Block.mov (L := L) (pc := pc 54) (g := g) (xs := saved::ra::xs) rax rsi
    (by decide) (by rw [code]; decide +kernel)
  have b := a.trans (Block.pop r15 (by decide) (by rw [code]; decide +kernel))
  have c := b.trans (Block.ret (by rw [code]; decide +kernel) can)
  exact ⟨_,c,rfl,rfl,rfl⟩

private theorem resumeCall (code : L.code = image) (g : Gprs) (saved ra : Addr)
    (xs : List Addr) (can : ra.canonical profile.feat.la57 = true) :
    ∃ f, Block L (pc 41) g (saved::ra::xs) ra f xs ∧
      f.rax = g.rax+3 ∧ f.r15 = saved ∧ kept f = kept g := by
  have a := Block.mov (L := L) (pc := pc 41) (g := g) (xs := saved::ra::xs) rsi rax
    (by decide) (by rw [code]; decide +kernel)
  have b := a.trans (Block.address rsi rsi 3 (by decide) (by rw [code]; decide +kernel))
  have c := b.trans (Block.mov rax rsi (by decide) (by rw [code]; decide +kernel))
  have d := c.trans (Block.pop r15 (by decide) (by rw [code]; decide +kernel))
  have e := d.trans (Block.ret (by rw [code]; decide +kernel) can)
  exact ⟨_,e,rfl,rfl,rfl⟩

/-- Synchronize all recursive descents and resumptions with the IR.
Neither the source fuel nor the initial machine stack size is fixed. -/
private theorem segment (code : L.code = image) (iso : LogicalRelation.Isolated L.vs)
    (n : Nat) (x : UInt64) (count : x.toNat = n) (g : Gprs) (arg : g.rsi = x.toBitVec)
    (ra : Addr) (can : ra.canonical profile.feat.la57 = true) (xs : List Addr)
    (fs : List CallFrame) (room : 8*(xs.length+1)+16*n ≤ L.reserve) (fuel : Nat) :
    ∃ y f, runSteps (fuel + 5*n + 2) recursive (enter x fs L.vs) = leave fuel y fs L.vs ∧
      Block L (pc 15) g (ra::xs) ra f xs ∧ f.rax = y.toBitVec ∧
      f.r15 = g.r15 ∧ kept f = kept g := by
  induction n generalizing x g ra xs fs fuel with
  | zero =>
    have hx : x = 0 := UInt64.toNat_inj.mp count
    subst x
    obtain ⟨u,start,a,b⟩ := splitEntry code iso g ra xs (by omega)
    have z : g.rsi = 0 := arg
    rw [ite_eq_left z] at start
    obtain ⟨f,last,v,saved,keep⟩ := base code u g.r15 ra xs can
    exact ⟨0,f,baseEval fuel fs L.vs,start.trans last,v.trans (a.trans z),saved,keep.trans b⟩
  | succ n ih =>
    have nz : x ≠ 0 := by intro e; rw [e] at count; change 0 = _ at count; omega
    have pred : (x-1).toNat = n := by
      rw [UInt64.toNat_sub_of_le x 1 (by change 1 ≤ x.toNat; omega),UInt64.toNat_one,count]
      omega
    obtain ⟨u,start,a,b⟩ := splitEntry code iso g ra xs (by omega)
    have nz' : g.rsi ≠ 0 := by
      rw [arg]; intro h; exact nz (UInt64.eq_of_toBitVec_eq h)
    rw [ite_eq_right nz'] at start
    obtain ⟨v,call,dec,c⟩ := descendCall code iso u (g.r15::ra::xs) (by simp) (by simp; omega)
    have arg' : v.rsi = (x-1).toBitVec := by rw [dec,a,arg]; rfl
    obtain ⟨y,f,ev,exec,ans,_,d⟩ := ih (x-1) pred v arg' (pc 41) (by decide +kernel)
      (g.r15::ra::xs) (caller x::fs) (by simp; omega) (fuel+2)
    obtain ⟨t,last,r,saved,e⟩ := resumeCall code f g.r15 ra xs can
    refine ⟨y+3,t,?_,start.trans (call.trans (exec.trans last)),by rw [r,ans]; rfl,saved,
      e.trans (d.trans (c.trans b))⟩
    rw [show fuel + 5*(n+1) + 2 = (fuel+2 + 5*n + 2) + 3 by omega,
      nextEval x nz,ev,leaveEval]

theorem finish (code : L.code = image) (iso : LogicalRelation.Isolated L.vs)
    {x : UInt64} (arg : L.state.cpu.gpr.rsi = x.toBitVec) (room : 16*x.toNat+8 ≤ L.reserve)
    {fuel out} (ev : evalModule fuel recursive [x] L.vs = some out) :
    Finish L (pc 0) L.state.cpu.gpr [0x100] out := by
  obtain ⟨u,tail,a,b,c⟩ := wrapper code iso (by omega) L.state.cpu.gpr
  obtain ⟨y,f,src,p,r,saved,keep⟩ := segment code iso x.toNat x rfl u (a.trans arg)
    0x100 (by decide +kernel) [] [] (by simp; omega) 0
  have run : evalModule (0+5*x.toNat+2+1) recursive [x] L.vs = some (.returned y L.vs []) :=
    (enterEval x _ _).trans src
  rw [CheckedCall.outcome_unique ev run]
  apply (tail.trans p).finish
  apply Finish.returned
  have eq := keep.trans c
  simp only [kept,Prod.mk.injEq] at eq
  exact ⟨r,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2.1,eq.2.2.2.2,saved.trans b⟩

/-- Both mappings, arbitrary arena contents and arbitrary source fuel.
The monitor still ranges over every budget, independently of reserve. -/
theorem simulation {code w origin img x vs fuel out reserve table sp}
    (em : X64.emitModuleX64 recursive = some (code,w))
    (mapped : XMapping code w.funcs[recursive.entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (placed : Placement.x64 origin img code [x] vs reserve table sp)
    (room : 16*x.toNat+8 ≤ reserve)
    (canonical : ∀ a : Addr, sp.toNat - reserve ≤ a.toNat → a.toNat < sp.toNat + 8 →
      a.canonical profile.feat.la57 = true)
    (ev : evalModule fuel recursive [x] vs = some out) :
    ∃ s : State, Placement.x64 origin img code [x] vs reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
      XExecutionFrom origin img code w.funcs[recursive.entryFunc.toNat]!.entryOff [x] vs out s := by
  obtain ⟨w',ok,offset⟩ := Example.emitted
  rw [em] at ok
  cases ok
  rw [offset] at mapped ⊢
  let L : Layout := ⟨origin,img,image,0,[x],vs,reserve,table,sp⟩
  exact ⟨L.state,(finish (L := L) (x := x) rfl iso rfl room ev).execution placed mapped iso canonical
    (by change xBase+0 < 2^64; decide)⟩

end Recursion
end Sinter.Assurance.Native
