/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64CycleSource

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

namespace Cycle

theorem initSegment (g : Gprs) :
    ∃ f, Segment image 0x20000 g [0x100] 0x20007 f [g.r15,0x100] ∧ f.rsi = g.rsi ∧ f.rdi = 0 := by
  have a := Segment.push (code := image) (pc := 0x20000) (g := g) (xs := [0x100]) r15
    (by decide) (by decide +kernel)
  have b := a.trans (Segment.data r15 (.mov rdi) (by decide) rfl (by decide +kernel))
  have c := b.trans (Segment.data rdi .zero (by decide) rfl (by decide +kernel))
  exact ⟨_,c,rfl,rfl⟩

theorem test (g : Gprs) (xs : Words) :
    Segment image 0x20007 g xs (if g.rsi = 0 then 0x2001a else 0x20010) g xs := by
  have eq : Segment.branchPC 0x20007 false (.inr 10) g.rsi =
      (if g.rsi = 0 then 0x2001a else 0x20010) := by
    simp [Segment.branchPC]
    split <;> decide +kernel
  rw [← eq]
  exact Segment.testBranch rsi false (.inr 10)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem back (g : Gprs) (xs : Words) :
    ∃ f, Segment image 0x20010 g xs 0x20007 f xs ∧ f.rsi = g.rsi-1 ∧ f.rdi = g.rdi+3 := by
  have a := Segment.data (code := image) (pc := 0x20010) (g := g) (xs := xs)
    rsi (.addOffset rsi (-1)) (by decide) rfl (by decide +kernel)
  have b := a.trans (Segment.data rdi (.addOffset rdi 3) (by decide) rfl (by decide +kernel))
  have jump (z : Gprs) : Segment image 0x20018 z xs 0x20007 z xs := by
    have step := Segment.jump (code := image) (pc := 0x20018) (g := z) (xs := xs)
      (.inl (-19)) (by decide +kernel) (by decide +kernel)
    rw [show (0x20018 : Addr).add (jmp (.inl (-19))).length + delta (.inl (-19)) =
      0x20007 by decide +kernel] at step
    exact step
  have c := b.trans (jump _)
  have plus (v : Addr) :
      (Data.addOffset rdi 3).value (g.set rsi v) rdi = g.rdi+3 := rfl
  refine ⟨_,c,?_,plus _⟩
  change g.rsi + (ext (-1)).toBitVec = g.rsi - 1
  rw [show (ext (-1)).toBitVec = -(1 : BitVec 64) by decide +kernel,BitVec.sub_eq_add_neg]

theorem finish (g : Gprs) (v : Addr) :
    ∃ f, Segment image 0x2001a g [v,0x100] 0x100 f [] ∧ f.rax = g.rdi + 1000 := by
  have a := Segment.data (code := image) (pc := 0x2001a) (g := g) (xs := [v,0x100])
    rsi (.mov rdi) (by decide) rfl (by decide +kernel)
  have b := a.trans (Segment.data rdi (.mov r15) (by decide) rfl (by decide +kernel))
  have c := b.trans (Segment.pop r15 (by decide) (by decide +kernel))
  have d := c.trans (Segment.jump (.inr 0) (by decide +kernel) (by decide +kernel))
  have e := d.trans (Segment.data rsi (.addOffset rsi 1000) (by decide) rfl (by decide +kernel))
  have f := e.trans (Segment.data rax (.mov rsi) (by decide) rfl (by decide +kernel))
  exact ⟨_,f.trans (Segment.ret (by decide +kernel) (by decide +kernel)),rfl⟩

/-- Each iteration records a real interpreter observation, visits the
    nonzero successor, and binds both block parameters on the backedge.
    An arbitrary number of iterations uses the same two stack words. -/
theorem simulate (n : Nat) (init x y a b : UInt64) (size : x.toNat = n)
    (ar : Array ArenaView) (sn : List ObserveSnap) (g : Gprs) (v : Addr)
    (dx : g.rsi = x.toBitVec) (dy : g.rdi = y.toBitVec) :
    ∃ rv snaps u, runSteps (5*n+5) program (header init x y a b ar sn) =
        some (.returned rv ar snaps) ∧
      Segment image 0x20007 g [v,0x100] 0x100 u [] ∧ u.rax = rv.toBitVec := by
  induction n generalizing x y a b sn g with
  | zero =>
    have zero : x = 0 := UInt64.toNat_inj.mp size
    subst x
    have branch := test g [v,0x100]
    rw [ite_eq_left (show g.rsi = 0 from dx)] at branch
    obtain ⟨u,r,ans⟩ := finish g v
    refine ⟨y+1000,record (header init 0 y a b ar sn),u,?_,branch.trans r,?_⟩
    · rw [runSteps_eq_indexed]; rfl
    · rw [ans,dy]; rfl
  | succ n ih =>
    have nz : x ≠ 0 := by intro e; rw [e] at size; change 0 = _ at size; omega
    have pred : (x-1).toNat = n := by
      have lim := x.toNat_lt
      rw [size] at lim
      rw [UInt64.toNat_sub,show (1 : UInt64).toNat = 1 from rfl,size]
      omega
    have branch := test g [v,0x100]
    rw [ite_eq_right (show g.rsi ≠ 0 by rw [dx]; intro h; exact nz (UInt64.eq_of_toBitVec_eq h))] at branch
    obtain ⟨f,r,fx,fy⟩ := back g [v,0x100]
    obtain ⟨rv,snaps,u,ev,path,ans⟩ := ih (x-1) (y+3) (x-1) (y+3) pred
      (record (header init x y a b ar sn)) f (by rw [fx,dx]; rfl) (by rw [fy,dy]; rfl)
    refine ⟨rv,snaps,u,?_,branch.trans (r.trans path),ans⟩
    rw [show 5*(n+1)+5 = 5*n+5+5 by omega,tick _ _ _ _ _ _ _ nz,ev]

def first (x : UInt64) (ar : Array ArenaView) : ExecState :=
  { funcId := 0,blkId := 0,pc := 0,regs := #[x,0,0,0,0,0,0,0,0,0]
    frames := [],arenas := ar,snaps := [] }

theorem entrySteps (x : UInt64) (ar : Array ArenaView) (n : Nat) :
    runSteps (n+2) program (first x ar) = runSteps n program (header x x 0 0 0 ar []) := by
  let t := {(first x ar) with pc := 1,regsHi := #[0,0,0,0,0,0,0,0,0,0]}
  have st : stepState program (first x ar) = some (.next t) := by rw [← indexedStep_eq]; rfl
  have j : stepState program t = some (.next (header x x 0 0 0 ar [])) := by
    rw [Branch.source (fn := count) (block := ⟨2,4,3,2,5⟩)
      (target := 1) (off := 1) (cnt := 2) (tok := 1) (xs := [0,2]) (ys := [3,4])
      rfl (by change 0 < 4; decide) (by
        rw [← SinterFunc.slotReader_eq,← SinterFunc.indexedReader_eq]; rfl) rfl rfl rfl]
    rfl
  rw [runSteps,st]
  change runSteps (n+1) program t = _
  rw [runSteps,j]

theorem cyclic_simulates (o : Oracle) (x : UInt64) (ar : Array ArenaView)
    {fuel : Nat} {rv : UInt64} {ar' : Array ArenaView} {sn : List ObserveSnap}
    (ev : evalModule fuel program [x] ar = some (.returned rv ar' sn)) :
    ∃ w n s k, X64.emitModuleX64 program = some (image,w) ∧
      checkNativeModuleX64 program image w = true ∧
      runX64Steps prof o n (x64ModuleCallEntry program image w [x] ar) 0 = some (s,k) ∧
      s.cpu.gpr.rax = rv.toBitVec ∧ s.cpu.rip = 0x100 ∧ s.cpu.gpr.rsp = 0x12000 := by
  obtain ⟨w,ok,zero⟩ := emitted
  have initial := X64MachineInv.entry program image w [x] ar
  rw [zero] at initial
  obtain ⟨g,start,dx,dy⟩ := initSegment (x64ModuleCallEntry program image w [x] ar).cpu.gpr
  obtain ⟨y,_,u,eval,seg,ax⟩ := simulate x.toNat x x 0 0 0 rfl ar [] g
    (x64ModuleCallEntry program image w [x] ar).cpu.gpr.r15 dx dy
  have entry (limit : Nat) : evalModule limit program [x] ar =
      runSteps limit program (first x ar) := by
    rw [evalModule_eq_indexed,runSteps_eq_indexed]; rfl
  rw [entry] at ev
  have same : rv = y := return_unique ev ((entrySteps x ar _).trans eval)
  obtain ⟨⟨s,k⟩,⟨n,run⟩,inv⟩ := start.trans seg _ initial o 0
  have regs : s.cpu.gpr = u := inv.regs
  exact ⟨w,n,s,k,ok,X64.emitModuleX64_sound ok,run,by rw [regs,same,ax],inv.rip,by rw [regs,inv.sp]; rfl⟩

end Cycle
end Sinter.Assurance
