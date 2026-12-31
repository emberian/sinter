/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64Examples

/-! Source contracts independent of Arm execution. The only bound on
    inputs here is their UInt64 width. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace Sinter.Assurance
open Sinter.Ir

theorem fuel_unique {m : SinterModule} {s : ExecState} {f g : Nat}
    {x y : UInt64} {a b : Array ArenaView} {p q : List ObserveSnap}
    (h : runSteps f m s = some (.returned x a p))
    (k : runSteps g m s = some (.returned y b q)) : x = y := by
  induction f generalizing s g with
  | zero => cases h
  | succ f ih =>
    cases g with
    | zero => cases k
    | succ g =>
      rw [runSteps] at h k
      generalize stepState m s = out at h k
      cases out with
      | none => contradiction
      | some z =>
        cases z with
        | next => exact ih h k
        | returned => cases h; cases k; rfl
        | trapped => cases h

theorem eval_unique {m : SinterModule} {args : List UInt64} {ar : Array ArenaView} {f g : Nat}
    {x y : UInt64} {a b : Array ArenaView} {p q : List ObserveSnap}
    (h : evalModule f m args ar = some (.returned x a p))
    (k : evalModule g m args ar = some (.returned y b q)) : x = y := by
  unfold evalModule at h k
  split at h <;> try contradiction
  next hf =>
    rw [dite_eq_left hf] at k
    dsimp only at h k
    split at h <;> try contradiction
    next hb =>
      rw [dite_eq_left hb] at k
      split at h <;> try contradiction
      next fs eq =>
        simp only [eq] at k
        split at h <;> try contradiction
        next arity =>
          rw [ite_eq_left arity] at k
          exact fuel_unique h k

-- As in CompiledVatKernel, submit Eq.refl to the kernel directly.
-- The elaborator otherwise re-expands the slab builder at every opcode.
open Lean Meta Elab Tactic in
local elab "kernel_rfl" : tactic => do
  let goal ← getMainGoal
  let some (_, _, rhs) := (← getMainTarget).eq? | throwError "expected equality"
  goal.assign (← mkEqRefl rhs)
  replaceMainGoal []

namespace Examples

def entry (x : UInt64) (ar : Array ArenaView) (fs : List CallFrame) : ExecState :=
  {funcId := 1,blkId := 0,pc := 0,regs := #[x,0,0,0,0,0,0,0],
   regsHi := #[0,0,0,0,0,0,0,0],frames := fs,arenas := ar,snaps := []}

def caller (x : UInt64) : CallFrame :=
  ⟨1,1,3,4,#[x,0,0,x-1,0,0,0,0],#[0,0,0,0,0,0,0,0]⟩

def afterReturn (k : Nat) (ar : Array ArenaView) (x : UInt64) : List CallFrame → Option StepOutcome
  | [] => some (.returned x ar [])
  | f::fs =>
    let rs := wrReg f.callerRegs f.retDst x
    runSteps k count {
      funcId := f.callerFunc, blkId := f.callerBlk, pc := f.resumePc, regs := rs,
      regsHi := wrRegHi rs.size f.callerRegsHi f.retDst 0, frames := fs, arenas := ar, snaps := [] }

theorem peel (x : UInt64) (nz : x ≠ 0) (ar : Array ArenaView)
    (fs : List CallFrame) (k : Nat) :
    runSteps (k+3) count (entry x ar fs) =
      runSteps k count (entry (x-1) ar (caller x :: fs)) := by
  let st := entry x ar fs
  have hf : st.funcId.toNat < count.funcs.size := by change 1 < 2; decide
  have hb : st.blkId.toNat < count.funcs[st.funcId.toNat].blocks.size := by change 0 < 3; decide
  have sl : count.funcs[st.funcId.toNat].getSlot? st.pc.toNat =
      some (.brCond 0 1 0 0 2 0 0 1) := by kernel_rfl
  have test : (rdReg st.regs 0 != 0) = true := bne_iff_ne.mpr nz
  have one : stepState count st = some (.next {st with blkId := 1,pc := 1}) := by
    unfold stepState stepWith
    rw [dite_eq_left hf,dite_eq_left hb,sl]
    simp only [test,↓reduceIte]
    kernel_rfl
  change runSteps (k+3) count st = _
  rw [runSteps,one]
  kernel_rfl

theorem unwind (x : UInt64) (ar : Array ArenaView) (fs : List CallFrame) (k : Nat) :
    afterReturn (k+2) ar (x-1) (caller x :: fs) = afterReturn k ar x fs := by
  have cancel : x - 1 + 1 = x := by
    apply UInt64.eq_of_toBitVec_eq
    simp [BitVec.sub_add_cancel]
  refine Eq.trans (b := afterReturn k ar (x-1+1) fs) ?_ ?_
  · cases fs <;> kernel_rfl
  · rw [cancel]

theorem count_run (x : UInt64) (ar : Array ArenaView) (fs : List CallFrame) (k : Nat) :
    runSteps (k + 5*x.toNat + 2) count (entry x ar fs) = afterReturn k ar x fs := by
  by_cases zero : x = 0
  · subst x
    cases fs <;> kernel_rfl
  have dec : (x-1).toNat = x.toNat-1 := by
    have nz : x.toNat ≠ 0 := fun h => zero (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
    rw [UInt64.toNat_sub]
    have := x.toNat_lt
    simp only [show (1 : UInt64).toNat = 1 from rfl,UInt64.size]
    omega
  have nz : x.toNat ≠ 0 := fun h => zero (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
  rw [show k + 5*x.toNat + 2 = (k+2 + 5*(x-1).toNat + 2) + 3 by omega,
    peel x zero,count_run (x-1),unwind]
termination_by x.toNat
decreasing_by omega

theorem count_eval (x : UInt64) (ar : Array ArenaView) :
    evalModule (5*x.toNat+3) count [x] ar = some (.returned x ar []) := by
  refine Eq.trans (b := runSteps (5*x.toNat+2) count (entry x ar [])) ?_ ?_
  · kernel_rfl
  simpa only [Nat.zero_add,afterReturn] using count_run x ar [] 0

/-- At the loop header the last temporary is dead. The backedge
    simultaneously rebinds the loop parameter to the decremented value. -/
def header (initial x tmp : UInt64) (ar : Array ArenaView) (snaps : List ObserveSnap) : ExecState :=
  {funcId := 1,blkId := 1,pc := 1,regs := #[initial,0,x,0,0,tmp,0],
   regsHi := #[0,0,0,0,0,0,0],frames := [],arenas := ar,snaps}

def observe (st : ExecState) : ObserveSnap := ⟨1,1,1,1,st.regs⟩

private theorem lap (initial x tmp : UInt64) (nz : x ≠ 0) (ar : Array ArenaView)
    (snaps : List ObserveSnap) (k : Nat) :
    runSteps (k+4) loop (header initial x tmp ar snaps) =
      runSteps k loop (header initial (x-1) (x-1) ar (snaps ++ [observe (header initial x tmp ar snaps)])) := by
  let cur := header initial x tmp ar snaps
  let st := {cur with pc := 2,snaps := snaps ++ [observe cur]}
  have hf : st.funcId.toNat < loop.funcs.size := by change 1 < 2; decide
  have hb : st.blkId.toNat < loop.funcs[st.funcId.toNat].blocks.size := by change 1 < 4; decide
  have sl : loop.funcs[st.funcId.toNat].getSlot? st.pc.toNat =
      some (.brCond 2 2 0 0 3 0 0 3) := by kernel_rfl
  have test : (rdReg st.regs 2 != 0) = true := bne_iff_ne.mpr nz
  have one : stepState loop st = some (.next {st with blkId := 2,pc := 3}) := by
    unfold stepState stepWith
    rw [dite_eq_left hf,dite_eq_left hb,sl]
    simp only [test,↓reduceIte]
    kernel_rfl
  refine Eq.trans (b := runSteps (k+3) loop st) ?_ ?_
  · kernel_rfl
  rw [runSteps,one]
  kernel_rfl

theorem loop_run (initial x tmp : UInt64) (ar : Array ArenaView) (snaps : List ObserveSnap) :
    ∃ ss, runSteps (4*x.toNat+3) loop (header initial x tmp ar snaps) = some (.returned 0 ar ss) := by
  by_cases zero : x = 0
  · subst x
    exact ⟨snaps ++ [observe (header initial 0 tmp ar snaps)],by kernel_rfl⟩
  have nz : x.toNat ≠ 0 := fun h => zero (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
  have dec : (x-1).toNat = x.toNat-1 := by
    rw [UInt64.toNat_sub]
    have := x.toNat_lt
    simp only [show (1 : UInt64).toNat = 1 from rfl,UInt64.size]
    omega
  rw [show 4*x.toNat+3 = (4*(x-1).toNat+3)+4 by omega,lap _ _ _ zero]
  exact loop_run _ _ _ _ _
termination_by x.toNat
decreasing_by omega

theorem loop_eval (x : UInt64) (ar : Array ArenaView) :
    ∃ ss, evalModule (4*x.toNat+5) loop [x] ar = some (.returned 0 ar ss) :=
  by
    obtain ⟨ss,h⟩ := loop_run x x 0 ar []
    refine ⟨ss,Eq.trans ?_ h⟩
    kernel_rfl

end Examples

namespace Native.ArmLoader

/-- Enter the loop directly, skipping the tail-call relay. -/
def countdown : SinterModule := {Examples.loop with entryFunc := 1}

private theorem same_steps (st : ExecState) (k : Nat) :
    runSteps k countdown st = runSteps k Examples.loop st := by
  induction k generalizing st with
  | zero => rfl
  | succ k ih =>
    have same : stepState countdown st = stepState Examples.loop st := rfl
    rw [runSteps,runSteps,same]
    split <;> first | rfl | exact ih _

theorem cycle_source (x : UInt64) (vs : Array ArenaView) :
    ∃ sn, evalModule (4*x.toNat+4) countdown [x] vs = some (.returned 0 vs sn) := by
  obtain ⟨sn,ev⟩ := Examples.loop_run x x 0 vs []
  rw [← same_steps] at ev
  refine ⟨sn,Eq.trans ?_ ev⟩
  kernel_rfl

/-- The two operands start in X6 and X7. They are absent from the
five-argument certificate bank shared by the original graph machines. -/
def seven : SinterModule :=
  { funcs := #[SinterFunc.ofSlots "sum67" 7 .i64
      #[.i64,.i64,.i64,.i64,.i64,.i64,.i64,.tok,.i64]
      #[⟨0,2,0,7,7⟩]
      #[.alu .add64 8 5 6,.ret .i64 8 7] #[0,1,2,3,4,5,6]], entryFunc := 0 }

theorem seven_source (a b c d e x y : UInt64) (vs : Array ArenaView) :
    evalModule 2 seven [a,b,c,d,e,x,y] vs = some (.returned (x+y) vs []) := by
  kernel_rfl

end Native.ArmLoader
end Sinter.Assurance
