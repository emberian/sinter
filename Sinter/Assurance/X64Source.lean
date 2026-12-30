/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64Examples
import Sinter.Ir.EvalFast

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

/-- Once the interpreter has returned, varying the fuel cannot change the result. -/
theorem return_unique {m : SinterModule} {s : ExecState} {n k : Nat}
    {x y : UInt64} {a b : Array ArenaView} {u v : List ObserveSnap}
    (left : runSteps n m s = some (.returned x a u))
    (right : runSteps k m s = some (.returned y b v)) : x = y := by
  induction n generalizing s k with
  | zero => contradiction
  | succ n ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      rw [runSteps] at left right
      split at left <;> rename_i e <;> rw [e] at right
      · contradiction
      · exact ih left right
      · cases left
        cases right
        rfl

namespace Example

def enter (x : UInt64) (fs : List CallFrame) (ar : Array ArenaView) : ExecState :=
  { funcId := 1, blkId := 0, pc := 0, regs := #[x,0,0,0,0,0,0,0]
    regsHi := #[0,0,0,0,0,0,0,0], frames := fs, arenas := ar, snaps := [] }

def caller (x : UInt64) : CallFrame :=
  { callerFunc := 1, callerBlk := 1, resumePc := 3, retDst := 4
    callerRegs := #[x,0,0,x-1,0,0,0,0], callerRegsHi := #[0,0,0,0,0,0,0,0] }

def leave (fuel : Nat) (x : UInt64) (fs : List CallFrame) (ar : Array ArenaView) : Option StepOutcome :=
  match fs with
  | [] => some (.returned x ar [])
  | fr :: rest => runSteps fuel recursive {
      funcId := fr.callerFunc, blkId := fr.callerBlk, pc := fr.resumePc
      regs := wrReg fr.callerRegs fr.retDst x
      regsHi := wrRegHi (wrReg fr.callerRegs fr.retDst x).size fr.callerRegsHi fr.retDst 0
      frames := rest, arenas := ar, snaps := [] }

theorem enterEval (x : UInt64) (fuel : Nat) (ar : Array ArenaView) :
    evalModule (fuel+1) recursive [x] ar = runSteps fuel recursive (enter x [] ar) := by
  rw [evalModule_eq_indexed,runSteps_eq_indexed]; rfl

theorem baseEval (fuel : Nat) (fs : List CallFrame) (ar : Array ArenaView) :
    runSteps (fuel+2) recursive (enter 0 fs ar) = leave fuel 0 fs ar := by
  unfold leave
  rw [runSteps_eq_indexed]
  cases fs <;> rfl

private def takeBranch (st : ExecState) (nz : Bool) : Option StepOutcome :=
  let (tgt, aOff, aCnt) : UInt16 × UInt16 × UInt8 := if nz then (1,0,0) else (2,0,0)
  if ht : tgt.toNat < triple.blocks.size then
    let blk := triple.blocks[tgt.toNat]
    match triple.getArgs aOff aCnt, triple.getArgs blk.paramsOff blk.paramsCnt with
    | some xs, some ys =>
      some (.next {st with
        blkId := tgt, pc := blk.startOp
        regs := bindParams st.regs ys (xs.map (rdReg st.regs))
        regsHi := bindParamsHi st.regs.size st.regsHi ys (xs.map (rdReg st.regsHi))})
    | _, _ => none
  else none

theorem nextEval (x : UInt64) (ne : x ≠ 0) (fuel : Nat) (fs : List CallFrame) (ar : Array ArenaView) :
    runSteps (fuel+3) recursive (enter x fs ar) =
      runSteps fuel recursive (enter (x-1) (caller x :: fs) ar) := by
  have step : stepState recursive (enter x fs ar) =
      some (.next {(enter x fs ar) with blkId := 1, pc := 1}) := by
    rw [← indexedStep_eq]
    change takeBranch (enter x fs ar) (x != 0) = _
    rw [show (x != 0) = true by simp [ne]]
    rfl
  rw [runSteps,step]
  rw [runSteps_eq_indexed]
  unfold caller
  simp only [UInt64.sub_eq_add_neg]
  rfl

theorem leaveEval (x y : UInt64) (fuel : Nat) (fs : List CallFrame) (ar : Array ArenaView) :
    leave (fuel+2) y (caller x :: fs) ar = leave fuel (y+3) fs ar := by
  unfold leave
  rw [runSteps_eq_indexed]
  cases fs <;> rfl

end Example
end Sinter.Assurance
