/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Elab.Term
import Sinter.Ir.Sem
import Sinter.Ir.WfFast

/-! Kernel replay through the indexed instruction reader. Keep the transition
rules in one place. The elaborator only builds a candidate term, and the
kernel checks the equality to the reference interpreter below. -/
set_option autoImplicit false
namespace Sinter.Ir

open Lean Elab Term in
local elab "indexedStep%" : term => do
  let some body := (← getConstInfo ``stepState).value? | throwError "missing stepState"
  return body.replace fun e =>
    if e.isConstOf ``SinterFunc.getSlot? then some (mkConst ``SinterFunc.slotReader) else none

def indexedStep : SinterModule → ExecState → Option StepOutcome := indexedStep%

theorem indexedStep_eq : indexedStep = stepState := by
  unfold indexedStep stepState
  rw [SinterFunc.slotReader_eq]

def indexedRun (fuel : Nat) (m : SinterModule) (st : ExecState) : Option StepOutcome :=
  match fuel with
  | 0 => none
  | n + 1 =>
    match indexedStep m st with
    | none => none
    | some (.next t) => indexedRun n m t
    | some done => some done

theorem runSteps_eq_indexed : runSteps = indexedRun := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih =>
    funext m st
    rw [runSteps, indexedRun, indexedStep_eq, ih]
    rfl

def evalIndexed (fuel : Nat) (m : SinterModule) (args : List UInt64) (arenas : Array ArenaView) :
    Option StepOutcome :=
  if hf : m.entryFunc.toNat < m.funcs.size then
    let fn := m.funcs[m.entryFunc.toNat]
    if hb : 0 < fn.blocks.size then
      let b0 := fn.blocks[0]
      match fn.getArgs b0.paramsOff b0.paramsCnt with
      | some formals =>
        if formals.length == args.length then
          let regs0 := bindParams (Array.replicate fn.numRegs.toNat 0) formals args
          indexedRun fuel m {
            funcId := m.entryFunc, blkId := 0, pc := b0.startOp,
            regs := regs0, frames := [], arenas, snaps := [] }
        else none
      | none => none
    else none
  else none

theorem evalModule_eq_indexed : evalModule = evalIndexed := by
  unfold evalModule evalIndexed
  rw [runSteps_eq_indexed]
  rfl

end Sinter.Ir
