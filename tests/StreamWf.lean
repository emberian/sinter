/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.WfFast

/-! Run with `lake env lean --run tests/StreamWf.lean`. Exercise the kernel,
    the list specification, the array checker and decoded-slice replay. -/
set_option autoImplicit false
open Sinter.Ir

-- Kernel clients also reduce WfFast.check on a known prefix.
example (rest : List SinterFunc) :
    WfFast.check (sampleValidFunc :: rest) sampleValidFunc = true := rfl

private def sample (ops : Array SinterSlot) : SinterFunc :=
  SinterFunc.ofSlots "body" 1 .i64 #[.i64, .tok, .i64, .i64]
    #[⟨0,ops.size.toUInt32,0,1,1⟩] ops #[0]

private def compareCheckers (f : SinterFunc) (want : Bool) : IO Unit := do
  let m : SinterModule := { funcs := #[f], entryFunc := 0 }
  let spec := checkModuleWf m
  let fast := checkModuleWfFast m
  let replay := WfFast.replay m.funcs f f.blockSlices
  unless spec == want && fast == spec && replay == spec do
    throw (IO.userError s!"{f.name} expected {want}, got spec={spec}, fast={fast}, replay={replay}")

def main : IO Unit := do
  let ret : SinterSlot := .ret .i64 0 1
  let set : SinterSlot := .const64 .i64 2 7
  compareCheckers (sample #[]) false
  compareCheckers (sample #[ret]) true
  compareCheckers (sample #[set]) false
  compareCheckers (sample #[set, .ret .i64 2 1]) true
  compareCheckers (sample #[ret, ret]) false
  compareCheckers (sample #[set, ret, ret]) false
  compareCheckers (sample #[set, set, ret]) false
  compareCheckers (sample #[set, .mov .i64 3 2, .ret .i64 3 1]) true
  compareCheckers (sample #[set, .mov .i64 3 3, .ret .i64 3 1]) false
  compareCheckers sampleValidFunc true
  compareCheckers sampleStaleTokFunc false
  compareCheckers (tableExample 1 2 1) true
  compareCheckers (tableExample 1 2 2) false
  IO.println "PASS body, terminator, malformed SSA and checked replay"
