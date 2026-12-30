-- SPDX-License-Identifier: AGPL-3.0-only
import Lean
open Lean

-- Include creation of a fresh type checker. Alternate the operand order
-- so the evaluator cannot share one loop-invariant result.
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let two := mkRawNatLit 2
  let x := mkApp2 (mkConst ``Nat.beq) (mkApp2 (mkConst ``Nat.add) two two) (mkRawNatLit 4)
  let y := mkConst ``Bool.true
  let count := 100000
  let start ← IO.monoNanosNow
  for i in [:count] do
    let a := if i % 2 == 0 then x else y
    let b := if i % 2 == 0 then y else x
    unless Kernel.isDefEqGuarded env {} a b do throwError "conversion failed"
  let elapsed := (← IO.monoNanosNow) - start
  IO.println s!"{count} conversions, {elapsed / count} ns/call"
