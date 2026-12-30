-- SPDX-License-Identifier: AGPL-3.0-only
-- Build a literal closed Bool expression with no helper definition at the root.
import Lean
set_option maxRecDepth 16384
set_option maxHeartbeats 4000000
open Lean Elab Term
elab "negations%" n:num b:term : term => do
  let mut e ← elabTerm b (some (mkConst ``Bool))
  for _ in [:n.getNat] do
    e := mkApp (mkConst ``Bool.not) e
  return e

example : (negations% 160 true) = true := rfl
example : false = (negations% 161 true) := rfl
example : (negations% 161 true) = false := rfl
example : true = (negations% 160 true) := rfl
example : (negations% 180 true) = true := by decide +kernel
example : (negations% 181 true) = false := by decide
