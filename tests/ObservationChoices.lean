-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationFinite

set_option autoImplicit false
namespace Choices
-- Moving the index into the traversal and enumerating its finite
-- possibilities can produce very different code for the same input.
def priced (x : Nat) :=
  (([3,2,7,1] : List Nat).zipIdx (x % 4)).foldl (fun a p => a + p.2 * p.1) 0

trial_observations priced as plan
example : plan_recurrence = plan_selector :=
  plan_recurrence_correct.symm.trans plan_selector_correct
example (x : Nat) : plan_recurrence x = x % 4 * 13 + 19 := rfl
open Lean in
run_cmd do
  let env ← getEnv
  if ((Compiler.CSimp.ext.getState env).map.find? ``priced).isSome then
    throwError "trials must not change the original implementation"
  let .defnInfo a ← getConstInfo ``plan_selector | throwError "missing selector"
  let .defnInfo b ← getConstInfo ``plan_recurrence | throwError "missing recurrence"
  if a.value == b.value then throwError "expected different residual terms"
end Choices

def chooseIndex (x : Nat) := Choices.plan_recurrence x
def chooseCases (x : Nat) := Choices.plan_selector x
