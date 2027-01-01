-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAuto

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
namespace CombinationTest
open Lean Meta Elab Command Sinter.Elab.ObservationAuto

def price (x : Nat) :=
  (([3,2,7,1] : List Nat).zipIdx (x % 4)).foldl (fun a p => a + p.2 * p.1) 0
def fare (x : Nat) :=
  (([9,3,7,8] : List Nat).zipIdx (x % 3)).foldl (fun a p => a + p.2 * p.1) 0
def total (n : Nat) := price n + fare (n+1)

private def checkBody (dst : Name) (edits : Array Edit) : MetaM Unit := do
  let .defnInfo d ← getConstInfo dst | throwError "missing {dst}"
  let deps := d.value.getUsedConstants
  for e in edits do
    if e.source == ``total then continue
    unless deps.contains (e.candidate.getD e.source) do
      throwError "{dst} did not install {e.strategy} at {e.source}"

-- A winner at the root masks both weighted lookups. A tuned traversal
-- continues under that cut, using the original visit and trial budgets.
run_cmd liftTermElabM do
  let base ← optimize ``total `CombinationTest.base {explore := true}
  unless base.cuts.map Prod.fst == #[``total] && base.visited == 1 do
    throwError "unexpected primary cut"
  let stopped ← optimize ``total `CombinationTest.stopped
    {explore := true,attempts := base.trials.size} true
  unless stopped.truncated && stopped.trials.size == base.trials.size do
    throwError "exploration restarted the trial budget"
  let r ← optimize ``total `CombinationTest.explore {explore := true} true
  unless r.visited == 3 && r.cuts.map Prod.fst == #[``total] &&
      [``price,``fare].all (fun n => r.trials.any (fun t => t.source == n &&
          t.exposedBy == some ``total && t.candidate.isSome)) do
    throwError "missed a hidden lookup or revisited the primary"
  let some joint := (proposals r 4).find? (fun es => es.size == 3)
    | throwError "no joint replacement behind the root"
  let both := joint.filter (·.candidate.isSome)
  unless both.size == 2 && !(proposals r 8 1).any (fun es => es.size > 2) do
    throwError "wrong active cut count"
  relinkEdits r `CombinationTest.joint joint
  checkBody `CombinationTest.joint joint
  -- Both children have valid links individually. Without releasing
  -- their parent neither can be installed. No silently smaller plan.
  let refused ← try
    relinkEdits r `CombinationTest.veto both
    pure false
  catch ex =>
    unless (← ex.toMessageData.toString).contains "unreached change" do throw ex
    pure true
  let env ← getEnv
  unless refused && !env.contains `CombinationTest.veto && !env.contains `CombinationTest.veto_link do
    throwError "accepted or leaked a partial alternative"

example : total = joint := joint_link

-- Disable the root optimization to test independent local strategy
-- exchanges, one-cut reversions and mixed alternatives.
run_cmd liftTermElabM do
  let r ← optimize ``total `CombinationTest.split {explore := true, skip := ["_recurrence"]} true
  let options := proposals r 1000000
  unless r.cuts.size == 2 && options.size == 8 && (proposals r 0).isEmpty &&
      proposals r 4 == options.take 4 do throwError "incorrect portfolio limits"
  unless options.any (fun es => es.size == 2 && es.all (·.candidate.isSome) &&
      es[0]!.strategy != es[1]!.strategy) do throwError "missing mixed strategy pair"
  for n in [``price,``fare] do
    unless options.any (fun es => es.size == 1 && es[0]!.source == n && es[0]!.strategy == "revert") do
      throwError "missing omission of {n}"
  unless options.any (fun es => es.size == 2 && es.any (·.candidate.isNone)) do
    throwError "missing strategy change combined with omission"
  for i in [:options.size] do
    let dst := `CombinationTest.option |>.appendAfter (toString i)
    relinkEdits r dst options[i]!
    checkBody dst options[i]!
    for earlier in [:i] do
      let a := options[i]!
      let b := options[earlier]!
      if a.size == b.size && a.all b.contains then throwError "duplicate proposal"

end CombinationTest
