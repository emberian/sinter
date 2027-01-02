-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationSession

/-! A syntactically present head with many inapplicable equations must not
    hide another head or an explicitly requested equation on the same head. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Starvation
open Lean Meta Elab Command Sinter.Elab.ObservationAuto

def noise (n : Nat) := n
theorem at1 : noise 1 = 1 := rfl
theorem at2 : noise 2 = 2 := rfl
theorem at3 : noise 3 = 3 := rfl
theorem at4 : noise 4 = 4 := rfl
theorem at5 : noise 5 = 5 := rfl
theorem at6 : noise 6 = 6 := rfl
theorem at7 : noise 7 = 7 := rfl
theorem at8 : noise 8 = 8 := rfl
register_observation_laws [at1]
register_observation_laws [at2]
register_observation_laws [at3]
register_observation_laws [at4]
register_observation_laws [at5]
register_observation_laws [at6]
register_observation_laws [at7]
register_observation_laws [at8]

def costly (n : Nat) := Nat.repeat Nat.succ n 0
theorem erase (n : Nat) : costly n = n := by
  unfold costly
  induction n with
  | zero => rfl
  | succ _ ih => exact congrArg Nat.succ ih
register_observation_laws [erase]
theorem general (n : Nat) : noise n = n := rfl
register_observation_laws [general]

def clean (n : Nat) := costly n
def hidden (n : Nat) := let _unused := noise n; costly n
def late (n : Nat) := noise n
def finite (n : Nat) := if n%2 = 0 then noise 3 else noise 7
example : clean = hidden := rfl

private def wanted := "law/Starvation.general"
private def earlier := (List.range 8).map fun i => s!"law/Starvation.at{i+1}"

run_cmd liftTermElabM do
  let fair ← optimize ``hidden `Starvation.fast {attempts := 2, skip := ["_recurrence"]}
  unless fair.trials.size == 2 && fair.trials[1]!.strategy == "law/Starvation.erase" &&
      fair.link.isSome && fair.truncated do
    throwError "unrelated head starved a valid rewrite: {toJson fair |>.compress}"
  let stop ← optimize ``late `Starvation.short {attempts := 8, explore := true} true
  unless stop.truncated && stop.trials.size == 8 && stop.link.isNone &&
      stop.nextTrial == some ⟨``late,wanted⟩ do
    throwError "lost the budget frontier: {toJson stop |>.compress}"
  let full ← optimize ``late `Starvation.complete {explore := true} true
  unless full.trials.any (fun t => t.strategy == wanted && t.candidate.isSome) &&
      !full.truncated && full.nextTrial.isNone && full.link.isSome do
    throwError "exploration ignored a matching equation"
  for (src,dst,tag) in [(``late,`Starvation.first,wanted),
      (``finite,`Starvation.factored,"factor/Starvation.general")] do
    let forced ← optimize src dst {attempts := 1, prefer := some tag}
    unless forced.trials.size == 1 && forced.trials[0]!.strategy == tag &&
        forced.link.isSome && !forced.truncated && forced.nextTrial.isNone do
      throwError "late preferred route was not first: {toJson forced |>.compress}"
  let filtered ← optimize ``late `Starvation.filtered {attempts := 1, skip := earlier}
  unless filtered.trials[0]!.strategy == wanted && filtered.link.isSome do
    throwError "skip consumed the attempt budget"
  let veto ← optimize ``late `Starvation.veto {prefer := some wanted, skip := [wanted]}
  if veto.trials.any (·.strategy == wanted) then throwError "preference bypassed an explicit skip"

example : clean = fast := fast_link
example : late = complete := complete_link
example : late = first := first_link
example : finite = factored := factored_link
example : late = filtered := filtered_link

-- The first untried tag is actionable, even under the same budget.
run_cmd do
  let env ← getEnv
  let ask := fun (query : Json) => do
    let r ← Sinter.Elab.ObservationSession.respond env query.compress
    unless r.getObjValD "ok" == .bool true do throwError "session failed: {r.compress}"
    pure (r.getObjValD "result")
  let short ← ask (json% {"op":"plan","name":"Starvation.late","attempts":8})
  let next := short.getObjValD "nextTrial"
  unless short.getObjValD "truncated" == .bool true &&
      next == (json% {"source":"Starvation.late","strategy":$(wanted)}) do
    throwError "missing cutoff diagnostic: {short.compress}"
  let response ← ask (json% {"op":"intervene","name":"Starvation.late","attempts":8,
    "variants":[{"prefer":$(next.getObjValD "strategy")}]})
  let .ok #[before,after] := (response.getObjValD "plans").getArr?
    | throwError "missing comparison"
  unless before.getObjValD "nextTrial" == next && after.getObjValD "status" == .str "selected" &&
      after.getObjValD "truncated" == .bool false && after.getObjValD "nextTrial" == .null do
    throwError "replaying the reported preference failed: {response.compress}"

end Starvation
