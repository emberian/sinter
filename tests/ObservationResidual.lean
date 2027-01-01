-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAuto

set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace ResidualTest
open Lean Meta Elab Command Sinter.Elab.ObservationAuto

-- The supplied law introduces a helper that was absent from the
-- original expression. Optimizing only the old graph will miss it.
def letter (n : Nat) := String.Pos.Raw.get "abc" ⟨n⟩
def original (n : Nat) := (String.Pos.Raw.get "abc" ⟨n⟩).toNat
theorem law (n : Nat) : original n = (letter n).toNat := rfl
register_observation_laws [law]
def charge (n : Nat) := original (n+1)

run_cmd liftTermElabM do
  let r ← optimize ``charge `ResidualTest.chosen
  let #[(src,target,_)] := r.cuts | throwError "expected one rebuilt caller"
  let some t := r.trials.find? (·.candidate == some target) | throwError "missing trial"
  unless src == ``charge && t.strategy == "_compose" && r.inner == 1 &&
      t.components.size == 2 && r.trials.any (fun w => w.strategy == "_lookup" &&
        w.source == ``letter && w.candidate.any t.components.contains) do
    throwError "did not optimize the residual program: {toJson r |>.compress}"
  let controls : List (String × Limits) := [("plain", {skip := ["_compose"]}),
      ("noLeaf", {skip := ["_lookup"]}), ("bounded", {cuts := 1})]
  for (tag,lim) in controls do
    let c ← optimize ``charge (`ResidualTest ++ Name.mkSimple tag) lim
    unless c.inner == 0 && c.link.isSome && c.cuts.size == 1 do
      throwError "expected the original cut to stand alone"
    unless c.truncated == (tag == "bounded") do
      throwError "confused an explicit skip with a cutoff: {tag}"
  for n in [:5] do
    let c ← optimize ``charge ((`ResidualTest ++ `limited).appendAfter (toString n)) {attempts := n}
    unless c.trials.size ≤ n do throwError "overspent the attempt budget"
    if n == 1 || n == 2 then
      unless c.truncated && c.link.isSome && c.inner == 0 do
        throwError "expected checked outer cut with residual search still pending"

example : charge = chosen := chosen_link
example : plain = chosen := plain_link.symm.trans chosen_link
example : chosen 0 = 98 := by decide +kernel

-- The session gate removes each law independently. Both compositions
-- introduce the same helper, but each can lose it separately.
def otherOriginal (n : Nat) := (String.Pos.Raw.get "abc" ⟨n⟩).toNat
theorem otherLaw (n : Nat) : otherOriginal n = (letter n).toNat := rfl
register_observation_laws [otherLaw]
def otherCharge (n : Nat) := otherOriginal (n+3)
def both (n : Nat) := charge n + otherCharge n

end ResidualTest
