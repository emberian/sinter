-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAuto
import tests.observations.Reuse
import tests.observations.CallerRetry

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option Elab.async false
namespace CallerRetry

-- The first offer needs a valid index. The second produces a different
-- value and needs a disjoint premise. Neither holds for the open producer.
@[sinter_offer] theorem inRange (count : Nat) (payload : Nat → Nat) (slot : Nat)
    (h : Reuse.Valid count slot) :
    lookup count payload slot = (let i := slot; some (payload i)) :=
  Reuse.lookup_valid count payload slot h

def Past (count slot : Nat) : Prop := count ≤ slot

@[sinter_supply] theorem pastEnd (n offset : Nat) : Past n (n + offset) :=
  Nat.le_add_right n offset

@[sinter_offer] theorem outOfRange (count : Nat) (payload : Nat → Nat) (slot : Nat)
    (h : Past count slot) : lookup count payload slot = none := by
  have le : ((List.range count).map payload).length ≤ slot := by simpa [Past] using h
  rw [lookup, List.drop_eq_nil_of_le le]
  rfl

open Lean Meta Elab Command Sinter.Elab ObservationAuto

private def definition (n : Name) : MetaM DefinitionVal := do
  let .defnInfo d ← getConstInfo n | throwError "expected a definition"
  return d

private def pending (n : Name) (via : Option ObservationAbduction.LocalOffer := none) :
    MetaM ObservationAbduction.LocalOffer := do
  let .inl o ← ObservationAbduction.project (← definition n) via
    | throwError "unconditional replacement of {n}"
  unless o.head == n && o.arity == 2 && o.alternatives.size == 1 do
    throwError "lost a caller choice at {n}"
  for c in #[o.toLocalLaw] ++ o.alternatives do
    unless !c.law.hasFVar && !c.proof.hasFVar && !c.law.hasMVar && !c.proof.hasMVar &&
        (← isDefEq (← inferType c.proof) c.law) do
      throwError "unsealed evidence for {n}"
  return o

run_cmd liftTermElabM do
  let scope ← getEnv
  let info ← ObservationAbduction.inspect ``price
  unless info.getObjValD "status" == .str "conditional" &&
      info.getObjValD "offer" == toJson ``inRange &&
      info.getObjValD "alternativeCount" == toJson 1 do
    throwError "unexpected order or missing route: {info.compress}"
  let .ok #[alternative] := (info.getObjValD "alternatives").getArr?
    | throwError "expected one alternative"
  unless alternative.getObjValD "offer" == toJson ``outOfRange do
    throwError "wrong alternative: {alternative.compress}"
  let first ← pending ``price
  let second ← pending ``invoice (some first)
  let d ← definition ``outside
  if (← observing? (ObservationAbduction.project d (some second) 1)).isSome then
    throwError "a retry escaped its local budget"
  let .inl _ ← ObservationAbduction.project d (some {second with alternatives := #[]})
    | throwError "the primary route alone cannot prove an out-of-range lookup"
  let .inr _ ← ObservationAbduction.project d (some second)
    | throwError "the caller should discharge the other premise"
  let off ← optimize ``outside `CallerRetry.off {wakeups := 0}
  let limited ← optimize ``outside `CallerRetry.limited {wakeups := 1}
  unless off.cuts.isEmpty && limited.cuts.isEmpty && limited.truncated do
    throwError "missing evidence should preserve the original entry"
  for (n,dst,origin) in [(``outside,`CallerRetry.miss,``invoice),
      (``inside,`CallerRetry.hit,``invoice),(``fixedMiss,`CallerRetry.closed,``price),
      (``guarded,`CallerRetry.byArm,``price)] do
    let r ← optimize n dst
    unless r.cuts.map Prod.fst == #[n] && r.link.isSome &&
        r.trials.any (fun t => t.source == n && t.strategy == "_wake" &&
          t.suppliedBy == some origin && t.candidate.isSome) do
      throwError "expected a checked caller retry for {n}: {(toJson r).compress}"
    unless r.axioms.all (fun a => [``propext,``Quot.sound].contains a) do
      throwError "unexpected proof dependency at {n}"
  -- A later search must not inherit the previous caller's proof.
  let bare ← optimize ``invoice `CallerRetry.unjustified
  unless bare.cuts.isEmpty && bare.link.isNone do throwError "sibling evidence escaped"
  for n in [``price,``invoice] do
    unless ObservationLibrary.offers scope n == ObservationLibrary.offers (← getEnv) n &&
        ((Compiler.CSimp.ext.getState (← getEnv)).map.find? n).isNone do
      throwError "private retry published a rule"

example : outside = miss := miss_link
example : inside = hit := hit_link
example : fixedMiss = closed := closed_link
example : guarded = byArm := byArm_link
example (n : Nat) : miss n = 16 := rfl
example (n i : Nat) : hit n i = (let j := i%(n+1); j*j+7)+3 := rfl
example (i : Nat) : closed i = 13+i := rfl
example (n i : Nat) : byArm n i = if n ≤ i then 13 else price n (i+1) := rfl

end CallerRetry
