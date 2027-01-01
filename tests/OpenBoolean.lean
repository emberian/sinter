-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenBoolean
import Sinter.Jit.OpenDecision
import Sinter.Jit.OpenResume

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace Sinter.Jit.OpenBooleanTest
open Frontend Term OpenNbe NatPrefix OpenBoolean

private def x := KExpr.fvar (.mkSimple "x")
private def suffix := Neutral.head (.fvar (.mkSimple "xs"))
private def delayed := KExpr.app (.lam .anonymous (.const (.mkSimple "Bool") []) (.bvar 0)) (bool false)
private def stuck := andThen x (bool false)
private def neutralAll := source [1,2,3] 1 suffix
private def knownFalse := source [1,2,3] 2 suffix

-- The legacy protocol calls the second comparison on both disagreement
-- and refusal. Only an equal reply to an actual target can select it.
private def twoCalls (fuel : Nat) (lhs : KExpr) : Option Bool :=
  if OpenDecision.compareValues {} fuel lhs (bool true) == some true then some true
  else if OpenDecision.compareValues {} fuel lhs (bool false) == some true then some false
  else none

#guard [0,1,2,3,8,1024].all fun fuel =>
  [x,stuck,delayed,knownFalse,neutralAll,bool true,bool false,
   andThen (bool false) x, andThen (bool true) delayed,
   bin .ble (nat 3) (nat 4),bin .beq (nat 4) (nat 5),
   all .zero ty (quoteList [3,4,5]) (predicate 1),
   all .zero ty (quoteList [3,4,5]) (predicate 4)].all fun e =>
     twoCalls fuel e == probe {} fuel e

-- Fuel zero observes only already available syntax. A blocked beta
-- redex is unknown until the requested computation can actually run.
theorem direct :
    probe {} 0 (bool true) = some true ∧ probe {} 0 (bool false) = some false ∧
    probe {} 0 delayed = none ∧ probe {} 8 delayed = some false ∧
    probe {} 8 stuck = none ∧ probe {} 8 x = none := by decide +kernel

theorem falseByEvidence :
    CicDefEq {} knownFalse (bool false) :=
  probe_sound 8 (b := false) (by decide +kernel)

-- A syntactic mismatch and a branch with exhausted fuel cannot yield
-- evidence of the opposite constructor. A Nat also has no Bool answer.
#guard openNbeEq {} 8 stuck (bool true) == false && (probe {} 8 stuck).isNone
#guard (probe {} 8 (nat 0)).isNone
#guard OpenDecision.compareValues {} 8 (bool false) (bool true) == some false &&
  OpenDecision.compareValues {} 8 (bool false) (bool false) == some true

-- The shared result survives a refusal, so the caller can preserve
-- the pending list observation instead of reevaluating the prefix.
#guard let r := OpenNbe.eval {} 1 neutralAll
  (observe r).isNone && r.task?.any fun t =>
    t.residual == all .zero ty suffix.read (predicate 1) &&
    match t.frames with
    | [.all ..] => true
    | _ => false

end Sinter.Jit.OpenBooleanTest
