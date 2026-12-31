-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationFinite
import Sinter.Elab.ObservationAffine

set_option autoImplicit false

namespace ObservationAffineTest
def fixture (start head : Nat) :=
  ([head,2,7,1] : List Nat).zipIdx start |>.foldl (fun a p => a + p.2 * p.1) 0

synthesize_observations_for fixture
#print axioms fixture_recurrence_correct
example (a x : Nat) : fixture_recurrence a x = a * (x + 10) + 19 := rfl

-- A second dynamic weight keeps the shared-offset residual.
def openWeight (start head y : Nat) :=
  ([head,2,y,1] : List Nat).zipIdx start |>.foldl (fun a p => a + p.2 * p.1) 0
synthesize_observations_for openWeight
#guard openWeight_recurrence 3 2 7 == openWeight 3 2 7

-- Distinct origins cannot be merged. Check refusal independently of the
-- fold simplifier and check that the open multiplier took the shared path.
def otherBase (s t h : Nat) := s*h+(t+1)*3+(s+2)*2

open Lean Meta in
run_cmd Lean.Elab.Command.liftTermElabM do
  let some (.defnInfo d) := (← getEnv).find? ``otherBase | throwError "no source"
  lambdaTelescope d.value fun _ body => do
    if (← Sinter.Elab.ObservationAffine.factorWeighted? body).isSome then
      throwError "merged unrelated bases"
  let some (.defnInfo g) := (← getEnv).find? ``openWeight_recurrence | throwError "no fallback"
  lambdaTelescope g.value fun _ body => do
    unless body.isLet do throwError "expected the sharing fallback"

end ObservationAffineTest

def affineEntry (n : Nat) := ObservationAffineTest.fixture (n % 11) n
