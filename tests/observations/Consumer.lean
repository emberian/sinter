-- SPDX-License-Identifier: AGPL-3.0-only
import tests.observations.Derived
open Sinter.Core.Observation.Difference

-- The outer addition is preserved by congruence. Only this caller
-- supplies the seed, so only this caller receives an unconditional rule.
def resumeEntry (n : Nat) := Trial.free (seed 11) 3 4 n + 5
#sinter_search resumeEntry
synthesize_abductively resumeEntry as shortcut
example : resumeEntry = shortcut := shortcut_correct
example (n : Nat) : shortcut n = Trial.residual (seed 11) 3 4 n + 5 := rfl

open Lean Sinter.Elab.ObservationLibrary in
run_cmd do
  let env ← getEnv
  unless offers env ``Trial.free == #[``Trial.residual_sufficient] do
    throwError "expected the imported conditional theorem"
  let rules := (Compiler.CSimp.ext.getState env).map
  if (rules.find? ``Trial.free).isSome || (rules.find? ``resume).isSome then
    throwError "conditional theorem leaked to public calls"
  unless (rules.find? ``resumeEntry).isSome do throwError "no local implementation"

#print axioms shortcut_correct
