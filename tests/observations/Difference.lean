-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationDifference
import Sinter.Elab.ObservationLibrary

/-! Import this module to offer compressed resumption and the two
    independent reachability rules. No source function is replaced here. -/
set_option autoImplicit false
open Sinter.Core.Observation.Difference

attribute [sinter_offer] resume_fast
attribute [sinter_supply] seed_fits push_fits

-- Both states have the same checkpoint. One is a reachable state and
-- the other has a different hidden increment. A public caller can tell.
example : freeze (5,2,3) = freeze (5,3,3) ∧
    resume (5,2,3) 1 ≠ resume (5,3,3) 1 := by decide +kernel
example : resume (5,2,3) 0 = fast (5,2,3) 0 := by decide +kernel
example : resume (5,2,3) 1 ≠ fast (5,2,3) 1 := by decide +kernel
example : Fits (5,3,3) := by unfold Fits; decide +kernel

-- A nontrivial prefix gives a symbolic certificate for every continuation.
example (k i j : Nat) : ∀ n, resume (push (push (seed k) i) j) n =
    fast (push (push (seed k) i) j) n :=
  (open_iff _).mpr (push_fits _ j (push_fits _ i (seed_fits k)))

-- The seed-aware residual omits the prefix computation altogether.
-- It supplies an independent oracle for the checkpoint residual.
example (k i j n : Nat) :
    fast (push (push (seed k) i) j) n = k + triples (i+j+n) := by
  rw [← resume_fast _ _ (push_fits _ j (push_fits _ i (seed_fits k))), push_add, resume_seed]

#print axioms Sinter.Core.Observation.Difference.resume_seed
#print axioms Sinter.Core.Observation.Difference.chunk
#print axioms Sinter.Core.Observation.Difference.resume_fast
#print axioms Sinter.Core.Observation.Difference.open_iff
