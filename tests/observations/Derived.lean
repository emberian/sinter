-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAbduction
import tests.observations.Difference
set_option autoImplicit false
namespace Trial
open Sinter.Core.Observation.Difference

def free (s : State) (i j n : Nat) := resume (push (push s i) j) n

-- Transport the checkpoint obligation twice, leaving one condition on
-- the caller's original state. The derived offer is stored in this module.
abduce_observation free as residual
example (s : State) (i j n : Nat) (h : Fits s) :
    free s i j n = residual s i j n := residual_sufficient s i j n h

-- The unconditional version of that theorem would be false.
example : free (5,2,3) 0 0 1 ≠ residual (5,2,3) 0 0 1 := by decide +kernel

end Trial
