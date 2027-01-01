-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationDifference

open Sinter.Core.Observation.Difference

-- The lower-level function has no premise about its incoming state.
def twoPushes (s : State) (i j n : Nat) := resume (push (push s i) j) n
def seeded (n : Nat) := twoPushes (seed 11) 3 4 n + 5
