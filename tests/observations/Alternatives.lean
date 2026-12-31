-- SPDX-License-Identifier: AGPL-3.0-only
import tests.observations.Producer
open Batches

-- The tail-recursive length implementation is valid on every list. It
-- still takes the shifted list, so it does not fit a site holding only n.
def scanShift (k : Nat) (xs : List Nat) := (shift k xs).lengthTR

@[local sinter_observation high] theorem lengthByScan (k : Nat) (xs : List Nat) :
    (shift k xs).length = scanShift k xs := by
  unfold scanShift
  rw [List.length_eq_lengthTR]

def withBuffer (n seed bump : Nat) := (shift bump (build seed n)).length
def withCount (n seed bump : Nat) := (shift bump (build seed n)).length

splice_observations withBuffer as scanPlan
splice_observations withCount as countPlan within [n]

example (n x y : Nat) : scanPlan n x y = scanShift y (build x n) := rfl
example (n x y : Nat) : countPlan n x y = n := rfl
example (n x y x' y' : Nat) : withCount n x y = withCount n x' y' := countPlan_frame n x y x' y'

def depends (n seed bump : Nat) := charge 4 (shift bump (build seed n))
/-- error: no observation plan fits the requested footprint -/
#guard_msgs in
splice_observations depends as invalid within [n]

example : depends 1 0 0 ≠ depends 1 1 0 := by decide +kernel
