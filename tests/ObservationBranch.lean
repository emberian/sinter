-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationFinite

set_option autoImplicit false
namespace BranchTest

-- The entire accumulator used to escape through the false arm.
def count (xs : List Nat) :=
  (xs.foldl (fun acc n => if n = 0 then acc else n::acc) ([] : List Nat)).length

synthesize_observations_for count
example (xs : List Nat) : count_recurrence xs =
    xs.foldl (fun n x => if x = 0 then n else n + 1) 0 := rfl
#guard count_recurrence [0,1,0,4,3,0] == 3

-- Count pairs of positions in the same run. The guard is shared by
-- both coordinates, and the second coordinate no longer stores the run.
def advance (stop : Nat) (p : Nat × List Nat) (x : Nat) : Nat × List Nat :=
  if x = stop then (p.1,[]) else (p.1 + p.2.length,x::p.2)

def pairs (stop : Nat) (xs : List Nat) :=
  (xs.foldl (advance stop) (0,[])).1

synthesize_observations_for pairs
example : pairs = pairs_recurrence := pairs_recurrence_correct
example (stop : Nat) (xs : List Nat) : pairs_recurrence stop xs =
    (xs.foldl (fun s x =>
      if x = stop then (s.1,0) else (s.1+s.2,s.2+1)) (0,0)).1 := rfl

#guard pairs_recurrence 0 [0,1,2,3,0,0,4,5,0] == 4

-- Only an empty/nonempty flag is needed to evaluate the next guard.
def skip (xs : List Nat) :=
  (xs.foldl (fun s i => if s.isEmpty then [i] else []) ([] : List Nat)).isEmpty

synthesize_observations_for skip
example (xs : List Nat) : skip_recurrence xs =
    xs.foldl (fun b _ => if b then false else true) true := rfl
#guard !skip_recurrence [1] && skip_recurrence [1,2]

-- Distinct heads, same length. The guard's dependence on the previous
-- list must disappear when both projected branches are identical.
def tag (xs : List Nat) :=
  (xs.foldl (fun s i =>
    if s.head? = some i then 0 :: s else i :: s) ([] : List Nat)).length
synthesize_observations_for tag
example (xs : List Nat) : tag_recurrence xs = xs.length := rfl

-- An ordered right fold must observe prepending in the proper order.
def order (xs : List Nat) :=
  let ys := xs.foldl (fun s i => if i = 0 then s else i :: s) []
  ys.foldr (fun x a => 10*a + x) 0

synthesize_observations_for order
example (xs : List Nat) : order_recurrence xs =
    xs.foldl (fun a x => if x = 0 then a else 10*a + x) 0 := rfl
#guard order_recurrence [0,1,2,0,3] == 123

-- A guard can genuinely require the previous payload instead of the
-- one-bit flag that sufficed above. Retain just its head.
def latest (xs : List Nat) :=
  (xs.foldl (fun s i => if s.head? = some i then [] else i :: s) ([] : List Nat)).head?

synthesize_observations_for latest
example (xs : List Nat) : latest_recurrence xs =
    xs.foldl (fun a i => if a = some i then none else some i) none := rfl
#guard latest_recurrence [2,1,1,0] == some 0 && latest_recurrence [2,1,1] == none

-- The same order-sensitive consumer also arises from appending on
-- the right. A left fold advances the answer at each accepted element.
def appendOrder (xs : List Nat) :=
  let ys := xs.foldl (fun s i => if i = 0 then s else s ++ [i]) []
  ys.foldl (fun a x => 10*a + x) 0

synthesize_observations_for appendOrder
example (xs : List Nat) : appendOrder_recurrence xs =
    xs.foldl (fun a x => if x = 0 then a else 10*a + x) 0 := rfl

-- Cross the array/list boundary without assuming or changing slice bounds.
def countPart (xs : Array Nat) (lo hi : Nat) :=
  (xs.foldl (fun s i => if i = 0 then s else i :: s) [] lo hi).length
synthesize_observations_for countPart
example (xs : Array Nat) (lo hi : Nat) : countPart_recurrence xs lo hi =
    xs.foldl (fun n i => if i = 0 then n else n + 1) 0 lo hi := rfl
#guard countPart_recurrence #[1,0,2,0,3] 1 12 == 2

end BranchTest

def branchEntry (n : Nat) := BranchTest.pairs (n / 2) (List.range n)
