-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationIterator

set_option autoImplicit false
namespace IterTest
open Sinter.Elab

def total (n : Nat) := ((*...n).iter.filter (fun _ => true)).fold (fun s x => s+x) 0
def offset (i n : Nat) := ((i...n).iter.map (fun x => 2*x)).fold (fun s x => s*7+x) 13
def product (n : Nat) :=
  ((*...n).iter.fold (fun (s : Nat × List Nat) x => (s.1+x,x::s.2)) (0,[])).1
def skip (n : Nat) :=
  ((*...n).iter.filter (fun i => i%3 == 1)).fold (fun s x => (s*7+x)%100003) 29

specialize_iterator total as direct
specialize_iterator offset as chain
specialize_iterator product as projected
specialize_iterator skip as filtered

example : total = direct := direct_link
example : offset = chain := chain_link
example : product = projected := projected_link
example : skip = filtered := filtered_link
example (n : Nat) : direct n = n*(n-1)/2 := rfl
example (n : Nat) : projected n = n*(n-1)/2 := rfl
#guard (List.range 60).all fun n =>
  projected n == product n && chain 14 n == offset 14 n && filtered n == skip n
#guard chain 17 10 == 13 && chain 10 10 == 13
#guard direct (2^65) == (2^65)*(2^65-1)/2

-- Standard fold equations cannot justify an opaque consumer.
opaque arbitrary : Nat → Nat
def unsupported (n : Nat) := arbitrary n
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let .defnInfo bad ← getConstInfo ``unsupported | throwError "missing client"
  if (← observing? (ObservationIterator.planWith bad [])).isSome then
    throwError "rewrote an opaque computation"
  for n in [``chain,``direct,``projected,``filtered] do
    let .defnInfo d ← getConstInfo n | throwError "missing specialization"
    unless (← collectAxioms n).isEmpty do throwError "unexpected worker axiom"
    if (d.value.find? fun e => e.isConstOf ``Std.Iter.fold || e.isConstOf ``List.range).isSome then
      throwError "retained producer in {n}"

#print axioms direct_link
#print axioms projected_link
end IterTest

def IterTest.ranged (n : Nat) := IterTest.chain 14 n

namespace IterTest
def classify (xs : Array Nat) :=
  (xs.iter.filterMap fun x => if x % 3 == 2 then some (x + 8) else none).fold
    (fun s x => (s + 3*x) % 12345) 17
def segment (xs : Array Nat) (i : Nat) :=
  ((xs.iter.drop i).map (fun k => 2*k)).fold (fun s k => s*3 + k) 7
def before (xs : Array Nat) (i : Nat) :=
  (xs.iter.take i).fold (fun s x => s*3 + x) 7

specialize_iterator classify as classifyFast
specialize_iterator segment as segmentFast
specialize_iterator before as beforeFast
example : classify = classifyFast := classifyFast_link
example : segment = segmentFast := segmentFast_link
example : before = beforeFast := beforeFast_link
example (xs : Array Nat) (i : Nat) :
    beforeFast xs i = xs.foldl (fun s x => s*3 + x) 7 0 i := rfl

#guard (List.range 20).all fun i =>
  let xs := Array.range 10
  segment xs i == segmentFast xs i && before xs i == beforeFast xs i &&
  classify (Array.range i) == classifyFast (Array.range i)

-- Typeclass resolution can change which traversal is performed. A
-- nonstandard loop returning only its seed has no lawful fold evidence.
section
open Std Std.Iterators
def silent (n : Nat) : Nat :=
  letI : IteratorLoop (Rxo.Iterator Nat) Id Id := ⟨fun _ _ _ _ s _ => s⟩
  (*...n).iter.fold (fun s x => s+x) 11
#guard silent 7 == 11
open Lean Meta Elab Command Sinter.Elab in
run_cmd liftTermElabM do
  let .defnInfo d ← getConstInfo ``silent | throwError "missing custom loop"
  if (← observing? (ObservationIterator.planWith d [])).isSome then
    throwError "admitted a loop without its fold law"
end
end IterTest

namespace IterTest
def lengthAt (i n : Nat) := (i...=n).iter.length
def hits (k n : Nat) := ((k...=n).iter.filter fun x => x%3 == 2).length
specialize_iterator lengthAt as count
specialize_iterator hits as counted
example : lengthAt = count := count_link
example : hits = counted := counted_link
#guard (List.range 41).all fun n =>
  lengthAt 13 n == count 13 n && hits 13 n == counted 13 n
end IterTest

namespace IterTest
def make (n : Nat) := Array.range n
specialize_iterator make as materialize
example : make = materialize := materialize_link
#guard (List.range 80).all fun n => make n == materialize n
def generated (n : Nat) := (materialize n).size
end IterTest

namespace IterTest
-- A traversal-wide simp can pull the comparison out of the tuple and
-- duplicate it after the update. This keeps the original array live
-- and turns repeated updates into a quadratic sequence of full copies.
def update (n i j : Nat) :=
  let a := Array.range n
  let (x,y) := if a[i]! > a[j]! then (j,i) else (i,j)
  let a := a.set! y (a[x]! + a[y]!)
  a[y]!

specialize_iterator update as directUpdate
example : update = directUpdate := directUpdate_link

open Lean Meta Elab Command Sinter.Core.Observation.Iterator in
run_cmd liftTermElabM do
  let .defnInfo d ← getConstInfo ``update | failure
  let .defnInfo q ← getConstInfo ``directUpdate | failure
  let original := q.value.replace fun e =>
    if e.isConstOf ``Sinter.Core.Observation.Iterator.materialize then some (mkConst ``Array.range)
    else none
  unless original != q.value && original == d.value do
    throwError "range rewrite changed its surrounding context"
end IterTest
