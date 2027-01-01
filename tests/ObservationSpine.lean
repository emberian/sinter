-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationSpine

set_option autoImplicit false
namespace SpineTest
open Sinter.Elab

def produce (xs : List Nat) := (xs.map (fun n => n*n)).reverse
def size (ys : List Nat) := ys.length
def indirect (xs : List Nat) := size (produce xs)
def count (n : Nat) := ((List.range n).map (fun i => i + 9) |>.filter (fun i => i%3 == 0)).length
def nested (xs : List Nat) :=
  (xs.flatMap fun i => List.replicate i (i+3)).length
def selective (xs : List Nat) :=
  (((xs.filter fun i => i%3 != 0).filter fun i => i%5 == 0).map Nat.succ).length
def first (xs : List Nat) := ((xs.filter fun i => i % 2 == 0).map Nat.succ).head?
def guarded (enabled : Bool) (xs : List Nat) :=
  if enabled then (xs.filter fun i => i%5 == 1).isEmpty else false
def viaLet (xs : List Nat) :=
  let ys := xs.map Nat.succ
  ys.length

open Lean in
run_cmd do
  for n in [``indirect,``count,``nested,``selective,``first,``guarded,``viaLet] do
    ObservationSynthesis.discover [ObservationSpine.strategy] (mkIdent n)

example (xs : List Nat) : indirect_spine xs = xs.length := rfl
example (xs : List Nat) : nested_spine xs = xs.foldl (· + ·) 0 := rfl
example : count = count_spine := count_spine_correct
example : guarded = guarded_spine := guarded_spine_correct
example (xs : List Nat) : viaLet_spine xs = xs.length := rfl
#guard count_spine 10 == 4
#guard first_spine [3,5,6,8] == some 7 && first_spine [] == none
#guard guarded_spine true [0,4] && !guarded_spine false []
#guard selective_spine [1,10,100,150] == 2
#print count_spine
#print selective_spine
#print first_spine
#print guarded_spine
#print axioms count_spine_correct
#print axioms nested_spine_correct

-- A strict callback can cause observable behavior even if the pure
-- return value is independent of its results.
opaque unknown : Nat → Nat
partial def spin (i : Nat) : Nat := spin i
def openMap (f : Nat → Nat) (xs : List Nat) := (xs.map f).length
def closedMap (xs : List Nat) := openMap Nat.succ xs
def pending (xs : List Nat) := (xs.map unknown).length
def looping (xs : List Nat) := (xs.map spin).length
def traced (xs : List Nat) := (xs.map fun n => dbgTrace "read" fun _ => n).length
def shared (xs : List Nat) :=
  let ys := produce xs
  ys.length + ys.sum

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  for name in [``pending,``looping,``traced,``shared,``openMap] do
    let .defnInfo d ← getConstInfo name | throwError "missing client"
    if (← observing? (ObservationSpine.plan d)).isSome then
      throwError "unexpected spine proposal for {name}"
  let .defnInfo d ← getConstInfo ``guarded_spine | throwError "missing result"
  unless d.value.bindingBody!.bindingBody!.isAppOf ``ite do
    throwError "moved work across a branch"

-- Early termination belongs to an observer. The count needs all
-- matching inputs, but the first-match client need never finish the
-- range. Both queries use the actual dynamic argument.
def headHit (n : Nat) := ((List.range n).filter fun i => i%193 == 177).head?.getD 5
def noneHit (n : Nat) := ((List.range n).filter fun i => i%193 == 177).isEmpty
def blocks (n : Nat) :=
  ((List.range n).flatMap fun i => List.replicate (i%5) (i+1)).length

open Lean in
run_cmd do
  for n in [``headHit,``noneHit,``blocks,``closedMap] do
    ObservationSynthesis.discover [ObservationSpine.strategy] (mkIdent n)

example : headHit = headHit_spine := headHit_spine_correct
example : noneHit = noneHit_spine := noneHit_spine_correct
example : blocks = blocks_spine := blocks_spine_correct
example (xs : List Nat) : closedMap_spine xs = xs.length := rfl
#guard headHit_spine 177 == 5 && headHit_spine 178 == 177
#guard noneHit_spine 177 && !noneHit_spine 178
#guard blocks_spine 0 == 0 && blocks_spine 13 == 23

open Lean in
run_cmd do
  for n in [``headHit_spine,``noneHit_spine,``blocks_spine,``count_spine] do
    let .defnInfo d ← getConstInfo n | throwError "missing residual {n}"
    if (d.value.find? fun e => [``List.range,``List.filter,``List.replicate,``List.map,``List.flatMap].any e.isConstOf).isSome then
      throwError "retained list stage in {n}"
end SpineTest

namespace SpineBoundary
open Lean Sinter.Elab

def hits (xs : List Nat) := (xs.filter (fun i => i % 3 == 0)).length
def both (xs : List Nat) : List Nat × Nat :=
  let kept := xs.filter (fun i => hits [i, i+1, i+2] > 0)
  (kept, kept.length)
def project (xs : List Nat) :=
  match both xs with
  | (ys, n) => if n == 0 then 0 else ys.sum + n

run_cmd do
  let env ← getEnv
  let .defnInfo caller ← getConstInfo ``project | throwError "missing caller"
  if ObservationSpine.candidate env caller then
    throwError "exposed shared product as a scalar observer"
  let .defnInfo observer ← getConstInfo ``hits | throwError "missing observer"
  unless ObservationSpine.candidate env observer do
    throwError "lost the scalar observer inside the product"
end SpineBoundary
