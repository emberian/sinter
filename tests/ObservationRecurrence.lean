-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationFinite

set_option autoImplicit false
namespace LoopTest

-- One terminal observation forces two further rounds of discovery.
-- The producer returns both the current and previous count information.
def advance (s : Nat × Nat × List Nat) (x : Nat) :=
  (s.1 + s.2.1, s.2.1 + s.2.2.length, x :: s.2.2)

def charge (seed : Nat) (xs : List Nat) :=
  (xs.foldl advance (seed, 0, [])).1

synthesize_recurrence charge as compressed
example : charge = compressed := compressed_correct
example (k : Nat) (xs : List Nat) : compressed k xs =
    (xs.foldl (fun s _ => (s.1+s.2.1,s.2.1+s.2.2,s.2.2+1)) (k,0,0)).1 := rfl

-- Equal current answers need not give equal future answers.
#guard charge 0 [1,2] == 0 && charge 0 [1,2,3] == 1

def right (xs : List Nat) :=
  (xs.foldr (fun i acc => (3 * acc.1 + i, i :: acc.2)) (0, ([] : List Nat))).1
synthesize_recurrence right as rightFast
example (xs : List Nat) : rightFast xs = xs.reverse.foldl (fun a i => 3 * a + i) 0 := rfl
#guard rightFast [2,4] == 14

def iter (n : Nat) :=
  (Nat.repeat (fun p : Nat × List Nat => (p.1+p.2.length, p.1 :: p.2)) n (0,[])).1
synthesize_recurrence iter as iterFast
example : iter = iterFast := iterFast_correct
#guard iterFast 100 == 4950

-- Two turns share one projected answer. The generated let is significant.
def build (xs : List Nat) :=
  (xs.foldl (fun acc i => (i+1) :: acc) ([] : List Nat)).reverse
def read (xs : List Nat) : Nat :=
  let values := build xs
  values.foldl (fun a x => 10*a+x) 0 + values.foldl (fun a x => 3*a+x) 1

def entry (n : Nat) := read (List.range n)
synthesize_observations_for entry
example : read = read_recurrence := read_recurrence_correct
#guard read_recurrence [0,1,2] == 168
#guard read_recurrence [2,1,0] != read_recurrence [0,1,2]

run_cmd do
  let some (.defnInfo d) := (← Lean.getEnv).find? ``read_recurrence | throwError "missing worker"
  let .letE _ _ val body _ := d.value.bindingBody! | throwError "lost shared result"
  unless val.isAppOf ``List.foldl && !(body.find? (·.isConstOf ``List.foldl)).isSome do
    throwError "expected one fold before the client"

-- Reject retaining an evolving state verbatim. The client can still
-- call the original producer, including after entry-driven discovery.
def collect (xs : List Nat) := xs.foldl (fun acc i => i :: acc) ([] : List Nat)
synthesize_observations_for collect
run_cmd do
  unless ((Lean.Compiler.CSimp.ext.getState (← Lean.getEnv)).map.find? ``collect).isNone do
    throwError "unexpected rule for identity observation"

-- Register one local law for a new view. The compiler can derive a
-- closed form without being told the iteration count or final result.
def volume (xs : List Nat) : Nat := xs.length * 2
@[sinter_observation] theorem volume_cons (i : Nat) (xs : List Nat) :
    volume (i::xs) = volume xs + 2 := by simp [volume,Nat.add_mul]
@[sinter_observation] theorem volume_nil : volume [] = 0 := rfl
def workload (n : Nat) := volume (Nat.repeat (fun l => 9 :: l) n [])
synthesize_recurrence workload as amount
example (n : Nat) : amount n = 2*n := rfl

-- Consumers behind a polymorphic producer can use a generated indexed fold.
def indexed {α : Type} (i : Nat) (xs : List α) := (xs.zipIdx i).map Prod.swap
def weighted (i : Nat) (xs : List Nat) :=
  (indexed i xs).foldl (fun n p => n + p.1 * p.2) 0
synthesize_observations_for weighted
example : weighted = weighted_recurrence := weighted_recurrence_correct
#guard weighted_recurrence 4 [3,1,7] == 59
end LoopTest

-- Call the public functions. The native differential selects the rules
-- only via the proof-gated compiler simplification mechanism.
def recurrenceEntry (n : Nat) := LoopTest.charge 11 (List.range n)
def pairedEntry (n : Nat) := LoopTest.entry n

-- Evaluating the projected recurrence eagerly on the untaken branch
-- can overflow the stack. Keep the decision outside the generated loop.
def guardedEntry (n : Nat) :=
  if n % 2 == 1 then
    (Nat.repeat (fun p : Nat × List Nat => ((p.1*3+1)%17,3::p.2)) n (7,[])).1
  else 12
synthesize_observations_for guardedEntry
#guard guardedEntry_recurrence 100000 == 12
example (n : Nat) : guardedEntry_recurrence n =
    if n % 2 == 1 then Nat.repeatTR (fun p => (p*3+1)%17) n 7 else 12 := rfl

def withShared (f : Nat → Nat) (n : Nat) :=
  let v := f n
  (Nat.repeat (fun p : Nat × List Nat => ((p.1*3+1)%17,3::p.2)) n (7,[])).1 + v*v
synthesize_recurrence withShared as keepLet
run_cmd do
  let some (.defnInfo d) := (← Lean.getEnv).find? ``keepLet | throwError "missing worker"
  unless d.value.bindingBody!.bindingBody!.isLet do throwError "lost caller share"

def reversedEntry (n : Nat) :=
  (List.range n).reverse.foldl (fun p x => (p*3+x)%17) 7
synthesize_observations_for reversedEntry
run_cmd do
  unless ((Lean.Compiler.CSimp.ext.getState (← Lean.getEnv)).map.find? ``reversedEntry).isNone do
    throwError "unexpected introduction of a right fold"

namespace SharingTest
-- The callee can fuse its own input, but the outer loop must not open
-- it under a callback just to discover an unrelated inner fusion.
def worker (k : Nat) := ((List.range k).map Nat.succ).foldl (· + ·) 0
def outer (n : Nat) := (List.range n).foldl (fun s i => s + worker i) 0

-- A local fusion that succeeds must keep a shared fold outside the loop
-- that consumes it. Projecting all the folds is unnecessary here.
def sharedInput (xs : List Nat) :=
  let total := (xs.map Nat.succ).foldl (fun s i => (s + i) % 7) 0
  xs.foldl (fun s i => (s + i * total) % 19) total

open Lean Meta Elab Command Sinter.Elab in
run_cmd liftTermElabM do
  let .defnInfo caller ← getConstInfo ``outer | throwError "missing caller"
  if (← observing? (ObservationRecurrence.plan caller)).isSome then
    throwError "opened an unrelated worker under the outer callback"
  let .defnInfo child ← getConstInfo ``worker | throwError "missing worker"
  let (fused,_) ← ObservationRecurrence.plan child
  if (fused.find? (·.isConstOf ``List.map)).isSome then
    throwError "independent producer fusion declined"

synthesize_recurrence sharedInput as sharedOutput
example : sharedInput = sharedOutput := sharedOutput_correct
open Lean in
run_cmd do
  let .defnInfo d ← getConstInfo ``sharedOutput | throwError "missing shared output"
  let .letE _ _ value body _ := d.value.bindingBody! | throwError "lost the shared fold"
  unless value.isAppOf ``List.foldl && body.isAppOf ``List.foldl &&
      !(body.appFn!.appFn!.appArg!.find? (·.isConstOf ``List.foldl)).isSome do
    throwError "nested the shared fold under a callback"
end SharingTest

namespace DeferredTest
open Lean Meta Elab Command Sinter.Elab
-- A terminal reverse cannot be computed from the previous reverse by
-- consing at the front. Its input is still available in the live state.
def accumulate (xs : List Nat) :=
  let state := xs.foldl (fun (s : List Nat × Nat × List Nat) x =>
    if x > 0 then (x :: s.1, s.2.1 + 1, (x+1) :: s.2.2) else s) ([],0,[])
  (state.1.reverse,state.2.1)

def both (xs : List Nat) :=
  let state := xs.foldl (fun (s : List Nat × Nat) x =>
    if x > 0 then (x :: s.1, s.2 + 1) else s) ([],0)
  (state.1.reverse,state.2)

synthesize_recurrence accumulate as deferReverse
example : accumulate = deferReverse := deferReverse_correct
#guard deferReverse [0,4,1,9,0] == ([4,1,9],3)

run_cmd liftTermElabM do
  let .defnInfo d ← getConstInfo ``deferReverse | throwError "missing replacement"
  let .letE _ _ loop result _ := d.value.bindingBody! | throwError "missing shared loop"
  if (loop.find? (·.isConstOf ``List.reverse)).isSome ||
      (result.find? (·.isConstOf ``List.reverse)).isNone then
    throwError "reverse moved into the hot loop"
  let .defnInfo pair ← getConstInfo ``both | throwError "missing test"
  if (← observing? (ObservationRecurrence.plan pair)).isSome then
    throwError "a permutation alone is not a smaller state"
end DeferredTest
