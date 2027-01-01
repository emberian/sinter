-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationSelector
set_option autoImplicit false
namespace SelectorTest
open Sinter.Elab Sinter.Core.Observation.Selector

-- A finite decision with arbitrary, independently varying payloads.
def atKey (i x y : Nat) : Nat :=
  (([x,y+3,x,19] : List Nat).drop (i%4)).head?.getD 0

def entry (i x : Nat) := atKey i x (x+2) + 1
run_cmd ObservationSynthesis.discover [ObservationSelector.strategy] (Lean.mkIdent ``entry)
example : atKey = atKey_selector := atKey_selector_correct
example (i x y : Nat) :
    atKey_selector i x y =
      (if i % 4 = 1 then y+3 else if i % 4 = 3 then 19 else x) := rfl
#guard atKey_selector (2^80+1) 9 (2^70) == 2^70+3

-- A prior value may be overwritten. The lookup decision can collide
-- with the update, even when each selector separately ranges freely.
def overwrite (i x : Nat) : Nat :=
  ([(1,x), (i % 3,x+1), (2,10)] : List (Nat × Nat)).foldl
    (fun old p => if p.1 == i % 4 then p.2 else old) 17

synthesize_selector overwrite as resolved
example : overwrite = resolved := resolved_correct
#guard resolved 1 21 == 22 && resolved 2 21 == 10 && resolved 5 21 == 21

-- The naive Cartesian product has 128 cells. Only sixteen are reachable.
def correlated (x n : Nat) : Nat :=
  ([x%8,x%16] : List Nat).foldl (fun s i => s + i) n
synthesize_selector correlated as smaller
example : correlated = smaller := smaller_correct
#guard (List.range 65).all fun x => smaller x 9 == 9 + x%8 + x%16

-- The same moduli on independent inputs cannot be coalesced.
def wide (x y : Nat) : Nat :=
  ([x%8,y%16] : List Nat).foldl (· + ·) 0
def dynamic (x m : Nat) := (([1,2,3] : List Nat).drop (x%m)).head?.getD 0
def openPayload (i x y : Nat) := (([x+y,7] : List Nat).drop (i%2)).head?.getD 0
def boundSelector (xs : List Nat) :=
  xs.foldl (fun s x => s + x%3) 0

open Lean in
run_cmd do
  for name in [``wide,``dynamic,``openPayload,``boundSelector] do
    ObservationSynthesis.discover [ObservationSelector.strategy] (mkIdent name)
    if ((Compiler.CSimp.ext.getState (← getEnv)).map.find? name).isSome then
      throwError "unexpected selector replacement for {name}"

-- The final covered leaf is checked too.
example : ¬ Agreement (fun _ => 3) (fun k => if k = 2 then 4 else 3) 3 := by
  intro h
  have bad := within _ _ _ h 2 (by decide)
  contradiction

end SelectorTest

namespace SelectorTest
-- Two contiguous runs need only one threshold test.
def interval (x i : Nat) : Nat :=
  (([x,x,17,17] : List Nat).drop (i%4)).head?.getD 0
synthesize_selector interval as threshold
example (x i : Nat) : threshold x i = if i%4 < 2 then x else 17 := rfl
end SelectorTest

namespace SelectorTest
-- The argument to the decision is itself computed. The proof covers
-- arbitrary input and leaves the returned value symbolic.
def digit (x n : Nat) :=
  let q := x / 17
  let options := if q % 3 == 0 then some n else if q % 2 == 0 then some (n+1) else none
  options.getD 7
synthesize_selector digit as chooseDigit
example : digit = chooseDigit := chooseDigit_correct
#guard (List.range 105).all fun x => chooseDigit x (2^70) == digit x (2^70)

-- Don't turn a potentially expensive dividend into an eager input.
def late (f : Nat → Nat) (x : Nat) := if x == 0 then 0 else if f x % 3 == 1 then 1 else 2
open Lean Sinter.Elab in
run_cmd do
  ObservationSynthesis.discover [ObservationSelector.strategy] (mkIdent ``late)
  if ((Compiler.CSimp.ext.getState (← getEnv)).map.find? ``late).isSome then
    throwError "eager query of an arbitrary function"
end SelectorTest

namespace SelectorTest
-- Even a discarded proof can occur in the source's dependency cone.
-- The inspector is diagnostic and never changes the allowed axioms.
private theorem hidden : True := Classical.choice (show Nonempty True from ⟨True.intro⟩)
def guarded (x : Nat) :=
  if x % 2 == 0 then (fun (_ : True) => 3) hidden else 4

#sinter_axiom_path guarded to Classical.choice
open Lean Sinter.Elab in
run_cmd do
  Lean.Elab.Command.liftTermElabM do
    let path ← ObservationSynthesis.axiomPath? ``guarded ``Classical.choice
    unless path == some [``guarded,``hidden,``Classical.choice] do
      throwError "unexpected dependency path {path}"
    unless (← ObservationSynthesis.axiomPath? ``guarded ``Classical.choice 0).isNone do
      throwError "axiom search exceeded its budget"
  ObservationSynthesis.discover [ObservationSelector.strategy] (mkIdent ``guarded)
  if ((Compiler.CSimp.ext.getState (← getEnv)).map.find? ``guarded).isSome then
    throwError "diagnostic must not admit the rule"
end SelectorTest
