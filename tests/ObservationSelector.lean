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

-- The 24 reachable pairs agree modulo four. The other 72 pairs would
-- force a payload outside the fragment. No runtime decision survives.
def agree (x n m : Nat) :=
  if (x%8)%4 == (x%12)%4 then n else m+n
synthesize_selector agree as projected
example : agree = projected := projected_correct
example (x n m : Nat) : projected x n m = n := rfl

-- The final modulus connects two previously coprime groups.
def connected (x : Nat) :=
  let q := x / 17
  ([q%3,q%4,q%6] : List Nat).foldl (fun s i => 10*s+i) 0
synthesize_selector connected as encoded
example : connected = encoded := encoded_correct
#guard ((List.range 409) ++ [2^83+17]).all fun x => encoded x == connected x

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  for (name,expected) in [(``overwrite,[3,4]),(``agree,[24]),(``connected,[12])] do
    let .defnInfo d ← getConstInfo name | throwError "missing example"
    forallTelescope d.type fun xs _ => do
      let (_,indices,_) ← ObservationSelector.prepare d xs
      unless indices.toList.map (·.width) == expected do
        throwError "unexpected period grouping for {name}"

-- The same moduli on independent inputs cannot be coalesced.
def wide (x y : Nat) : Nat :=
  ([x%8,y%16] : List Nat).foldl (· + ·) 0
-- The reachable image itself exceeds the budget here (36 cells).
def tooLong (x : Nat) := ([x%4,x%6,x%9] : List Nat).foldl (· + ·) 0
def dynamic (x m : Nat) := (([1,2,3] : List Nat).drop (x%m)).head?.getD 0
def openPayload (i x y : Nat) := (([x+y,7] : List Nat).drop (i%2)).head?.getD 0
def boundSelector (xs : List Nat) :=
  xs.foldl (fun s x => s + x%3) 0

open Lean in
run_cmd do
  for name in [``wide,``tooLong,``dynamic,``openPayload,``boundSelector] do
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

namespace SelectorTest
-- The same twelve answers can be dispatched by a single residue or
-- by two shallower decisions. Trial generation installs neither.
def joint (x : Nat) := ([x%4,x%6] : List Nat).foldl (fun s i => 10*s+i) 0
trial_selector_layouts joint as layout
example : layout_nested = layout_flat :=
  layout_nested_correct.symm.trans layout_flat_correct
open Lean in
run_cmd do
  if ((Compiler.CSimp.ext.getState (← getEnv)).map.find? ``joint).isSome then
    throwError "unrequested rule"
  let .defnInfo a ← getConstInfo ``layout_nested | throwError "missing nested plan"
  let .defnInfo b ← getConstInfo ``layout_flat | throwError "missing flat plan"
  if a.value == b.value then throwError "expected distinct layouts"
synthesize_selector joint as favored
example : favored = layout_nested := rfl
#guard (List.range 48).all fun x => favored x == 10 * (x % 4) + x % 6

-- When the common period already occurs in the source, the projected
-- proof must use that exact occurrence, including the overloaded mod.
def explicitPeriod (x : Nat) := ([x%4,x%6,x%12] : List Nat).foldl (fun s i => 10*s+i) 0
trial_selector_layouts explicitPeriod as fixed
example : fixed_nested = fixed_flat :=
  fixed_nested_correct.symm.trans fixed_flat_correct
end SelectorTest

namespace SelectorTest
-- The Boolean dispatcher retains the same symbolic source agreement.
local instance : BEq Nat := ⟨fun _ _ => true⟩
open Lean Meta Elab Command Sinter.Elab.ObservationSelector in
run_cmd liftTermElabM do
  let .defnInfo d ← getConstInfo ``atKey | throwError "missing selector"
  forallTelescope d.type fun xs _ => do
    let (src,ks,_) ← prepare d xs
    let (value,h) ← splitBoolWith literal src ks.toList
    unless (value.find? (·.isAppOf ``BEq.beq)).isSome do
      throwError "expected Boolean point test"
    check h
    unless ← isDefEq (← inferType h) (← mkEq src value) do
      throwError "Boolean selector proof mismatch"
end SelectorTest
