-- SPDX-License-Identifier: AGPL-3.0-only
import Driver
import Lean.Elab.Term
import Lean.Meta.Eqns

/-!
# Parser observations on the staged ParseIt driver

Import the original Driver. No upstream sources or parser implementations
are replaced. The lemmas here are ordinary Lean theorems and install no
compiler rules. The source dependency on Classical.choice is inherited.
-/
set_option autoImplicit false
namespace ParseLaws
open ParseIt Std

-- Recover the well-founded equation from the implementation actually used
-- by tokenMap. Lean still checks the equation and every application of it.
-- This avoids relying on a particular private name mangling or module index.
open Lean Meta in
local elab "parseItNextEquation" : term => do
  let .defnInfo d ← getConstInfo ``tokenMap | throwError "expected ParseIt.tokenMap"
  let some next := d.value.getUsedConstants.find? (fun n =>
      privateToUserName n == `ParseIt.nextToken) | throwError "could not find nextToken"
  let some eqs ← getEqnsFor? next | throwError "missing nextToken equation"
  let some eq := eqs[0]? | throwError "no equations for nextToken"
  mkConstWithFreshMVarLevels eq

abbrev It := Iter (α := CharIterator) Char
abbrev P (α : Type) := ParseIt.Parser ParseIt.Error.Trivial CharIterator Char α

/-- A successful prefix still has to hand its cursor to the suffix. -/
def view {α : Type} (p : P α) (it : It) : Option (It × α) :=
  match p.run it with
  | .ok rest _ a => some (rest, a)
  | .error _ => none

def move : It → Option (It × Char)
  | ⟨⟨s, i⟩⟩ =>
    if h : i = s.endPos then none else some (⟨⟨s, i.next h⟩⟩, i.get h)

/-- This iterator has no skip step. One use of the recursive equation
    suffices even for a completely unknown slice and position. -/
theorem filter_view (f : Char → Bool) (it : It) :
    view (tokenFilter f) it = (move it).filter fun r => f r.2 := by
  rcases it with ⟨⟨s, i⟩⟩
  unfold view ParseIt.Parser.run tokenFilter
  rw [tokenMap.eq_1, parseItNextEquation]
  simp only [Iter.step_eq, CharIterator.instIteratorIdChar, Iter.toIterM, Id.run, pure, move]
  by_cases h : i = s.endPos
  · simp only [dite_eq_left h, Shrink.inflate_deflate]
    rfl
  · simp only [dite_eq_right h, Shrink.inflate_deflate, IterM.Step.toPure,
      IterStep.mapIterator, Option.filter]
    by_cases g : f (i.get h) = true <;> simp only [g] <;> rfl

theorem token_view (c : Char) (it : It) :
    view (token c) it = (move it).filter fun r => r.2 == c :=
  filter_view (· == c) it

theorem view_seq {α β : Type} (p : P α) (q : P β) (it : It) :
    view (p *> q) it = (view p it).bind fun r => view q r.1 := by
  unfold view ParseIt.Parser.run
  simp only [SeqRight.seqRight, bind, pure]
  cases p it with
  | error => rfl
  | ok rest _ _ => simp only [Option.bind]; cases q rest <;> rfl

/-- The right branch starts at the original input after any failure,
    including a failure deep inside the left branch. -/
theorem view_alt {α : Type} (p q : P α) (it : It) :
    view (p <|> q) it = (view p it).orElse fun _ => view q it := by
  unfold view ParseIt.Parser.run
  simp only [HOrElse.hOrElse, OrElse.orElse]
  simp only [bind, pure]
  cases p it with
  | ok => rfl
  | error => simp only [Option.orElse]; cases q it <;> rfl

def finish {α : Type} : Option (It × α) → Except ParseIt.Error.Trivial α
  | some a => .ok a.2
  | none => .error ⟨⟩

/-- Only the outer client is allowed to discard the remaining cursor. -/
theorem exposed {α : Type} (p : P α) (s : String) :
    p.parseString s = finish (view p (CharIterator.ofSlice s.toSlice)) := by
  unfold ParseIt.Parser.parseString ParseIt.Parser.parseSlice ParseIt.Parser.parse view
  cases p.run (CharIterator.ofSlice s.toSlice) <;> rfl

-- Independent regressions for the driver's two successes and final failure.
theorem key_ab :
    ParseIt.Parser.parseString (ε := ParseIt.Error.Trivial)
      ((token 'a' *> token 'b') <|> (token 'a' *> token 'c')) "ab" = .ok 'b' := by
  simp only [exposed, view_alt, view_seq, token_view]
  rfl

theorem key_ac :
    ParseIt.Parser.parseString (ε := ParseIt.Error.Trivial)
      ((token 'a' *> token 'b') <|> (token 'a' *> token 'c')) "ac" = .ok 'c' := by
  simp only [exposed, view_alt, view_seq, token_view]
  rfl

theorem key_ad :
    ParseIt.Parser.parseString (ε := ParseIt.Error.Trivial)
      ((token 'a' *> token 'b') <|> (token 'a' *> token 'c')) "ad" = .error ⟨⟩ := by
  simp only [exposed, view_alt, view_seq, token_view]
  rfl

theorem step_correct (x : Nat) :
    zooStep x = if x / 17 % 3 == 0 then 98 else if x / 17 % 2 == 0 then 99 else 1 := by
  unfold zooStep
  dsimp only
  by_cases h : (x / 17 % 3 == 0) = true
  · simp only [ite_eq_left h, key_ab]
    rfl
  · by_cases g : (x / 17 % 2 == 0) = true
    · simp only [ite_eq_right h, ite_eq_left g, key_ac]
      rfl
    · simp only [ite_eq_right h, ite_eq_right g, key_ad]

#print axioms step_correct
end ParseLaws
