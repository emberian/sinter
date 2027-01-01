-- SPDX-License-Identifier: AGPL-3.0-only
import Fusion

/-! Expose direct slice operations to clients with arbitrary token predicates.
    The final character suffices because parseString discards the cursor. -/
set_option autoImplicit false
namespace ParseLaws
open ParseIt Std Sinter.Core.Observation.Parser

/-- The second read supplies only a character. No caller needs a third
    position or a temporary pair containing that position. -/
def directSlice {R : Type} (pre left right : Char → Bool) (yes : Char → R) (no : R)
    (s : String.Slice) : R :=
  if h : s.startPos = s.endPos then no
  else if pre (s.startPos.get h) then
    let i := s.startPos.next h
    if g : i = s.endPos then no
    else
      let c := i.get g
      if left c || right c then yes c else no
  else no

theorem directSlice_correct {R : Type} (pre left right : Char → Bool) (yes : Char → R)
    (no : R) (s : String.Slice) :
    emit move pre left right yes no (CharIterator.ofSlice s) =
      directSlice pre left right yes no s := by
  unfold emit CharIterator.ofSlice directSlice
  by_cases h : s.startPos = s.endPos
  · simp only [move, dite_eq_left h]
  · simp only [move, dite_eq_right h]
    by_cases g : s.startPos.next h = s.endPos
    · simp only [dite_eq_left g]
    · simp only [dite_eq_right g]

/-- Reconstruct the ordinary result for any downstream observer.
    Trivial errors are unique, so there is no missing diagnostic. -/
theorem parse_filters (pre left right : Char → Bool) (s : String) :
    ParseIt.Parser.parseString (ε := Error.Trivial)
      ((tokenFilter pre *> tokenFilter left) <|> (tokenFilter pre *> tokenFilter right)) s =
    directSlice pre left right Except.ok (.error ⟨⟩) s.toSlice := by
  have h := three_filter (R := Except Error.Trivial Char)
    pre left right Except.ok (.error ⟨⟩) s
  rw [directSlice_correct] at h
  generalize ParseIt.Parser.parseString _ s = result at h ⊢
  cases result with
  | ok => exact h
  | error e => cases e; exact h

end ParseLaws
