-- SPDX-License-Identifier: AGPL-3.0-only
import ParseLaws
import Sinter.Core.ObservationParser

/-!
# Link the pure parser laws to ParseIt's concrete iterator

The full equality uses the extra fact that a finite iterator cannot
return to its starting cursor after strict progress. The scalar projection
only needs the two transition laws and the observation of a token.
-/
set_option autoImplicit false
namespace ParseLaws
open ParseIt Std Sinter.Core.Observation.Parser

theorem fuse_view {α : Type} (p : P α) (l r : Char → Bool) (s : It) :
    view ((p *> tokenFilter l) <|> (p *> tokenFilter r)) s =
    view (p *> tokenFilter fun x => l x || r x) s := by
  simp only [view_alt, view_seq, filter_view]
  exact congrFun (fuse (view p) move l r) s

/-- Expose success or failure after any shared prefix. The two branches
    need one read of the suffix even on a failed first alternative. -/
theorem parse_after {α : Type} (p : P α) (b c : Char) (s : String) :
    ((p *> token b) <|> (p *> token c)).parseString s =
      finish ((view p (CharIterator.ofSlice s.toSlice)).bind fun entry =>
        (move entry.1).filter fun e =>
          e.2.toNat == b.toNat || e.2.toNat == c.toNat) := by
  rw [exposed]
  unfold token
  rw [fuse_view, view_seq]
  simp only [filter_view]
  rfl

theorem observe {R : Type} (yes : Char → R) (no : R) (p : P Char) (s : String) :
    (match p.parseString s with | .ok c => yes c | .error _ => no) =
    project yes no (view p (CharIterator.ofSlice s.toSlice)) := by
  rw [exposed]
  cases view p (CharIterator.ofSlice s.toSlice) <;> rfl

/-- The continuation receives the actual second character. No final
    cursor, error object or progress constructor occurs in the target. -/
theorem three_filter {R : Type} (first l r : Char → Bool) (yes : Char → R) (no : R)
    (s : String) :
    (match ParseIt.Parser.parseString (ε := Error.Trivial)
      ((tokenFilter first *> tokenFilter l) <|> (tokenFilter first *> tokenFilter r)) s with
     | .ok c => yes c | .error _ => no) =
    emit move first l r yes no (CharIterator.ofSlice s.toSlice) := by
  rw [observe]
  simp only [view_alt, view_seq, filter_view]
  exact project_fuse move first l r yes no (CharIterator.ofSlice s.toSlice)

private theorem no_loop {α : Type} {r : α → α → Prop} (wf : WellFounded r) (x : α) : ¬ r x x :=
  wf.induction x (C := fun y => ¬ r y y) (fun y ih h => ih y h h)

theorem no_stutter (it : It) : ¬ Advanced it it :=
  no_loop (WellFoundedRelation.wf (α := IterM.TerminationMeasures.Finite CharIterator Id))
    it.finitelyManySteps!

/-- A successful cursor determines the progress tag. In particular
    the zero-length success case cannot be a moved result. -/
theorem progress_unique {s t : It} (a b : Progress s t) : a = b := by
  cases a with
  | stay h =>
    subst s
    cases b with
    | stay => rfl
    | moved h => exact False.elim (no_stutter t h)
  | moved h =>
    cases b with
    | stay ht => subst s; exact False.elim (no_stutter t h)
    | moved => rfl

/-- Full recovery also needs trivial errors. An arbitrary diagnostic
    type need not be reconstructible from failure. -/
theorem full {α : Type} {p q : P α} (h : ∀ s, view p s = view q s) : p = q := by
  funext s
  specialize h s
  unfold view ParseIt.Parser.run at h
  cases hp : p s <;> cases hq : q s <;> simp only [hp, hq] at h
  · cases h
    exact congrArg (fun x => Result.ok _ x _) (progress_unique _ _)
  · cases h
  · cases h
  · rfl

theorem fuse_full {α : Type} (p : P α) (l r : Char → Bool) :
    ((p *> tokenFilter l) <|> (p *> tokenFilter r)) =
    (p *> tokenFilter fun x => l x || r x) :=
  full (fuse_view p l r)

-- No driver-specific lemmas. Check both a multibyte prefix with a
-- nonempty unconsumed suffix and a failure at the end of the slice.
example :
    ParseIt.Parser.parseString (ε := Error.Trivial)
      ((token 'λ' *> token 'β') <|> (token 'λ' *> token 'γ')) "λγ!" = .ok 'γ' := by
  simp only [parse_after, token_view]
  rfl

example :
    ParseIt.Parser.parseString (ε := Error.Trivial)
      ((token 'λ' *> token 'β') <|> (token 'λ' *> token 'γ')) "λ" = .error ⟨⟩ := by
  simp only [parse_after, token_view]
  rfl

#print axioms fuse_full
#print axioms three_filter
#print axioms parse_after
#print axioms move
end ParseLaws
