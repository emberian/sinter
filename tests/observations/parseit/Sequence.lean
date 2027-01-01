-- SPDX-License-Identifier: AGPL-3.0-only
import ParseLaws
import Std

/-! Observe ordered token sequences through their returned lists. A successful
    parse always returns the original requested sequence. The proof tracks
    the remaining cursor through each array-loop step. Only the terminal
    observation may drop it. -/

set_option autoImplicit false

namespace ParseLaws
open ParseIt Std

private theorem view_bind {α β : Type} (p : P α) (f : α → P β) (it : It) :
    view (p >>= f) it = (view p it).bind fun r => view (f r.2) r.1 := by
  unfold view ParseIt.Parser.run
  simp only [bind, pure]
  cases p it with
  | error => rfl
  | ok rest _ x => simp only [Option.bind]; cases f x rest <;> rfl

private theorem view_pure {α : Type} (x : α) (it : It) :
    view (pure x) it = some (it, x) := rfl

private theorem view_map {α β : Type} (p : P α) (f : α → β) (it : It) :
    view (f <$> p) it = (view p it).map fun r => (r.1, f r.2) := by
  change view (p >>= fun x => pure (f x)) it = _
  rw [view_bind]
  cases view p it <;> rfl

private def collectOne (c : Char) (acc : Array Char) : P (ForInStep (Array Char)) :=
  do return .yield (acc.push (← token c))

private def atPos (s : String.Slice) (i : s.Pos) : It := ⟨⟨s,i⟩⟩

private def output (o : Option (It × Array Char)) : Option (List Char) :=
  o.map fun r => r.2.toList

/-- Relate any cursor with a known remaining character list to the list
    traversed by the array parser. The accumulator preserves earlier tokens. -/
private theorem inspectLoop (pattern input : List Char) (s : String.Slice) (i : s.Pos)
    (prior : String) (h : i.Splits prior (String.ofList input)) (acc : Array Char) :
    output (view (forIn pattern acc collectOne) (atPos s i)) =
    if pattern.isPrefixOf input then some (acc.toList ++ pattern) else none := by
  induction pattern generalizing input i prior acc with
  | nil => simp [output, view_pure]
  | cons x xs ih =>
    rw [List.forIn_cons, view_bind]
    simp only [collectOne,view_bind,token_view]
    cases input with
    | nil =>
      have hi : i = s.endPos := h.eq_endPos_iff.mpr (by simp)
      subst i
      simp [move, atPos, output]
    | cons y ys =>
      rw [String.ofList_cons] at h
      have get := h.next.get_eq_of_singleton
      by_cases heq : x = y
      · subst x
        simp only [atPos,move, dite_eq_right h.ne_endPos_of_singleton,get,Option.filter,beq_self_eq_true,
          Option.bind, view_pure, List.isPrefixOf_cons_cons_self, ite_true]
        simpa only [atPos,Array.toList_push,List.append_assoc,List.cons_append,List.nil_append] using
          ih ys _ _ h.next (acc.push y)
      · have hne : (y == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm heq)
        have hne' : (x == y) = false := beq_eq_false_iff_ne.mpr heq
        simp [atPos,move, h.ne_endPos_of_singleton, get, Option.filter, hne, hne',
          List.isPrefixOf_cons_cons, output]

private def answer {α : Type} (p : P α) (input : List Char) : Option α :=
  (view p (CharIterator.ofSlice (String.ofList input).toSlice)).map Prod.snd

private theorem listSpec (pattern input : List Char) :
    answer (tokenList pattern) input =
    if pattern.isPrefixOf input then some pattern else none := by
  let s := (String.ofList input).toSlice
  have h : s.startPos.Splits "" (String.ofList input) := by
    simp [s]
  let acc : Array Char := Array.emptyWithCapacity pattern.toArray.size
  have spec := inspectLoop pattern input s s.startPos _ h acc
  have init : acc.toList = [] := by simp [acc]
  rw [init,List.nil_append] at spec
  unfold answer tokenList tokenArray
  simp only [view_map,List.forIn_toArray,view_bind,view_pure]
  rw [← spec]
  have strip (r : Option (It × Array Char)) :
      ((r.bind fun a => some (a.1, a.2)).map fun a => (a.1, a.2.toList)).map Prod.snd =
        output r := by cases r <;> rfl
  exact strip (view (forIn pattern acc collectOne) (atPos s s.startPos))

private theorem altSpec {α : Type} (p q : P α) (xs : List Char) :
    answer (p <|> q) xs = (answer p xs).orElse (fun _ => answer q xs) := by
  unfold answer
  rw [view_alt]
  cases view p _ <;> rfl

private def close {α : Type} : Option α → Except Error.Trivial α
  | none => .error ⟨⟩
  | some a => .ok a

private theorem parseList {α : Type} (p : P α) (xs : List Char) :
    p.parseString (String.ofList xs) = close (answer p xs) := by
  rw [exposed]
  unfold answer
  cases view p _ <;> rfl

/-- A terminal list-built input permits a pure prefix query. -/
theorem parseOne (pattern input : List Char) :
    ParseIt.Parser.parseString (ε := Error.Trivial) (tokenList pattern) (String.ofList input) =
      if pattern.isPrefixOf input then .ok pattern else .error ⟨⟩ := by
  rw [parseList,listSpec]
  split <;> rfl

/-- The right alternative observes the original input, even when the
    left alternative has consumed several tokens before failing. -/
theorem parseChoice (a b xs : List Char) :
    ParseIt.Parser.parseString (ε := Error.Trivial) (tokenList a <|> tokenList b)
      (String.ofList xs) =
        if a.isPrefixOf xs then .ok a
        else if b.isPrefixOf xs then .ok b else .error ⟨⟩ := by
  rw [parseList,altSpec,listSpec,listSpec]
  by_cases ha : a.isPrefixOf xs = true
  · rw [ite_eq_left ha, ite_eq_left ha]; rfl
  · rw [ite_eq_right ha, ite_eq_right ha]
    by_cases hb : b.isPrefixOf xs = true
    · rw [ite_eq_left hb, ite_eq_left hb]; rfl
    · rw [ite_eq_right hb, ite_eq_right hb]; rfl

/-- Skip a shared arbitrary prefix of a pattern and a generated input. -/
theorem cancelPrefix (p a xs : List Char) :
    (p ++ a).isPrefixOf (p ++ xs) = a.isPrefixOf xs := by
  induction p <;> simp_all

abbrev Outcome := Except Error.Trivial (List Char)

/-- Move a choice across a terminal consumer. The first
    argument constrains distribution to this observation. Polymorphism
    in the other two lets either arm occur first in generated matchers. -/
theorem handle {A B R : Type} (k : Outcome → A → B → R)
    (p : Prop) [Decidable p] (yes no : Outcome)
    (f : A) (g : B) :
    k (if p then yes else no) f g = if p then k yes f g else k no f g := by
  split <;> rfl
end ParseLaws
