-- SPDX-License-Identifier: AGPL-3.0-only
import Std

/-! Recognize a traversal by its effect on a terminal list observation.
    An instance supplies the cursor action and proofs of its local behaviour.
    No parser implementation or library equations are assumed here. -/

set_option autoImplicit false
namespace Sinter.Core.Observation.Parse

abbrev Result := Except PUnit.{1} (List Char)
abbrev Action (m : Type → Type) := Char → Array Char → m (ForInStep (Array Char))
abbrev Read (m : Type → Type) :=
  m (Array Char) → (s : String.Slice) → s.Pos → Result

def next {m : Type → Type} [Monad m] (f : Action m) (x : Char)
    (acc : Array Char) (k : Array Char → m (Array Char)) : m (Array Char) :=
  f x acc >>= fun
    | .done a => pure a
    | .yield a => k a

variable {m : Type → Type} [Monad m] (f : Action m) (read : Read m)

theorem observe
    (base : ∀ (s : String.Slice) (i : s.Pos) a, read (pure a) s i = .ok a.toList)
    (stop : ∀ (s : String.Slice) x a k, read (next f x a k) s s.endPos = .error ⟨⟩)
    (hit : ∀ (s : String.Slice) (i : s.Pos) (hi : i ≠ s.endPos) x a k,
      (i.get hi == x) = true →
        read (next f x a k) s i = read (k (a.push (i.get hi))) s (i.next hi))
    (miss : ∀ (s : String.Slice) (i : s.Pos) (hi : i ≠ s.endPos) x a k,
      (i.get hi == x) = false → read (next f x a k) s i = .error ⟨⟩)
    (pattern input : List Char) :
    let s := (String.ofList input).toSlice
    read (forIn pattern.toArray (Array.emptyWithCapacity pattern.toArray.size) f) s s.startPos =
      if pattern.isPrefixOf input then .ok pattern else .error ⟨⟩ := by
  suffices eq : ∀ (ps xs : List Char) (s : String.Slice) (i : s.Pos) prior,
      i.Splits prior (String.ofList xs) → ∀ a,
      read (forIn ps a f) s i =
      if ps.isPrefixOf xs then .ok (a.toList ++ ps) else .error ⟨⟩ by
    simp only [List.forIn_toArray]
    simpa using eq pattern input (String.ofList input).toSlice _ "" (by simp) (Array.emptyWithCapacity pattern.toArray.size)
  intro ps
  induction ps with
  | nil =>
    intro xs s i prior h a
    simp [base]
  | cons x ps ih =>
    intro xs s i prior h a
    have step : forIn (x::ps) a f = next f x a (fun b => forIn ps b f) := by
      rw [List.forIn_cons]
      unfold next
      apply congrArg (fun k => bind (f x a) k)
      funext r
      cases r <;> rfl
    rw [step]
    cases xs with
    | nil =>
      have hi : i = s.endPos := h.eq_endPos_iff.mpr (by simp)
      subst i
      simp [stop]
    | cons y ys =>
      rw [String.ofList_cons] at h
      have get := h.next.get_eq_of_singleton
      by_cases heq : x = y
      · subst x
        rw [hit s i h.ne_endPos_of_singleton _ _ _ (by rw [get]; simp), ih ys _ _ _ h.next]
        simp [get]
      · rw [miss s i h.ne_endPos_of_singleton _ _ _ (by simp [get,Ne.symm heq])]
        simp [List.isPrefixOf_cons_cons,heq]

theorem single {P : Type} (p : List Char → P) (parse : P → String → Result)
    (each : ∀ a xs, parse (p a) (String.ofList xs) = if a.isPrefixOf xs then .ok a else .error ⟨⟩)
    (a xs : List Char) : parse (p a) (String.ofList xs) =
      if a.isPrefixOf xs then .ok a else .error ⟨⟩ := each a xs

def retry (a b : Result) : Result :=
  match a with | .ok x => .ok x | .error _ => b

theorem ordered {P : Type} (p : List Char → P) (parse : P → String → Result)
    (alt : P → (Unit → P) → P)
    (each : ∀ a xs, parse (p a) (String.ofList xs) = if a.isPrefixOf xs then .ok a else .error ⟨⟩)
    (reset : ∀ x y s, parse (alt x (fun _ => y)) s = retry (parse x s) (parse y s))
    (a b xs : List Char) :
    parse (alt (p a) (fun _ => p b)) (String.ofList xs) =
      if a.isPrefixOf xs then .ok a else if b.isPrefixOf xs then .ok b else .error ⟨⟩ := by
  rw [reset, each, each]
  split <;> rfl

theorem cancel (p a xs : List Char) :
    (p ++ a).isPrefixOf (p ++ xs) = a.isPrefixOf xs := by
  induction p <;> simp_all

theorem handle {ε A B R : Type} (k : Except ε (List Char) → A → B → R)
    (p : Prop) [Decidable p] (yes no : Except ε (List Char))
    (f : A) (g : B) :
    k (if p then yes else no) f g = if p then k yes f g else k no f g := by
  split <;> rfl

end Sinter.Core.Observation.Parse
