-- SPDX-License-Identifier: AGPL-3.0-only
/-! A loop may retain a different state if one turn commutes with
projection and the client can decode its answer. The step checks are
independent of the number of turns, the seed and the input stream. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.Recurrence
variable {S T I A : Type}

/-- Transport a fold from the left. The client may use the final state
many times, but the replacement executes the projected loop once. -/
theorem left (step : S → I → S) (save : S → T) (next : T → I → T)
    (turn : ∀ s i, save (step s i) = next (save s) i)
    (ask : S → A) (read : T → A) (finish : ∀ s, ask s = read (save s))
    (seed : S) (start : T) (init : save seed = start) (input : List I) :
    ask (input.foldl step seed) = read (input.foldl next start) := by
  induction input generalizing seed start with
  | nil => exact (finish seed).trans (congrArg read init)
  | cons i rest ih =>
    exact ih _ _ ((turn seed i).trans (congrArg (fun t => next t i) init))

theorem right (step : I → S → S) (save : S → T) (next : I → T → T)
    (turn : ∀ i s, save (step i s) = next i (save s))
    (ask : S → A) (read : T → A) (finish : ∀ s, ask s = read (save s))
    (seed : S) (start : T) (init : save seed = start) (input : List I) :
    ask (input.foldr step seed) = read (input.foldr next start) := by
  have go : save (input.foldr step seed) = input.foldr next start := by
    induction input with
    | nil => exact init
    | cons i rest ih =>
      exact (turn i _).trans (congrArg (next i) ih)
  exact (finish _).trans (congrArg read go)

theorem iterate (step : S → S) (save : S → T) (next : T → T)
    (turn : ∀ s, save (step s) = next (save s))
    (ask : S → A) (read : T → A) (finish : ∀ s, ask s = read (save s))
    (seed : S) (start : T) (init : save seed = start) (n : Nat) :
    ask (Nat.repeat step n seed) = read (Nat.repeat next n start) := by
  have go : save (Nat.repeat step n seed) = Nat.repeat next n start := by
    induction n with
    | zero => exact init
    | succ n ih => exact (turn _).trans (congrArg next ih)
  exact (finish _).trans (congrArg read go)

/-- After projection, a counted traversal may collapse to one operation. -/
theorem repeatAdd (n seed k : Nat) :
    Nat.repeat (fun x => x + k) n seed = seed + k * n := by
  induction n with
  | zero => simp [Nat.repeat]
  | succ n ih => simp only [Nat.repeat, ih, Nat.mul_succ, Nat.add_assoc]

/-- Reconstruct positions as feedback. The consumer still sees its
    original element and index, including an arbitrary starting offset. -/
theorem indexed (xs : List I) (first : Nat) (seed : S) (f : S → I × Nat → S) :
    (xs.zipIdx first).foldl f seed =
      (xs.foldl (fun p i => (f p.1 (i,p.2),p.2+1)) (seed,first)).1 := by
  induction xs generalizing first seed with
  | nil => rfl
  | cons x xs ih =>
    rw [List.zipIdx_cons, List.foldl_cons, List.foldl_cons]
    exact ih _ _

end Sinter.Core.Observation.Recurrence
