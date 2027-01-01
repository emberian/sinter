-- SPDX-License-Identifier: AGPL-3.0-only
/-! A captured list observed by repeated indexing can be represented
by one array. Keep the original list operation on a miss, including
its operational panic behavior. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.Index

def read {α : Type} [Inhabited α] (a : Array α) (i : Nat) : α :=
  if h : i < a.size then a[i] else a.toList[i]!

theorem read_eq {α : Type} [Inhabited α] :
    (fun (xs : List α) (i : Nat) => xs[i]!) = fun xs i => read xs.toArray i := by
  funext xs i
  unfold read
  split
  next h =>
    have hi : i < xs.length := h
    rw [getElem!_pos xs i hi]
    rfl
  · rfl

def read? {α : Type} (a : Array α) (i : Nat) : Option α :=
  if h : i < a.size then some a[i] else none

/-- A total optional reader can have its own implementation. Recover its
behavior from three symbolic constructor equations. The tail and index
in the third equation are arbitrary. -/
theorem ofEquations {α : Type} (f : List α → Nat → Option α)
    (nil : ∀ i, f [] i = none)
    (zero : ∀ x xs, f (x :: xs) 0 = some x)
    (step : ∀ x xs i, f (x :: xs) (i+1) = f xs i) :
    f = (fun xs i => read? xs.toArray i) := by
  funext xs i
  induction xs generalizing i with
  | nil =>
    rw [nil]
    unfold read?
    split
    next h => exact False.elim (Nat.not_lt_zero i h)
    · rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      rw [zero]
      rfl
    | succ i =>
      rw [step,ih]
      symm
      unfold read?
      split
      next h =>
        have h' : i < xs.toArray.size := Nat.lt_of_succ_lt_succ h
        rw [dite_eq_left h']
        rfl
      next h =>
        rw [dite_eq_right (show ¬ i < xs.toArray.size from fun h' => h (Nat.succ_lt_succ h'))]

end Sinter.Core.Observation.Index
