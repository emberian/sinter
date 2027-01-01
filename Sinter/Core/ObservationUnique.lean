-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationSort

/-! The most recently emitted key is the maximum of the keys seen so
far on ascending input. Testing only that key suffices for erasing
duplicates. Sortedness comes from a producer theorem, never a prepass. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.Unique

private def seen (x : Nat) : List Nat → Bool
  | [] => false
  | y :: _ => x == y

def walk (rev : List Nat) : List Nat → List Nat
  | [] => rev.reverse
  | x :: xs =>
    if seen x rev then walk rev xs
    else walk (x :: rev) xs

private theorem seen_eq (x : Nat) (rev : List Nat)
    (sorted : rev.Pairwise (· ≥ ·)) (bound : ∀ y ∈ rev, y ≤ x) :
    rev.any (fun y => x == y) = seen x rev := by
  cases rev with
  | nil => rfl
  | cons y ys =>
    by_cases eq : x = y
    · simp [seen, eq]
    have hy := bound y (by simp)
    have tail : ys.any (fun z => x == z) = false := by
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨z,hz,h⟩ := List.any_eq_true.mp hit
      have := (List.pairwise_cons.mp sorted).1 z hz
      have : x = z := by simpa using h
      omega
    simp [seen, tail]

private theorem walk_eq (xs rev : List Nat)
    (ordered : xs.Pairwise (· ≤ ·)) (sorted : rev.Pairwise (· ≥ ·))
    (separated : ∀ y ∈ rev, ∀ z ∈ xs, y ≤ z) :
    List.eraseDupsBy.loop (fun x y => x == y) xs rev = walk rev xs := by
  induction xs generalizing rev with
  | nil => rfl
  | cons x xs ih =>
    have bound : ∀ y ∈ rev, y ≤ x := fun y hy => separated y hy _ (by simp)
    have rest : ∀ y ∈ rev, ∀ z ∈ xs, y ≤ z :=
      fun y hy z hz => separated y hy _ (List.mem_cons_of_mem _ hz)
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ordered
    rw [List.eraseDupsBy.loop, seen_eq x rev sorted bound, walk]
    cases h : seen x rev with
    | true => exact ih rev tail sorted rest
    | false =>
      apply ih _ tail (List.pairwise_cons.mpr ⟨bound,sorted⟩)
      intro y hy z hz
      rcases List.mem_cons.mp hy with eq | mem
      · exact eq.symm ▸ head z hz
      · exact rest y mem z hz

theorem ofSorted (xs : List Nat) (h : xs.Pairwise (· ≤ ·)) :
    xs.eraseDups = walk [] xs :=
  walk_eq xs [] h .nil (by simp)

def unique (xs : List Nat) := walk [] (Sort.numbers xs)

theorem unique_eq :
    (fun xs : List Nat => (xs.mergeSort (fun x y => decide (x ≤ y))).eraseDups) = unique := by
  funext xs
  unfold unique
  rw [← Sort.numbers_eq]
  apply ofSorted
  have sorted := List.pairwise_mergeSort (le := fun x y : Nat => decide (x ≤ y))
    (by simp; exact fun _ _ _ => Nat.le_trans) (by simp [Nat.le_total]) xs
  simpa using sorted

end Sinter.Core.Observation.Unique
