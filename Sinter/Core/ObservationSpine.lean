-- SPDX-License-Identifier: AGPL-3.0-only
/-!
List queries whose caller only needs a count, emptiness, or a first match.
The equations concern total pure functions. In particular, filtering once
per stage and filtering once per element need not order effects alike.
-/
set_option autoImplicit false
namespace Sinter.Core.Observation.Spine
variable {α β : Type}

theorem lengthFilter (p : α → Bool) (xs : List α) :
    (xs.filter p).length = xs.countP p :=
  List.countP_eq_length_filter.symm

theorem emptyFilter (p : α → Bool) (xs : List α) :
    (xs.filter p).isEmpty = !xs.any p := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih]

theorem emptyAppend (xs ys : List α) :
    (xs ++ ys).isEmpty = (xs.isEmpty && ys.isEmpty) := by
  cases xs <;> rfl

/-- The downstream predicate need only run when its input passes
    the upstream filter. -/
theorem countFilter (p q : α → Bool) (xs : List α) :
    (xs.filter p).countP q = xs.countP (fun x => p x && q x) := by
  rw [List.countP_filter]
  simp only [Bool.and_comm]

private theorem lengths (f : α → List β) (xs : List α) (a : Nat) :
    xs.foldl (fun s x => s + (f x).length) a = a + (xs.flatMap f).length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.flatMap_cons, List.length_append, Nat.add_assoc]

/-- The residual fold exposes the observation on each generated segment
    to further rewrites under the binder. -/
theorem lengthFlatMap (f : α → List β) (xs : List α) :
    (xs.flatMap f).length = xs.foldl (fun s x => s + (f x).length) 0 := by
  rw [lengths,Nat.zero_add]

/-- Numeric folds can share the traversal with predicate counts.
    The caller supplies the state update, including variable segment widths. -/
def walk (f : Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | _, 0, s => s
  | i, k+1, s => walk f (i+1) k (f s i)

theorem foldRange (f : Nat → Nat → Nat) (s n : Nat) :
    (List.range n).foldl f s = walk f 0 n s := by
  rw [List.range_eq_range']
  suffices ∀ i k acc, (List.range' i k).foldl f acc = walk f i k acc from this 0 n s
  intro i k
  induction k generalizing i with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro acc
    rw [List.range'_succ,List.foldl_cons,walk,ih]

theorem countRange (p : Nat → Bool) (k : Nat) :
    (List.range k).countP p = walk (fun a i => if p i then a+1 else a) 0 k 0 := by
  suffices aux : ∀ (i k acc : Nat),
      walk (fun a i => if p i then a+1 else a) i k acc = acc + (List.range' i k).countP p by
    rw [aux,Nat.zero_add,List.range_eq_range']
  intro i n acc
  induction n generalizing i acc with
  | zero => rfl
  | succ n ih =>
    rw [walk, ih, List.range'_succ, List.countP_cons]
    split <;> simp only [Nat.zero_add, Nat.add_assoc, Nat.add_comm]

/-- Stop on the first match, preserving the order of the input. -/
def search (p : Nat → Bool) : Nat → Nat → Option Nat
  | _, 0 => none
  | i, k+1 => if p i then some i else search p (i+1) k

theorem findRange (p : Nat → Bool) (n : Nat) :
    (List.range n).find? p = search p 0 n := by
  rw [List.range_eq_range']
  suffices ∀ i k, (List.range' i k).find? p = search p i k from this 0 n
  intro i k
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ,List.find?_cons,search]
    cases p i <;> simp [ih]

theorem anyRange (p : Nat → Bool) (n : Nat) :
    (List.range n).any p = (search p 0 n).isSome := by
  rw [← findRange]
  generalize List.range n = xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.any_cons,List.find?_cons]
    cases p x <;> simp [ih]

end Sinter.Core.Observation.Spine
