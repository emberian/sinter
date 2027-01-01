-- SPDX-License-Identifier: AGPL-3.0-only
/-! Adaptive stable sorting. A probe may cross a total of one pair per
input element. A single insertion can use the entire budget. Only
strictly smaller elements are crossed. On exhaustion, fall back to
merge sort on the original input. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.Sort
variable {α : Type} (le : α → α → Bool)

def put (x : α) (rev : List α) : Nat → List α → Option (Nat × List α)
  | k, [] => some (k, rev.reverseAux [x])
  | k, y :: ys =>
    if le x y then some (k, rev.reverseAux (x :: y :: ys))
    else match k with
      | 0 => none
      | k+1 => put x (y :: rev) k ys

def probe (fuel : Nat) (acc : List α) : List α → Option (List α)
  | [] => some acc
  | x :: xs =>
    match put le x [] fuel acc with
    | none => none
    | some (k,next) => probe k next xs

private theorem atSplit (x : α) (pre post : List α)
    (lt : ∀ y, y ∈ pre → !le x y)
    (ge : ∀ y, y ∈ post → le x y)
    (rev : List α) (k j : Nat) (out : List α)
    (h : put le x rev k (pre ++ post) = some (j,out)) :
    out = rev.reverse ++ pre ++ x :: post ∧ j + pre.length = k := by
  induction pre generalizing k rev with
  | nil =>
    cases post with
    | nil =>
      simp [put,List.reverseAux_eq] at h
      exact ⟨by simp [h.2.symm],h.1.symm⟩
    | cons y ys =>
      simp [put,ge y (by simp),List.reverseAux_eq] at h
      exact ⟨by simp [h.2.symm],h.1.symm⟩
  | cons y ys ih =>
    have smaller : le x y = false := by simpa using lt y (by simp)
    cases k with
    | zero => simp [put,smaller] at h
    | succ k =>
      simp only [List.cons_append,put,smaller,Bool.false_eq_true,↓reduceIte] at h
      obtain ⟨hout,hk⟩ := ih (fun z hz => lt z (List.mem_cons_of_mem _ hz)) (y :: rev) k h
      simp [hout, hk, ← Nat.add_assoc]

variable (trans : ∀ x y z, le x y → le y z → le x z)
         (total : ∀ x y, le x y || le y x)

include trans total in
private theorem put_eq (x : α) (prev out : List α) (k j : Nat)
    (h : put le x [] k (prev.mergeSort le) = some (j,out)) :
    out = (x :: prev).mergeSort le := by
  obtain ⟨pre,post,whole,tail,lt⟩ := List.mergeSort_cons trans total x prev
  have sorted := List.pairwise_mergeSort trans total (x :: prev)
  rw [whole] at sorted ⊢
  rw [tail] at h
  have ge := (List.pairwise_cons.mp (List.pairwise_append.mp sorted).2.1).1
  simpa using (atSplit le x pre post lt ge [] k j out h).1

include trans total in
private theorem probe_eq (xs prev out : List α) (k : Nat)
    (h : probe le k (prev.mergeSort le) xs = some out) :
    out = (xs.reverse ++ prev).mergeSort le := by
  induction xs generalizing prev k with
  | nil => simpa [probe] using h.symm
  | cons x xs ih =>
    rw [probe] at h
    split at h
    · contradiction
    next j next eq =>
      rw [put_eq le trans total x prev next k j eq] at h
      simpa using ih (x :: prev) j h

def adaptive (xs : List α) : List α :=
  match probe le xs.length [] xs.reverse with
  | some out => out
  | none => xs.mergeSort le

include trans total in
theorem adaptive_eq : (fun xs => List.mergeSort xs le) = adaptive le := by
  funext xs
  unfold adaptive
  split
  next out h =>
    have eq := probe_eq le trans total xs.reverse [] out xs.length (by simpa using h)
    simpa using eq.symm
  · rfl

private theorem natTrans (x y z : Nat) :
    decide (x ≤ y) → decide (y ≤ z) → decide (x ≤ z) := by
  simp only [decide_eq_true_eq]
  exact Nat.le_trans

private theorem natTotal (x y : Nat) :
    decide (x ≤ y) || decide (y ≤ x) := by simp [Nat.le_total]

def numbers (xs : List Nat) : List Nat :=
  match probe (fun x y => decide (x ≤ y)) xs.length [] xs with
  | some out => out
  | none => adaptive (fun x y => decide (x ≤ y)) xs

theorem numbers_eq :
    (fun (xs : List Nat) => xs.mergeSort (fun x y => decide (x ≤ y))) = numbers := by
  funext xs
  unfold numbers
  split
  next out h =>
    have eq := probe_eq _ natTrans natTotal xs [] out xs.length (by simpa using h)
    rw [List.append_nil] at eq
    rw [eq]
    exact List.Perm.eq_of_pairwise
      (fun _ _ _ _ hp hq => Nat.le_antisymm (of_decide_eq_true hp) (of_decide_eq_true hq))
      (List.pairwise_mergeSort natTrans natTotal xs)
      (List.pairwise_mergeSort natTrans natTotal xs.reverse)
      ((List.mergeSort_perm xs _).trans ((List.reverse_perm xs).symm.trans
        (List.mergeSort_perm xs.reverse _).symm))
  · exact congrFun (adaptive_eq _ natTrans natTotal) xs

theorem byKey_eq (key : α → Nat) :
    (fun (xs : List α) => xs.mergeSort (fun x y => decide (key x ≤ key y))) =
      adaptive (fun x y => decide (key x ≤ key y)) :=
  adaptive_eq _ (fun x y z => natTrans (key x) (key y) (key z)) (fun x y => natTotal (key x) (key y))

end Sinter.Core.Observation.Sort
