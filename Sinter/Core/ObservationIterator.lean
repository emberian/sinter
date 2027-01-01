-- SPDX-License-Identifier: AGPL-3.0-only
import Std.Data.Iterators
import Sinter.Core.ObservationSpine

/-! A one-step interface for a pure, finite iterator consumer. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.Iterator
open Std Std.Iterators

variable {α β S T : Type}
section
variable [Std.Iterator α Id β]

/-- A private consumer can register this law. An opaque recursive
    function still needs evidence for the equation. -/
def Consumes (run : Iter (α := α) β → S → S) (step : S → β → S) : Prop :=
  ∀ it s, run it s =
    match it.step.val with
    | .yield next x => run next (step s x)
    | .skip next => run next s
    | .done => s

/-- The remaining client may forget parts of the state as long as
    its view determines the next view for every element. -/
theorem transport [Finite α Id] {run : Iter (α := α) β → S → S}
    {step : S → β → S} (law : Consumes run step) (view : S → T)
    (advance : T → β → T) (compat : ∀ s x, view (step s x) = advance (view s) x)
    (it : Iter (α := α) β) (s : S) :
    view (run it s) = it.toList.foldl advance (view s) := by
  induction it using Iter.inductSteps generalizing s with | step it iy iskip =>
  rw [law it s, Iter.toList_eq_match_step]
  cases it.step using PlausibleIterStep.casesOn
  · rename_i _ h
    simp only [List.foldl_cons, iy h, compat]
  · rename_i h
    exact iskip h s
  · rfl

theorem collect [Finite α Id] {run : Iter (α := α) β → S → S}
    {step : S → β → S} (law : Consumes run step)
    (it : Iter (α := α) β) (s : S) :
    run it s = it.toList.foldl step s :=
  transport law id step (by intros; rfl) it s

end

theorem rangeList (n : Nat) : (*...n).iter.toList = List.range n := by
  rw [Rio.toList_iter,Nat.toList_rio_eq_toList_rco,List.range_eq_toList_rco]

theorem decideTop : decide True = true := rfl

theorem all (xs : List β) : xs.filter (fun _ => true) = xs := by
  induction xs <;> simp_all

theorem sumRange (n z : Nat) :
    (List.range n).foldl (fun x y : Nat => x+y) z = z + n * (n-1) / 2 := by
  suffices twice : (List.range n).foldl (fun x y : Nat => x+y) z * 2 = z*2 + n*(n-1) by omega
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,Nat.add_mul,ih]
    cases n with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]; omega

/-- A concrete producer class for the standard consumer. -/
theorem standard [Std.Iterator α Id β] [Finite α Id]
    [IteratorLoop α Id Id] [LawfulIteratorLoop α Id Id]
    (f : S → β → S) :
    Consumes (fun it : Iter (α := α) β => fun s => it.fold f s) f := by
  intro it s
  dsimp only
  rw [Iter.fold_eq_match_step]
  cases it.step using PlausibleIterStep.casesOn <;> rfl

theorem startList (i n : Nat) :
    (i...n).iter.toList = List.range' i (n-i) := by
  rw [Rco.toList_iter]
  by_cases h : i ≤ n
  · rw [List.range'_eq_toList_rco,Nat.add_sub_of_le h]
  · rw [Nat.toList_rco_eq_nil (Nat.le_of_not_ge h),Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h)]
    rfl

theorem inclusiveList (i n : Nat) :
    (i...=n).iter.toList = List.range' i (n+1-i) := by
  rw [Rcc.toList_iter, Nat.toList_rcc_eq_toList_rco, ← Rco.toList_iter, startList]

theorem walkFrom (f : Nat → Nat → Nat) (s i n : Nat) :
    (List.range' i n).foldl f s = Spine.walk f i n s := by
  induction n generalizing i s with
  | zero => rfl
  | succ n ih => rw [List.range'_succ,List.foldl_cons,Spine.walk,ih]

theorem throughMap (f : α → β) (g : S → β → S) (xs : List α) (s : S) :
    (xs.map f).foldl g s = xs.foldl (fun a x => let y := f x; g a y) s :=
  List.foldl_map

/-- An array slice can be a pair of bounds on the primitive traversal.
    Neither the intermediate list nor an extracted subarray is needed. -/
theorem takeArray (xs : Array α) (n : Nat) (f : S → α → S) (s : S) :
    (xs.toList.take n).foldl f s = xs.foldl f s 0 n := by
  rw [Array.foldl_eq_foldl_extract, ← Array.foldl_toList, Array.toList_extract]
  rfl

theorem dropArray (xs : Array α) (n : Nat) (f : S → α → S) (s : S) :
    (xs.toList.drop n).foldl f s = xs.foldl f s n xs.size := by
  rw [Array.foldl_eq_foldl_extract, ← Array.foldl_toList, Array.toList_extract,
    List.extract_eq_drop_take', ← Array.length_toList, List.take_length]

end Sinter.Core.Observation.Iterator

namespace Sinter.Core.Observation.Iterator

/-- Expose the decreasing count before the growing array. The compiler
    can run this loop directly, with no proof argument or Fin payload. -/
def fill (n : Nat) : Nat → Array Nat → Array Nat
  | 0, xs => xs
  | k+1, xs => fill n k (xs.push (n-k-1))

theorem extendRange (n k : Nat) (xs : Array Nat) (h : k ≤ n) :
    Array.ofFn.go (fun i : Fin n => i.val) xs k h = fill n k xs := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [Array.ofFn.go,fill]
    exact ih _ _

theorem arrayRange (n : Nat) :
    Array.range n = (let size := n; fill size size (Array.emptyWithCapacity size)) :=
  extendRange n n _ (Nat.le_refl n)

def materialize (size : Nat) := fill size size (Array.emptyWithCapacity size)

theorem range_eq : Array.range = materialize := funext arrayRange

end Sinter.Core.Observation.Iterator
