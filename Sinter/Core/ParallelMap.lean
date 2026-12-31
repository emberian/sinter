/- SPDX-License-Identifier: AGPL-3.0-only -/
/-! Pure, ordered chunk scheduling shared by emission and replay. -/
set_option autoImplicit false
namespace Sinter.Core.ParallelScc
variable {α β : Type}

private def splitWork (width : Nat) : Nat → List α → List (List α)
  | 0, xs => [xs]
  | n+1, xs =>
    if xs.isEmpty then [] else xs.take width :: splitWork width n (xs.drop width)

private theorem flatten_split (width n : Nat) (xs : List α) :
    (splitWork width n xs).flatten = xs := by
  induction n generalizing xs with
  | zero => simp [splitWork]
  | succ n ih =>
    cases xs with
    | nil => simp [splitWork]
    | cons x xs => simp only [splitWork,List.isEmpty_cons,Bool.false_eq_true,ite_false,
        List.flatten_cons,ih,List.take_append_drop]

/-- At most 64 compute threads. Dedicated Lean tasks avoid delaying
short compilations while the general-purpose pool grows. -/
def chunks (workers : Nat) (xs : List α) :=
  let n := min (min 64 (max 1 workers)) (max 1 xs.length)
  splitWork ((xs.length + n - 1) / n) (n-1) xs

def chunkedGather (workers : Nat) (f : α → β) (xs : List α) :=
  ((chunks workers xs).map (List.map f)).flatten

theorem chunkedGather_eq_map (workers : Nat) (f : α → β) (xs : List α) :
    chunkedGather workers f xs = xs.map f := by
  rw [chunkedGather, ← List.map_flatten,chunks]
  simp only [flatten_split]

/-- Launch every chunk before forcing any result. Task.spawn has a pure
kernel body, so the standalone process runtime can use the same map even
without a thread scheduler. The host runs dedicated Lean tasks. -/
def taskMap (workers : Nat) (f : α → β) (xs : List α) : List β :=
  if workers ≤ 1 then xs.map f else
  let tasks := (chunks workers xs).map fun group =>
    Task.spawn (fun _ => group.map f) (prio := .dedicated)
  (tasks.map Task.get).flatten

theorem taskMap_eq (workers : Nat) (f : α → β) (xs : List α) :
    taskMap workers f xs = xs.map f := by
  unfold taskMap
  split
  · rfl
  · simp only [List.map_map]
    exact chunkedGather_eq_map workers f xs

end Sinter.Core.ParallelScc
