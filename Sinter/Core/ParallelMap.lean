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

private def stripe (a : Array α) (f : α → β) (n r : Nat) :=
  ((List.range (a.size / n + 1)).map fun k => a[r + n*k]?.map f).toArray

/-- Keep large families of adjacent workers, especially synthesized PAP
dispatchers, from filling a single chunk. Each task owns one residue
class of input ordinals. Gather by the original quotient and remainder. -/
def stripedMap (jobs : Nat) (f : α → β) (xs : List α) : List β :=
  if jobs ≤ 1 then xs.map f else
  let n := min 64 jobs
  let rows := (taskMap n (stripe xs.toArray f n) (List.range n)).toArray
  xs.zipIdx.map fun (x,i) => match (rows[i%n]?.bind (·[i/n]?)).join with
    | some y => y
    | none => f x

theorem stripedMap_eq (jobs : Nat) (f : α → β) (xs : List α) :
    stripedMap jobs f xs = xs.map f := by
  unfold stripedMap
  split
  · rfl
  next h =>
    simp only [taskMap_eq]
    let n := min 64 jobs
    have hn : 0 < n := by unfold n; omega
    apply List.ext_getElem
    · simp
    intro i hx hy
    have hi : i < xs.length := by simpa using hy
    have hr := Nat.mod_lt i hn
    have hk := Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt hi) : i / n ≤ xs.length / n)
    dsimp [n] at hr hk
    simp [stripe, List.getElem_zipIdx, List.getElem?_map, Nat.mod_add_div,
      hr, hk, List.getElem?_eq_getElem hi]

end Sinter.Core.ParallelScc
