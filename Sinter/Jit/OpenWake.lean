-- SPDX-License-Identifier: AGPL-3.0-only
import Std

/-! Persistent subscriptions for suspended search. Job and dependency IDs
are local to a snapshot. The caller retains the waiting tasks and chooses
which keys can change. One event detaches each notified job completely.
After re-evaluation the caller subscribes again to its remaining needs.

The reverse index contains exactly the transposed forward edges. Watching
a job visits its old and new dependencies. Waking a key visits its bucket
and the incident edges of its jobs. Both avoid enumerating unrelated jobs.
-/
set_option autoImplicit false
namespace Sinter.Jit.OpenNbe.Wake
open Std

private abbrev Bucket := TreeSet Nat
private abbrev Index := TreeMap Nat Bucket
private def get (t : Index) (i : Nat) : Bucket := t[i]?.getD {}

-- Discard empty buckets. A long-lived session with changing keys should
-- pay for its current dependencies, independently of its key high water mark.
private def put (t : Index) (i : Nat) (s : Bucket) : Index :=
  if s.isEmpty then t.erase i else t.insert i s

private theorem mem_put (t : Index) (i : Nat) (s : Bucket) (j x : Nat) :
    x ∈ get (put t i s) j ↔ if i = j then x ∈ s else x ∈ get t j := by
  unfold put
  split
  · rename_i h
    by_cases e : i = j <;>
      simp [get, TreeMap.getElem?_erase, LawfulEqCmp.compare_eq_iff_eq, e,
        TreeSet.not_mem_of_isEmpty (a := x) h]
  · by_cases e : i = j <;>
      simp [get, TreeMap.getElem?_insert, LawfulEqCmp.compare_eq_iff_eq, e]

private def attach (j : Nat) (t : Index) (k : Nat) :=
  put t k ((get t k).insert j)

private def detach (j : Nat) (t : Index) (k : Nat) :=
  put t k ((get t k).erase j)

private theorem attach_spec (t : Index) (ks : List Nat) (j k x : Nat) :
    x ∈ get (ks.foldl (attach j) t) k ↔
      (x = j ∧ k ∈ ks) ∨ x ∈ get t k := by
  induction ks generalizing t with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons, ih, attach, mem_put, TreeSet.mem_insert,
        LawfulEqCmp.compare_eq_iff_eq, List.mem_cons]
    split <;> grind

private theorem detach_spec (t : Index) (ks : List Nat) (j k x : Nat) :
    x ∈ get (ks.foldl (detach j) t) k ↔
      (x ≠ j ∨ k ∉ ks) ∧ x ∈ get t k := by
  induction ks generalizing t with
  | nil => simp
  | cons i is ih =>
    rw [List.foldl_cons, ih, detach, mem_put, TreeSet.mem_erase, List.mem_cons]
    simp only [ne_eq, LawfulEqCmp.compare_eq_iff_eq]
    split <;> grind

private structure Links where
  forward : Index := {}
  reverse : Index := {}

private def Links.Coherent (s : Links) :=
  ∀ j k, j ∈ get s.reverse k ↔ k ∈ get s.forward j

private def Links.replace (s : Links) (j : Nat) (ks : Bucket) : Links :=
  let rest := (get s.forward j).toList.foldl (detach j) s.reverse
  ⟨put s.forward j ks,ks.toList.foldl (attach j) rest⟩

private theorem Links.replace_ok (s : Links) (h : s.Coherent) (j : Nat) (ks : Bucket) :
    (s.replace j ks).Coherent := by
  intro x k
  dsimp only [replace]
  rw [attach_spec, detach_spec, mem_put, TreeSet.mem_toList, TreeSet.mem_toList, h]
  split <;> grind

/-- Immutable and coherent by construction. Reusing an old value restores
    the exact dependency relation from that point in a search. -/
structure Agenda where
  private links : {s : Links // s.Coherent} := ⟨{}, by intro j k; rfl⟩

instance : Inhabited Agenda := ⟨{}⟩

namespace Agenda

def keys (a : Agenda) (job : Nat) : List Nat :=
  (get a.links.val.forward job).toList

def watchers (a : Agenda) (key : Nat) : List Nat :=
  (get a.links.val.reverse key).toList

/-- Replace all subscriptions for this job. Empty input cancels the job. -/
def watch (a : Agenda) (job : Nat) (ks : List Nat) : Agenda :=
  let fresh : Bucket := TreeSet.ofList ks
  let table := a.links.val
  let good := Links.replace_ok table a.links.property job fresh
  Agenda.mk (Subtype.mk (table.replace job fresh) good)

theorem watches (a : Agenda) (job key : Nat) :
    job ∈ a.watchers key ↔ key ∈ a.keys job := by
  simpa only [watchers, keys, TreeSet.mem_toList] using a.links.property job key

theorem watch_spec (a : Agenda) (job : Nat) (ks : List Nat) (j k : Nat) :
    k ∈ (a.watch job ks).keys j ↔ if job = j then k ∈ ks else k ∈ a.keys j := by
  simp only [keys, watch, Links.replace, TreeSet.mem_toList, mem_put, TreeSet.mem_ofList,
    List.contains_iff_mem]

theorem keys_ordered (a : Agenda) (job : Nat) : (a.keys job).Pairwise (· < ·) := by
  exact TreeSet.ordered_toList.imp fun h => Nat.compare_eq_lt.mp h

theorem watchers_ordered (a : Agenda) (key : Nat) : (a.watchers key).Pairwise (· < ·) := by
  exact TreeSet.ordered_toList.imp fun h => Nat.compare_eq_lt.mp h

private def cancel (a : Agenda) (job : Nat) := a.watch job []

private theorem cancel_spec (a : Agenda) (jobs : List Nat) (j k : Nat) :
    k ∈ (jobs.foldl cancel a).keys j ↔ j ∉ jobs ∧ k ∈ a.keys j := by
  induction jobs generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih, cancel, watch_spec, List.mem_cons]
    split <;> grind

/-- Return each affected job once, in increasing ID order. Remove it
    from all buckets before the caller resumes any job. -/
def wake (a : Agenda) (key : Nat) : List Nat × Agenda :=
  let jobs := a.watchers key
  (jobs,jobs.foldl cancel a)

theorem wake_nodup (a : Agenda) (key : Nat) : (a.wake key).1.Nodup :=
  (a.watchers_ordered key).imp fun h => Nat.ne_of_lt h

theorem wake_exact (a : Agenda) (key j : Nat) :
    j ∈ (a.wake key).1 ↔ key ∈ a.keys j :=
  a.watches j key

theorem wake_rest (a : Agenda) (key j k : Nat) :
    k ∈ (a.wake key).2.keys j ↔ key ∉ a.keys j ∧ k ∈ a.keys j := by
  rw [wake]
  exact (a.cancel_spec _ j k).trans (by rw [a.watches])

theorem wake_empty (a : Agenda) (key : Nat) :
    ((a.wake key).2.wake key).1 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro j
  rw [wake_exact, wake_rest]
  exact fun h => h.1 h.2

/-- Coalesced events: without an intervening resubscription each job
    fires once if and only if at least one of the two inputs changed. -/
theorem wake_union (a : Agenda) (x y j : Nat) :
    j ∈ (a.wake x).1 ++ ((a.wake x).2.wake y).1 ↔ x ∈ a.keys j ∨ y ∈ a.keys j := by
  rw [List.mem_append, wake_exact, wake_exact, wake_rest]
  grind

theorem wake_disjoint (a : Agenda) (x y : Nat) :
    ((a.wake x).1 ++ ((a.wake x).2.wake y).1).Nodup := by
  refine List.nodup_append.mpr ⟨a.wake_nodup x, (a.wake x).2.wake_nodup y, ?_⟩
  intro j first k second same
  subst k
  exact ((a.wake_rest x j y).mp (((a.wake x).2.wake_exact y j).mp second)).1
    ((a.wake_exact x j).mp first)

/-- Swapping the events may change notification order. The remaining
    subscriptions agree extensionally even for overlapping buckets. -/
theorem wake_commutes (a : Agenda) (x y j k : Nat) :
    k ∈ ((a.wake x).2.wake y).2.keys j ↔ k ∈ ((a.wake y).2.wake x).2.keys j := by
  simp only [wake_rest]
  grind

end Agenda
end Sinter.Jit.OpenNbe.Wake
