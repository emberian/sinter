-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenWake
import Sinter.Core.ObservationWorld

/-! Reuse the search wake index for facts that an already executed
observer relied on. Each key is the absolute start of an eight-byte
store in one arena, not an input ID. Keep this agenda separate from
pending binding requests. Each job watches one historical window.

The reference policy is World.post, which conservatively counts even
out-of-bounds stores and stores of the old value. Callers must provide
a complete write set for that arena, including indirect writes.
-/
set_option autoImplicit false
namespace Sinter.Jit.OpenNbe.Invalidation
open Wake Sinter.Core.Observation.World

/-- Index the store starts, rather than probing eight bytes per event. -/
def offsets (w : Window) : List Nat :=
  let start := w.start - 7
  let bytes := w.inv.footprintBytes
  if bytes = 0 then [] else List.range' start (w.start + bytes - start)

theorem hit_iff (w : Window) (off : Nat) :
    off ∈ offsets w ↔ ∃ i, w.start ≤ i ∧ i < w.start + w.inv.footprintBytes ∧
                           off ≤ i ∧ i < off + 8 := by
  simp only [offsets]
  split
  · simp only [List.not_mem_nil, false_iff]
    rintro ⟨i,h⟩
    omega
  · rw [List.mem_range']
    constructor
    · rintro ⟨k,hk,eq⟩
      exact ⟨max w.start off,by omega⟩
    · rintro ⟨i,h⟩
      exact ⟨off - (w.start - 7),by omega,by omega⟩

def watch (a : Agenda) (job : Nat) (w : Window) : Agenda :=
  a.watch job (offsets w)

def Tracks (a : Agenda) (job : Nat) (w : Window) : Prop :=
  ∀ off, off ∈ a.keys job ↔ off ∈ offsets w

theorem registered (a : Agenda) (j : Nat) (w : Window) : Tracks (watch a j w) j w := by
  intro k
  simp [watch, Agenda.watch_spec]

theorem other {a : Agenda} {j k : Nat} {w : Window} (tracked : Tracks a j w)
    (diff : j ≠ k) (v : Window) : Tracks (watch a k v) j w := by
  intro i
  simp [watch, Agenda.watch_spec, Ne.symm diff, tracked i]

private def drain (a : Agenda) (acc : List Nat) : List Store → List Nat × Agenda
  | [] => (acc.reverse,a)
  | w::ws =>
    let (ids,next) := a.wake w.offset
    drain next (ids.reverse ++ acc) ws

private theorem drain_spec (a : Agenda) (acc : List Nat) (ws : List Store) :
    drain a acc ws = (acc.reverse ++ (drain a [] ws).1, (drain a [] ws).2) := by
  induction ws generalizing a acc with
  | nil => simp [drain]
  | cons w ws ih =>
    simp only [drain,List.append_nil]
    rw [ih _ ((a.wake w.offset).1.reverse ++ acc), ih _ (a.wake w.offset).1.reverse]
    simp [List.reverse_append,List.append_assoc]

/-- Each invalidated job is detached before the next store arrives.
    A subsequent fresh observation must explicitly re-register. -/
def notify (a : Agenda) (ws : List Store) := drain a [] ws

theorem notify_cons (a : Agenda) (w : Store) (ws : List Store) :
    notify a (w :: ws) =
      let (ids,next) := a.wake w.offset
      let (later,out) := notify next ws
      (ids ++ later,out) := by
  simp only [notify,drain,List.append_nil]
  rw [drain_spec _ (a.wake w.offset).1.reverse, List.reverse_reverse]

variable {a : Agenda} {w : Window} {j : Nat}

theorem notified (a : Agenda) (j : Nat) (ws : List Store) :
    j ∈ (notify a ws).1 ↔ ∃ off ∈ ws.map Store.offset, off ∈ a.keys j := by
  induction ws generalizing a with
  | nil => simp [notify,drain]
  | cons op ws ih =>
    simp only [notify_cons, List.mem_append, ih, Agenda.wake_exact, Agenda.wake_rest,
      List.map_cons, List.mem_cons]
    grind

theorem once (a : Agenda) (ws : List Store) : (notify a ws).1.Nodup := by
  induction ws generalizing a with
  | nil => simp [notify,drain]
  | cons op ws ih =>
    rw [notify_cons]
    refine List.nodup_append.mpr ⟨a.wake_nodup _,ih _,?_⟩
    intro i first k second eq
    subst k
    obtain ⟨off,_,mem⟩ := (notified _ i ws).mp second
    exact ((a.wake_rest _ i off).mp mem).1 ((a.wake_exact _ i).mp first)

theorem live_iff (t : Tracks a j w) (ws : List Store) :
    w.live ws = true ↔ j ∉ (notify a ws).1 := by
  have live : w.live ws = true ↔ (w.ref,w.inv) ∈ post w.arena ws w.facts := by
    simp [Window.live,Sinter.Splice.FactCtx.hasFact,List.any_eq_true]
  rw [live, mem_post w.resolved,notified]
  constructor
  · rintro ⟨_,frame⟩ ⟨off,mem,key⟩
    obtain ⟨i,lo,hi,o,p⟩ := (hit_iff w off).mp ((t off).mp key)
    have outside := frame off mem i lo hi
    omega
  · intro ok
    refine ⟨w.present,?_⟩
    intro off mem i lo hi
    by_cases left : i < off
    · exact .inl left
    right
    apply Nat.le_of_not_gt
    intro inside
    exact ok ⟨off,mem,(t off).mpr ((hit_iff w off).mpr ⟨i,lo,hi,Nat.le_of_not_gt left,inside⟩)⟩

/-- One answer can depend on several facts, including aliases. All
    windows must refer to the same physical address space. -/
def watchAll (a : Agenda) (job : Nat) (windows : List Window) : Agenda :=
  a.watch job (windows.flatMap offsets)

theorem all_live_iff (a : Agenda) (j : Nat) (windows : List Window) (ws : List Store) :
    (∀ v ∈ windows, v.live ws = true) ↔ j ∉ (notify (watchAll a j windows) ws).1 := by
  have single (v : Window) : v.live ws = true ↔
      ¬ ∃ off ∈ ws.map Store.offset, off ∈ offsets v := by
    rw [live_iff (registered a j v) ws, notified]
    simp only [watch, Agenda.watch_spec, ↓reduceIte]
  simp only [single, notified, watchAll, Agenda.watch_spec, ↓reduceIte, List.mem_flatMap]
  grind

/-- A callback can be delivered as bursts. An overlap in the first
    burst prevents duplicate notifications in the second. -/
theorem notify_append (a : Agenda) (xs ys : List Store) :
    notify a (xs ++ ys) =
      let (now,next) := notify a xs
      let (later,out) := notify next ys
      (now ++ later,out) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,notify_cons,ih,List.append_assoc]

theorem kept (t : Tracks a j w) (ws : List Store) (ok : j ∉ (notify a ws).1) :
    Tracks (notify a ws).2 j w := by
  induction ws generalizing a with
  | nil => exact t
  | cons op ws ih =>
    rw [notify_cons,List.mem_append,not_or] at ok
    rw [notify_cons]
    apply ih _ ok.2
    intro off
    have safe : op.offset ∉ a.keys j := fun mem => ok.1 ((a.wake_exact _ j).mpr mem)
    rw [Agenda.wake_rest, and_iff_right safe, t off]

def snapshot (w : Window) (x : w.Input) (j : Nat) (ids : List Nat) : Option w.Copy :=
  if j ∈ ids then some (Vector.ofFn fun i => x.val.get! (w.start + i.val)) else none

theorem same_snapshot (t : Tracks a j w) (ws : List Store) (x : w.Input) :
    snapshot w x j (notify a ws).1 = w.protect ws x := by
  unfold snapshot Window.protect
  by_cases bad : j ∈ (notify a ws).1
  · have dead : ¬w.live ws := fun live => (live_iff t ws).mp live bad
    rw [ite_eq_left bad,ite_eq_right dead]
  · rw [ite_eq_right bad, ite_eq_left ((live_iff t ws).mpr bad)]

/-- Plan before the callback. The callback may skip, reorder and repeat
    the declared stores. A fresh fact cannot replace a historical byte. -/
theorem resume (t : Tracks a j w) {ws vs : List Store}
    (within : vs.map Store.offset ⊆ ws.map Store.offset) (x : w.Input) (q : w.Question) :
    w.resume (snapshot w x j (notify a ws).1) (run vs x.val) q = w.answer vs x q := by
  rw [same_snapshot t]
  exact w.resume_subset within x q

end Sinter.Jit.OpenNbe.Invalidation
