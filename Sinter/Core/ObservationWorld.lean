-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.Observation
import Sinter.Splice.Contract
import Sinter.Ir.Slab

/-!
A continuation can ask for a byte as it was before a callback or as it is
now. Use the splice fact's exact read footprint to decide whether to save
a copy before the callback. The actual writes may be any sequence over
a declared set of offsets. The post-state remains available in either
case, and its retained facts are valid for the next splice.
-/
set_option autoImplicit false
namespace Sinter.Core.Observation.World
open Sinter.Splice Sinter.Ir.Slab

structure Store where
  offset : Nat
  value : UInt64

/-- A callback's ordered stores use Sinter's checked slab operations.
    Invalidation conservatively includes out-of-bounds stores. -/
def run : List Store → ByteArray → ByteArray
  | [], b => b
  | w::ws, b => run ws (baWriteU64LE b w.offset w.value)

def post (layout : ArenaLayout) : List Store → Splice.FactCtx → Splice.FactCtx
  | [], ctx => ctx
  | w::ws, ctx => post layout ws (Splice.FactCtx.killRange layout ctx w.offset 8)

variable {layout : ArenaLayout} {ctx : Splice.FactCtx} {b : ByteArray} {ws : List Store}

theorem run_size (ws : List Store) (b : ByteArray) : (run ws b).size = b.size := by
  induction ws generalizing b with
  | nil => rfl
  | cons op ops ih => rw [run,ih,baWriteU64LE_size]

/-- Planning can precede the choice of stored values. -/
theorem post_offsets {vs : List Store} (same : ws.map Store.offset = vs.map Store.offset) :
    post layout ws ctx = post layout vs ctx := by
  induction ws generalizing vs ctx with
  | nil => cases vs <;> simp_all [post]
  | cons a ws ih =>
    cases vs with
    | nil => contradiction
    | cons b vs =>
      simp only [List.map_cons,List.cons.injEq] at same
      rw [post,post,same.1,ih same.2]

theorem post_holds (ws : List Store) (valid : Splice.FactCtx.holds layout ctx b) :
    Splice.FactCtx.holds layout (post layout ws ctx) (run ws b) := by
  induction ws generalizing ctx b with
  | nil => exact valid
  | cons w ws ih =>
    exact ih (Splice.FactCtx.killRange_sound (baWriteU64LE_size ..)
      (fun i => baWriteU64LE_get!_out b w.offset i w.value) valid)

/-- An offset summary can include stores on mutually exclusive paths.
    The callback may skip, reorder or repeat any of the listed writes. -/
theorem mem_post {r : SliceRef} {inv : SliceInvariant} {start : Nat}
    (resolved : r.absOffset? layout = some start) :
    (r,inv) ∈ post layout ws ctx ↔ (r,inv) ∈ ctx ∧
      ∀ off ∈ ws.map Store.offset, ∀ i, start ≤ i → i < start + inv.footprintBytes →
        i < off ∨ off + 8 ≤ i := by
  induction ws generalizing ctx with
  | nil => simp [post]
  | cons op ops ih =>
    simp only [post,ih,Splice.FactCtx.mem_killRange resolved,List.map_cons,
      List.forall_mem_cons,and_assoc]

theorem frame {r : SliceRef} {inv : SliceInvariant} {start : Nat}
    (resolved : r.absOffset? layout = some start)
    (live : (r,inv) ∈ post layout ws ctx) (i : Fin inv.footprintBytes) (b : ByteArray) :
    (r,inv) ∈ ctx ∧ (run ws b).get! (start + i.val) = b.get! (start + i.val) := by
  induction ws generalizing ctx b with
  | nil => exact ⟨live,rfl⟩
  | cons w ws ih =>
    obtain ⟨kept,eq⟩ := ih (ctx := Splice.FactCtx.killRange layout ctx w.offset 8)
      live (baWriteU64LE b w.offset w.value)
    obtain ⟨mem,outside⟩ := (Splice.FactCtx.mem_killRange resolved).mp kept
    exact ⟨mem,eq.trans (baWriteU64LE_get!_out _ _ _ _
      (outside _ (Nat.le_add_right ..) (Nat.add_lt_add_left i.isLt _)))⟩

/-- A question may address any byte read by a specific established fact.
    Slot capacity outside that footprint is deliberately excluded. -/
structure Window where
  arena : ArenaLayout
  facts : Splice.FactCtx
  ref : SliceRef
  inv : SliceInvariant
  start : Nat
  resolved : ref.absOffset? arena = some start
  present : (ref,inv) ∈ facts

namespace Window
variable (w : Window)

abbrev Input := {b : ByteArray // Splice.FactCtx.holds w.arena w.facts b}
abbrev Index := Fin w.inv.footprintBytes
abbrev Copy := Vector UInt8 w.inv.footprintBytes

theorem in_bounds (x : w.Input) (i : w.Index) : w.start + i.val < x.val.size := by
  obtain ⟨a,ha,_,valid⟩ := x.property w.ref w.inv w.present
  rw [w.resolved] at ha
  cases ha
  have bound : w.start + w.inv.footprintBytes ≤ x.val.size := by
    generalize w.inv = inv at valid ⊢
    cases inv <;> exact valid.1
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) bound

def live (ws : List Store) : Bool :=
  Splice.FactCtx.hasFact (post w.arena ws w.facts) w.ref w.inv

theorem live_read (ok : w.live ws) (x : w.Input) (i : w.Index) :
    (run ws x.val).get! (w.start + i.val) = x.val.get! (w.start + i.val) := by
  obtain ⟨⟨r,inv⟩,mem,eq⟩ := List.any_eq_true.mp ok
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  rw [eq.1,eq.2] at mem
  exact (frame w.resolved mem i x.val).2

/-- The historical copy, when needed, contains exactly the fact's bytes.
    The post-state remains available for current reads. -/
def protect (ws : List Store) (x : w.Input) : Option w.Copy :=
  if w.live ws then none
  else some (Vector.ofFn fun i => x.val.get! (w.start + i.val))

inductive Question (w : Window) where
  | prior (i : w.Index)
  | current (i : w.Index)

def answer (ws : List Store) (x : w.Input) : w.Question → UInt8
  | .prior i => x.val.get! (w.start + i.val)
  | .current i => (run ws x.val).get! (w.start + i.val)

def resume (snapshot : Option w.Copy) (now : ByteArray) : w.Question → UInt8
  | .prior i =>
    match snapshot with
    | some saved => saved[i.val]
    | none => now.get! (w.start + i.val)
  | .current i => now.get! (w.start + i.val)

theorem resume_subset {vs : List Store}
    (allowed : vs.map Store.offset ⊆ ws.map Store.offset) (x : w.Input) (q : w.Question) :
    w.resume (w.protect ws x) (run vs x.val) q = w.answer vs x q := by
  cases q with
  | current => rfl
  | prior i =>
    by_cases ok : w.live ws
    · obtain ⟨⟨r,inv⟩,mem,eq⟩ := List.any_eq_true.mp ok
      simp only [Bool.and_eq_true,beq_iff_eq] at eq
      rw [eq.1,eq.2] at mem
      obtain ⟨before,outside⟩ := (mem_post w.resolved).mp mem
      have actual : (w.ref,w.inv) ∈ post w.arena vs w.facts :=
        (mem_post w.resolved).mpr ⟨before,fun off h => outside off (allowed h)⟩
      simpa [resume,answer,protect,ok] using (frame w.resolved actual i x.val).2
    · simp [resume,answer,protect,ok]

theorem resume_ok (ws : List Store) (x : w.Input) (q : w.Question) :
    w.resume (w.protect ws x) (run ws x.val) q = w.answer ws x q :=
  w.resume_subset (List.Subset.refl _) x q

theorem resume_offsets {vs : List Store}
    (same : ws.map Store.offset = vs.map Store.offset) (x : w.Input) (q : w.Question) :
    w.resume (w.protect ws x) (run vs x.val) q = w.answer vs x q :=
  w.resume_subset (by rw [same]; exact List.Subset.refl _) x q

/-- Announce any function of the final arena. The saved representation
    pairs that arena with an optional independent historical copy. -/
def deferred {V : Type} (ws : List Store) (announce : ByteArray → V) :
    Deferred (fun x : w.Input => announce (run ws x.val)) (fun _ => w.Question)
      (w.answer ws) (Option w.Copy × ByteArray) where
  save x := (w.protect ws x,run ws x.val)
  read _ p := w.resume p.1 p.2
  correct x q := w.resume_ok ws x q

/-- Compute the snapshot at the input boundary. Execute the stores once,
    and release only the announcement before the chooser runs. -/
def plan {V : Type} {E : Omni.EffectSig} (ws : List Store) (announce : ByteArray → V) :
    Plan (E := E) (fun x : w.Input => .ret x) (w.deferred ws announce).pack where
  Input := Option w.Copy × ByteArray
  project x := (w.protect ws x,x.val)
  run p :=
    let now := World.run ws p.2
    .ret (announce now,p.1,now)
  correct _ := Answers.pure rfl

/-- A fresh nonzero witness can reestablish a killed fact. It says
    nothing about the previous contents of the window. -/
def refresh (ws : List Store) (x : w.Input) (i : w.Index) : Splice.FactCtx :=
  let next := post w.arena ws w.facts
  if w.inv == .nonZeroBytes w.inv.footprintBytes &&
      (run ws x.val).get! (w.start + i.val) != 0 then
    (w.ref,w.inv)::next
  else next

theorem refresh_holds (ws : List Store) (x : w.Input) (i : w.Index) :
    Splice.FactCtx.holds w.arena (w.refresh ws x i) (run ws x.val) := by
  have rest := post_holds ws x.property
  unfold refresh
  dsimp only
  split
  · rename_i checked
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at checked
    intro r inv mem
    rcases List.mem_cons.mp mem with same | other
    · cases same
      obtain ⟨a,ha,fit,valid⟩ := x.property w.ref w.inv w.present
      refine ⟨w.start,w.resolved,fit,?_⟩
      rw [w.resolved] at ha
      cases ha
      rw [checked.1] at valid ⊢
      exact ⟨by rw [run_size]; exact valid.1,i.val,i.isLt,checked.2⟩
    · exact rest _ _ other
  · exact rest

end Window
end Sinter.Core.Observation.World
