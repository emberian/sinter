-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationWorld

set_option autoImplicit false
namespace Sinter.Core.Observation.World.Test
open Sinter.Splice Sinter.Core.Omni

private def arena : ArenaLayout := ⟨0,16,#[⟨0,"buffer",0,16,8⟩]⟩
private def ref : SliceRef := ⟨0,0,16⟩
private def w : Window :=
  ⟨arena,[(ref,.nonZeroBytes 2)],ref,.nonZeroBytes 2,0,rfl,by simp⟩

private def bytes (a : UInt8) : ByteArray :=
  ⟨#[7,a,0,0,0,0,0,0,0,0,0,0,0,0,0,0]⟩

private def input (a : UInt8) : w.Input := by
  refine ⟨bytes a,?_⟩
  intro r inv mem
  change (r,inv) ∈ [(ref,SliceInvariant.nonZeroBytes 2)] at mem
  simp only [List.mem_singleton,Prod.mk.injEq] at mem
  obtain ⟨rfl,rfl⟩ := mem
  exact ⟨0,rfl,by decide,by change 0 + 2 ≤ 16; decide,0,by decide,
    by change (7 : UInt8) ≠ 0; decide⟩

private def second : w.Index := ⟨1,by decide⟩
private def nearby : List Store := [⟨2,42⟩,⟨8,11⟩]
private def overwrite : List Store := [⟨1,9⟩,⟨2,42⟩]

-- An eight-byte store at offset two is inside the slot but beyond the
-- read footprint. Starting one byte earlier changes the required storage.
theorem boundary :
    checkArenaLayout arena = true ∧
    w.protect nearby (input 1) = none ∧
    (w.protect overwrite (input 1)).isSome = true ∧
    post arena overwrite w.facts = [] ∧
    w.refresh overwrite (input 1) second = w.facts ∧
    w.refresh [⟨0,0⟩] (input 1) second = [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- The values can be chosen after planning. This callback skips the
-- store at offset two and repeats the other one with different values.
theorem delayed_values (u v : UInt64) (x : w.Input) (q : w.Question) :
    let actual : List Store := [⟨8,u⟩,⟨8,v⟩]
    w.resume (w.protect nearby x) (run actual x.val) q = w.answer actual x q := by
  apply w.resume_subset
  intro addr mem
  simp only [List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl <;> simp [nearby]

theorem refreshed :
    Splice.FactCtx.holds arena w.facts (run overwrite (input 1).val) :=
  w.refresh_holds overwrite (input 1) second

-- Even the entire final arena plus refreshed evidence cannot tell which
-- byte occupied the overwritten location before the callback.
private def finalView (x : w.Input) :=
  (run overwrite x.val,w.refresh overwrite x second)

private theorem collapse : finalView (input 1) = finalView (input 2) := by
  have same : (bytes 1).set! 1 9 = (bytes 2).set! 1 9 := rfl
  have arenaEq : run overwrite (input 1).val = run overwrite (input 2).val := by
    apply congrArg (run [⟨2,42⟩])
    change Ir.Slab.baWriteU64LE (bytes 1) 1 9 = Ir.Slab.baWriteU64LE (bytes 2) 1 9
    unfold Ir.Slab.baWriteU64LE
    simp only [show 1 + 8 ≤ (bytes 1).size by decide,
      show 1 + 8 ≤ (bytes 2).size by decide,↓reduceIte]
    rw [show (9 : UInt64).toUInt8 = 9 from rfl, same]
  unfold finalView Window.refresh
  rw [arenaEq]

theorem no_historical_decoder :
    ¬ ∃ read : ByteArray × Splice.FactCtx → UInt8,
      ∀ x : w.Input, read (finalView x) = w.answer overwrite x (.prior second) :=
  cannot_decode (f := finalView) (want := fun x => w.answer overwrite x (.prior second))
    (x := input 1) (y := input 2) collapse (by change (1 : UInt8) ≠ 2; decide)

private def announce (b : ByteArray) := b.get! 1
private def choose (v : UInt8) : OmniTree SyscallE w.Question :=
  .vis v.toUInt64 fun reply =>
    if reply == 0 then .ret (.prior second) else .ret (.current second)

private def service :=
  (w.deferred overwrite announce).serve (w.plan overwrite announce) choose
    (fun _ _ a => .ret a)

-- Announce the current byte. The caller then chooses between a historical
-- and current read. The same retained packet must support both replies.
theorem adaptive :
    service.run (service.project (input 1)) =
      .vis 9 (fun reply => if reply == 0 then .ret 1 else .ret 9) := by
  apply congrArg (OmniTree.vis (E := SyscallE) (R := UInt8) 9)
  funext reply
  by_cases h : reply == 0 <;>
    simp only [service,Deferred.serve,Plan.through,Window.plan,OmniTree.bind,
      choose,h,↓reduceIte] <;> rfl

end Sinter.Core.Observation.World.Test
