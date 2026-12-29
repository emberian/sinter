/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Allocator

set_option autoImplicit false
namespace Sinter.Runtime

private def view (s : SlabModel) (a : Nat) :=
  (findBlock? a s.blocks).map SlabBlock.kind

private theorem update (bs : List SlabBlock) (a b : Nat) (k : BlockKind) :
    (findBlock? a (setBlockKind b k bs)).map SlabBlock.kind =
      (findBlock? a bs).map (fun x => if a = b then k else x.kind) := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    by_cases ha : x.addr = a <;> by_cases hb : x.addr = b
    · subst a b
      simp [findBlock?, setBlockKind]
    · subst a
      simp [findBlock?, setBlockKind, hb]
    · subst b
      simp [findBlock?, setBlockKind, ha, Ne.symm ha]
    · simp [findBlock?, setBlockKind, ha, hb, ih]

private theorem drop_other (s : SlabModel) (a b : Nat) (ne : a ≠ b) :
    view (dropLazySpec s b) a = view s a := by
  unfold dropLazySpec
  split <;> try rfl
  split <;> try rfl
  split <;> try rfl
  split
  · simp [view, update, ne]
  split <;> simp [view, update, ne]

private theorem drop_fields (a aliases : Nat) (tag : UInt16) (payload xs : List Nat)
    (aligned : 128 ≤ a ∧ a % 2 = 0) (s : SlabModel)
    (live : view s a = some (.live (aliases + 1 + xs.count a) tag payload)) :
    view (xs.foldl dropLazySpec s) a = some (.live (aliases + 1) tag payload) := by
  induction xs generalizing s with
  | nil => simpa using live
  | cons x xs ih =>
    rw [List.foldl_cons]
    apply ih
    by_cases he : x = a
    · subst x
      simp only [List.count_cons_self, view] at live
      cases hf : findBlock? a s.blocks with
      | none => simp [hf] at live
      | some blk =>
        simp only [hf, Option.map_some, Option.some.injEq] at live
        have ge : 0 < aliases + 1 + xs.count a := by omega
        simp [view, dropLazySpec, Nat.not_lt.mpr aligned.1, aligned.2, hf, live, ge, update,
          ← Nat.add_assoc]
    · rw [drop_other s a x (Ne.symm he)]
      simpa [List.count_cons, he, Ne.symm he] using live

private theorem free_other (s : SlabModel) (a b : Nat) (ne : a ≠ b) :
    view (freeShellSpec s b) a = view s a := by
  unfold freeShellSpec
  split <;> try rfl
  split <;> try rfl
  split <;> simp [view, update, ne]

/-- Count references in the actual sequence of popped parents, including
    repeated fields and newly queued children. Reject a live target on the
    worklist, or a popped parent which was not dead. -/
def releasedRefs (a : Nat) : Nat → SlabModel → Option Nat
  | 0, _ => some 0
  | k+1, s => do
    let p :: _ := s.worklist | return 0
    if p == a then none else pure ()
    let some (.queuedDrop _ xs) := view s p | none
    let next ← drainDropsStepSpec s
    return (← releasedRefs a k next) + xs.count a

/-- Every live alias retains the original payload. In particular the
    caller becomes unique exactly when there are no other live references
    or unreleased edges left. The hypothesis counts those as aliases. -/
theorem drain_preserves_aliases (a budget aliases n : Nat) (s : SlabModel)
    (tag : UInt16) (payload : List Nat) (aligned : 128 ≤ a ∧ a % 2 = 0)
    (refs : releasedRefs a budget s = some n)
    (live : view s a = some (.live (aliases + 1 + n) tag payload)) :
    view (drainDropsSpec budget s).2 a = some (.live (aliases + 1) tag payload) := by
  induction budget generalizing s n with
  | zero =>
    simp [releasedRefs] at refs
    subst n
    exact live
  | succ k ih =>
    cases hw : s.worklist with
    | nil =>
      simp [releasedRefs, hw] at refs
      subst n
      simpa [drainDropsSpec, drainDropsStepSpec, hw] using live
    | cons p ps =>
      by_cases h : p = a
      · simp [releasedRefs, hw, h] at refs
      cases hp : findBlock? p s.blocks with
      | none => simp [releasedRefs, hw, view, hp, h] at refs
      | some b =>
        cases hk : b.kind with
        | queuedDrop t xs =>
          let next := freeShellSpec (xs.foldl dropLazySpec {s with worklist := ps}) p
          let post := { next with dropSteps := next.dropSteps + 1 }
          have step : drainDropsStepSpec s = some post := by
            simp [drainDropsStepSpec, hw, hp, SlabBlock.childrenOf, hk, post, next]
          cases hr : releasedRefs a k post with
          | none => simp [releasedRefs, hw, view, hp, hk, h, step, hr] at refs
          | some m =>
            simp [releasedRefs, hw, view, hp, hk, h, step, hr] at refs
            subst n
            rw [drainDropsSpec, step]
            apply ih m post hr
            change view next a = _
            rw [free_other _ a p (Ne.symm h)]
            rw [Nat.add_assoc] at live
            have eq : aliases + (1 + (m + xs.count a)) = (aliases + m) + 1 + xs.count a := by omega
            rw [eq] at live
            rw [show aliases + 1 + m = aliases + m + 1 by omega]
            exact drop_fields a (aliases + m) tag payload xs aligned _ live
        | _ => simp [releasedRefs, hw, view, hp, hk, h] at refs

#trjitt_verify_axioms drain_preserves_aliases

private def sample (aliases : Nat) : SlabModel :=
  { bumpPtr := 184, worklist := [152], blocks :=
      [⟨152, 3, .queuedDrop 0 [128, 3, 128]⟩, ⟨128, 2, .live (aliases+3) 4 [9, 11]⟩] }

theorem drain_reset_witness :
    let s := sample 0
    checkSlabDisjoint s = true ∧ releasedRefs 128 64 s = some 2 ∧
    view (drainDropsSpec 64 s).2 128 = some (.live 1 4 [9,11]) ∧
    (resetSpec (drainDropsSpec 64 s).2 128).2 = some 128 := by decide +kernel

/-- #tooth. A missed drain loses reuse. A second live owner must still
    force a miss and keep both fields after the caller releases its share. -/
theorem tooth_drain_reset :
    let s := sample 1
    let after := resetSpec (drainDropsSpec 64 s).2 128
    checkSlabDisjoint s = true ∧ releasedRefs 128 64 s = some 2 ∧
    (resetSpec (sample 0) 128).2 = none ∧ after.2 = none ∧
    view after.1 128 = some (.live 1 4 [9,11]) ∧
    releasedRefs 128 1 {s with worklist := [128]} = none := by decide +kernel

#trjitt_verify_axioms drain_reset_witness
#trjitt_verify_axioms tooth_drain_reset
end Sinter.Runtime
