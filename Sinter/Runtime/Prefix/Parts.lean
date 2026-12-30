/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Allocator
import Sinter.Ir.WfFast

set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Runtime
open Sinter.Ir

/-- Check disjoint ranges against one call table. Splitting the proof
    bounds kernel conversion without changing the executable check. -/
theorem checkParts (xs : List SinterFunc) (p : SinterFunc → Bool) (k : Nat)
    (a : (xs.take k).all p = true) (b : (xs.drop k).all p = true) : xs.all p = true := by
  conv => lhs; arg 1; rw [← List.take_append_drop k xs]
  rw [List.all_append, a, b]
  rfl

-- A successful call already names an element of the original table.
-- The only instruction whose check reads that table is the call.
set_option maxHeartbeats 2400000 in

private theorem extendOps (a b : Array SinterFunc) (f : SinterFunc) (ss : List SinterSlot)
    (k : VReg) (ds : List VReg) (gs : List GuardFact) (out : VReg × List VReg × List GuardFact)
    (h : checkBlockOps a f ss k ds gs = some out) :
    checkBlockOps (a ++ b) f ss k ds gs = some out := by
  induction ss generalizing k ds gs with
  | nil => exact h
  | cons s ss ih =>
    cases s <;> simp only [checkBlockOps,SinterSlot.isTerminator,Bool.false_eq_true,↓reduceIte,
      bind,Option.bind] at h ⊢
    case' call _ _ _ c _ _ _ =>
      by_cases hi : c.toNat < a.size
      case' pos =>
        have hj : c.toNat < (a ++ b).size := by simp; omega
        simp only [hi,hj,↓reduceDIte,Array.getElem_append_left hi] at h ⊢
      case neg => simp [hi] at h
    all_goals
      repeat' first
        | exact h
        | contradiction
        | exact ih _ _ _ h
        | (split at h <;> (try simp only [*,Bool.false_eq_true,↓reduceIte,↓reduceDIte] at *))

private theorem extendBlock (a b : Array SinterFunc) (f : SinterFunc)
    (i : Nat) (blk : SinterBlock) (ss : List SinterSlot) (ds : List VReg)
    (h : checkBlockWfSlice a f i blk ss ds = true) :
    checkBlockWfSlice (a ++ b) f i blk ss ds = true := by
  unfold checkBlockWfSlice at *
  repeat' first
    | contradiction
    | exact h
    | (split at h <;> (try simp only [*,Bool.false_eq_true,↓reduceIte] at *))
  all_goals
    have op := extendOps a b f
    have upd : ∀ k ds gs out, checkBlockOps a f (ss.take (ss.length-1)) k ds gs = some out →
        checkBlockOps (a ++ b) f (ss.take (ss.length-1)) k ds gs = some out := op _
    have hit := upd _ _ _ _ (by assumption)
    rw [hit] <;> first
      | exact h
      | (rename_i hi _ _ _
         have le : a.size ≤ (a ++ b).size := by simp
         simpa only [dite_eq_left (Nat.lt_of_lt_of_le hi le),Array.getElem_append_left hi] using h)

theorem extendPrefix (a : Array SinterFunc) (tail : List SinterFunc)
    (ok : a.toList.all (WfFast.check a.toList) = true) :
    a.toList.all (WfFast.check (a.toList ++ tail)) = true := by
  rw [WfFast.check_eq] at ok
  rw [show a.toList ++ tail = (a ++ tail.toArray).toList by simp,WfFast.check_eq]
  apply List.all_eq_true.mpr
  intro f hf
  have h := List.all_eq_true.mp ok f hf
  unfold checkFuncWf checkFuncSlices at h ⊢
  cases e : f.blockSlices with
  | none => simp [e] at h
  | some ss =>
    cases d : computeDomDefsFromSlices f ss with
    | none => simp [e,d] at h
    | some ins =>
      simp only [e,d,Bool.and_eq_true,List.all_eq_true] at h ⊢
      exact ⟨h.1,h.2.1,fun i hi => extendBlock _ _ _ _ _ _ _ (h.2.2 i hi)⟩
end Sinter.Runtime
