/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf

/-! Lowering builds the user table in reverse order, then appends an
optional release worker and a variable number of dynamic dispatchers.
The sentinel for a table too large for the ABI is explicit. -/
set_option autoImplicit false
namespace Sinter.Perceus.AnfSsa
open Sinter.Ir LowerM

def TableLayout (p : AnfModule) (rt : Array SinterFunc) (m : SinterModule) :=
  (m.funcs = #[] ∧ m.entryFunc = noReg) ∨
    (m.funcs.toList.take rt.size = rt.toList ∧
      rt.size + p.funcs.length ≤ m.funcs.size ∧ m.funcs.size ≤ 65535 ∧
      (p.entryFunc < p.funcs.length →
       m.entryFunc.toNat = rt.size + p.entryFunc ∧ m.entryFunc.toNat < m.funcs.size))

private theorem finish_table (p : AnfModule) (rt users extra : Array SinterFunc)
    (size : p.funcs.length ≤ users.size) :
    TableLayout p rt (if rt.size + users.size + extra.size > 65535 then
      {funcs := #[],entryFunc := noReg} else
      {funcs := rt ++ users ++ extra,entryFunc := (rt.size + p.entryFunc).toUInt16}) := by
  split
  · exact .inl ⟨rfl,rfl⟩
  right
  simp only [Array.toList_append,Array.size_append,List.append_assoc]
  refine ⟨by rw [List.take_append_of_le_length (by simp),List.take_of_length_le (by simp)],
    by omega,by omega,fun h => ?_⟩
  rw [Nat.toUInt16_eq,UInt16.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl,by omega⟩

private theorem rev_size {α β : Type} (xs : List α) (step : β × List SinterFunc × ClosedTable →
    α → β × List SinterFunc × ClosedTable)
    (len : ∀ s a, (step s a).2.1.length = s.2.1.length + 1)
    (s : β × List SinterFunc × ClosedTable) :
    (xs.foldl step s).2.1.length = s.2.1.length + xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,len,List.length_cons]; omega

private theorem push_size {α β : Type} (xs : List α) (step : β × Array SinterFunc → α → β × Array SinterFunc)
    (len : ∀ s a, (step s a).2.size = s.2.size + 1) (s : β × Array SinterFunc) :
    (xs.foldl step s).2.size = s.2.size + xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,ih,len,List.length_cons]; omega

private theorem finalize {σ : Type} (p : AnfModule) (rt : Array SinterFunc)
    (pair : σ × Array SinterFunc) (share : Bool) (release : SinterFunc)
    (extra : Array SinterFunc) (sz : pair.2.size = p.funcs.length) :
    TableLayout p rt (let (state,fs) := pair
      let users := if !share then fs else fs.push release
      if rt.size + users.size + extra.size > 65535 then
        ((state, {funcs := #[],entryFunc := noReg}) : σ × SinterModule)
      else (state,{funcs := rt ++ users ++ extra,entryFunc := (rt.size + p.entryFunc).toUInt16})).2 := by
  obtain ⟨s,fs⟩ := pair
  let users := if !share then fs else fs.push release
  have h := finish_table p rt users extra (by cases share <;> simp_all [users])
  dsimp only
  rw [apply_ite Prod.snd]
  exact h

private theorem choose_size {σ : Type} (cond : Prop) [Decidable cond]
    (yes no : σ × Array SinterFunc) (n : Nat)
    (hy : yes.2.size = n) (hn : no.2.size = n) :
    (if cond then yes else no).2.size = n := by split <;> assumption

set_option maxHeartbeats 900000 in
theorem table_layout {σ : Type} (s : σ)
    (step : σ → CallTable → LowerContext → AnfFunDecl → σ × SinterFunc × ClosedTable)
    (p : AnfModule) (rt : Array SinterFunc) (fuel : Nat) (fuse : PrefixLowering)
    (bare : σ → LoopOrigins → σ) :
    TableLayout p rt (lowerModuleWith s step p rt fuel fuse bare).2 := by
  unfold lowerModuleWith
  apply finalize
  apply choose_size (rt.size ≥ 7)
  · simp only [List.size_toArray,List.length_reverse]
    rw [rev_size _ _ (by rintro ⟨_,_,_⟩ ⟨_,_⟩; rfl)]
    simp
  · rw [push_size _ _ (by rintro ⟨_,_⟩ ⟨_,_⟩; simp)]
    simp

end Sinter.Perceus.AnfSsa
