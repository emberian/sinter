/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Elab.Tactic.Basic
import Sinter.Runtime.FixedPrefix

/-! Certify the fixed runtime once, abstracting over the suffix of user
    functions. The kernel must resolve every runtime call without inspecting
    that suffix. A call past the end of the prefix breaks the proof. -/
set_option autoImplicit false
set_option Elab.async false

namespace Sinter.Runtime
open Sinter.Ir

/-- Leave conversion of large closed values to the kernel. -/
elab "witness_refl" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some (_, _, rhs) := (← Lean.instantiateMVars (← g.getType)).consumeMData.eq?
    | throwError "expected an equality"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  return []

def checkSuffix (n : Nat) (m : SinterModule) : Bool :=
  m.entryFunc.toNat < m.funcs.size && (m.funcs.toList.drop n).all (WfFast.check m.funcs.toList)

theorem checkSuffix_eq (rt : Array SinterFunc)
    (ok : ∀ tail, rt.toList.all (WfFast.check (rt.toList ++ tail)) = true)
    (m : SinterModule) (h : m.funcs.toList.take rt.size = rt.toList) :
    checkModuleWfFast m = checkSuffix rt.size m := by
  have decomp : rt.toList ++ m.funcs.toList.drop rt.size = m.funcs.toList := by
    conv => lhs; arg 1; rw [← h]
    exact List.take_append_drop _ _
  have e := ok (m.funcs.toList.drop rt.size)
  rw [decomp] at e
  unfold checkModuleWfFast checkSuffix
  rw [WfFast.checkArray_eq, ← WfFast.check_eq]
  conv => lhs; arg 2; arg 1; rw [← decomp]
  rw [List.all_append, e, Bool.true_and]

/-- Prove static validity independently of the execution trace. A large
    generated dispatcher can also release the kernel's liveness cache
    before it checks the block typing and dominance equations. -/
theorem checkNext (fs mods : List SinterFunc)
    (present : (WfFast.slices (fs.headD default) (fs.headD default).decodeAllSlots).isSome = true)
    (ok : WfFast.checkSlices mods (fs.headD default) true (some
      ((WfFast.slices (fs.headD default) (fs.headD default).decodeAllSlots).getD #[])) = true)
    (tail : fs.tail.all (WfFast.check mods) = true) :
    fs.all (WfFast.check mods) = true := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    simp only [List.headD_cons, List.tail_cons] at *
    rw [List.all_cons, tail, Bool.and_true, WfFast.check]
    cases h : WfFast.slices f f.decodeAllSlots with
    | none => simp [h] at present
    | some ss => simpa only [h, Option.getD_some] using ok

macro "check_next_proc" : tactic =>
  `(tactic| (
    refine Sinter.Runtime.checkNext _ _ (by as_aux_lemma => decide +kernel) ?_ ?_
    · simp only [WfFast.checkSlices, WfFast.checkSlicesAt, Bool.and_eq_true]
      refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩ <;> as_aux_lemma => decide +kernel))

end Sinter.Runtime
