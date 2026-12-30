/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Elab.Tactic.Basic
import Sinter.Runtime.Allocator
import Sinter.Ir.WfFast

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

set_option maxRecDepth 131072
set_option maxHeartbeats 6400000

theorem allocatorRuntime_wf (tail : List SinterFunc) :
    allocatorRuntime.toList.all (WfFast.check (allocatorRuntime.toList ++ tail)) = true := by
  witness_refl

private theorem bigNat_wf (tail : List SinterFunc) :
    BigNat.SSA.funcs.toList.all (WfFast.check (runtimeFuncs.toList ++ tail)) = true := by
  witness_refl

private theorem packed_wf (tail : List SinterFunc) :
    Packed.funcs.toList.all (WfFast.check (runtimeFuncs.toList ++ tail)) = true := by
  witness_refl

theorem runtimeFuncs_wf (tail : List SinterFunc) :
    runtimeFuncs.toList.all (WfFast.check (runtimeFuncs.toList ++ tail)) = true := by
  have eq : runtimeFuncs.toList =
      allocatorRuntime.toList ++ BigNat.SSA.funcs.toList ++ Packed.funcs.toList := by
    simp only [runtimeFuncs, Array.toList_append]
  have head : allocatorRuntime.toList.all (WfFast.check (runtimeFuncs.toList ++ tail)) = true := by
    rw [eq, List.append_assoc, List.append_assoc]
    exact allocatorRuntime_wf _
  conv => lhs; arg 1; rw [eq]
  rw [List.all_append, List.all_append, head, bigNat_wf, packed_wf]
  rfl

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
  conv => lhs; arg 2; arg 1; rw [← decomp]
  rw [List.all_append, e, Bool.true_and]

end Sinter.Runtime
