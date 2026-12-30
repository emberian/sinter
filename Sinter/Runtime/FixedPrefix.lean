/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Prefix.Allocator
import Sinter.Runtime.Prefix.BigNat
import Sinter.Runtime.Prefix.Packed

/-! Check each component once. A successful lookup remains valid under
extension, so the same proofs apply to any user suffix. -/
set_option autoImplicit false
namespace Sinter.Runtime
open Sinter.Ir

theorem fixedPrefix :
    runtimeFuncs.toList.all (WfFast.check runtimeFuncs.toList) = true := by
  have eq : runtimeFuncs.toList =
      allocatorRuntime.toList ++ BigNat.SSA.funcs.toList ++ Packed.funcs.toList := by
    simp only [runtimeFuncs, Array.toList_append]
  have head : allocatorRuntime.toList.all (WfFast.check runtimeFuncs.toList) = true := by
    rw [eq, List.append_assoc]
    exact allocatorRuntime_wf _
  conv => lhs; arg 1; rw [eq]
  rw [List.all_append, List.all_append, head, bigNat_wf, packed_wf]
  rfl

theorem runtimeFuncs_wf (tail : List SinterFunc) :
    runtimeFuncs.toList.all (WfFast.check (runtimeFuncs.toList ++ tail)) = true :=
  extendPrefix _ _ fixedPrefix

end Sinter.Runtime
