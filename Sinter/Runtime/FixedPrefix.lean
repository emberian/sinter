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

/- Close over the concrete prefix at kernel checking time. No tactic
    elaborator or runtime verifier is needed in the host compiler. -/
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 131072 in
theorem fixedPrefix :
    runtimeFuncs.toList.all (WfFast.check runtimeFuncs.toList) = true := by
  iterate 96
    refine checkParts _ _ 1 (by as_aux_lemma => decide +kernel) ?_
  decide +kernel

end Sinter.Runtime
