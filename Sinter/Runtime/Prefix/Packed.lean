/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Prefix.Parts

set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Runtime
open Sinter.Ir

set_option maxRecDepth 131072
set_option maxHeartbeats 6400000

theorem packed_wf :
    Packed.funcs.toList.all (WfFast.check runtimeFuncs.toList) = true := by
  -- Reduce the exact ordered rows without evaluating a hash table in the kernel.
  delta WfFast.check WfFast.checkSlices Liveness.valid Liveness.inputs
  rw [show Liveness.solveLive = Liveness.solveList from funext fun b => funext fun n => funext fun s =>
    Liveness.solveLive_eq b n s]
  iterate 19
    refine checkParts _ _ 1 (by as_aux_lemma => decide +kernel) ?_
  decide +kernel

end Sinter.Runtime
