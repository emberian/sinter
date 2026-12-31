/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Prefix.Parts

set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Runtime
open Sinter.Ir

set_option maxRecDepth 131072
set_option maxHeartbeats 6400000

private theorem allocatorRuntime_closed :
    allocatorRuntime.toList.all (WfFast.check allocatorRuntime.toList) = true := by
  iterate 35
    refine checkParts _ _ 1 (by as_aux_lemma => decide +kernel) ?_
  decide +kernel

theorem allocatorRuntime_wf (tail : List SinterFunc) :
    allocatorRuntime.toList.all (WfFast.check (allocatorRuntime.toList ++ tail)) = true :=
  extendPrefix _ _ allocatorRuntime_closed

end Sinter.Runtime
