/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Prefix.Parts

set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Runtime
open Sinter.Ir

set_option maxRecDepth 131072
set_option maxHeartbeats 6400000

theorem bigNat_wf :
    BigNat.SSA.funcs.toList.all (WfFast.check runtimeFuncs.toList) = true := by
  iterate 45
    refine checkParts _ _ 1 (by as_aux_lemma => decide +kernel) ?_
  decide +kernel

end Sinter.Runtime
