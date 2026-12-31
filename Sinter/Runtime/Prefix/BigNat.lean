/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Prefix.BigNatChecks

set_option autoImplicit false
namespace Sinter.Runtime
open Sinter.Ir

theorem bigNat_wf :
    BigNat.SSA.funcs.toList.all (WfFast.check runtimeFuncs.toList) = true := by
  refine checkParts _ _ 11 BigNat.arithmetic_wf ?_
  refine checkParts _ _ 2 BigNat.division_wf ?_
  rw [List.drop_drop]
  refine checkParts _ _ 11 BigNat.conversions_wf ?_
  rw [List.drop_drop]
  refine checkParts _ _ 13 BigNat.signed_wf ?_
  rw [List.drop_drop]
  exact BigNat.modular_wf

end Sinter.Runtime
