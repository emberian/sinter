/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.AnfSsaUniversalSim

set_option autoImplicit false
namespace Sinter.Perceus.AnfSsa
open Sinter.Ir Sinter.Ir.Slab Production

private def roots := smallHeap (packSplitObjHdr 2 1 1 0) (tagScalar 42) (packSplitObjHdr 2 2 0 0)

private def released (expected : UInt32) : Option StepOutcome → Bool
  | some (.returned w views _) =>
    let bytes := views[0]!.bytes
    w == tagScalar 42 && baReadU64LE bytes 128 == packSplitObjHdr 1 1 1 0 &&
      baReadU64LE bytes 136 == tagScalar 42 &&
      baReadU64LE bytes 144 == packSplitObjHdr expected 2 0 0
  | _ => false

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 65536 in
/-- #tooth. The caller retains one reference to each input. The old
arm leaves the second count at two. Dropping the field instead of the
outer register would skip the decrement because the field is immediate. -/
theorem tooth_shadow_register :
    released 2 (evalModule 180 (Tmc.lower shadowBefore Sinter.Runtime.coreRuntimeFuncs)
      [128,144] roots) = true ∧
    released 1 (evalModule 180 (Tmc.lower (perceusCompileModule shadow) Sinter.Runtime.coreRuntimeFuncs)
      [128,144] roots) = true := by
  rw [evalModule_eq_indexed]
  constructor <;> as_aux_lemma => decide +kernel

end Sinter.Perceus.AnfSsa
