/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.UpfrontLower
import Sinter.Cert.MultiBlockIsaRefinement

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Sinter.Perceus.Upfront.Kernel
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional

theorem supportsX64 (p : Kernel) : X64.supportedModule p.ssa = true := by
  cases p <;> decide +kernel

theorem supportsArm64 (p : Kernel) : Arm64.supportedModule p.ssa = true := by
  cases p <;> decide +kernel

def emitVerifiedX64 (p : Kernel) := X64.emitSupported p.ssa p.wf p.supportsX64
def emitVerifiedArm64 (p : Kernel) := Arm64.emitSupported p.ssa p.wf p.supportsArm64

theorem emitVerifiedX64_sound (p : Kernel) :
    let (code,w) := p.emitVerifiedX64
    checkNativeModuleX64 p.ssa code w = true ∧ w.funcs[0]!.entryOff = 0 ∧
    0 < code.size ∧ code.size ≤ 4096 := by
  cases p <;> decide +kernel

theorem emitVerifiedArm64_sound (p : Kernel) :
    let (code,w) := p.emitVerifiedArm64
    checkNativeModuleArm64 p.ssa code w = true ∧ w.funcs[0]!.entryOff = 0 ∧
    0 < code.size ∧ code.size ≤ 4096 ∧
    Arm64.frameBytes w.funcs[0]!.alloc.numSpills w.funcs[0]!.alloc.numSpill128 ≤ 4080 := by
  cases p <;> decide +kernel

def xGraph (p : Kernel) :=
  (AutoGraph.buildGraphX64 p.ssa p.emitVerifiedX64.2).getD ⟨[],[],[]⟩

def aGraph (p : Kernel) :=
  (AutoGraph.buildGraphArm64 p.ssa p.emitVerifiedArm64.2).getD ⟨[],[],[]⟩

/-- The checked finite graph covers both arms of every conditional.
    Graph construction and checking are paid once at proof time. -/
theorem xFragment (p : Kernel) :
    checkGraph xIsa p.xGraph p.ssa (layoutX64 p.ssa p.emitVerifiedX64.2) = true := by
  cases p <;> decide +kernel

theorem aFragment (p : Kernel) :
    checkGraph aIsa p.aGraph p.ssa (layoutArm64 p.ssa p.emitVerifiedArm64.2) = true := by
  cases p <;> decide +kernel

#trjitt_verify_axioms emitVerifiedX64_sound
#trjitt_verify_axioms emitVerifiedArm64_sound
#trjitt_verify_axioms xFragment
#trjitt_verify_axioms aFragment
end Sinter.Perceus.Upfront.Kernel
