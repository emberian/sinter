/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.UpfrontLower
import Sinter.Cert.NativeIsaSim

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

theorem fragment (p : Kernel) (h : p ≠ .mux) : checkIsaSimFragment p.ssa = true := by
  cases p <;> first | contradiction | decide +kernel

#trjitt_verify_axioms emitVerifiedX64_sound
#trjitt_verify_axioms emitVerifiedArm64_sound
#trjitt_verify_axioms fragment
end Sinter.Perceus.Upfront.Kernel
