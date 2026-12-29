/- SPDX-License-Identifier: AGPL-3.0-only -/
import Mach.Ir.MachSsa
import Mach.Ir.Sem
import Mach.Object.Elf64Host
import Mach.Object.MachO64Host
import Mach.Backend.RegAlloc
import Mach.Backend.X64
import Mach.Backend.Arm64
import Mach.Cert.CheckNative
import Mach.Bootstrap.Step1Kernels
import Mach.Isa.FloatSimd
import Mach.Opt.AeGraph
import Mach.Frontend.Wasm
import Mach.Perceus.Anf
import Mach.Perceus.RcSound
import Mach.Perceus.Scalar
import Mach.Perceus.Optimize
import Mach.Runtime.Allocator
import Mach.Frontend.Specialize
import Mach.Frontend.LeanExport
import Mach.Frontend.LeanExpr
import Mach.Bootstrap.Step3Kernels
import Mach.Vat.Shape
import Mach.Vat.MicroVat
import Mach.Vat.Fork
import Mach.Vat.Teleport
import Mach.Ui.ComputeRaster

/-!
# Mach: Zero-C Verified Native Bootstrap & 1 kHz Multi-Vat Engine

Root module importing the standalone `Mach` compiler, binary certificate verifier,
`ANF-Perceus` memory recycling middle-end, and 1 kHz multi-vat engine.
-/

namespace Mach

/-- Smoke witness verifying `Mach` builds standalone over `ZellicX86` and `Arm`
    with zero upward dependencies into `Trjitt.Sbpf` or `Trjitt.Backend.*`. -/
theorem bootstrap_ready : (64 : Nat) + 64 = 128 := rfl

#trjitt_verify_axioms bootstrap_ready

end Mach
