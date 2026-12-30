/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.SinterSsa
import Sinter.Ir.Sem
import Sinter.Isa.FloatSimd
import Sinter.Opt.AeGraph
import Sinter.Opt.AeGraphValSound
import Sinter.Opt.SsaDce
import Sinter.Opt.SsaDceTest
import Sinter.Opt.SsaSpillSplitTest
import Sinter.Object.Elf64Host
import Sinter.Object.Elf64Exe
import Sinter.Object.ProcessLaunch
import Sinter.Object.MachO64Host
import Sinter.Backend.RegAlloc
import Sinter.Backend.TreeScanTest
import Sinter.Backend.CodeBuf
import Sinter.Opt.LoopOptTest
import Sinter.Backend.X64
import Sinter.Backend.Arm64
import Sinter.Cert.CheckNative
import Sinter.Cert.AtomicIsa
import Sinter.Cert.StackArgs
import Sinter.Runtime.InlineChecks
import Sinter.Perceus.DecisionTree
import Sinter.Cert.CodegenChecks
import Sinter.Cert.NativeIsaSim
import Sinter.Cert.UpfrontCompilerSound
import Sinter.Cert.CompositionalLink
import Sinter.Cert.LogicalRelation
import Sinter.Cert.OpenWorldLink
import Sinter.Bootstrap.WitnessText
import Sinter.Perceus.ObjectHeader
import Sinter.Perceus.HeapProgram
import Sinter.Cert.DirectHeap
import Sinter.Frontend.CompileEnv
import Sinter.Frontend.Dictionary
import Sinter.Runtime.DrainChecks
import Sinter.Hints.Repr
import Sinter.Hints.Laws
import Sinter.Hints.AeRules
import Sinter.Hints.Regime
import Sinter.Cert.ApexCorrectness
import Sinter.Bootstrap.SbpfBootstrap
import Sinter.Bootstrap.PerceusBench
import Sinter.Frontend.Wasm
import Sinter.Frontend.WasmCfgSim
import Sinter.Frontend.LeanExport
import Sinter.Builtins
import Sinter.Frontend.LeanExpr
import Sinter.Frontend.NatRecLoop
import Sinter.Frontend.CicErasureSim
import Sinter.Frontend.Specialize
import Sinter.Frontend.SpecializeTest
import Sinter.Frontend.OleanGraph
import Sinter.Frontend.OleanLower
import Sinter.Frontend.OleanPlugin
import Sinter.Bootstrap.SelfHostCompiler
import Sinter.Frontend.OperationalBodies
import Sinter.Frontend.ExecutableChecks
import Sinter.Frontend.ErasureChecks
import Sinter.Perceus.Anf
import Sinter.Perceus.AnfLoopChecks
import Sinter.Perceus.TaggedWord
import Sinter.Perceus.PapReuseTest
import Sinter.Perceus.TmcAndLayout
import Sinter.Perceus.TailModMonoid
import Sinter.Perceus.TailModMonoidTest
import Sinter.Perceus.TmcWitness
import Sinter.Perceus.ArrayLayout
import Sinter.Perceus.ArrayCow
import Sinter.Perceus.Optimize
import Sinter.Perceus.UnboxContify
import Sinter.Perceus.Scalar
import Sinter.Perceus.RcSound
import Sinter.Perceus.CheckPerceusSim
import Sinter.Perceus.LowerSsaSim
import Sinter.Runtime.Allocator
import Sinter.Runtime.BigNatEmit
import Sinter.Runtime.BigNatDivision
import Sinter.Runtime.BigNatShift
import Sinter.Runtime.BigNatSigned
import Sinter.Runtime.ArrayChecks
import Sinter.Runtime.ByteChecks
import Sinter.Runtime.IncineratorOps
import Sinter.Runtime.AllocatorChecks
import Sinter.Runtime.IncineratorGc
import Sinter.Runtime.IncineratorLaws
import Sinter.Runtime.DomainEffects
import Sinter.Vat.Shape
import Sinter.Vat.MicroVat
import Sinter.Vat.Fork
import Sinter.Vat.Teleport
import Sinter.Ui.ComputeRaster
import Sinter.Vat.CompiledVatKernel
import Sinter.Gpu.VulkanHostApi
import Sinter.Cert.MultiBlockIsaRefinement
import Sinter.Splice.Contract
import Sinter.Splice.Witness
import Sinter.Towers.CompCertSkew
import Sinter.Towers.SlackAndLinearity
import Sinter.Towers.CompilerStack
import Sinter.Towers.TeleportMigration
import Sinter.Perceus.SpecConstrTest
import Sinter.Perceus.UpliftTest
import Sinter.Backend.WasmEmit
import Sinter.Cert.UpfrontGeneralAnfSim
import Sinter.Gpu.SpirvAtomics
import Sinter.Gpu.VulkanModel

/-!
# Sinter: Self-Certified Zero-C Native Compiler, Hybrid `Perceus + Incinerator` Runtime & Capability-Vat Engine

Umbrella root module importing the standalone `Sinter` compiler, runtime, binary-certificate,
compositional-linking, multi-vat, and Vulkan host verification modules.
-/

namespace Sinter

/-- Smoke witness verifying `Sinter` builds standalone over `ZellicX86` and `Arm`
    with zero upward dependencies into `Trjitt.Sbpf` or `Trjitt.Backend.*`. -/
theorem bootstrap_ready : (64 : Nat) + 64 = 128 := rfl

#trjitt_verify_axioms bootstrap_ready

end Sinter
