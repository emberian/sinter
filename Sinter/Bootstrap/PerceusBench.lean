/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Bootstrap.PerceusBenchWf
import Sinter.Bootstrap.DynamicPapBench

set_option autoImplicit false

namespace Sinter.Bootstrap.Perceus

open Sinter.Frontend Sinter.Perceus Sinter.Runtime Sinter.Ir Sinter.Backend Sinter.Cert

private def forceFuncsCPS : List SinterFunc → (List SinterFunc → Bool) → Bool
  | [], k => k []
  | f :: fs, k =>
    match f.opsSlab.data.toList with
    | [] => false
    | b0 :: bs =>
      let fForced : SinterFunc := { f with opsSlab := ByteArray.mk ⟨b0 :: bs⟩ }
      forceFuncsCPS fs (fun tl => k (fForced :: tl))

def rbExecution : Bool :=
  match rbCompiled with
  | .ok (mod, expIdxs) =>
    forceFuncsCPS mod.funcs.toList fun forcedList =>
      let modForced : SinterModule := { mod with funcs := ⟨forcedList⟩ }
      let findFn (nm : String) : UInt16 :=
        match expIdxs.find? (fun p => p.1 == nm) with | some (_, i) => i.toUInt16 | none => 0
      let buildIdx := findFn "mach_step3_rbmap_build"
      let updIdx   := findFn "mach_step3_rbmap_update"
      let sumIdx   := findFn "mach_step3_rbmap_sum"
      let arenas0  := Sinter.Runtime.mkFreshHeapArenas 2048 64
      let rdU64 (bs : List UInt8) (off : Nat) : UInt64 :=
        match bs.drop off with
        | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: _ =>
          b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
          (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)
        | _ => 0
      let toArenas (ars : List (List UInt8)) : Array ArenaView :=
        match ars with
        | [b0, b1] =>
          #[{ arenas0[0]! with bytes := ByteArray.mk { toList := b0 } },
            { arenas0[1]! with bytes := ByteArray.mk { toList := b1 } }]
        | _ => arenas0
      match Sinter.Runtime.evalModulePredecoded 2100 { modForced with entryFunc := buildIdx } [tagScalar 2] arenas0 with
      | some (treePtr, ars1) =>
        let b0_1 := ars1.headD []
        let alloc1 := rdU64 b0_1 Sinter.Runtime.offAllocCount.toNat
        match Sinter.Runtime.evalModulePredecoded 2400 { modForced with entryFunc := updIdx } [treePtr, tagScalar 2, tagScalar 2] (toArenas ars1) with
        | some (treePtr2, ars2) =>
          let b0_2 := ars2.headD []
          let alloc2 := rdU64 b0_2 Sinter.Runtime.offAllocCount.toNat
          let reuse2 := rdU64 b0_2 Sinter.Runtime.offReuseCount.toNat
          match Sinter.Runtime.evalModulePredecoded 2100 { modForced with entryFunc := sumIdx } [treePtr2] (toArenas ars2) with
          | some (sumWord, _) =>
            let header := rdU64 b0_2 treePtr2.toNat
            unpackHdrNumScanFields header == 5 && unpackHdrNumRawWords header == 0 &&
              alloc1 == 2 && alloc2 == 2 && reuse2 >= 2 && untagScalar sumWord == 17
          | _ => false
        | _ => false
      | _ => false
  | .error _ => false

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 131072 in
theorem rbExecution_ok : rbExecution = true := by
  unfold rbExecution
  rw [rbStage]
  unfold rbRaw lowerKernelBinEntries
  rw [rbRoundTrip]
  decide +kernel

#trjitt_verify_axioms rbExecution_ok

/-- **Inhabited End-to-End `MACHKENV → ANF-Perceus → SinterSSA` Zero-Alloc RBMap Witness:**
    1. Encodes `step3RbSliceKEnv` to a `MACHKENV` binary DAG slab (`encodeKEnvBin`) and compiles
       `step3_rbmap_build`, `step3_rbmap_update`, and `step3_rbmap_sum` linked with all Zero-C
       `Sinter.Runtime.Allocator` procedures (`checkModuleWf = true`, every procedure `arity ≤ 5`), and
    2. Executes `step3_rbmap_build 2` followed by `step3_rbmap_update tree 2 2` over
       `mkFreshHeapArenas`, proving `2` initial 5-field RBTree allocations (`alloc1 == 2`) and
       **2 persistent RBMap path updates with ZERO fresh heap allocations (`alloc2 == 2`,
       `reuse2 >= 2`, `sum == 17`)**! -/
theorem step3BenchModule_wf_and_rbmap_zero_alloc_witness :
    (rbWellFormed && rbExecution) = true := by
  simp [rbWellFormed_ok, rbExecution_ok]

#trjitt_verify_axioms step3BenchModule_wf_and_rbmap_zero_alloc_witness

end Sinter.Bootstrap.Perceus
