/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.CallRowsCheck
import Sinter.Frontend.LeanExpr
import Sinter.Runtime.Allocator
import Sinter.Cert.DirectHeap
import Sinter.Object.Elf64Host

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

namespace Sinter.Bootstrap.Perceus

open Sinter.Frontend Sinter.Perceus Sinter.Ir Sinter.Backend Sinter.Cert
open Sinter.Object.Elf64Host

/-! ## Unspecialized Dynamic Higher-Order Closure / PAP Dispatch Witness (`__sinter_apply_1`) -/

/-- Unspecialized dynamic higher-order closure module exercising:
    1. Runtime selection via `ifScalar` between TWO DIFFERENT 3-arg closures (`addPair` with a
       `.borrowed` parameter vs all-`.owned` `mulPair`), each capturing a boxed heap object `Box x`;
    2. Curried 2-step partial application (`ncap: 1 → 2` under-application copy loop in `__sinter_apply_1`);
    3. Both shared (`rc == 2`, `dup`ping captured `Box x`) and unique (`rc == 1`, `0` dups + shell reuse)
       exact saturation dispatches;
    4. Multi-stage over-application (`applyN (mkPap mkAdder 1 []) [sum, 100]`). -/
def dynamicPapDispatchMod : AnfModule :=
  let addPair : AnfFunDecl := {
    name := "pap_add_pair",
    params := [(0, .owned), (1, .borrowed), (2, .owned)],
    body := .cases 0 [.mk 0 false [10] (
      .letVal 11 (.prim .add (.var 10) (.var 1)) (
      .letVal 12 (.prim .add (.var 11) (.var 2)) (
      .ret (.var 12))))] none }
  let mulPair : AnfFunDecl := {
    name := "pap_mul_pair",
    params := [(0, .owned), (1, .owned), (2, .owned)],
    body := .cases 0 [.mk 0 false [10] (
      .letVal 11 (.prim .mul (.var 10) (.var 1)) (
      .letVal 12 (.prim .add (.var 11) (.var 2)) (
      .ret (.var 12))))] none }
  let mkAdder : AnfFunDecl := {
    name := "pap_mk_adder",
    params := [(0, .owned)],
    body := .letVal 10 (.mkPap 3 2 [.var 0]) (.ret (.var 10)) }
  let add2 : AnfFunDecl := {
    name := "pap_add2",
    params := [(0, .owned), (1, .owned)],
    body := .letVal 10 (.prim .add (.var 0) (.var 1)) (.ret (.var 10)) }
  let entry : AnfFunDecl := {
    name := "dynamic_pap_entry",
    params := [(0, .owned), (1, .owned)],
    body :=
      .letVal 10 (.ctorBox 0 [.var 1]) (
      .jp 1 [20]
        (.letVal 30 (.applyN (.var 20) [.scalar 10]) (
         .letVal 31 (.applyN (.var 30) [.scalar 7]) (
         .letVal 32 (.applyN (.var 30) [.scalar 3]) (
         .letVal 33 (.prim .add (.var 31) (.var 32)) (
         .letVal 40 (.mkPap 2 1 []) (
         .letVal 41 (.applyN (.var 40) [.var 33, .scalar 100]) (
         .ret (.var 41))))))))
        (.ifScalar (.var 0)
          (.letVal 21 (.mkPap 0 3 [.var 10]) (.jmp 1 [.var 21]))
          (.letVal 22 (.mkPap 1 3 [.var 10]) (.jmp 1 [.var 22])))) }
  { funcs := [addPair, mulPair, mkAdder, add2, entry], entryFunc := 4 }

def dynamicPapSsaMod : SinterModule :=
  lowerAnfToSinterModule (perceusCompileModule dynamicPapDispatchMod) Sinter.Runtime.allocatorRuntime

def dynamicPapFullMod : SinterModule :=
  lowerAnfToSinterModule (perceusCompileModule dynamicPapDispatchMod) Sinter.Runtime.runtimeFuncs

def dynamicPapProgram : HeapProgram := ⟨dynamicPapFullMod, .anf dynamicPapDispatchMod⟩

set_option Elab.async false

local elab "dispatch_rows" : term =>
  return Lean.toExpr (Sinter.Runtime.CallRows.snapshot
    dynamicPapSsaMod.funcs[Sinter.Runtime.allocatorRuntime.size + 6]!)

private def rows : Sinter.Runtime.CallRows.Snapshot := dispatch_rows

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 131072 in
private theorem dynamicPapWf : checkModuleWf dynamicPapSsaMod = true := by
  rw [checkModuleWf_eq_fast, Sinter.Runtime.checkSuffix_eq Sinter.Runtime.allocatorRuntime
    Sinter.Runtime.allocatorRuntime_wf]
  · rw [Sinter.Runtime.checkSuffix, Bool.and_eq_true]
    refine ⟨by decide +kernel, ?_⟩
    iterate 4
      refine Sinter.Runtime.checkParts _ _ 1 (by as_aux_lemma => decide +kernel) ?_
    -- Release the kernel liveness cache before checking dominance for
    -- the larger entry body and both generated dispatchers.
    check_dispatch_proc
    check_dispatch_proc
    check_proc_rows rows
    decide +kernel
  · witness_refl

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 131072 in
/-- **Inhabited End-to-End Unspecialized Dynamic Higher-Order Closure / PAP Dispatch Witness:**
    Verifies exact agreement between `evalPureModule`, `evalRcExp` (with `0` leaked heap cells!),
    and `SinterSSA` execution (`__sinter_apply_1` synthesized automatically, `checkModuleWf = true`,
    every procedure `arity ≤ 5`) across both runtime-selected closures (`140` and `210`), curried
    2-step partial application, shared (`rc == 2`) & unique (`rc == 1`) closure saturation,
    borrowed-param callee drops, and over-application! -/
theorem dynamicPapDispatch_eval_sound :
    (let rcMod := perceusCompileModule dynamicPapDispatchMod
     let entryDecl := rcMod.funcs[rcMod.entryFunc]!
     let pure1 := evalPureModule 128 dynamicPapDispatchMod [.scalar 1, .scalar 5] == some (.scalar 140)
     let pure0 := evalPureModule 128 dynamicPapDispatchMod [.scalar 0, .scalar 5] == some (.scalar 210)
     let rcCheck (ch exp : UInt64) : Bool :=
       match evalRcExp 128 rcMod.funcs {} { owned := [(0, .scalar ch), (1, .scalar 5)] } [] entryDecl.body with
       | .ok (.scalar v, hOut) =>
         v == exp && (List.range hOut.cells.size).all fun i => decide (hOut.getCell i = .free)
       | _ => false
     let wfOk := checkModuleWf dynamicPapSsaMod
     let arityOk := dynamicPapSsaMod.funcs.toList.all fun f => f.arity <= 5
     let hasApply := dynamicPapSsaMod.funcs.toList.any fun f => f.name == "__sinter_apply_1"
     let arenas0 := Sinter.Runtime.mkFreshHeapArenas 2048 64
     let ssaCheck (ch exp : UInt64) : Bool :=
       match Sinter.Runtime.evalModulePredecoded 3600 dynamicPapSsaMod [tagScalar ch, tagScalar 5] arenas0 with
       | some (rv, _) => rv == tagScalar exp
       | _ => false
     pure1 && pure0 && rcCheck 1 140 && rcCheck 0 210 && wfOk && arityOk && hasApply &&
       ssaCheck 1 140 && ssaCheck 0 210) = true := by
  dsimp only
  have ready : Sinter.Runtime.ready dynamicPapSsaMod.funcs.toList = true := by
    apply List.all_eq_true.mpr
    intro f hf
    have w := List.all_eq_true.mp (Bool.and_eq_true_iff.mp dynamicPapWf).2 f hf
    change f.decodeAllSlots.isSome = true
    cases h : f.decodeAllSlots with
    | some => rfl
    | none => simp [checkFuncWf,checkFuncSlices,← SinterFunc.blockSlices_eq_windows,SinterFunc.blockSlicesList,h,SinterFunc.slicesList] at w
  rw [dynamicPapWf, Sinter.Runtime.eval_ready _ _ ready, Bool.and_eq_true]
  refine ⟨?_, by as_aux_lemma => decide +kernel⟩
  rw [Bool.and_eq_true]
  exact ⟨by as_aux_lemma => decide +kernel, by as_aux_lemma => decide +kernel⟩

/-- Emit and dual-ISA certify (`checkHeapX64` + `checkHeapArm64` + standalone ELF/Mach-O)
    the unspecialized dynamic higher-order PAP module (`__sinter_apply_1`), also checking exact
    `Sinter.Ir.evalModule` semantics on both dynamic closure choices! -/
def buildDynamicPapNativeCert :
    Option (ByteArray × X64.X64ModWitness × ByteArray × Arm64.Arm64ModWitness × ByteArray) := do
  unless checkModuleWf dynamicPapFullMod do none
  let arenas0 := Sinter.Runtime.mkFreshHeapArenas 2048 64
  match evalModule 4200 dynamicPapFullMod [tagScalar 1, tagScalar 5] arenas0,
        evalModule 4200 dynamicPapFullMod [tagScalar 0, tagScalar 5] arenas0 with
  | some (.returned rv1 _ _), some (.returned rv0 _ _ ) =>
    unless rv1 == tagScalar 140 && rv0 == tagScalar 210 do none
  | _, _ => none
  let (xCode, xWit) ← X64.emitHeapX64 dynamicPapProgram
  unless checkHeapX64 dynamicPapProgram xCode xWit do none
  let (aCode, aWit) ← Arm64.emitHeapArm64 dynamicPapProgram
  unless checkHeapArm64 dynamicPapProgram aCode aWit do none
  let nf := dynamicPapFullMod.funcs.size
  let expIdxs : List (String × Nat) :=
    [("mach_drain_drops", 6), ("dynamic_pap_entry", dynamicPapFullMod.entryFunc.toNat)]
  let elfExports : List ElfExport := expIdxs.map fun (sym, fi) =>
    let off := xWit.funcs[fi]!.entryOff
    let nextOff := if fi + 1 < nf then xWit.funcs[fi + 1]!.entryOff else xCode.size
    { name := sym, codeOff := off, size := nextOff - off }
  let so := writeHostElf64So elfExports xCode
  unless checkStandaloneHostElf64 so do none
  some (xCode, xWit, aCode, aWit, so)

end Sinter.Bootstrap.Perceus
