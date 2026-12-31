/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.CallRowsCheck
import Sinter.Runtime.AllocatorProofs

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

namespace Sinter.Bootstrap.Perceus

open Sinter.Perceus Sinter.Ir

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

set_option Elab.async false

local elab "dispatch_rows" : term =>
  return Lean.toExpr (Sinter.Runtime.CallRows.snapshot
    dynamicPapSsaMod.funcs[Sinter.Runtime.allocatorRuntime.size + 6]!)

private def rows : Sinter.Runtime.CallRows.Snapshot := dispatch_rows

private def dispatchFn := Sinter.Runtime.CallRows.restore rows

local elab "dispatch_calls" : term =>
  return Lean.toExpr (Sinter.Runtime.CallRows.calls dispatchFn)

private def dispatchCalls : List (VReg × Array VReg) := dispatch_calls

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 131072 in
private theorem dispatch_calls_def :
    Sinter.Runtime.CallRows.calls dispatchFn = dispatchCalls := by witness_refl

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 131072 in
private theorem dispatch_live :
    Liveness.valid dispatchFn ((WfFast.slices dispatchFn dispatchFn.decodeAllSlots).getD #[]) = true := by
  have h := dispatch_calls_def
  unfold Sinter.Runtime.CallRows.calls at h
  simp only [Liveness.valid, h, Liveness.inputs, Liveness.solveLive_eq]
  decide +kernel

-- Each obligation refers to the same call table. Keep the conversion
-- for a single row out of the proof terms for the rest of the image.
section
open Sinter.Runtime
set_option maxHeartbeats 12000000
set_option maxRecDepth 131072

private def suffix (n : Nat) :=
  dynamicPapSsaMod.funcs.toList.drop (allocatorRuntime.size + n)

private def validRow := WfFast.check dynamicPapSsaMod.funcs.toList

private theorem next (n : Nat) (row : ((suffix n).take 1).all validRow = true)
    (rest : (suffix (n+1)).all validRow = true) : (suffix n).all validRow = true := by
  refine checkParts _ _ 1 row ?_
  rw [suffix, List.drop_drop, Nat.add_assoc]
  exact rest

private theorem binaryDispatch : (suffix 7).all validRow = true := by
  unfold validRow
  check_dispatch_proc
  as_aux_lemma => decide +kernel

private theorem unaryDispatch : (suffix 6).all validRow = true := by
  unfold validRow
  check_proc_rows rows using dispatch_live
  rw [List.tail_cons, ← List.drop_one, suffix, List.drop_drop, Nat.add_assoc]
  exact binaryDispatch

private theorem userEntry : (suffix 4).all validRow = true := by
  refine next 4 ?_ (next 5 ?_ unaryDispatch)
  · unfold validRow
    check_dispatch_proc
    as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel

private theorem userRows : (suffix 0).all validRow = true := by
  refine next 0 ?_ (next 1 ?_ (next 2 ?_ (next 3 ?_ userEntry))) <;>
    as_aux_lemma => decide +kernel

private theorem prefix_eq :
    dynamicPapSsaMod.funcs.toList.take allocatorRuntime.size = allocatorRuntime.toList := by
  witness_refl

private theorem dynamicPapWf : checkModuleWf dynamicPapSsaMod = true := by
  rw [checkModuleWf_eq_fast, checkSuffix_eq allocatorRuntime allocatorRuntime_wf _ prefix_eq,
    checkSuffix, Bool.and_eq_true]
  exact ⟨by decide +kernel, userRows⟩

end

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

end Sinter.Bootstrap.Perceus
