/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.CallRowsCheck
import Sinter.Perceus.Anf

set_option autoImplicit false
namespace Sinter.Perceus.DispatchTests.Mixed
open Sinter.Ir Sinter.Runtime Sinter.Backend

set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

/-- #tooth. Saturated `__sinter_apply_2` with mixed `.owned`/`.borrowed` params,
    shared (`rc == 2`) vs unique (`rc == 1`) closure with boxed capture, plus
    over-application (`ncap + 2 > arity`) and under-application (`ncap + 2 < arity`). -/
def multiPapModule : SinterModule :=
  let mix3 : AnfFunDecl := {
    name := "mix3", params := [(0, .owned), (1, .borrowed), (2, .owned)]
    body := .cases 0 [.mk 0 false [10]
      (.cases 1 [.mk 0 false [11]
        (.letVal 12 (.prim .add (.var 10) (.var 11))
          (.letVal 13 (.prim .add (.var 12) (.var 2)) (.ret (.var 13))))] none)] none }
  let mkAdd : AnfFunDecl := {
    name := "mkAdd", params := [(0, .owned)]
    body := .letVal 1 (.mkPap 2 2 [.var 0]) (.ret (.var 1)) }
  let add2 : AnfFunDecl := {
    name := "add2", params := [(0, .owned), (1, .owned)]
    body := .letVal 2 (.prim .add (.var 0) (.var 1)) (.ret (.var 2)) }
  let entry : AnfFunDecl := {
    name := "entry", params := []
    body :=
      .letVal 0 (.ctorBox 0 [.scalar 10])
      (.letVal 1 (.ctorBox 0 [.scalar 20])
      (.letVal 2 (.mkPap 0 3 [.var 0])
      -- Shared (`rc == 2`) then unique (`rc == 1`) `__sinter_apply_2` with borrowed arg `1`
      (.letVal 3 (.applyN (.var 2) [.var 1, .scalar 5])
      (.letVal 4 (.applyN (.var 2) [.var 1, .scalar 7])
      -- Over-application through `__sinter_apply_2` (`arity = 1`, supplied = 2)
      (.letVal 5 (.mkPap 1 1 [])
      (.letVal 6 (.applyN (.var 5) [.var 3, .var 4])
      -- Under-application through `__sinter_apply_2` (`arity = 3`, supplied = 2 -> PAP, then 1)
      (.letVal 7 (.ctorBox 0 [.scalar 3])
      (.letVal 8 (.ctorBox 0 [.scalar 4])
      (.letVal 9 (.mkPap 0 3 [])
      (.letVal 10 (.applyN (.var 9) [.var 7, .var 8])
      (.letVal 11 (.applyN (.var 10) [.scalar 1])
      (.letVal 12 (.prim .add (.var 6) (.var 11)) (.ret (.var 12)))))))))))))) }
  lowerAnfToSinterModule (perceusCompileModule ⟨[mix3, mkAdd, add2, entry], 3⟩) runtimeFuncs

-- Check the emitted program against a table of concrete functions before
-- replay. This lets each subsequent check start from the same closed rows
-- without repeatedly running Perceus and lowering the entire module.
local elab "pap_image" : term =>
  return Lean.toExpr ((multiPapModule.funcs.toList.drop runtimeFuncs.size).map CallRows.snapshot)

private def userRows : List CallRows.Snapshot := pap_image

def image : SinterModule :=
  ⟨⟨runtimeFuncs.toList ++ userRows.map CallRows.restore⟩,(runtimeFuncs.size+3).toUInt16,.empty⟩

-- The mixed entry has a large control-flow graph. Check each quoted
-- intermediate by kernel conversion so the reduction cache can be
-- released before the next part of the same well-formedness check.
def entryFn := (userRows.map CallRows.restore)[3]!

local elab "pap_windows" : term =>
  return Lean.toExpr ((WfFast.slices entryFn entryFn.decodeAllSlots).getD #[])

private def windows : Array (List SinterSlot) := pap_windows

local elab "pap_calls" : term => do
  let calls := (TreeScan.points entryFn (TreeScan.analyzeWithSlices entryFn windows)).calls
  return Lean.toExpr calls

private def liveCalls : List (VReg × Array VReg) := pap_calls

private theorem calls_eq :
    (TreeScan.points entryFn (TreeScan.analyzeWithSlices entryFn windows)).calls = liveCalls := by
  witness_refl

private theorem live_ok : Liveness.valid entryFn windows = true := by
  simp only [Liveness.valid, calls_eq, Liveness.inputs, Liveness.solveLive_eq]
  decide +kernel

-- Reconstruct the candidate local definitions. The kernel compares these
-- with the fold inside computeDomDefsFromSlices before using them.
private abbrev State := List VReg × List (List VReg)
private abbrev step : State → Nat → Option State :=
    fun (allDefs, localRev) bi =>
      let blk := entryFn.blocks[bi]!
      let bSlots := windows[bi]!
      match blockLocalNonTokDefsSlice entryFn blk bSlots with
      | none => none
      | some ldefs =>
        if allDefs.contains blk.tokParam || ldefs.contains blk.tokParam then none else
        match addUniqueRegs ldefs (blk.tokParam :: allDefs) with
        | none => none
        | some seen1 =>
          match addBlockTokAndGuardDefsSlice bSlots seen1 with
          | none => none
          | some seen2 => some (seen2, ldefs :: localRev)

local elab "pap_rows" : term =>
  return Lean.toExpr ((List.range entryFn.blocks.size).foldlM step ([],[]))

private def rows : Option State := pap_rows

-- Keep predecessor lookup separate from the dominance fixed point.
local elab "pap_ins" : term =>
  return Lean.toExpr (computeDomDefsFromSlices entryFn windows)

private def ins : Option (Array (List VReg)) := pap_ins

local elab "pap_preds" : term =>
  return Lean.toExpr (blockPredsFromSlices entryFn entryFn.blocks.size windows)

private def preds : Array (List Nat) := pap_preds

private theorem pred_eq : blockPredsFromSlices entryFn entryFn.blocks.size windows = preds := by
  witness_refl

private theorem dom_eq : computeDomDefsFromSlices entryFn windows = ins := by
  unfold computeDomDefsFromSlices
  dsimp only
  generalize hu : List.foldlM (m := Option) (s := List VReg × List (List VReg)) _ _ (List.range entryFn.blocks.size) = u
  have e : u = rows := by
    rw [← hu]
    as_aux_lemma => witness_refl
  rw [e, pred_eq]
  simp only [domFixLoop_eq]
  as_aux_lemma => witness_refl

theorem entry_ok : WfFast.check image.funcs.toList entryFn = true := by
  have slices : WfFast.slices entryFn entryFn.decodeAllSlots = some windows := by
    as_aux_lemma => witness_refl
  rw [WfFast.check, slices]
  simp only [WfFast.checkSlices, Bool.and_eq_true, dom_eq]
  refine ⟨?_,⟨⟨?_,?_⟩,?_⟩⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · exact live_ok
  · as_aux_lemma => decide +kernel

private theorem sameHead {fs gs : List SinterFunc} (f : SinterFunc)
    (same : fs.head? = some f) (next : fs.tail = gs) :
    fs = f :: gs := by
  cases fs <;> simp_all

private theorem assemble (m : SinterModule) (rows : List SinterFunc)
    (prefixOK : m.funcs.toList.take runtimeFuncs.size = runtimeFuncs.toList)
    (suffixOK : m.funcs.toList.drop runtimeFuncs.size = rows)
    (metaOK : (m.entryFunc,m.rodata) = ((runtimeFuncs.size+3).toUInt16,ByteArray.empty)) :
    m = ⟨⟨runtimeFuncs.toList ++ rows⟩,(runtimeFuncs.size+3).toUInt16,.empty⟩ := by
  rw [← prefixOK,← suffixOK,List.take_append_drop]
  cases m
  simp at metaOK
  simp [metaOK]

theorem image_eq : multiPapModule = image := by
  refine assemble _ (userRows.map CallRows.restore) ?_ ?_ ?_
  · as_aux_lemma => witness_refl
  · iterate 6
      refine sameHead _ (by as_aux_lemma => witness_refl) ?_
    as_aux_lemma => witness_refl
  · as_aux_lemma => witness_refl

end Sinter.Perceus.DispatchTests.Mixed
