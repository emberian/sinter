/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.CallRowsCheck
import Sinter.Perceus.Anf
import Sinter.Runtime.AllocatorProofs

set_option autoImplicit false
namespace Sinter.Perceus.DispatchTests
open Sinter.Ir

-- Procedure 0 has a compatible arity but is never materialized as a
-- closure. Two different widths reach procedure 1 through the same PAP ABI.
def add3 : AnfFunDecl := {
  name := "add3", params := [(0,.owned),(1,.owned),(2,.owned)]
  body := .letVal 3 (.prim .add (.var 0) (.var 1))
    (.letVal 4 (.prim .add (.var 3) (.var 2)) (.ret (.var 4))) }

def source : AnfModule :=
  let entry : AnfFunDecl := {
    name := "entry", params := []
    body := .letVal 0 (.mkPap 1 3 [.scalar 1])
      (.letVal 1 (.applyN (.var 0) [.scalar 2,.scalar 3])
       (.letVal 2 (.mkPap 1 3 [])
        (.letVal 3 (.applyN (.var 2) [.scalar 4,.scalar 5,.scalar 6])
         (.letVal 4 (.prim .add (.var 1) (.var 3)) (.ret (.var 4)))))) }
  ⟨[{ add3 with name := "unreachable" },add3,entry],2⟩

private def stubs : Array SinterFunc := Array.replicate 7 default
private def emitted := lowerAnfToSinterModule source stubs

private def direct (fn : SinterFunc) (id : UInt16) : Bool :=
  (fn.decodeAllSlots.getD []).any fun
    | .call _ _ _ c .. | .tailCall c .. => id == c
    | _ => false

set_option maxRecDepth 65536 in
theorem pruned :
    let e := emitted.funcs[9]!
    let a := emitted.funcs[11]!
    let b := emitted.funcs[12]!
    emitted.funcs.size == 13 && direct e 11 && direct e 12 && !direct e 10 &&
      a.name == "__sinter_apply_2" && b.name == "__sinter_apply_3" &&
      [a,b].all fun f => direct f 8 && !direct f 7 && !direct f runtimeAllocIdx && direct f 10 :=
  by decide +kernel

private def reuse : AnfFunDecl := {
  name := "diff", params := [(0,.owned)]
  body := .reset 1 0 2 [2,3]
    (.letVal 4 (.reuseCtor 1 9 [.var 2,.scalar 17]) (.ret (.var 4))) }

private def stores (slots : List SinterSlot) (d : UInt32) : Nat :=
  (slots.filter fun
    | .sliceStore _ _ _ _ _ _ off => d == off
    | _ => false).length

-- The shared-edge retain targets the child. The other two stores
-- decrement the shared parent or reinstall the unique shell header.
private def childIncrement (slots : List SinterSlot) : Bool :=
  let targets := slots.filterMap fun
    | .sliceStore .w64 _ 0 p _ _ 0 => some p
    | _ => none
  slots.any fun
    | .sliceLoad .w64 true child 0 0 _ 8 => child != 0 && targets.count child == 1
    | _ => false

-- First field on the slow edge only. Second once after the join.
set_option maxRecDepth 65536 in
theorem diffStores :
    let f := lowerAnfDecl stubs reuse
    let slots := f.decodeAllSlots.getD []
    stores slots 8 == 1 && stores slots 16 == 1 && stores slots 0 == 3 && childIncrement slots &&
      stores slots 32 == 1 && !direct f runtimeDupIdx && !direct f runtimeReuseAllocIdx && direct f runtimeAllocIdx := by decide +kernel

private def dupOnly : SinterModule :=
  let f := lowerAnfDecl stubs {
    name := "retain", params := [(0,.owned)], body := .dup 0 (.ret (.var 0)) }
  { funcs := #[f], entryFunc := 0 }

private def dupHeader (rc : UInt32) : Option (UInt32 × UInt64) := do
  let a : ArenaView := ⟨0,255,256,ByteArray.mk {toList := List.replicate 272 0}⟩
  let a := a.writeMasked .w64 128 0 (packSplitObjHdr rc 7 2 3)
  match ← evalModule 40 dupOnly [128] #[a] with
  | .returned 128 ars _ => return (0,ars[0]!.readMasked .w64 true 128 0)
  | .trapped 11 ars _ => return (11,ars[0]!.readMasked .w64 true 128 0)
  | _ => none

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
/-- A standalone retain must work without any linked helper. Exercise
    both scalar exits without an arena and check the tag across overflow. -/
theorem inline_retain :
    checkModuleWf dupOnly = true ∧
    (evalModule 40 dupOnly [126] #[]).any (fun s => s matches .returned 126 ..) = true ∧
    (evalModule 40 dupOnly [129] #[]).any (fun s => s matches .returned 129 ..) = true ∧
    dupHeader 0 = some (0,packSplitObjHdr 0 7 2 3) ∧
    dupHeader 0xfffffffe = some (0,packSplitObjHdr 0xffffffff 7 2 3) ∧
    dupHeader 0xffffffff = some (11,packSplitObjHdr 0xffffffff 7 2 3) := by decide +kernel

open Sinter.Runtime

set_option Elab.async false

-- Keep the postcondition outside the proof of static validity. The
-- kernel can release the CFG analysis before executing the program.
private abbrev Result := Option (UInt64 × List (List UInt8))

private def checked (m : SinterModule) (fuel work : Nat) (post : Result → Bool) : Bool :=
  checkModuleWf m && post (evalModulePredecoded fuel m [] (mkFreshHeapArenas 2048 work))

private theorem checked_iff (m : SinterModule) (fuel work : Nat) (post : Result → Bool)
    (hp : m.funcs.toList.take runtimeFuncs.size = runtimeFuncs.toList) :
    checked m fuel work post = true ↔
      checkSuffix runtimeFuncs.size m = true ∧
      post (evalModulePredecoded fuel m [] (mkFreshHeapArenas 2048 work)) = true := by
  rw [checked, checkModuleWf_eq_fast, checkSuffix_eq _ runtimeFuncs_wf m hp, Bool.and_eq_true]

-- Check the ordinary procedures first, then split each dispatcher into
-- separate slice and dominance checks to bound the kernel reduction cache.
local macro "replay_pap " ordinary:num dispatchers:num : tactic =>
  `(tactic| (
    rw [checkModuleWf_eq_fast, checkSuffix_eq runtimeFuncs runtimeFuncs_wf, eval_runtime]
    · rw [Bool.and_eq_true]
      refine ⟨?_, by as_aux_lemma => decide +kernel⟩
      rw [checkSuffix, Bool.and_eq_true]
      refine ⟨by decide +kernel, ?_⟩
      iterate $ordinary
        refine checkParts _ _ 1 (by as_aux_lemma => decide +kernel) ?_
      iterate $dispatchers
        check_dispatch_proc
      decide +kernel
    all_goals witness_refl))

private def word (bs : List UInt8) (off : Nat) : UInt64 :=
  ((bs.drop off).take 8).foldr (fun b n => (n <<< 8) ||| b.toUInt64) 0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 6400000 in
/-- Only the two original closure allocations. Supplying the remaining
two or three arguments must not allocate an intermediate closure. -/
theorem saturated :
    let m := lowerAnfToSinterModule source runtimeFuncs
    checkModuleWf m &&
      match evalModulePredecoded 2700 m [] (mkFreshHeapArenas 2048 64) with
      | some (rv,h :: _) => rv == tagScalar 21 && word h 24 == 2
      | _ => false := by
  dsimp only
  replay_pap 3 2

private def recycle (oldTag : UInt16) : Bool :=
  let d := { reuse with
    params := []
    body := .letVal 0 (.ctorBox oldTag [.scalar 5,.scalar 7]) reuse.body }
  let m := lowerAnfToSinterModule ⟨[d],0⟩ runtimeFuncs
  checked m 2400 64 fun result =>
    match result with
    | some (p,h :: _) =>
      let obj := h.drop p.toNat
      word h 24 == 1 && word h 32 == 1 &&
      word obj 0 == packSplitObjHdr 1 9 2 0 &&
      word obj 8 == tagScalar 5 && word obj 16 == tagScalar 17
    | _ => false

set_option maxRecDepth 131072 in
set_option maxHeartbeats 6400000 in
/-- #tooth. Always keeping the old header fails the second case.
Both executions consume a unique shell and return one live object. -/
theorem tooth_crossTag : recycle 9 && recycle 8 := by
  apply Bool.and_eq_true_iff.mpr
  constructor <;> dsimp only [recycle, checked] <;> replay_pap 1 0

/-- #tooth. Duplicate binder `[2, 2]` in `reset` must still store slot 0 when
    reusing `[.var 2, .var 2]` (not leave old slot 0 intact!). -/
private def dupBinderReuse : Bool :=
  let d : AnfFunDecl := {
    name := "dupBinder", params := []
    body := .letVal 0 (.ctorBox 9 [.scalar 5, .scalar 7])
      (.reset 1 0 2 [2, 2]
        (.letVal 4 (.reuseCtor 1 9 [.var 2, .var 2]) (.ret (.var 4)))) }
  let m := lowerAnfToSinterModule ⟨[d], 0⟩ runtimeFuncs
  checked m 2400 64 fun result =>
    match result with
    | some (p, h :: _) =>
      let obj := h.drop p.toNat
      word h 24 == 1 && word h 32 == 1 &&
      word obj 0 == packSplitObjHdr 1 9 2 0 &&
      word obj 8 == tagScalar 7 &&
      word obj 16 == tagScalar 7
    | _ => false

/-- #tooth. Cross-split `(scan=2, raw=0) -> (scan=1, raw=1)` reuse updates the
    split header and writes the unboxed raw field without corrupting slot 0. -/
private def crossSplitReuse : Bool :=
  let d : AnfFunDecl := {
    name := "crossSplit", params := []
    body := .letVal 0 (.ctorBox 9 [.scalar 5, .scalar 7])
      (.reset 1 0 2 [2, 3]
        (.letVal 4 (.reuseCtor 1 9 [.var 2, .scalar 19]) (.ret (.var 4)) (.scannedPtr 1))) }
  let m := lowerAnfToSinterModule ⟨[d], 0⟩ runtimeFuncs
  checked m 2400 64 fun result =>
    match result with
    | some (p, h :: _) =>
      let obj := h.drop p.toNat
      word h 24 == 1 && word h 32 == 1 &&
      word obj 0 == packSplitObjHdr 1 9 1 1 &&
      word obj 8 == tagScalar 5 &&
      word obj 16 == 19
    | _ => false

/-- #tooth. Saturated `__sinter_apply_2` with mixed `.owned`/`.borrowed` params,
    shared (`rc == 2`) vs unique (`rc == 1`) closure with boxed capture, plus
    over-application (`ncap + 2 > arity`) and under-application (`ncap + 2 < arity`). -/
private def multiPapModule : SinterModule :=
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

local elab "multi_image" : term =>
  return Lean.toExpr ((multiPapModule.funcs.toList.drop runtimeFuncs.size).map CallRows.snapshot)

private def userRows : List CallRows.Snapshot := multi_image

private def image : SinterModule :=
  ⟨⟨runtimeFuncs.toList ++ userRows.map CallRows.restore⟩,(runtimeFuncs.size+3).toUInt16,.empty⟩

set_option maxRecDepth 131072 in
set_option maxHeartbeats 12000000 in
private theorem image_eq : multiPapModule = image := by witness_refl

-- The mixed entry has a large control-flow graph. Check each quoted
-- intermediate by kernel conversion so the reduction cache can be
-- released before the next part of the same well-formedness check.
section
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000
open Sinter.Backend

private def entryFn := image.funcs[runtimeFuncs.size + 3]!
private def windows : Array (List SinterSlot) := (WfFast.slices entryFn entryFn.decodeAllSlots).getD #[]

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

private theorem entry_ok : WfFast.check image.funcs.toList entryFn = true := by
  have slices : WfFast.slices entryFn entryFn.decodeAllSlots = some windows := by
    as_aux_lemma => witness_refl
  rw [WfFast.check, slices]
  simp only [WfFast.checkSlices, Bool.and_eq_true, dom_eq]
  refine ⟨?_,⟨⟨?_,?_⟩,?_⟩⟩
  · as_aux_lemma => decide +kernel
  · as_aux_lemma => decide +kernel
  · exact live_ok
  · as_aux_lemma => decide +kernel

private theorem checkedHead (fs mods : List SinterFunc)
    (ok : WfFast.check mods (fs.headD default) = true)
    (next : fs.tail.all (WfFast.check mods) = true) :
    fs.all (WfFast.check mods) = true := by
  cases fs with
  | nil => rfl
  | cons f fs =>
    simp only [List.headD_cons, List.tail_cons] at *
    rw [List.all_cons,ok,next]
    rfl

end

private def multiPapMixedAndOverUnder : Bool :=
  checked multiPapModule 5000 128 fun result =>
    match result with
    | some (rv, _) => rv == tagScalar ((10 + 20 + 5) + (10 + 20 + 7) + (3 + 4 + 1))
    | _ => false

set_option maxRecDepth 131072 in
set_option maxHeartbeats 8000000 in
theorem tooth_reuse_dup_and_split :
    dupBinderReuse = true ∧ crossSplitReuse = true := by
  constructor
  · dsimp only [dupBinderReuse, checked]
    replay_pap 1 0
  · dsimp only [crossSplitReuse, checked]
    replay_pap 1 0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 12000000 in
theorem tooth_multi_pap_mixed_over_under :
    multiPapMixedAndOverUnder = true := by
  dsimp only [multiPapMixedAndOverUnder]
  rw [image_eq]
  apply (checked_iff _ _ _ _ (by witness_refl)).mpr
  constructor
  · rw [checkSuffix, Bool.and_eq_true]
    refine ⟨by decide +kernel, ?_⟩
    iterate 3
      refine checkParts _ _ 1 (by as_aux_lemma => decide +kernel) ?_
    refine checkedHead _ _ entry_ok ?_
    check_dispatch_proc
    decide +kernel
  · rw [eval_runtime]
    · decide +kernel
    · witness_refl

end Sinter.Perceus.DispatchTests
