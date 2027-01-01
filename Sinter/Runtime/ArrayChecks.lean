-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.AllocatorProofs
import Sinter.Perceus.ArrayCow
import Sinter.Opt.SsaDce

set_option Elab.async false
namespace Sinter.Runtime
open Sinter.Perceus Sinter.Ir

/-- The program keeps the original and the two updated arrays alive. The
    second set and last push have space and one reference each. -/
private def cowDriver : AnfFunDecl := {
  name := "cow_driver", params := []
  body := .letVal 0 (.arrayReserve (.scalar 2)) <|
    .letVal 1 (.arrayPushCow 0 (.scalar 4)) <|
    .dup 1 <| .letVal 2 (.arraySetCow 1 (.scalar 0) (.scalar 7)) <|
    .dup 1 <| .letVal 3 (.arrayPushCow 1 (.scalar 5)) <|
    .letVal 4 (.arraySetCow 2 (.scalar 0) (.scalar 9)) <|
    .letVal 5 (.arrayPushCow 4 (.scalar 8)) <|
    .letVal 6 (.arraySwapCow 5 (.scalar 0) (.scalar 1)) <|
    .letVal 7 (.ctorBox 0 [.var 1,.var 6,.var 3]) (.ret (.var 7)) }

private def cowModule := lowerAnfToSinterModule ⟨[cowDriver],0⟩ runtimeFuncs

private def inspectCow (m : SinterModule) : Bool :=
  match evalModulePredecoded 2700 m [] (mkFreshHeapArenas 2048 64) with
  | some (ptr, heap :: _) =>
    let atWord := fun (off : Nat) => Sinter.Ir.Slab.baReadU64LE ⟨⟨(heap.drop off).take 8⟩⟩ 0
    let x := atWord (ptr.toNat + 8)
    let y := atWord (ptr.toNat + 16)
    let z := atWord (ptr.toNat + 24)
    ptr == 1472 && atWord 24 == 4 && x == 1280 && y == 1344 && z == 1408 &&
      atWord (x.toNat + 8) == 1 && atWord (x.toNat + 24) == tagScalar 4 &&
      atWord (y.toNat + 8) == 2 && atWord (y.toNat + 24) == tagScalar 8 && atWord (y.toNat + 32) == tagScalar 9 &&
      atWord (z.toNat + 8) == 2 && atWord (z.toNat + 24) == tagScalar 4 && atWord (z.toNat + 32) == tagScalar 5
  | _ => false

set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem array_ssa_witness : inspectCow cowModule = true := by
  unfold inspectCow
  rw [eval_runtime _ _ (by witness_refl)]
  decide +kernel

/-- #tooth. Replace the uniqueness check by an unconditional identity. -/
private def destructive : SinterFunc :=
  SinterFunc.ofSlots "bad_prepare" 2 .i64 #[.i64,.i64,.tok]
    #[{ startOp := 0, endOp := 1, paramsOff := 0, paramsCnt := 2, tokParam := 2 }]
    #[.ret .i64 0 2] #[0,1]

-- Check the altered prefix independently of the generated user procedure.
-- This keeps the kernel from unfolding its lowering once per runtime row.
private def altered := runtimeFuncs.set! ArrayLayout.prepare.toNat destructive

set_option maxRecDepth 131072 in
set_option maxHeartbeats 8000000 in
private theorem altered_wf (tail : List SinterFunc) :
    altered.toList.all (WfFast.check (altered.toList ++ tail)) = true := by
  -- Reuse the runtime proof for the unmodified procedures. Their
  -- checker observes only the callee arities and result types.
  let sig := fun f : SinterFunc => (f.arity,f.retTy)
  let a := (altered.toList ++ tail).toArray
  let b := (runtimeFuncs.toList ++ tail).toArray
  have same : a.map sig = b.map sig := by
    have prefixEq : altered.toList.map sig = runtimeFuncs.toList.map sig := by witness_refl
    apply Array.ext'
    simp [a,b,prefixEq]
  have size : a.size = b.size := by simpa using congrArg Array.size same
  have check : WfFast.check (altered.toList ++ tail) =
      WfFast.check (runtimeFuncs.toList ++ tail) := by
    have eq : checkFuncWf a = checkFuncWf b := by
      funext f
      apply Sinter.Opt.Dce.wf_signatures size
      intro i hi hj
      have entry := congrArg (fun t => t[i]?) same
      simpa [sig,hi,hj] using entry
    rw [← WfFast.check_eq,← WfFast.check_eq] at eq
    simpa only [a,b,List.toList_toArray] using eq
  have replace (p : SinterFunc → Bool) (x : SinterFunc) (hx : p x = true)
      (xs : List SinterFunc) (i : Nat) (ok : xs.all p = true) : (xs.set i x).all p = true := by
    induction xs generalizing i with
    | nil => rfl
    | cons f fs ih =>
      simp only [List.all_cons,Bool.and_eq_true] at ok
      cases i <;> simp [hx,ok.1,ok.2,ih _ ok.2]
  rw [check,altered,Array.toList_set!]
  exact replace _ _ (by witness_refl) _ _ (runtimeFuncs_wf tail)

-- The mutant differs in a single procedure. Its well-formedness check
-- already certifies successful decoding, so interpreter replay can use
-- that proof for the whole program instead of decoding the runtime again.
private theorem ready_of_wf {m : SinterModule} (ok : checkModuleWf m = true) :
    ready m.funcs.toList = true := by
  rw [checkModuleWf_eq_fast, checkModuleWfFast, Bool.and_eq_true,
      WfFast.checkArray_eq, ← WfFast.check_eq] at ok
  apply List.all_eq_true.mpr
  intro f hf
  have h := List.all_eq_true.mp ok.2 f hf
  unfold WfFast.check at h
  cases e : f.decodeAllSlots with
  | some => rfl
  | none => simp [e, WfFast.slices, WfFast.checkSlices] at h

private def destructiveModule :=
  {cowModule with funcs := cowModule.funcs.set! ArrayLayout.prepare.toNat destructive}

set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
private theorem destructive_wf : checkModuleWf destructiveModule = true := by
  rw [checkModuleWf_eq_fast, checkSuffix_eq altered altered_wf _ (by witness_refl),
      checkSuffix, Bool.and_eq_true]
  refine ⟨by decide +kernel, ?_⟩
  check_next_proc
  decide +kernel

set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem tooth_array_ssa_refuses_destructive_update :
    let m := { cowModule with funcs := cowModule.funcs.set! ArrayLayout.prepare.toNat destructive }
    checkModuleWf m = true ∧ inspectCow m = false := by
  refine ⟨destructive_wf, ?_⟩
  change inspectCow destructiveModule = false
  unfold inspectCow
  rw [eval_ready _ _ (ready_of_wf destructive_wf)]
  decide +kernel

/-- The alternate dynamic scan is impossible for any nonempty raw
    suffix, even for an object whose tag equals the reserved array tag. -/
theorem raw_excludes_dynamic (h : UInt64) (tail : unpackHdrNumRawWords h ≠ 0) :
    evalCmp .eq false (h >>> 32) Perceus.arrayObjTag.toUInt64 = 0 := by
  have ne : h >>> 32 ≠ Perceus.arrayObjTag.toUInt64 := by
    intro eq
    have high := congrArg UInt64.toNat eq
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      show (32 : UInt64).toNat % 64 = 32 from rfl,
      show Perceus.arrayObjTag.toUInt64.toNat = 65533 from rfl] at high
    have noCounts : h >>> 48 = 0 := by
      apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
        show (48 : UInt64).toNat % 64 = 48 from rfl, show (0 : UInt64).toNat = 0 from rfl]
      omega
    apply tail
    unfold unpackHdrNumRawWords Perceus.unpackObjNumRawWords Perceus.unpackObjNFields
    rw [noCounts]
    rfl
  simp [evalCmp, ne]

/-- #tooth A tag-only dispatch would treat this raw slot as a length. -/
theorem tooth_array_tag_with_raw :
    let h := packSplitHdr 1 Perceus.arrayObjTag 0 1
    unpackHdrTag h = Perceus.arrayObjTag ∧ unpackHdrNumRawWords h = 1 ∧
    evalCmp .eq false (h >>> 32) Perceus.arrayObjTag.toUInt64 = 0 :=
  by decide +kernel

end Sinter.Runtime

/-! Execute the linked replicate procedure via the normal ANF lowering.
For a box the caller keeps one reference in addition to the n slots.
Even an empty array must consume the reference passed to replicate. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000
namespace Sinter.Runtime.ReplicateTest
open Sinter.Ir Sinter.Perceus

private def driver (n : UInt64) (boxed : Bool) : AnfFunDecl :=
  { name := "replicate_test", params := []
    body := if boxed then
      .letVal 0 (.ctorBox 17 [.scalar 23]) <|
      .dup 0 <|
      .letVal 1 (.arrayReplicate (.scalar n) (.var 0)) <|
      .letVal 2 (.ctorBox 18 [.var 0, .var 1]) (.ret (.var 2))
    else
      .letVal 0 (.arrayReplicate (.scalar n) (.scalar 700)) (.ret (.var 0)) }

private def linked (n : UInt64) (boxed : Bool) :=
  lowerAnfToSinterModule ⟨[driver n boxed], 0⟩ runtimeFuncs

private def verify (n : UInt64) (boxed : Bool) : Bool :=
  match evalModulePredecoded 1800 (linked n boxed) [] (mkFreshHeapArenas 2048 64) with
  | some (ret, heap :: _) =>
    let read := fun (off : UInt64) =>
      Slab.baReadU64LE ⟨⟨(heap.drop off.toNat).take 8⟩⟩ 0
    let a := if boxed then read (ret + 16) else ret
    let v := if boxed then read (ret + 8) else tagScalar 700
    let rc := !boxed || (read v == packObjHdr (n+1).toUInt32 17 1 && read (v+8) == tagScalar 23)
    rc && read (a+8) == n && read (a+16) == n &&
      (List.range n.toNat).all fun i => read (a+24+i.toUInt64*8) == v
  | _ => false

theorem zero_immediate : verify 0 false = true := by
  unfold verify
  rw [eval_runtime _ _ (by witness_refl)]
  decide +kernel

theorem many_immediate : verify 8 false = true := by
  unfold verify
  rw [eval_runtime _ _ (by witness_refl)]
  decide +kernel

theorem zero_boxed : verify 0 true = true := by
  unfold verify
  rw [eval_runtime _ _ (by witness_refl)]
  decide +kernel

theorem many_boxed : verify 4 true = true := by
  unfold verify
  rw [eval_runtime _ _ (by witness_refl)]
  decide +kernel

end Sinter.Runtime.ReplicateTest
