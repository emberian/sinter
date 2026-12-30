/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.SsaLiveness

set_option autoImplicit false
namespace Sinter.Ir
open Sinter.Ir.Slab

/-- Full procedure well-formedness check (`16 B` slab geometry + global SSA dominance + linear tokens + coarse `ObservePt` slack). -/
def checkFuncSlices (mods : Array SinterFunc) (fn : SinterFunc)
    (slices : Option (Array (List SinterSlot))) : Bool :=
  fn.blocks.size > 0 &&
  fn.regTypes.size == fn.numRegs.toNat &&
  (fn.opExt.isEmpty || fn.opExt.size == fn.numOps.toNat) &&
  fn.opsSlab.size == 16 * fn.numOps.toNat &&
  match slices with
  | none => false
  | some bSlices =>
    checkObserveBoundedSlices fn bSlices && Liveness.valid fn bSlices &&
    match computeDomDefsFromSlices fn bSlices with
    | none => false
    | some domIn =>
      (List.range fn.blocks.size).all fun bi =>
        checkBlockWfSlice mods fn bi fn.blocks[bi]! bSlices[bi]! domIn[bi]!

def checkFuncWf (mods : Array SinterFunc) (fn : SinterFunc) : Bool :=
  checkFuncSlices mods fn fn.blockSlices

/-- Full module well-formedness check (`toList.all` avoids `Array.all`'s `USize` kernel blocker). -/
def checkModuleWf (m : SinterModule) : Bool :=
  m.entryFunc.toNat < m.funcs.size &&
  m.funcs.toList.all (checkFuncWf m.funcs)

/-! ## `#tooth` Mutation-Sensitivity Witnesses (Stale Linear Token & Unobserved Loop Refusal) -/

/-- Valid minimal function: reads from view 0, mutates view 0 (`tok0 → tok1`), reads under `tok1`, returns. -/
def sampleValidFunc : SinterFunc :=
  SinterFunc.ofSlots "valid_tok" 1 .i64
    #[.i64, .tok, .i64, .tok, .i64]
    #[{ startOp := 0, endOp := 4, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.sliceLoad .w64 true 2 0 0 1 0,
      .sliceStore .w64 3 0 0 2 1 8,
      .sliceLoad .w64 true 4 0 0 3 8,
      .ret .i64 4 3]
    #[0]

/-- Mutated function (`#tooth` #1): attempts to reuse stale `tok0` (`reg 1`) AFTER `sliceStore` consumed `1 → 3`! -/
def sampleStaleTokFunc : SinterFunc :=
  SinterFunc.ofSlots "stale_tok" 1 .i64
    #[.i64, .tok, .i64, .tok, .i64]
    #[{ startOp := 0, endOp := 4, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.sliceLoad .w64 true 2 0 0 1 0,
      .sliceStore .w64 3 0 0 2 1 8,
      .sliceLoad .w64 true 4 0 0 1 8,  -- STALE token 1!
      .ret .i64 4 3]
    #[0]

/-- Mutated function (`#tooth` #2): attempts to use a `ShapeGuard` bound to `tok0` (`reg 1`) AFTER `sliceStore`
    mutated the heap (`1 → 4`), defeating V8 CVE-2021-30632 across-mutation shape confusion! -/
def sampleStaleShapeGuardFunc : SinterFunc :=
  SinterFunc.ofSlots "stale_shape_guard" 1 .i64
    #[.i64, .tok, .shapeGuard, .i64, .tok, .i64]
    #[{ startOp := 0, endOp := 5, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.shapeGuard 2 0 1 42,
      .const64 .i64 3 99,
      .sliceStore .w64 4 0 0 3 1 0,    -- mutates heap: tok 1 -> tok 4!
      .shapeLoad 5 0 2 4 0,            -- guard 2 was bound to tok 1, NOT tok 4!
      .ret .i64 5 4]
    #[0]

/-- Mutated function (`#tooth` #3): tight self-loop back-edge with NO `observePt`! -/
def sampleUnobservedLoopFunc : SinterFunc :=
  SinterFunc.ofSlots "unobserved_loop" 1 .i64
    #[.i64, .tok]
    #[{ startOp := 0, endOp := 1, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.br 0 0 1 1]
    #[0]

theorem sampleValidFunc_accepted :
    checkModuleWf { funcs := #[sampleValidFunc], entryFunc := 0 } = true := rfl

theorem tooth_stale_token_use_refused :
    checkModuleWf { funcs := #[sampleStaleTokFunc], entryFunc := 0 } = false := rfl

theorem tooth_stale_shape_guard_refused :
    checkModuleWf { funcs := #[sampleStaleShapeGuardFunc], entryFunc := 0 } = false := rfl

theorem tooth_unobserved_backedge_refused :
    checkModuleWf { funcs := #[sampleUnobservedLoopFunc], entryFunc := 0 } = false := rfl

/-- A table consumes a PC even though its extension word is zero. Check
    the neighboring atomic operands through both slab readers. -/
theorem mixed_slot_extensions :
    let cas := SinterSlot.atomicCas64 1 2 .acqRel 0 3 4 5 6 8
    let table := SinterSlot.brTable 1 0 2 3 4
    let rmw := SinterSlot.atomicRmw64 .or64 7 8 .acqRel 0 9 10 11 16
    let f := SinterFunc.ofSlots "mixed" 0 .i64 #[] #[] #[cas,table,rmw] #[]
    f.opExt = #[cas.encodeExt,0,rmw.encodeExt] ∧
      f.getSlot? 1 = some table ∧ f.getSlot? 2 = some rmw ∧
      f.decodeAllSlots = some [cas,table,rmw] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

/-- Both targets read a dominating value, including the default successor. -/
def tableExample (target fallback count : UInt16) : SinterFunc :=
  SinterFunc.ofSlots "table" 1 .i64 #[.i64, .tok, .tok, .tok]
    #[⟨0, 1, 0, 1, 1⟩, ⟨1, 2, 0, 0, 2⟩, ⟨2, 3, 0, 0, 3⟩]
    #[.brTable 0 1 count fallback 1, .ret .i64 0 2, .ret .i64 0 3] #[0, target]

theorem tableExample_accepted :
    checkModuleWf ⟨#[tableExample 1 2 1], 0, ByteArray.empty⟩ = true := by decide +kernel

/-- #tooth. Reject an out-of-function entry, an invalid default and a short slab. -/
theorem tooth_table_targets_refused :
    checkModuleWf ⟨#[tableExample 3 2 1], 0, ByteArray.empty⟩ = false ∧
    checkModuleWf ⟨#[tableExample 1 3 1], 0, ByteArray.empty⟩ = false ∧
    checkModuleWf ⟨#[tableExample 1 2 2], 0, ByteArray.empty⟩ = false := by decide +kernel

end Sinter.Ir

/-! Sequential decode and random access agree on every valid slab.
Both the runtime slice validator and native simulation use this bridge. -/
namespace Sinter.Ir.SinterFunc
open Sinter.Ir.Slab
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

private theorem u64_from_u32_le (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
     ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32)) =
    (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
     (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
             UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
             UInt8.toBitVec_toUInt64, BitVec.getLsbD_or,
             BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp (disch := omega) [h, hi, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · simp (disch := omega) [h, Nat.sub_sub, Nat.sub_lt_iff_lt_add]

theorem baGetBang_eq_list (b : ByteArray) (i : Nat) (hi : i < b.size) :
    b.get! i = b.data.toList[i]'(by simpa using hi) := by
  change (if h : i < b.data.size then b.data[i] else (0 : UInt8)) = _
  change i < b.data.size at hi
  rw [dite_eq_left hi]; rfl

private theorem decodeSlotsStream_getSlot :
    ∀ (ext : Array UInt64) (n : Nat) (bs : List UInt8) (pc : Nat) (slots : List SinterSlot),
      SinterFunc.decodeSlotsStream ext n bs pc = some slots →
      slots.length = n ∧ bs.length = 16 * n ∧
      ∀ (i : Nat) (hi : i < slots.length),
        let b (k : Nat) := bs[16 * i + k]?.getD 0
        let w0 : UInt64 :=
          (b 0).toUInt64 ||| ((b 1).toUInt64 <<< 8) ||| ((b 2).toUInt64 <<< 16) ||| ((b 3).toUInt64 <<< 24) |||
          ((b 4).toUInt64 <<< 32) ||| ((b 5).toUInt64 <<< 40) ||| ((b 6).toUInt64 <<< 48) ||| ((b 7).toUInt64 <<< 56)
        let w1 : UInt64 :=
          (b 8).toUInt64 ||| ((b 9).toUInt64 <<< 8) ||| ((b 10).toUInt64 <<< 16) ||| ((b 11).toUInt64 <<< 24) |||
          ((b 12).toUInt64 <<< 32) ||| ((b 13).toUInt64 <<< 40) ||| ((b 14).toUInt64 <<< 48) ||| ((b 15).toUInt64 <<< 56)
        SinterSlot.decodeSlot w0 w1 (ext[pc+i]?.getD 0) = some slots[i]
  | _, 0, [], _, slots, h => by
    simp only [SinterFunc.decodeSlotsStream, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, fun _ hi => nomatch hi⟩
  | _, 0, _ :: _, _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | ext, n + 1, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
           c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: rest, pc, slots, h => by
    unfold SinterFunc.decodeSlotsStream at h
    dsimp only at h
    cases hsl : SinterSlot.decodeSlot _ _ _ with
    | none => rw [hsl] at h; cases h
    | some sl =>
      rw [hsl] at h
      cases htl : SinterFunc.decodeSlotsStream ext n rest (pc+1) with
      | none => rw [htl] at h; cases h
      | some tl =>
        rw [htl] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hLen, hBsLen, hRest⟩ := decodeSlotsStream_getSlot ext n rest (pc+1) tl htl
        refine ⟨by simp [hLen], by simp [hBsLen]; omega, ?_⟩
        intro i hi
        cases i with
        | zero => simpa using hsl
        | succ i' =>
          have hi' : i' < tl.length := by simpa using hi
          have hr := hRest i' hi'
          rw [show 16 * (i' + 1) = 16 * i' + 16 by omega]
          rw [show pc + (i' + 1) = pc + 1 + i' by omega]
          exact hr
  | _, _ + 1, [], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _, _, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _, _ + 1, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, _, h => by simp [SinterFunc.decodeSlotsStream] at h

/-- Connecting `decodeAllSlots` (used by `CheckNative`) to `getSlot?` (used by `Sem.stepState`). -/
theorem getSlot?_of_decode {fn : SinterFunc} {slots : List SinterSlot}
    (hDec : fn.decodeAllSlots = some slots) (i : Nat) (hi : i < slots.length) :
    fn.getSlot? i = some slots[i] := by
  rw [decode_spec] at hDec
  obtain ⟨hLen, hBsLen, hAt⟩ := decodeSlotsStream_getSlot fn.opExt fn.numOps.toNat fn.opsSlab.data.toList 0 slots hDec
  have hSz : fn.opsSlab.size = 16 * fn.numOps.toNat := by
    change fn.opsSlab.data.size = _; rw [← Array.length_toList, hBsLen]
  have hiOp : i < fn.numOps.toNat := by omega
  have hBound : 16 * (i + 1) ≤ fn.opsSlab.size := by omega
  unfold SinterFunc.getSlot?
  rw [ite_eq_left ⟨hiOp, hBound⟩]
  have hGet (k : Nat) (hk : k < 16) :
      fn.opsSlab.get! (16 * i + k) = fn.opsSlab.data.toList[16 * i + k]?.getD 0 := by
    have hlt : 16 * i + k < fn.opsSlab.size := by omega
    have hltL : 16 * i + k < fn.opsSlab.data.toList.length := by simpa using hlt
    rw [baGetBang_eq_list _ _ hlt, List.getElem?_eq_getElem hltL, Option.getD_some]
  have hW0 : baReadU64LE fn.opsSlab (16 * i) =
      let b (k : Nat) := fn.opsSlab.data.toList[16 * i + k]?.getD 0
      (b 0).toUInt64 ||| ((b 1).toUInt64 <<< 8) ||| ((b 2).toUInt64 <<< 16) ||| ((b 3).toUInt64 <<< 24) |||
      ((b 4).toUInt64 <<< 32) ||| ((b 5).toUInt64 <<< 40) ||| ((b 6).toUInt64 <<< 48) ||| ((b 7).toUInt64 <<< 56) := by
    unfold baReadU64LE baReadU32LE
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    have h0 := hGet 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [h0, hGet 1 (by omega), hGet 2 (by omega), hGet 3 (by omega),
               hGet 4 (by omega), hGet 5 (by omega), hGet 6 (by omega), hGet 7 (by omega),
               Nat.add_zero, Nat.add_assoc]
    exact u64_from_u32_le _ _ _ _ _ _ _ _
  have hW1 : baReadU64LE fn.opsSlab (16 * i + 8) =
      let b (k : Nat) := fn.opsSlab.data.toList[16 * i + k]?.getD 0
      (b 8).toUInt64 ||| ((b 9).toUInt64 <<< 8) ||| ((b 10).toUInt64 <<< 16) ||| ((b 11).toUInt64 <<< 24) |||
      ((b 12).toUInt64 <<< 32) ||| ((b 13).toUInt64 <<< 40) ||| ((b 14).toUInt64 <<< 48) ||| ((b 15).toUInt64 <<< 56) := by
    unfold baReadU64LE baReadU32LE
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [show 16 * i + 8 + 1 = 16 * i + 9 by omega, show 16 * i + 8 + 2 = 16 * i + 10 by omega,
               show 16 * i + 8 + 3 = 16 * i + 11 by omega, show 16 * i + 8 + 4 = 16 * i + 12 by omega,
               show 16 * i + 12 + 1 = 16 * i + 13 by omega, show 16 * i + 12 + 2 = 16 * i + 14 by omega,
               show 16 * i + 12 + 3 = 16 * i + 15 by omega,
               hGet 8 (by omega), hGet 9 (by omega), hGet 10 (by omega), hGet 11 (by omega),
               hGet 12 (by omega), hGet 13 (by omega), hGet 14 (by omega), hGet 15 (by omega)]
    exact u64_from_u32_le _ _ _ _ _ _ _ _
  rw [hW0, hW1]
  simpa only [Nat.zero_add] using hAt i hi

theorem length_of_decode {fn : SinterFunc} {slots : List SinterSlot}
    (h : fn.decodeAllSlots = some slots) : slots.length = fn.numOps.toNat :=
  (decodeSlotsStream_getSlot fn.opExt fn.numOps.toNat fn.opsSlab.data.toList 0 slots (fn.decode_spec.symm.trans h)).1

theorem getSlot?_eq_getElem? {fn : SinterFunc} {slots : List SinterSlot}
    (h : fn.decodeAllSlots = some slots) (i : Nat) : fn.getSlot? i = slots[i]? := by
  by_cases hi : i < slots.length
  · rw [getSlot?_of_decode h i hi, List.getElem?_eq_getElem hi]
  · rw [List.getElem?_eq_none (Nat.le_of_not_gt hi)]
    simp [getSlot?, ← length_of_decode h, hi]

/-- For sequential validators in the kernel, share one decoded list
    instead of walking the slab for each byte at each PC. Malformed slabs
    keep the exact semantics of the partial random-access decoder. -/
def indexedReader (f : SinterFunc) : Nat → Option SinterSlot :=
  match f.decodeAllSlots with
  | some slots => (TailIndex.ofList slots).get?
  | none => f.getSlot?

/-- Compiled validators use constant-time random access. -/
def slotReader := getSlot?

theorem slotReader_eq : @slotReader = @getSlot? := rfl

theorem indexedReader_eq : @indexedReader = @slotReader := by
  funext f i
  unfold indexedReader slotReader
  cases eq : f.decodeAllSlots with
  | some xs => simpa using (getSlot?_eq_getElem? eq i).symm
  | none => rfl

end Sinter.Ir.SinterFunc
