/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Allocator
import Sinter.Ir.EvalFast

set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Runtime.Packed
open Sinter.Ir

/-- Little-endian byte predicate used by the scalar decoder. -/
def continuation (w : UInt64) (i : Nat) : Bool :=
  let b := (w.toBitVec >>> (8*i)).setWidth 8
  (b &&& 0xc0#8) == 0x80#8

def scalarCount (w : UInt64) (n : Nat) : UInt64 :=
  (List.range n).foldl (fun acc i => if continuation w i then acc else acc + 1) 0

private def markers (w : UInt64) :=
  (w &&& highBits) &&& ((w <<< 1) ^^^ highBits)

private theorem byte_test : ∀ b : BitVec 8,
    ((b &&& 0xc0#8) == 0x80#8) = (b.getLsbD 7 && !b.getLsbD 6) := by decide +kernel

private theorem high_bit : ∀ i j : Fin 8,
    highBits.toBitVec.getLsbD (8*i.val+j.val) = decide (j.val = 7) := by decide +kernel

private theorem shifted (x : UInt64) (i : Nat) (h : i < 64) :
    ((x >>> i.toUInt64) &&& 1) = if x.toBitVec.getLsbD i then 1 else 0 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and,UInt64.toNat_shiftRight,
      show i.toUInt64.toNat = i from UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      Nat.mod_eq_of_lt h, Nat.shiftRight_eq_div_pow,
      show (1 : UInt64).toNat = 2^1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  change x.toNat / 2^i % 2 = (if x.toNat.testBit i then (1 : UInt64) else 0).toNat
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  split <;> simp_all <;> omega

private theorem marker_bit (w : UInt64) {i : Nat} (hi : i < 8) (j : Nat) (hj : j < 8) :
    ((markers w >>> (8*i+j).toUInt64) &&& 1) =
      if j = 7 ∧ continuation w i = true then 1 else 0 := by
  have mask : highBits.toBitVec.getLsbD (8*i+j) = decide (j = 7) :=
    high_bit ⟨i,hi⟩ ⟨j,hj⟩
  rw [shifted _ _ (by omega),markers,UInt64.toBitVec_and,UInt64.toBitVec_and,
    UInt64.toBitVec_xor,BitVec.getLsbD_and,BitVec.getLsbD_and,BitVec.getLsbD_xor,mask]
  by_cases h : j = 7
  · subst j
    have shift : (w <<< 1).toBitVec = w.toBitVec <<< (1 : Nat) := by
      rw [UInt64.toBitVec_shiftLeft,BitVec.shiftLeft_eq']; rfl
    rw [shift,BitVec.getLsbD_shiftLeft,continuation,byte_test]
    simp [show 8*i+7 < 64 by omega,
      show 8*i+7-1 = 8*i+6 by omega]
  · simp [h]

private def popPrefix (w : UInt64) (n : Nat) :=
  (List.range (8*n)).foldl (fun acc i => acc + ((markers w >>> i.toUInt64) &&& 1)) 0

private theorem pop_step (w : UInt64) {i : Nat} (hi : i < 8) :
    popPrefix w (i+1) = popPrefix w i + (if continuation w i then 1 else 0) := by
  unfold popPrefix
  rw [Nat.mul_succ]
  iterate 8 rw [List.range_succ]
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
  have first := marker_bit w hi 0 (by decide)
  simp only [Nat.add_zero] at first
  rw [first,marker_bit w hi 1 (by decide),
      marker_bit w hi 2 (by decide),marker_bit w hi 3 (by decide),
      marker_bit w hi 4 (by decide),marker_bit w hi 5 (by decide),
      marker_bit w hi 6 (by decide),marker_bit w hi 7 (by decide)]
  simp

private theorem account (w : UInt64) (n : Nat) (hn : n ≤ 8) :
    scalarCount w n + popPrefix w n = n.toUInt64 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have step : scalarCount w (n+1) =
        if continuation w n then scalarCount w n else scalarCount w n + 1 := by
      simp [scalarCount,List.range_succ]
    rw [step,pop_step w hn, Nat.toUInt64,UInt64.ofNat_add,← Nat.toUInt64_eq,
      ← ih (by omega)]
    cases continuation w n <;> simp [UInt64.add_assoc, UInt64.add_comm 1]

/-- The full-word branch of lengthFunc with the actual SSA ALU semantics.
    This identity holds even when the word starts or ends inside a scalar. -/
theorem swar_non_continuations (w : UInt64) :
    (do
      let high ← evalAlu .and64 w highBits
      if high == 0 then return (8 : UInt64)
      let shifted ← evalAlu .shl64 w 1
      let inverse ← evalAlu .xor64 shifted highBits
      let hits ← evalAlu .and64 high inverse
      let count ← evalAlu .popcnt64 hits hits
      evalAlu .sub64 8 count) = some (scalarCount w 8) := by
  have total : scalarCount w 8 + evalBitPopcnt64 (markers w) = 8 := account w 8 (by decide)
  have result := congrArg (fun n => n - evalBitPopcnt64 (markers w)) total
  rw [UInt64.add_sub_cancel] at result
  by_cases h : w &&& highBits = 0
  · have empty : markers w = 0 := by simp [markers,h]
    rw [empty,show evalBitPopcnt64 0 = 0 by decide +kernel,UInt64.sub_zero] at result
    simp [evalAlu,h,result]
  · simp only [evalAlu,bind,Option.bind,beq_iff_eq,h,↓reduceIte]
    exact congrArg some result.symm

-- Aligning a short final word to the high end discards every padding
-- byte. The zero bytes introduced at the low end are never continuations.
private theorem pad_byte (w : UInt64) {d i : Nat} (hd : d < 8) (hi : i < 8) :
    continuation (w <<< (8*d).toUInt64) i =
      if i < d then false else continuation w (i-d) := by
  have hs : ((8*d).toUInt64.toBitVec % 64).toNat = 8*d := by
    change (8*d).toUInt64.toNat % 64 = 8*d
    rw [show (8*d).toUInt64.toNat = 8*d from
      UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),Nat.mod_eq_of_lt (by omega)]
  simp only [continuation,byte_test,BitVec.getLsbD_setWidth,BitVec.getLsbD_ushiftRight,
    UInt64.toBitVec_shiftLeft,BitVec.shiftLeft_eq',hs,BitVec.getLsbD_shiftLeft]
  split
  · simp [show 8*i+7 < 8*d by omega]
  · simp [show 8*i+7 < 64 by omega,show 8*i+6 < 64 by omega,
          show ¬ 8*i+7 < 8*d by omega,show ¬ 8*i+6 < 8*d by omega,
          show 8*i+7-8*d = 8*(i-d)+7 by omega,show 8*i+6-8*d = 8*(i-d)+6 by omega]

private theorem pad_pop (w : UInt64) {d i : Nat} (hd : d < 8) (hi : i ≤ 8) :
    popPrefix (w <<< (8*d).toUInt64) i = popPrefix w (i-d) := by
  induction i with
  | zero => rw [Nat.zero_sub]; rfl
  | succ i ih =>
    rw [pop_step _ hi,ih (by omega),pad_byte _ hd hi]
    split
    · simp [show i-d = 0 by omega,show i+1-d = 0 by omega]
    · rw [show i+1-d = i-d+1 by omega,pop_step _ (by omega)]

/-- The tail path counts precisely the low n bytes for every possible
    value of the unused high bytes of the final allocated word. -/
theorem swar_tail (w : UInt64) (n : Nat) (pos : 0 < n) (short : n < 8) :
    (do
      let pad ← evalAlu .sub64 8 n.toUInt64
      let bits ← evalAlu .shl64 pad 3
      let last ← evalAlu .shl64 w bits
      let high ← evalAlu .and64 last highBits
      let shifted ← evalAlu .shl64 last 1
      let inverse ← evalAlu .xor64 shifted highBits
      let hits ← evalAlu .and64 high inverse
      let count ← evalAlu .popcnt64 hits hits
      evalAlu .sub64 n.toUInt64 count) = some (scalarCount w n) := by
  have shift : ∀ k : Fin 8, k.val ≠ 0 → ((8 - k.val.toUInt64) <<< (3 &&& 63)) &&& 63 =
      (8 * (8-k.val)).toUInt64 := by decide +kernel
  have pad : ((8 - n.toUInt64) <<< (3 &&& 63)) &&& 63 = (8*(8-n)).toUInt64 := by
    exact shift ⟨n,short⟩ (Nat.ne_of_gt pos)
  simp only [evalAlu,bind,Option.bind,pad]
  change some (n.toUInt64 - popPrefix (w <<< (8*(8-n)).toUInt64) 8) = _
  rw [pad_pop _ (by omega) (by decide),show 8-(8-n) = n by omega,
    ← account w n (by omega),UInt64.add_sub_cancel]

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- Pin the mask, load width, branch and accumulator registers in the
    linked procedure to the operations above. -/
theorem length_word_code :
    let f := runtimeFuncs[Perceus.ByteOp.length.idx.toNat]!
    let ops := (f.blockSlices.getD #[])
    ops[0]! = [.const64 .i64 11 highBits, .const64 .i64 12 8,
      .sliceLoad .w64 true 13 0 0 1 Perceus.ArrayLayout.sizeOff, .const64 .i64 14 0,
      .br 1 4 3 1] ∧
    ops[1]! = [.observePt 93 5, .cmp .uge false 15 3 12, .brCond 15 2 7 0 4 7 0 5] ∧
    ops[2]! = [.sliceLoad .w64 true 16 0 2 6 Perceus.ArrayLayout.dataOff,
      .alu .and64 17 16 11, .aluImm .add64 18 2 8, .aluImm .sub64 19 3 8,
      .aluImm .add64 20 4 8, .brCond 17 3 7 0 1 7 3 6] ∧
    ops[3]! = [.aluImm .shl64 21 16 1, .alu .xor64 22 21 11,
      .alu .and64 23 17 22, .alu .popcnt64 24 23 23, .alu .sub64 25 20 24,
      .br 1 10 3 7] ∧
    ops[4]! = [.brCond 3 5 13 0 6 13 0 8] ∧
    ops[5]! = [.alu .sub64 26 12 3, .aluImm .shl64 27 26 3,
      .sliceLoad .w64 true 28 0 2 9 Perceus.ArrayLayout.dataOff, .alu .shl64 29 28 27,
      .alu .and64 30 29 11, .aluImm .shl64 31 29 1, .alu .xor64 32 31 11,
      .alu .and64 33 30 32, .alu .popcnt64 34 33 33, .alu .add64 35 4 3,
      .alu .sub64 36 35 34, .ret .i64 36 9] ∧
    ops[6]! = [.ret .i64 4 10] ∧
    f.getArgs 0 13 = some [0,2,3,4,0,13,14,18,19,20,18,19,25] := by decide +kernel

open Sinter.Ir.Slab in
private def trial (s : String) : Option UInt64 := do
  let bs := s.toUTF8
  let a := (mkFreshHeapArenas 256 64)[0]!
  let bytes := baWriteU64LE a.bytes 128 (packHdr 1 Perceus.byteArrayTag 0)
  let bytes := baWriteU64LE bytes 136 bs.size.toUInt64
  let bytes := baWriteU64LE bytes 144 bs.size.toUInt64
  -- Fill the unused bytes with continuation markers to expose overcounts.
  let bytes := (bytes.extract 0 152) ++ bs ++ ByteArray.mk (Array.replicate (104-bs.size) 0x80)
  let m : SinterModule := {funcs := #[lengthFunc],entryFunc := 0}
  let .returned r .. ← evalIndexed 128 m [128] #[{a with bytes}] | none
  return r

/-- #tooth The last byte of 水 is alone in the second word. The second
    case straddles a word with 🌲 after an entire ASCII word. -/
theorem tooth_utf8_boundaries :
    trial "λ🌲水" = some 3 ∧ trial "abcdefgh1234567🌲λ水" = some 18 ∧
    trial "λ水水" = some 3 ∧ trial "🌲" = some 1 ∧ trial "" = some 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

open Sinter.Ir.Slab in
/-- #tooth Counting all high bits loses the three leading bytes. Skipping
    the final shift subtracts stale continuations from a two-byte string. -/
theorem tooth_wrong_utf8_masks :
    let w := baReadU64LE "λ🌲水".toUTF8 0
    let last := baReadU64LE ("λ".toUTF8 ++ ByteArray.mk (Array.replicate 6 0x80)) 0
    (8 : UInt64) - evalBitPopcnt64 (markers w) = 3 ∧ (8 : UInt64) - evalBitPopcnt64 (w &&& highBits) ≠ 3 ∧
    (2 : UInt64) - evalBitPopcnt64 (markers (last <<< 48)) = 1 ∧ (2 : UInt64) - evalBitPopcnt64 (markers last) ≠ 1 :=
  by decide +kernel

end Sinter.Runtime.Packed
