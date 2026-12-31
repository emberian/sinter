/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.SinterSsa
import Sinter.Ir.Sem

set_option autoImplicit false

set_option Elab.async false
namespace Sinter.Runtime.IncineratorGc
open Sinter.Ir

/-! ## Segment geometry -/

def segOffsetMask : UInt64 := 0x7FFF
def segBaseMask : UInt64 := ~~~segOffsetMask
def allOnes : UInt64 := 0xffffffffffffffff
def bit (x : UInt64) (i : Nat) : Bool := x.toBitVec.getLsbD i
def tzcnt (mask : UInt64) : Nat := mask.toBitVec.ctz.toNat

theorem tzcnt_first (x : UInt64) (h : tzcnt x < 64) :
    bit x (tzcnt x) = true ∧ ∀ i, i < tzcnt x → bit x i = false := by
  refine ⟨BitVec.getLsbD_true_ctz_of_ne_zero ?_, fun _ hi => BitVec.getLsbD_false_of_lt_ctz hi⟩
  intro hz
  unfold tzcnt at h
  rw [hz, BitVec.ctz_zero] at h
  exact (Nat.lt_irrefl 64) h

def sweepWord64 (a p m : UInt64) : UInt64 := a &&& (p ||| m)

private theorem test_shifted_bit (x : UInt64) (i : Nat) (hi : i < 64) :
    (((x >>> i.toUInt64) &&& 1) == 1) = bit x i := by
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, ← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight,
      show i.toUInt64.toNat = i from UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
      Nat.mod_eq_of_lt hi, Nat.shiftRight_eq_div_pow,
      show (1 : UInt64).toNat = 2^1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  change x.toNat / 2^i % 2 = 1 ↔ x.toNat.testBit i = true
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]

/-- The actual SinterSSA CTZ operator agrees with the bitmap search for
    every mask, including the width sentinel on an exhausted word. -/
theorem evalAlu_ctz64 (x y : UInt64) :
    evalAlu .ctz64 x y = some (tzcnt x).toUInt64 := by
  let p := fun i : Nat => ((x >>> i.toUInt64) &&& 1) == 1
  change some (evalBitCtz64 x) = _
  unfold evalBitCtz64
  by_cases hz : x.toBitVec = 0#64
  · have miss : (List.range 64).find? p = none := by
      apply List.find?_range_eq_none.mpr
      intro i hi
      dsimp only [p]
      rw [test_shifted_bit x i hi]
      simp [bit, hz]
    rw [miss, tzcnt, hz, BitVec.ctz_zero]
    rfl
  · have lt : tzcnt x < 64 := (BitVec.ctz_lt_iff_ne_zero (x := x.toBitVec)).mpr hz
    obtain ⟨hit, earlier⟩ := tzcnt_first x lt
    have found : (List.range 64).find? p = some (tzcnt x) := by
      apply List.find?_range_eq_some.mpr
      refine ⟨(test_shifted_bit x _ lt).trans hit, List.mem_range.mpr lt, ?_⟩
      intro j hj
      dsimp only [p]
      rw [test_shifted_bit x j (Nat.lt_trans hj lt), earlier j hj]
      rfl
    rw [found]

end Sinter.Runtime.IncineratorGc


/-! Shared lease arithmetic and the SIMD instruction sequence used by
    the linked heap runtime. -/
set_option autoImplicit false
namespace Sinter.Runtime.IncineratorFastInline
open Sinter.Ir Sinter.Runtime.IncineratorGc Sinter.Isa.FloatSimd

abbrev ctz64 := tzcnt
abbrev testBit := bit

theorem ctz_bound {m : UInt64} (hm : m ≠ 0) : ctz64 m < 64 := by
  have h : m.toBitVec ≠ 0#64 := fun e => hm (UInt64.toBitVec_inj.mp e)
  exact BitVec.ctz_lt_iff_ne_zero.mpr h

theorem blsr_clears_ctz_and_preserves_others (m : UInt64) (hm : m ≠ 0) :
    let b := ctz64 m
    testBit m b = true ∧ testBit (m &&& (m - 1)) b = false ∧
    ∀ j, j ≠ b → j < 64 → testBit (m &&& (m - 1)) j = testBit m j := by
  have hb := ctz_bound hm
  obtain ⟨hit, lower⟩ := tzcnt_first m hb
  have dec (i : Nat) (hi : i < 64) :
      bit (m - 1) i = !(bit m i ^^ decide (∃ j < i, bit m j = true)) := by
    change (m.toBitVec - 1#64).getLsbD i = _
    rw [← BitVec.not_neg, BitVec.getLsbD_not, BitVec.getLsbD_neg]
    simp only [hi, decide_true, Bool.true_and, bit]
    rfl
  have andBit (j : Nat) : bit (m &&& (m - 1)) j = (bit m j && bit (m - 1) j) :=
    BitVec.getLsbD_and
  refine ⟨hit, ?_, fun j ne hj => ?_⟩
  · have no : ¬∃ j < tzcnt m, bit m j = true := by
      rintro ⟨j, hj, bad⟩
      rw [lower j hj] at bad
      contradiction
    simp only [testBit, ctz64, andBit, dec _ hb, no, hit, decide_false]
    rfl
  · unfold testBit
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · rw [andBit, lower j lt, Bool.false_and]
    · have yes : ∃ i < j, bit m i = true := ⟨_, gt, hit⟩
      rw [andBit, dec j hj, decide_eq_true yes]
      cases bit m j <;> rfl

def popFreeBitBlsr (m : UInt64) : Nat × UInt64 := (ctz64 m, m &&& (m - 1))

private theorem pack_eq (lo hi : UInt64) :
    packV128 lo hi = hi.toBitVec ++ lo.toBitVec := by
  unfold packV128
  rw [BitVec.or_comm, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  rfl

/-- The opcodes used below, including the intermediate unpack and repack. -/
theorem simd128_sweep_eq_bitwise_sweep (al ah pl ph ml mh : UInt64) :
    (do
      let (l, h) ← evalFpSimdCode FpSimdOp.v128Or.code pl ph ml mh 0 0 0
      evalFpSimdCode FpSimdOp.v128And.code al ah l h 0 0 0) =
    some (sweepWord64 al pl ml, sweepWord64 ah ph mh) := by
  change some (unpackV128 (packV128 al ah &&&
    packV128 (unpackV128 (packV128 pl ph ||| packV128 ml mh)).1
             (unpackV128 (packV128 pl ph ||| packV128 ml mh)).2)) = _
  have unpack (lo hi : UInt64) : unpackV128 (packV128 lo hi) = (lo, hi) := by
    rw [pack_eq]
    exact Prod.ext (congrArg UInt64.ofBitVec BitVec.extractLsb'_append_eq_right)
      (congrArg UInt64.ofBitVec BitVec.extractLsb'_append_eq_left)
  have hOr : packV128 pl ph ||| packV128 ml mh = packV128 (pl ||| ml) (ph ||| mh) := by
    rw [pack_eq, pack_eq, pack_eq]
    exact BitVec.or_append
  have hAnd (l h : UInt64) : packV128 al ah &&& packV128 l h = packV128 (al &&& l) (ah &&& h) := by
    rw [pack_eq, pack_eq, pack_eq]
    exact BitVec.and_append
  rw [hOr, unpack, hAnd, unpack]
  rfl

/-- The two scalar inputs to the summary and population reductions are
    exactly the words written back, in address order. -/
theorem extract_swept_pair (lo hi : UInt64) :
    evalFpSimdCode FpSimdOp.v128Extract64.code lo hi 0 0 0 0 0 = some (lo, 0) ∧
    evalFpSimdCode FpSimdOp.v128Extract64.code lo hi 0 0 0 0 1 = some (hi, 0) := by
  change some (UInt64.ofBitVec ((packV128 lo hi).extractLsb' 0 64), 0) = _ ∧
         some (UInt64.ofBitVec ((packV128 lo hi).extractLsb' 64 64), 0) = _
  rw [pack_eq, BitVec.extractLsb'_append_eq_right, BitVec.extractLsb'_append_eq_left]
  exact ⟨rfl,rfl⟩

/-- Five consecutive vector registers followed by two store tokens and
    two scalar results. Neither reduction needs to read the heap again. -/
def sweepPairAt (base zero t r : VReg) (d : UInt32) : List SinterSlot :=
  [.sliceLoad .w128 true r 0 base t d,
   .sliceLoad .w128 true (r+1) 0 base t (256+d),
   .sliceLoad .w128 true (r+2) 0 base t (512+d),
   .fpSimd FpSimdOp.v128Or.code (r+3) (r+1) (r+2) noReg 0,
   .fpSimd FpSimdOp.v128And.code (r+4) r (r+3) noReg 0,
   .sliceStore .w128 (r+5) 0 base (r+4) t d,
   .sliceStore .w128 (r+6) 0 base zero (r+5) (512+d),
   .fpSimd FpSimdOp.v128Extract64.code (r+7) (r+4) noReg noReg 0,
   .fpSimd FpSimdOp.v128Extract64.code (r+8) (r+4) noReg noReg 1]

end Sinter.Runtime.IncineratorFastInline
