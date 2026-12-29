-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.IncineratorGc

/-! Shared lease arithmetic and the SIMD instruction sequence used by
    both the single-view collector and the linked heap runtime. -/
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

#trjitt_verify_axioms ctz_bound
#trjitt_verify_axioms blsr_clears_ctz_and_preserves_others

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

#trjitt_verify_axioms pack_eq
#trjitt_verify_axioms simd128_sweep_eq_bitwise_sweep

/-- Sweep two bitmap words at displacement d using five consecutive
    vector registers followed by two store tokens. -/
def sweepPairAt (base zero t r : VReg) (d : UInt32) : List SinterSlot :=
  [.sliceLoad .w128 true r 0 base t d,
   .sliceLoad .w128 true (r+1) 0 base t (256+d),
   .sliceLoad .w128 true (r+2) 0 base t (512+d),
   .fpSimd FpSimdOp.v128Or.code (r+3) (r+1) (r+2) noReg 0,
   .fpSimd FpSimdOp.v128And.code (r+4) r (r+3) noReg 0,
   .sliceStore .w128 (r+5) 0 base (r+4) t d,
   .sliceStore .w128 (r+6) 0 base zero (r+5) (512+d)]

end Sinter.Runtime.IncineratorFastInline
