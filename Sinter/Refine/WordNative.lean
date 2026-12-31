/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Refine.Word

/-! Lean's standard primitive instance. Its equations are checked against
the structural instance. Keep the standard library's choice dependency
out of the generic laws and the portable implementation. -/
set_option autoImplicit false
namespace Sinter.Refine.Word

open Portable

private theorem read_bit (x : UInt64) (i : Nat) :
    x.toBitVec.getLsbD i = bit x.toNat i := by
  rw [← BitVec.testBit_toNat,Nat.testBit_eq_decide_div_mod_eq]; rfl

theorem band_eq (x y : UInt64) : band x y = x &&& y := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [UInt64.toBitVec_and,BitVec.getLsbD_and,read_bit,read_bit,read_bit,bit_band _ _ h]

theorem bor_eq (x y : UInt64) : bor x y = x ||| y := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [UInt64.toBitVec_or,BitVec.getLsbD_or,read_bit,read_bit,read_bit,bit_bor _ _ h]

theorem inv_eq (x : UInt64) : inv x = ~~~x := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i h
  rw [UInt64.toBitVec_not,BitVec.getLsbD_not,read_bit,read_bit,bit_inv _ h,
    decide_eq_true h,Bool.true_and]

theorem ctz_eq (x : UInt64) : ctz x.toNat = x.toNat.trailingZeros := by
  by_cases zero : x = 0
  · subst x; rfl
  obtain ⟨_,b,least⟩ := ctz_spec zero
  symm
  apply Nat.trailingZeros_eq_of_testBit
  · rw [Nat.testBit_eq_decide_div_mod_eq]; exact b
  · intro i lt
    apply Bool.eq_false_iff.mpr
    rw [Nat.testBit_eq_decide_div_mod_eq]
    exact fun h => Nat.not_le_of_lt lt (least _ h)

-- Multiplication by a de Bruijn sequence maps the 64 one-hot words
-- to distinct six-bit indices. Check every entry in the kernel.
private def positions : Array Nat :=
  #[0,1,48,2,57,49,28,3,61,58,50,42,38,29,17,4,
    62,55,59,36,53,51,43,22,45,39,33,30,24,18,12,5,
    63,47,56,27,60,41,37,16,54,35,52,21,44,32,23,11,
    46,26,40,15,34,20,31,10,25,14,19,9,13,8,7,6]

@[inline] private def position (one : UInt64) :=
  positions[((one * 0x03f79d71b4cb0a89) >>> 58).toNat]?.getD 0

private theorem position_mask : ∀ i : Fin 64, position (mask i) = i.val := by
  decide +kernel

@[inline] def wordCtz (x : UInt64) := position (x ^^^ (x &&& (x - 1)))

theorem wordCtz_eq (x : UInt64) : wordCtz x = ctz x.toNat := by
  by_cases hx : x = 0
  · subst x; rfl
  obtain ⟨lt,first,least⟩ := ctz_spec hx
  let i : Fin 64 := ⟨ctz x.toNat,lt⟩
  suffices h : x ^^^ (x &&& (x - 1)) = mask i by
    rw [wordCtz,h,position_mask]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [UInt64.toBitVec_xor,BitVec.getLsbD_xor,read_bit,read_bit,read_bit,
    bit_mask,← band_eq]
  have hb : bit (band x (x-1)).toNat j = true ↔
      bit x.toNat j = true ∧ ctz x.toNat < j := @bit_blsr ops x hx j hj
  change _ = decide (ctz x.toNat = j)
  by_cases e : ctz x.toNat = j
  · subst j
    rw [first, Bool.eq_false_iff.mpr (fun b => Nat.lt_irrefl _ (hb.mp b).2)]
    simp
  · have same : bit (band x (x-1)).toNat j = bit x.toNat j :=
      Bool.eq_iff_iff.mpr ⟨fun b => (hb.mp b).1, fun b =>
        hb.mpr ⟨b,Nat.lt_of_le_of_ne (least _ b) e⟩⟩
    simp [same,e]

@[inline] instance native : Ops where
  band := (· &&& ·)
  bor := (· ||| ·)
  inv := (~~~·)
  ctz := wordCtz
  bit_band x y {i} h := by rw [← band_eq]; exact bit_band x y h
  bit_bor x y {i} h := by rw [← bor_eq]; exact bit_bor x y h
  bit_inv x {i} h := by rw [← inv_eq]; exact bit_inv x h
  ctz_spec {x} hx := by rw [wordCtz_eq]; exact ctz_spec hx

end Sinter.Refine.Word
