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

@[inline] instance native : Ops where
  band := (· &&& ·)
  bor := (· ||| ·)
  inv := (~~~·)
  ctz x := x.toNat.trailingZeros
  bit_band x y {i} h := by rw [← band_eq]; exact bit_band x y h
  bit_bor x y {i} h := by rw [← bor_eq]; exact bit_bor x y h
  bit_inv x {i} h := by rw [← inv_eq]; exact bit_inv x h
  ctz_spec {x} hx := by rw [← ctz_eq]; exact ctz_spec hx

end Sinter.Refine.Word
