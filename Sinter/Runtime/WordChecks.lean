-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.BigNat

set_option autoImplicit false
namespace Sinter.Runtime.BigNat
open Sinter.Ir

/-- For a narrow conversion it is safe to use just the low digit, even
    when the original Nat was much larger than one word. -/
theorem low_mask (n w : Nat) (hw : w ≤ 64) :
    n.toUInt64.toNat &&& (2^w - 1) = (BitVec.ofNat w n).toNat := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hw)

/-- Test only the selected limb. The natural-number model zero-extends
    every missing digit. -/
theorem test_limb (x k : Nat) :
    ((x >>> (64 * (k / 64))) % 2^64).testBit (k % 64) = x.testBit k := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    Nat.div_add_mod k 64, decide_eq_true (Nat.mod_lt k (by decide)), Bool.true_and]

theorem masked_bit (x k : Nat) :
    x &&& (1 <<< k) = if x.testBit k then 1 <<< k else 0 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases eq : k = i
  · subst i
    split <;> simp_all [Nat.testBit_two_pow]
  · split <;> simp [Nat.testBit_two_pow, eq]

private def reducePair (p : UInt64 × UInt64) (m : Nat) :=
  (p.1.toNat + 2^64 * (p.2.toNat % m)) % m

private theorem reducePair_eq (p : UInt64 × UInt64) (m : Nat) :
    reducePair p m = (p.1.toNat + 2^64 * p.2.toNat) % m := by
  unfold reducePair
  rw [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod]

theorem reduce_product (x y : UInt64) (m : Nat) :
    reducePair (evalWide .umulWide64 x y 0) m = x.toNat * y.toNat % m := by
  rw [reducePair_eq, wide_product]

theorem reduce_sum (x y : UInt64) (m : Nat) :
    reducePair (evalWide .addCarry64 x y 0) m = (x.toNat + y.toNat) % m := by
  rw [reducePair_eq, (adc x y 0 (by decide)).1]
  rfl

/-- The reciprocal rounds down. For any two-word dividend the estimate
    cannot overshoot and the residual needs at most one subtraction. -/
theorem barrett_correct (x m : Nat) (hx : x < 2^128) (hm : 2 ≤ m) :
    let q := x * (2^128 / m) / 2^128
    let r := x - q*m
    q*m ≤ x ∧ r < 2*m ∧ (if r ≥ m then r-m else r) = x % m := by
  let b : Nat := 2^128
  let u := b / m
  let q := x * u / b
  have hb : 0 < b := by decide
  have pos : 0 < m := by omega
  have lo : u*m ≤ b := Nat.div_mul_le_self b m
  have hi : b < (u+1)*m := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self u)
  have lq : q*b ≤ x*u := Nat.div_mul_le_self _ _
  have hq : x*u < (q+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self q)
  have lower : q*m ≤ x := by
    apply Nat.le_of_mul_le_mul_right _ hb
    calc
      q*m*b = q*b*m := Nat.mul_right_comm _ _ _
      _ ≤ x*u*m := Nat.mul_le_mul_right _ lq
      _ ≤ x*b := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ lo
  have upper : x < (q+2)*m := by
    have e : x*(u+1) < (q+2)*b := by
      rw [Nat.mul_succ]
      rw [Nat.succ_mul] at hq ⊢
      rw [Nat.succ_mul]
      change x < b at hx
      omega
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    calc
      x*b ≤ x*((u+1)*m) := Nat.mul_le_mul_left _ (Nat.le_of_lt hi)
      _ = x*(u+1)*m := (Nat.mul_assoc _ _ _).symm
      _ < (q+2)*b*m := Nat.mul_lt_mul_of_pos_right e pos
      _ = (q+2)*m*b := Nat.mul_right_comm _ _ _
  rw [Nat.add_mul] at upper
  change q*m ≤ x ∧ x-q*m < 2*m ∧ (if x-q*m ≥ m then x-q*m-m else x-q*m) = x%m
  have rem : x%m = (x-q*m)%m := by
    conv => lhs; rw [← Nat.sub_add_cancel lower, Nat.add_mul_mod_self_right]
  refine ⟨lower,by omega,?_⟩
  rw [rem]
  split
  · rw [Nat.mod_eq_sub_mod (by omega : m ≤ x-q*m), Nat.mod_eq_of_lt (by omega)]
  · exact (Nat.mod_eq_of_lt (by omega)).symm

/-- With carry set, subtracting the modulus fits precisely when the
    low word is strictly smaller than the modulus. -/
theorem carry_guard (lo m : Nat) :
    2^64 + lo - m < 2^64 ↔ lo < m := by omega

end Sinter.Runtime.BigNat
