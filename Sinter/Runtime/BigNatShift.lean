-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.BigNatSpec

set_option autoImplicit false
namespace Sinter.Runtime.BigNat

/-- Common cross-word operation of the two shift loops. Right shifts
    traverse high-to-low, with complementary counts, and handle k=0
    separately because the native shift instructions mask the count. -/
def splitShift (x : UInt64) (k : Nat) : UInt64 × UInt64 :=
  (x <<< k.toUInt64, if k = 0 then 0 else x >>> (64-k).toUInt64)

theorem splitShift_correct (x : UInt64) (k : Nat) (hk : k < 64) :
    let p := splitShift x k
    p.1.toNat = (x.toNat % 2^(64-k)) * 2^k ∧ p.2.toNat = x.toNat / 2^(64-k) := by
  have hx := x.toNat_lt
  simp only [splitShift,UInt64.toNat_shiftLeft,Nat.toUInt64_eq,UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (by omega : k < 2^64),Nat.mod_eq_of_lt hk,Nat.shiftLeft_eq]
  constructor
  · have h : (2:Nat)^64 = 2^(64-k) * 2^k := by rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hk)]
    rw [h,Nat.mul_mod_mul_right]
  · split
    · subst k
      exact (Nat.div_eq_of_lt hx).symm
    · rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow, UInt64.toNat_ofNat',
         Nat.mod_eq_of_lt (by omega : 64-k < 2^64), Nat.mod_eq_of_lt (by omega : 64-k < 64)]

theorem shift_with_carry (x c : UInt64) (k : Nat) (hk : k < 64) (hc : c.toNat < 2^k) :
    let p := splitShift x k
    (p.1 ||| c).toNat + 2^64 * p.2.toNat = x.toNat * 2^k + c.toNat ∧
      p.2.toNat < 2^k := by
  obtain ⟨lo,hi⟩ := splitShift_correct x k hk
  have h : (2:Nat)^64 = 2^(64-k) * 2^k := by rw [← Nat.pow_add,Nat.sub_add_cancel (Nat.le_of_lt hk)]
  dsimp only
  rw [UInt64.toNat_or,lo,hi,← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt hc,
      Nat.shiftLeft_eq]
  constructor
  · rw [h, Nat.mul_right_comm (2^(64-k)) (2^k), Nat.add_right_comm,← Nat.add_mul,
        Nat.mod_add_div]
  · apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
    rw [Nat.mul_comm,← h]
    exact x.toNat_lt

theorem right_cross (x : UInt64) (k : Nat) (hk : k < 64) :
    (if k = 0 then (0 : UInt64) else x <<< (64-k).toUInt64).toNat =
      (x.toNat % 2^k) * 2^(64-k) := by
  split
  · subst k; simp [Nat.mod_one]
  · have e := (splitShift_correct x (64-k) (by omega)).1
    rw [show 64-(64-k) = k by omega] at e
    exact e

/-- #tooth. A whole-limb shift cannot inject an extra copy of the source. -/
theorem tooth_shift :
    splitShift 23 0 = (23,0) ∧ splitShift 23 0 ≠ (23,23) ∧
    splitShift 0xffffffffffffffff 63 = (0x8000000000000000,0x7fffffffffffffff) ∧
    splitShift 0x8000000000000000 1 ≠ (0,0) := by decide +kernel

end Sinter.Runtime.BigNat
