-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.BigNatShift

/-! Normalization and extraction of the two leading words of a division window. -/
set_option autoImplicit false
namespace Sinter.Runtime.BigNat.Knuth
open Sinter.Ir
local notation "B" => (2^64 : Nat)

def atWord (xs : Limbs) (i : Nat) := (xs.drop i).headD 0

theorem drop_value (xs : Limbs) (n : Nat) :
    toNat xs / B^n = toNat (xs.drop n) := by
  induction n generalizing xs with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    cases xs with
    | nil => simp [toNat]
    | cons x xs =>
      rw [toNat, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt x.toNat_lt,
        Nat.zero_add, ih, List.drop_succ_cons]

theorem word_value (xs : Limbs) (i : Nat) :
    toNat xs / B^i = (atWord xs i).toNat + B * (toNat xs / B^(i+1)) := by
  rw [drop_value, drop_value, ← List.drop_drop]
  rw [List.drop_one]
  exact split_digit (xs.drop i)

theorem top_value (xs : Limbs) (i : Nat) (h : xs.length = i+1) :
    toNat xs / B^i = (atWord xs i).toNat := by
  rw [word_value,drop_value,List.drop_eq_nil_of_le (by omega),toNat,Nat.mul_zero,Nat.add_zero]

theorem size_bound (xs : Limbs) : toNat xs < B^xs.length := by
  have h : toNat xs / B^xs.length < 1 := by rw [drop_value, List.drop_length]; decide
  simpa using (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < B))).mp h

theorem top_nonzero (xs : Limbs) (n : Nat) (h : (trim xs).length = n+1) :
    (atWord (trim xs) n).toNat ≠ 0 := by
  induction xs generalizing n with
  | nil => simp [trim] at h
  | cons x xs ih =>
    simp only [trim] at h ⊢
    split <;> rename_i keep <;> simp only [keep,↓reduceIte] at h
    · simp at h
    · have h : (trim xs).length = n := Nat.succ.inj h
      cases n with
      | zero =>
        have : trim xs = [] := List.length_eq_zero_iff.mp h
        simp [this] at keep
        exact fun e => keep (UInt64.toNat_inj.mp e)
      | succ n => simpa [atWord] using ih n h

/-- The actual CLZ instruction finds the first set bit from the left. -/
theorem clz (x : UInt64) (hx : x.toNat ≠ 0) :
    (evalBitClz64 x).toNat = 63 - x.toNat.log2 := by
  let test := fun i : Nat => ((x >>> (63-i).toUInt64) &&& 1) == 1
  have bit (i : Nat) : test i = x.toNat.testBit (63-i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [test, Nat.testBit_eq_decide_div_mod_eq,
      beq_iff_eq, decide_eq_true_eq, ← UInt64.toNat_inj, UInt64.toNat_and,
      UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : 63-i < B), Nat.mod_eq_of_lt (by omega : 63-i < 64),
      Nat.shiftRight_eq_div_pow, UInt64.toNat_one]
    rw [show (1:Nat) = 2^1-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have hl := (Nat.log2_lt hx).2 x.toNat_lt
  have hit : (List.range 64).find? test = some (63 - x.toNat.log2) := by
    apply List.find?_eq_some_iff_getElem.mpr
    refine ⟨?_, 63 - x.toNat.log2, by simp; omega, by simp, ?_⟩
    · rw [bit, show 63 - (63 - x.toNat.log2) = x.toNat.log2 by omega]
      exact Nat.testBit_log2 hx
    · intro j hj
      rw [List.getElem_range, bit, Nat.testBit_lt_two_pow ((Nat.log2_lt hx).mp (by omega))]
      rfl
  unfold evalBitClz64
  rw [hit]
  simp only [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : 63-x.toNat.log2 < B)]

/-- D1, including the extra high word of the dividend. -/
def shift (k : Nat) : Limbs → UInt64 → Limbs
  | [], c => [c]
  | x :: xs, c =>
    let p := splitShift x k
    (p.1 ||| c) :: shift k xs p.2

theorem shift_value (k : Nat) (hk : k < 64) (xs : Limbs) (c : UInt64)
    (hc : c.toNat < 2^k) :
    toNat (shift k xs c) = toNat xs * 2^k + c.toNat := by
  induction xs generalizing c with
  | nil => simp [shift,toNat]
  | cons x xs ih =>
    obtain ⟨eq,lt⟩ := shift_with_carry x c k hk hc
    rw [shift,toNat,ih _ lt,toNat,Nat.add_mul,Nat.mul_assoc,Nat.mul_add]
    omega

/-- D8. The next higher limb supplies the cross-word bits. -/
def unshift (k : Nat) : Limbs → Limbs
  | [] => []
  | x :: xs =>
    let cross := if k = 0 then 0 else (xs.headD 0) <<< (64-k).toUInt64
    ((x >>> k.toUInt64) ||| cross) :: unshift k xs

theorem unshift_value (k : Nat) (hk : k < 64) (xs : Limbs) :
    toNat (unshift k xs) * 2^k + (xs.headD 0).toNat % 2^k = toNat xs := by
  have base : B = 2^(64-k) * 2^k := by rw [← Nat.pow_add,Nat.sub_add_cancel (by omega)]
  induction xs with
  | nil => simp [unshift,toNat]
  | cons x xs ih =>
    have hl : x.toNat / 2^k < 2^(64-k) :=
      (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (base ▸ x.toNat_lt)
    simp only [unshift,List.headD_cons,toNat,UInt64.toNat_or,UInt64.toNat_shiftRight,
      Nat.toUInt64_eq,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega : k < B),
      Nat.mod_eq_of_lt hk,Nat.shiftRight_eq_div_pow,right_cross _ k hk]
    rw [Nat.or_comm, ← Nat.shiftLeft_eq _ (64-k), ← Nat.shiftLeft_add_eq_or_of_lt hl, Nat.shiftLeft_eq,
      Nat.add_mul, Nat.add_mul, Nat.mul_assoc, ← base, Nat.mul_comm _ B,
      Nat.mul_assoc, Nat.add_right_comm _ _ (x.toNat % 2^k)]
    have eq := Nat.mod_add_div' x.toNat (2^k)
    have e := congrArg (B * ·) ih
    rw [Nat.mul_add] at e
    omega

theorem normalize_bounds (xs : Limbs) (n : Nat) (h : (trim xs).length = n+1) :
    let k := (evalBitClz64 (atWord (trim xs) n)).toNat
    k < 64 ∧ 2^63 * B^n ≤ toNat xs * 2^k ∧ toNat xs * 2^k < B^(n+1) := by
  let t := (atWord (trim xs) n).toNat
  have ht : t ≠ 0 := top_nonzero xs n h
  have eq : toNat xs / B^n = t := by rw [← toNat_trim xs]; exact top_value _ _ h
  have hl : t.log2 < 64 := (Nat.log2_lt ht).mpr (atWord (trim xs) n).toNat_lt
  let k := 63 - t.log2
  have hp : 0 < B^n := Nat.pow_pos (by decide)
  have lo := (Nat.le_div_iff_mul_le hp).mp (show 2^t.log2 ≤ toNat xs / B^n by
    rw [eq]; exact Nat.log2_self_le ht)
  have hi := (Nat.div_lt_iff_lt_mul hp).mp (show toNat xs / B^n < 2^(t.log2+1) by
    rw [eq]; exact Nat.lt_log2_self)
  have a := Nat.mul_le_mul_right (2^k) lo
  have b := Nat.mul_lt_mul_of_pos_right hi (Nat.two_pow_pos k)
  rw [Nat.mul_right_comm, ← Nat.pow_add, show t.log2 + k = 63 by omega] at a
  rw [Nat.mul_right_comm, ← Nat.pow_add, show t.log2+1+k = 64 by omega] at b
  rw [clz _ ht, show B^(n+1) = B * B^n from Nat.pow_succ']
  exact ⟨by omega,a,b⟩

end Sinter.Runtime.BigNat.Knuth
