-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.BigNatKnuth
import Sinter.Runtime.BigNatSigned

/-! Arithmetic behind the specialized loops in Runtime.BigNat. The
    statements concern values and wide instructions. Ownership and
    in-place stores are checked separately by run_bignat_exact.sh. -/
set_option autoImplicit false
namespace Sinter.Runtime.BigNat.Observation
open Sinter.Ir
local notation "B" => (2^64 : Nat)

/-- Any base P (one unit of the retained prefix). The small-quotient
    test can skip the unread suffix when its effect fits in the slack. -/
theorem prefixQuotient (x y P a b : Nat) (ha : a < P) (hb : b < P)
    (slack : x / y ≤ x % y) (hy : 0 < y) :
    (x * P + a) / (y * P + b) = x / y := by
  have h := Nat.div_add_mod x y
  have h' := Nat.mod_lt x hy
  apply Nat.div_eq_of_lt_le
  · calc
      _ = x / y * y * P + x / y * b := by rw [Nat.mul_add, Nat.mul_assoc]
      _ ≤ x / y * y * P + x % y * P :=
        Nat.add_le_add_left (Nat.mul_le_mul slack (Nat.le_of_lt hb)) _
      _ = x * P := by rw [← Nat.add_mul, Nat.mul_comm (x / y), h]
      _ ≤ _ := Nat.le_add_right _ _
  · calc
      _ < (x + 1) * P := by rw [Nat.add_mul, Nat.one_mul]; omega
      _ ≤ ((x / y + 1) * y) * P := by
        apply Nat.mul_le_mul_right
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (x / y)]
        omega
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _)

/-- The numerator prefix has either one limb (hi = 0) or two. The
    hi < d guard excludes a saturated udiv128 estimate. -/
theorem prefixQuotientWide (lo d hi : UInt64) (h : hi.toNat < d.toNat)
    (P a b : Nat) (ha : a < P) (hb : b < P) :
    let qr := evalWide .udiv128 lo d hi
    qr.1.toNat ≤ qr.2.toNat →
      ((lo.toNat + B * hi.toNat) * P + a) / (d.toNat * P + b) = qr.1.toNat := by
  obtain ⟨q,r⟩ := Knuth.wide_div lo d hi h
  intro qr slack
  exact (prefixQuotient _ _ _ _ _ ha hb (q ▸ r ▸ slack) (Nat.zero_lt_of_lt h)).trans q.symm

/-- End-to-end arithmetic for the limb indices used in prefixQuotient.
    atWord xs (i+1) is zero when the inputs have equal lengths. -/
theorem prefixQuotientLimbs (xs ys : Limbs) (i : Nat)
    (hx : xs.length ≤ i + 2) (hy : ys.length = i + 1)
    (h : (Knuth.atWord xs (i+1)).toNat < (Knuth.atWord ys i).toNat) :
    let qr := evalWide .udiv128 (Knuth.atWord xs i) (Knuth.atWord ys i) (Knuth.atWord xs (i+1))
    qr.1.toNat ≤ qr.2.toNat → toNat xs / toNat ys = qr.1.toNat := by
  intro qr slack
  have hp : 0 < B^i := Nat.pow_pos (by decide)
  have num : toNat xs / B^i =
      (Knuth.atWord xs i).toNat + B * (Knuth.atWord xs (i+1)).toNat := by
    rw [Knuth.word_value xs i, Knuth.word_value xs (i+1), Knuth.drop_value,
      List.drop_eq_nil_of_le hx, toNat, Nat.mul_zero, Nat.add_zero]
  have ans := prefixQuotientWide (Knuth.atWord xs i) _ _ h (B^i) _ _
    (Nat.mod_lt (toNat xs) hp) (Nat.mod_lt (toNat ys) hp) slack
  rw [← num, ← Knuth.top_value ys i hy, Nat.div_add_mod', Nat.div_add_mod'] at ans
  exact ans

/-- Boxed sign changes do not affect length or limb payload. The
    view need not be canonical for Nat, e.g. at 2^61. -/
theorem boxedMagnitude (s : Bool) (xs : Limbs) :
    (SignedValue.boxed s xs).decode.natAbs = toNat xs := by
  cases s <;> simp [SignedValue.decode,signed]

theorem smallMagnitude (s : Bool) (n : Nat) (h : n < 2^61 + (if s then 1 else 0)) :
    let tag := Perceus.tagScalar n.toUInt64
    let w := if s then 2 - tag else tag
    (if w &&& (if s then 1 else 0) != 0 then 2 - w else w) = tag := by
  cases s
  · simp
  · simp only [↓reduceIte] at h ⊢
    have ht := small_word n (by omega)
    have bit : ((2 : UInt64) - Perceus.tagScalar n.toUInt64) &&& 1 != 0 := by
      rw [bne_iff_ne]
      intro zero
      have contra := congrArg UInt64.toNat zero
      rw [UInt64.toNat_and, UInt64.toNat_sub, ht] at contra
      change (_ &&& (2^1 - 1)) = 0 at contra
      rw [Nat.and_two_pow_sub_one_eq_mod, show (2 : UInt64).toNat = 2 from rfl] at contra
      omega
    rw [ite_eq_left bit]
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_sub, show (2 : UInt64).toNat = 2 from rfl, ht]
    omega

/-- Unlike mac, a single-row product has no existing accumulator word. -/
def scaleStep (x y c : UInt64) : UInt64 × UInt64 :=
  let p := evalWide .umulWide64 x y 0
  let s := evalWide .addCarry64 p.1 c 0
  (s.1, p.2 + s.2)

theorem scaleStep_correct (x y c : UInt64) :
    (scaleStep x y c).1.toNat + B * (scaleStep x y c).2.toNat =
      x.toNat * y.toNat + c.toNat := by
  have p := wide_product x y
  have h := product_bound x y
  have a := (adc (evalWide .umulWide64 x y 0).1 c 0 (by decide)).1
  have hc := c.toNat_lt
  simp only [UInt64.toNat_zero] at a
  simp only [scaleStep, UInt64.toNat_add]
  omega

def scale (y : UInt64) : Limbs → UInt64 → Limbs
  | [], c => [c]
  | x :: xs, c =>
    let p := scaleStep x y c
    p.1 :: scale y xs p.2

theorem scale_correct (y : UInt64) (xs : Limbs) (c : UInt64) :
    toNat (scale y xs c) = toNat xs * y.toNat + c.toNat := by
  induction xs generalizing c with
  | nil => simp [scale,toNat]
  | cons x xs ih =>
    simp only [scale,toNat,ih,Nat.add_mul,Nat.mul_assoc]
    have := scaleStep_correct x y c
    omega

/-- The carry or borrow and the written prefix suffice to resume
    a zipped operation on the remaining suffix. -/
theorem zipPrefix (op : WideOp) (k n : Nat) (a b : Limbs) (c : UInt64) :
    let p := zipWide op k a b c
    let t := zipWide op n (a.drop k) (b.drop k) p.2
    zipWide op (k+n) a b c = (p.1 ++ t.1, t.2) := by
  induction k generalizing a b c with
  | zero => simp [zipWide]
  | succ k ih =>
    rw [Nat.succ_add]
    cases a <;> cases b <;> simp [zipWide,ih]

end Sinter.Runtime.BigNat.Observation
