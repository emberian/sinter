-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.BigNatProof

/-! Sign-magnitude arithmetic and the signed tagged ABI. -/
set_option autoImplicit false
namespace Sinter.Runtime.BigNat

def signed (negative : Bool) (magnitude : Nat) : Int :=
  if negative then -(magnitude : Int) else magnitude

inductive SignedValue where
  | small (word : UInt64)
  | boxed (negative : Bool) (limbs : Limbs)
  deriving DecidableEq, Repr

def SignedValue.decode : SignedValue → Int
  | .small w => w.toBitVec.toInt / 2
  | .boxed s ds => signed s (toNat ds)

def packInt (s : Bool) (m : Nat) : SignedValue :=
  if m < 2^61 + (if s then 1 else 0) then
    let tag := Perceus.tagScalar m.toUInt64
    .small (if s then 2 - tag else tag)
  else .boxed s (digits m)

theorem packInt_correct (s : Bool) (m : Nat) : (packInt s m).decode = signed s m := by
  cases s <;> simp only [packInt,Bool.false_eq_true,↓reduceIte] <;> split
  all_goals try rw [SignedValue.decode,toNat_digits]
  all_goals
    have ht := small_word m (by omega)
    simp only [SignedValue.decode,signed,Bool.false_eq_true,↓reduceIte,BitVec.toInt_eq_toNat_cond]
  · change (if 2 * (Perceus.tagScalar m.toUInt64).toNat < 2^64
      then ((Perceus.tagScalar m.toUInt64).toNat : Int)
      else (Perceus.tagScalar m.toUInt64).toNat - ((2^64 : Nat) : Int)) / 2 = _
    split <;> omega
  · change (if 2 * (2 - Perceus.tagScalar m.toUInt64).toNat < 2^64
      then ((2 - Perceus.tagScalar m.toUInt64).toNat : Int)
      else (2 - Perceus.tagScalar m.toUInt64).toNat - ((2^64 : Nat) : Int)) / 2 = _
    simp only [UInt64.toNat_sub,show (2 : UInt64).toNat = 2 from rfl,ht]
    split <;> omega

theorem signed_roundtrip (x : Int) :
    (packInt (decide (x < 0)) x.natAbs).decode = x := by
  rw [packInt_correct,signed]
  split <;> simp_all <;> omega

/-- Equal signs add magnitudes. Opposite signs order them before
    subtracting so that saturation never destroys the sign. -/
def signedAdd (sa sb : Bool) (a b : Limbs) : SignedValue :=
  if sa = sb then packInt sa (toNat (add a b)) else
    if cmp a b = .lt then packInt sb (toNat (sub b a))
    else packInt sa (toNat (sub a b))

theorem signedAdd_correct (sa sb : Bool) (a b : Limbs) :
    (signedAdd sa sb a b).decode = signed sa (toNat a) + signed sb (toNat b) := by
  have lt : cmp a b = .lt ↔ toNat a < toNat b := by
    rw [toNat_cmp,Nat.compare_eq_ite_lt]
    split
    · simp_all
    · split <;> simp_all
  cases sa <;> cases sb <;> simp only [signedAdd,lt,Bool.false_eq_true,Bool.true_eq_false,
    ↓reduceIte,packInt_correct,toNat_add,signed]
  all_goals first | omega | (split <;> simp [packInt_correct,toNat_sub,signed] <;> omega)

theorem signedSub_correct (sa sb : Bool) (a b : Limbs) :
    (signedAdd sa (!sb) a b).decode = signed sa (toNat a) - signed sb (toNat b) := by
  rw [signedAdd_correct]
  cases sb <;> simp [signed,Int.sub_eq_add_neg]

theorem signedMul_correct (sa sb : Bool) (a b : Limbs) :
    (packInt (sa ^^ sb) (toNat (mul a b))).decode =
      signed sa (toNat a) * signed sb (toNat b) := by
  rw [packInt_correct,toNat_mul]
  cases sa <;> cases sb <;> simp [signed,Int.neg_mul,Int.mul_neg]

/-- #tooth. The asymmetric endpoints and negative zero catch an
    unsigned comparison, an extra sign bit, or an unnormalized sign. -/
theorem tooth_signed :
    packInt true 0 = .small 1 ∧ packInt true (2^61) = .small 0xc000000000000001 ∧
    packInt false (2^61) = .boxed false [2^61] ∧
    packInt true (2^61+1) ≠ .small 0xbfffffffffffffff ∧
    signedAdd true false [0,0,1] [1] =
      .boxed true [0xffffffffffffffff,0xffffffffffffffff] ∧
    signedAdd true false [0,1] [0,1] ≠ .boxed true [] := by decide +kernel


end Sinter.Runtime.BigNat
