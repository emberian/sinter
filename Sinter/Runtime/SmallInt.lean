-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.BigNatSigned

/-! Arithmetic for the signed immediate edges of LowerM.emitNumeric.
The hypotheses describe canonical operands. Even pointers always take
the runtime edge before a speculative result can be observed. -/
set_option autoImplicit false
namespace Sinter.Runtime.BigNat.SmallInt

def Fits (x : Int) := -(2^61) ≤ x ∧ x < 2^61
def tag (x : Int) := BitVec.ofInt 64 (2*x+1)

theorem signedWord {x : Int} (h : Fits x) : (tag x).toInt = 2*x+1 := by
  unfold Fits at h
  exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)

/-- The representation includes the sign extension and the low tag. -/
theorem packed {x : Int} (h : Fits x) :
    packInt (decide (x < 0)) x.natAbs = .small (UInt64.ofBitVec (tag x)) := by
  unfold Fits at h
  have ht := small_word x.natAbs (by omega)
  unfold packInt
  by_cases neg : x < 0
  · rw [decide_eq_true neg, ite_eq_left (by simp; omega)]
    change SignedValue.small (2 - _) = _
    congr 1
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub, ht]
    change (2^64 - (x.natAbs * 2 + 1) + 2) % 2^64 = (tag x).toNat
    rw [tag, BitVec.toNat_ofInt]
    omega
  · rw [decide_eq_false neg, ite_eq_left (by simp; omega)]
    change SignedValue.small (Perceus.tagScalar _) = _
    congr 1
    apply UInt64.toNat_inj.mp
    change _ = (tag x).toNat
    rw [ht, tag, BitVec.toNat_ofInt]
    omega

private theorem minus (x y : Int) :
    BitVec.ofInt 64 x - BitVec.ofInt 64 y = BitVec.ofInt 64 (x-y) := by
  rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

private theorem guardSum {z : Int} (lo : -(2^62) ≤ z) (hi : z < 2^62) :
    (0 ≤ (tag z + 0x4000000000000000).toInt ↔ Fits z) := by
  change 0 ≤ (BitVec.ofInt 64 (2*z+1) + BitVec.ofInt 64 0x4000000000000000).toInt ↔ _
  rw [← BitVec.ofInt_add, BitVec.toInt_ofInt, Int.bmod_def]
  unfold Fits
  split <;> omega

theorem addSub {x y : Int} (hx : Fits x) (hy : Fits y) :
    let a := tag x - 1 + tag y
    let b := tag x - tag y + 1
    a = tag (x+y) ∧ b = tag (x-y) ∧
    (0 ≤ (a + 0x4000000000000000).toInt ↔ Fits (x+y)) ∧
    (0 ≤ (b + 0x4000000000000000).toInt ↔ Fits (x-y)) := by
  unfold Fits at hx hy
  have add : tag x - 1 + tag y = tag (x+y) := by
    unfold tag
    rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl, minus, ← BitVec.ofInt_add]
    congr 1; omega
  have sub : tag x - tag y + 1 = tag (x-y) := by
    unfold tag
    rw [show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl, minus, ← BitVec.ofInt_add]
    congr 1; omega
  exact ⟨add,sub,by rw [add]; exact guardSum (by omega) (by omega),
    by rw [sub]; exact guardSum (by omega) (by omega)⟩

private theorem narrow {x : Int} (h : (tag x + 0x80000000).toNat < 2^32)
    (hx : Fits x) : x.natAbs ≤ 2^30 := by
  unfold Fits at hx
  change (BitVec.ofInt 64 (2*x+1) + BitVec.ofInt 64 0x80000000).toNat < _ at h
  rw [← BitVec.ofInt_add, BitVec.toNat_ofInt] at h
  omega

/-- One combined unsigned comparison excludes overflow. The arithmetic
    right shift removes the tag from the first signed multiplicand only. -/
theorem mul {x y : Int} (hx : Fits x) (hy : Fits y)
    (ok : ((tag x + 0x80000000) ||| (tag y + 0x80000000)).toNat < 2^32) :
    Fits (x*y) ∧ (tag x).sshiftRight 1 * (tag y - 1) + 1 = tag (x*y) := by
  rw [BitVec.toNat_or] at ok
  have a := narrow (Nat.lt_of_le_of_lt Nat.left_le_or ok) hx
  have b := narrow (Nat.lt_of_le_of_lt Nat.right_le_or ok) hy
  have ab := Nat.mul_le_mul a b
  rw [← Int.natAbs_mul] at ab
  have shr : (tag x).sshiftRight 1 = BitVec.ofInt 64 x := by
    rw [← BitVec.ofInt_toInt (x := (tag x).sshiftRight 1), BitVec.toInt_sshiftRight,
      Int.shiftRight_eq_div_pow, signedWord hx]
    congr 1; omega
  refine ⟨by unfold Fits; omega, ?_⟩
  rw [shr, show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl]
  unfold tag
  rw [minus, ← BitVec.ofInt_mul, ← BitVec.ofInt_add,
    show 2*y+1-1 = 2*y by omega, Int.mul_left_comm x 2 y]

theorem order {x y : Int} (hx : Fits x) (hy : Fits y) :
    ((tag x).slt (tag y) ↔ x < y) ∧ ((tag x).sle (tag y) ↔ x ≤ y) ∧
    (tag x = tag y ↔ x = y) := by
  rw [BitVec.slt_iff_toInt_lt, BitVec.sle_iff_toInt_le, ← BitVec.toInt_inj,
    signedWord hx, signedWord hy]
  omega

theorem unary {x : Int} (hx : Fits x) :
    (tag x ≠ 0xc000000000000001 ↔ Fits (-x)) ∧ 2 - tag x = tag (-x) ∧
    (if (tag x).toInt < 0 then 2 - tag x else tag x) =
      (Perceus.tagScalar x.natAbs.toUInt64).toBitVec := by
  have h := signedWord hx
  unfold Fits at hx ⊢
  have neg : 2 - tag x = tag (-x) := by
    unfold tag
    rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl, minus]
    congr 1; omega
  refine ⟨?_,neg,?_⟩
  · rw [Ne, ← BitVec.toInt_inj,h,show (0xc000000000000001 : BitVec 64).toInt = -(2^62)+1 by rfl]
    omega
  · rw [neg,h]
    have a : (Perceus.tagScalar x.natAbs.toUInt64).toBitVec.toNat = x.natAbs * 2 + 1 :=
      small_word _ (by omega)
    apply BitVec.eq_of_toNat_eq
    rw [a]
    split <;> rw [tag, BitVec.toNat_ofInt] <;> omega

theorem fromNat {n : Nat} (hn : n < 2^62) :
    let a := (Perceus.tagScalar n.toUInt64).toBitVec
    (a.toNat < 2^62 ↔ Fits n ∧ Fits (Int.negSucc n)) ∧
    a = tag n ∧ 0 - a = tag (Int.negSucc n) := by
  have h : (Perceus.tagScalar n.toUInt64).toBitVec.toNat = n * 2 + 1 := small_word _ (by omega)
  have e : (Perceus.tagScalar n.toUInt64).toBitVec = tag n := by
    apply BitVec.eq_of_toNat_eq
    rw [h,tag,BitVec.toNat_ofInt]
    omega
  refine ⟨by unfold Fits; omega,e,?_⟩
  rw [e, show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl]
  unfold tag
  rw [minus]
  congr 1

end Sinter.Runtime.BigNat.SmallInt
