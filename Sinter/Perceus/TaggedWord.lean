/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf

/-! Word identities for the tagged and power-of-two lowering paths. -/
set_option autoImplicit false
namespace Sinter.Perceus
open Sinter.Ir LowerM

theorem tagged_nat (v : UInt64) :
    (tagScalar v).toNat = (v.toNat * 2) % 2^64 + 1 := by
  unfold tagScalar
  rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, show (1 : UInt64).toNat = 1 from rfl]
  change (((v.toNat <<< 1) % 2^64) ||| 1) = _
  rw [Nat.shiftLeft_eq]
  have h : v.toNat * 2 ^ 1 % 2 ^ 64 = ((v.toNat * 2) % 2 ^ 64 / 2) <<< 1 := by
    rw [Nat.shiftLeft_eq]
    omega
  rw [h, ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2 ^ 1), Nat.shiftLeft_eq]

theorem tagged_order (x y : UInt64) (hx : x.toNat < 2^63) (hy : y.toNat < 2^63) :
    (tagScalar x = tagScalar y ↔ x = y) ∧
    (tagScalar x < tagScalar y ↔ x < y) ∧
    (tagScalar x ≤ tagScalar y ↔ x ≤ y) := by
  simp only [← UInt64.toNat_inj, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, tagged_nat]
  omega

/-- The immediate comparison driving a choice has exactly the truth value
    of the consuming Nat operation, including equality at either endpoint. -/
theorem tagged_choice (op : NumOp) (cc : CmpCond) (hc : choiceCmp? op = some cc)
    (x y : UInt64) (hx : x.toNat < 2^62) (hy : y.toNat < 2^62) :
    (RuntimeOp.numeric op).evalPure (some [.nat x.toNat,.nat y.toNat]) =
      some (.scalar (evalCmp cc false (tagScalar x) (tagScalar y))) := by
  have ord := tagged_order x y (by omega) (by omega)
  cases op <;> simp [choiceCmp?] at hc <;> subst cc
  · rw [RuntimeOp.numeric_lt]
    simp [evalCmp, ord.2.1, UInt64.lt_iff_toNat_lt]
  · rw [RuntimeOp.numeric_le]
    simp [evalCmp, ord.2.2, UInt64.le_iff_toNat_le]

/-- No binder can change the incoming register assignment on a skipped arm.
    The only permitted heap operations must leave the heap unchanged. -/
def ChoiceArm (ρ : AnfVar → RcVal) (heap : RcHeap) (fuel j : Nat) (result : AnfAtom) :
    AnfExp → Prop
  | .dup v body => heap.dupVal (ρ v) = .ok heap ∧ ChoiceArm ρ heap fuel j result body
  | .drop v body => heap.dropVal fuel (ρ v) = .ok heap ∧ ChoiceArm ρ heap fuel j result body
  | .jmp k [a] => k = j ∧ a = result
  | _ => False

theorem choiceArm_sound (args : List AnfAtom) (ρ : AnfVar → RcVal)
    (scalar : ∀ v, AnfAtom.var v ∈ args → ∃ w, ρ v = .scalar w)
    (heap : RcHeap) (fuel j : Nat) (a : AnfAtom) (arm : AnfExp)
    (picked : choiceArm? args j arm = some a) :
    a ∈ args ∧ ChoiceArm ρ heap fuel j a arm := by
  induction arm using choiceArm?.induct args j
  all_goals simp [choiceArm?] at picked
  all_goals simp_all [ChoiceArm]
  case case1 | case3 =>
    obtain ⟨w,hw⟩ := scalar _ picked.1
    rw [hw]
    cases fuel <;> rfl
  case case6 =>
    obtain ⟨⟨_,mem⟩,rfl⟩ := picked
    contradiction

theorem tagged_add (x y : UInt64) :
    tagScalar x - 1 + tagScalar y = tagScalar (x + y) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_add, UInt64.toNat_sub, tagged_nat, tagged_nat, tagged_nat, UInt64.toNat_add,
    show (1 : UInt64).toNat = 1 from rfl]
  omega

theorem tagged_sub (x y : UInt64) (hx : x.toNat < 2^63) (hy : y.toNat < 2^63) :
    (if tagScalar x ≤ tagScalar y then 1 else (tagScalar x - tagScalar y) ||| 1) =
      tagScalar (evalAnfPrim .sub x y) := by
  simp only [evalAnfPrim, (tagged_order x y hx hy).2.2]
  split
  · split
    · rfl
    · have : x = y := by apply UInt64.toNat_inj.mp; simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at *; omega
      rw [this, UInt64.sub_self]
      rfl
  · split
    · simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at *; omega
    · have he : tagScalar x - tagScalar y = (x - y) <<< 1 := by
        apply UInt64.toNat_inj.mp
        rw [UInt64.toNat_sub, tagged_nat, tagged_nat, UInt64.toNat_shiftLeft,
          show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftLeft_eq, UInt64.toNat_sub]
        omega
      rw [he]
      rfl

theorem tagged_bits (x y : UInt64) :
    (tagScalar x &&& tagScalar y) = tagScalar (x &&& y) ∧
    (tagScalar x ||| tagScalar y) = tagScalar (x ||| y) ∧
    ((tagScalar x ^^^ tagScalar y) ||| 1) = tagScalar (x ^^^ y) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply UInt64.eq_of_toBitVec_eq
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    cases i <;> simp [hi, tagScalar, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_or,
      BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_one]

theorem pow2_div_mod (x d : UInt64) (k : Nat) (h : pow2Shift? d = some k) :
    x / d = x >>> k.toUInt64 ∧ x % d = (x &&& (d - 1)) := by
  simp only [pow2Shift?] at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
    obtain ⟨lt, eq⟩ := ok
    cases h
    have pos : 0 < d.toNat := by rw [eq]; exact Nat.two_pow_pos _
    have hd := d.toNat_lt
    constructor
    · apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_div, UInt64.toNat_shiftRight, Nat.toUInt64_eq, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt (by omega : d.toNat.log2 < 2^64), Nat.mod_eq_of_lt lt, Nat.shiftRight_eq_div_pow]
      exact congrArg (x.toNat / ·) eq
    · apply UInt64.toNat_inj.mp
      rw [UInt64.toNat_mod, UInt64.toNat_and, UInt64.toNat_sub, show (1 : UInt64).toNat = 1 from rfl,
        show (2^64 - 1 + d.toNat) % 2^64 = d.toNat - 1 by omega]
      conv => lhs; rw [eq]
      conv => rhs; rw [eq]
      exact (Nat.and_two_pow_sub_one_eq_mod _ _).symm
  · contradiction

/-- The tagged multiply-remainder fast path may discard the high word
    even when the product overflows. Its exact residue fits a small Nat. -/
theorem pow2_product_mod (x y d : UInt64) (k : Nat) (h : pow2Shift? d = some k)
    (small : k ≤ 62) :
    let r := (x * y) &&& (2^k - 1 : Nat).toUInt64
    r.toNat = x.toNat * y.toNat % d.toNat ∧ r.toNat < 2^62 ∧
    (tagScalar r).toNat = 2 * (x.toNat * y.toNat % d.toNat) + 1 := by
  have eq : d.toNat = 2^k := by
    simp only [pow2Shift?] at h
    split at h
    · rename_i ok
      cases h
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
    · contradiction
  have upper := Nat.pow_le_pow_right (by decide : 0 < 2) small
  have fits := Nat.mod_lt (x.toNat * y.toNat) (Nat.two_pow_pos k)
  dsimp only
  rw [tagged_nat, UInt64.toNat_and, UInt64.toNat_mul, Nat.toUInt64_eq, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show 2^k - 1 < 2^64 by omega), Nat.and_two_pow_sub_one_eq_mod,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (show k ≤ 64 by omega)), eq]
  omega

/-- #tooth. A carry through the tag, saturation, and the highest legal
    shift exercise the boundary cases. Reject zero and a near power. -/
theorem tooth_tagged_boundaries :
    tagScalar 0x7FFFFFFFFFFFFFFF - 1 + tagScalar 1 = 1 ∧
    (if tagScalar 2 ≤ tagScalar 5 then 1 else (tagScalar 2 - tagScalar 5) ||| 1) = 1 ∧
    pow2Shift? 0 = none ∧ pow2Shift? 3 = none ∧
    pow2Shift? 0x8000000000000000 = some 63 ∧
    ((emitTaggedPrim .add 0 1).run {regs := #[.i64,.i64]}).2.slots.toList =
      [.aluImm .sub64 2 0 1, .alu .add64 3 2 1] := by decide +kernel

end Sinter.Perceus
