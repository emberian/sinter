-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.BigNatKnuth

set_option autoImplicit false
namespace Sinter.Runtime.BigNat
open Sinter.Ir
local notation "B" => (2^64 : Nat)

namespace Knuth

/-- The recursive call handles the more significant words first. -/
def single (d : UInt64) : Limbs → Limbs × UInt64
  | [] => ([],0)
  | x :: xs =>
    let p := single d xs
    let t := evalWide .udiv128 x d p.2
    (t.1 :: p.1,t.2)

theorem single_value (d : UInt64) (hd : 0 < d.toNat) (a : Limbs) :
    let p := single d a
    toNat p.1 * d.toNat + p.2.toNat = toNat a ∧ p.2.toNat < d.toNat := by
  induction a with
  | nil => simp [single,toNat,hd]
  | cons x xs ih =>
    obtain ⟨eq,lt⟩ := ih
    obtain ⟨q,r⟩ := wide_div x d _ lt
    simp only [single,toNat,q,r,Nat.add_mul,Nat.mul_assoc]
    have e := Nat.div_add_mod' (x.toNat + B*(single d xs).2.toNat) d.toNat
    exact ⟨by omega,Nat.mod_lt _ hd⟩

/-- D2 and D7. Each step consumes one digit, prepending it to the
    preceding remainder to obtain the next overlapping window. -/
def scan (v : Limbs) (n : Nat) : Nat → Limbs → Limbs × Limbs
  | 0, xs => ([],xs)
  | count+1, xs =>
    let p := scan v n count xs.tail
    let t := step v (xs.headD 0 :: p.2) n
    (t.1 :: p.1, t.2)

theorem scan_value (v : Limbs) (n : Nat) (len : v.length = n+1)
    (norm : 2^63 * B^n ≤ toNat v) (count : Nat) (a : Limbs)
    (initial : toNat (a.drop count) < toNat v) :
    let p := scan v n count a
    toNat p.1 * toNat v + toNat p.2 = toNat a ∧ toNat p.2 < toNat v := by
  induction count generalizing a with
  | zero => simpa [scan,toNat] using initial
  | succ count ih =>
    have e : a.drop (count+1) = a.tail.drop count := by cases a <;> simp
    rw [e] at initial
    obtain ⟨eq,lt⟩ := ih a.tail initial
    have h := (a.headD 0).toNat_lt
    obtain ⟨val,small⟩ := step_value v (a.headD 0 :: (scan v n count a.tail).2) n len norm
      (by rw [toNat]; omega)
    rw [toNat] at val
    have := split_digit a
    simp only [scan,toNat,Nat.add_mul,Nat.mul_assoc]
    exact ⟨by omega, small⟩

theorem normalized_length (xs : Limbs) (n : Nat) (lo : 2^63 * B^n ≤ toNat xs)
    (hi : toNat xs < B^(n+1)) : (trim xs).length = n+1 := by
  have s := size_bound (trim xs)
  rw [toNat_trim] at s
  have a : n < (trim xs).length := by
    apply Nat.lt_of_not_ge
    intro h
    have := Nat.pow_le_pow_right (by decide : B > 0) h
    omega
  cases h : (trim xs).length with
  | zero => omega
  | succ j =>
    have nz := top_nonzero xs j h
    have top := top_value _ _ h
    rw [toNat_trim] at top
    have b : j < n+1 := by
      apply Nat.lt_of_not_ge
      intro ge
      have := Nat.pow_le_pow_right (by decide : B > 0) ge
      rw [Nat.div_eq_of_lt (by omega)] at top
      exact nz top.symm
    omega

def multi (a d : Limbs) (n : Nat) : Limbs × Limbs :=
  let k := (evalBitClz64 (atWord (trim d) n)).toNat
  let v := trim (shift k (trim d) 0)
  let p := scan v n (a.length-n) (shift k a 0)
  (trim p.1,trim (unshift k p.2))

theorem multi_value (a d : Limbs) (n : Nat) (len : (trim d).length = n+1) :
    let p := multi a d n
    toNat p.1 * toNat d + toNat p.2 = toNat a ∧ toNat p.2 < toNat d := by
  let k := (evalBitClz64 (atWord (trim d) n)).toNat
  let v := trim (shift k (trim d) 0)
  let u := shift k a 0
  obtain ⟨hk,lo,hi⟩ := normalize_bounds d n len
  have pos := Nat.two_pow_pos k
  have val (xs : Limbs) : toNat (shift k xs 0) = toNat xs * 2^k := shift_value k hk xs 0 pos
  have nv : toNat v = toNat d * 2^k := by unfold v; rw [toNat_trim,val,toNat_trim]
  have nu : toNat u = toNat a * 2^k := val a
  have size : v.length = n+1 := by
    apply normalized_length
    · rw [val,toNat_trim]; exact lo
    · rw [val,toNat_trim]; exact hi
  have norm : 2^63 * B^n ≤ toNat v := by rw [nv]; exact lo
  have init : toNat (u.drop (a.length-n)) < toNat v := by
    rw [← drop_value, Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : B > 0)),nu]
    calc
      _ < B^a.length * 2^k := Nat.mul_lt_mul_of_pos_right (size_bound a) pos
      _ ≤ 2^63 * B^(n+(a.length-n)) := by
        rw [Nat.mul_comm]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
          (Nat.pow_le_pow_right (by decide) (by omega))
      _ ≤ _ := by rw [Nat.pow_add,← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ norm
  let p := scan v n (a.length-n) u
  have eq : toNat p.1 * toNat v + toNat p.2 = toNat u := (scan_value v n size norm _ _ init).1
  have lt : toNat p.2 < toNat v := (scan_value v n size norm _ _ init).2
  have rem : toNat (unshift k p.2) = toNat a - toNat p.1 * toNat d := by
    have e := unshift_value k hk p.2
    have l := Nat.mod_lt (p.2.headD 0).toNat pos
    rw [nu,nv,← Nat.mul_assoc] at eq
    have quot : toNat p.2 / 2^k = toNat (unshift k p.2) :=
      Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul]; omega)
    rw [← quot,show toNat p.2 = (toNat a-toNat p.1*toNat d)*2^k by rw [Nat.sub_mul]; omega,
        Nat.mul_div_cancel _ pos]
  change toNat (trim p.1) * toNat d + toNat (trim (unshift k p.2)) = _ ∧
    toNat (trim (unshift k p.2)) < _
  rw [toNat_trim,toNat_trim,rem]
  rw [nu,nv,← Nat.mul_assoc] at eq
  rw [nv] at lt
  have h := (Nat.mul_le_mul_right_iff pos).mp
    (show toNat p.1 * toNat d * 2^k ≤ toNat a * 2^k by omega)
  have l := Nat.lt_of_mul_lt_mul_right (a := 2^k)
    (show (toNat a-toNat p.1*toNat d)*2^k < toNat d * 2^k by rw [Nat.sub_mul]; omega)
  exact ⟨by omega,l⟩

end Knuth

def divMod (a d : Limbs) : Limbs × Limbs :=
  match (trim d).length with
  | 0 => ([],trim a)
  | 1 =>
    let p := Knuth.single ((trim d).headD 0) a
    (trim p.1, trim [p.2])
  | n+2 => Knuth.multi a d (n+1)

theorem toNat_divMod (a d : Limbs) :
    let p := divMod a d
    toNat p.1 = toNat a / toNat d ∧ toNat p.2 = toNat a % toNat d := by
  by_cases zero : toNat d = 0
  · simp [divMod,trim_zero zero,toNat_trim,zero,toNat]
  have inv : toNat (divMod a d).1 * toNat d + toNat (divMod a d).2 = toNat a ∧
      toNat (divMod a d).2 < toNat d := by
    rw [divMod]
    split
    · rename_i h
      exact False.elim (zero (by rw [← toNat_trim d,List.length_eq_zero_iff.mp h]; rfl))
    · rename_i h
      have eq : toNat d = ((trim d).headD 0).toNat := by
        have e := Knuth.top_value (trim d) 0 h
        simpa [Knuth.atWord,toNat_trim] using e
      simp only [toNat_trim,toNat,Nat.mul_zero,Nat.add_zero,eq]
      exact Knuth.single_value _ (by omega) a
    · exact Knuth.multi_value a d _ (by assumption)
  obtain ⟨eq,lt⟩ := inv
  dsimp only
  rw [Nat.mul_comm] at eq
  rw [← eq,Nat.mul_add_div (by omega),Nat.div_eq_of_lt lt,Nat.add_zero,
    Nat.mul_add_mod,Nat.mod_eq_of_lt lt]
  exact ⟨rfl,rfl⟩

/-- The word operations agree with long division even at the
    boundaries. At zero the runtime takes the explicit trivial exit. -/
theorem word_divMod (x d : UInt64) :
    let p := divMod [x] [d]
    toNat p.1 = (x / d).toNat ∧ toNat p.2 = (x % d).toNat := by
  simpa only [UInt64.toNat_div, UInt64.toNat_mod, toNat, Nat.mul_zero, Nat.add_zero]
    using toNat_divMod [x] [d]

/-- The frontend can tag these results without a dynamic size check. -/
theorem word_small (x d : UInt64) (hd : d.toNat < limit) :
    (d ≠ 0 → (x % d).toNat < limit) ∧
    (d = 0 ∨ 4 ≤ d.toNat → (x / d).toNat < limit) := by
  rw [UInt64.toNat_mod, UInt64.toNat_div]
  constructor
  · intro nz
    have pos : 0 < d.toNat := Nat.pos_of_ne_zero (fun h => nz (UInt64.toNat_inj.mp h))
    exact Nat.lt_trans (Nat.mod_lt _ pos) hd
  · rintro (rfl | h)
    · simp [limit]
    · rw [Nat.div_lt_iff_lt_mul (by omega)]
      have := x.toNat_lt
      unfold limit
      omega

/-- #tooth. A saturated estimate must avoid overflowing the hardware
    quotient. In the second window the estimate is two too high. -/
theorem tooth_estimate :
    evalWide .udiv128 0 0 0 = (0xffffffffffffffff,0) ∧
    evalWide .udiv128 0xffffffffffffffff 0x8000000000000000 0x8000000000000000 =
      (0xffffffffffffffff,0x8000000000000000) ∧
    Knuth.estimate 0xfffffffffffffffd 0x8000000000000000 0x7fffffffffffffff =
      0xffffffffffffffff ∧
    divMod [1,0xfffffffffffffffd,0x7fffffffffffffff] [0xffffffffffffffff,0x8000000000000000] =
      ([0xfffffffffffffffd],[0xfffffffffffffffe,0x8000000000000000]) := by decide +kernel

/-- #tooth. Include a two-by-two subtraction that borrows, a shift
    of 63, dividend below divisor, unit divisor and zero divisor. -/
theorem tooth_division :
    divMod [0,0x8000000000000000] [0xffffffffffffffff,0x8000000000000000] =
      ([],[0,0x8000000000000000]) ∧
    divMod [0,2] [1,1] = ([1],[0xffffffffffffffff]) ∧
    divMod [3,1] [0,1] = ([1],[3]) ∧
    divMod [0,0,1] [] = ([],[0,0,1]) ∧
    divMod [1] [0,1] = ([],[1]) ∧
    divMod [0xffffffffffffffff,1] [1] = ([0xffffffffffffffff,1],[]) ∧
    divMod [0,1] [3] = ([0x5555555555555555],[1]) ∧
    divMod [3,1] [0,1] ≠ ([],[3]) := by decide +kernel

end Sinter.Runtime.BigNat
