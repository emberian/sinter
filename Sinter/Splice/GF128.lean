-- SPDX-License-Identifier: AGPL-3.0-only
import Trjitt.AxiomGate

/-! Polynomial basis, bit zero constant. A linear operator proof keeps the
128-bit algebra independent of the choice of carryless multiplier. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Sinter.Splice
abbrev F := BitVec 128
abbrev Limb := BitVec 64
def gf128Add (x y : F) := x ^^^ y

namespace Poly

def z (x : F) : F := (x <<< 1) ^^^ (if x.msb then 0x87 else 0)
def power (x : F) : Nat → F
  | 0 => x
  | n+1 => z (power x n)

def eval (x y : F) : Nat → F
  | 0 => 0
  | n+1 => if x.getLsbD n then eval x y n ^^^ power y n else eval x y n

def mul (x y : F) := eval x y 128

theorem z_add (x y : F) : z (x ^^^ y) = z x ^^^ z y := by
  simp only [z, BitVec.shiftLeft_xor_distrib, BitVec.msb_xor]
  have h (a b c : F) : (a ^^^ c) ^^^ (b ^^^ c) = a ^^^ b := by
    rw [BitVec.xor_assoc, ← BitVec.xor_assoc c, BitVec.xor_comm c b, BitVec.xor_assoc b,
      BitVec.xor_self, BitVec.xor_zero]
  cases x.msb <;> cases y.msb <;> simp [h] <;> ac_rfl

theorem power_add (x y : F) (n : Nat) :
    power (x ^^^ y) n = power x n ^^^ power y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, ih, z_add]; rfl

theorem eval_add (x y t : F) (n : Nat) :
    eval x (y ^^^ t) n = eval x y n ^^^ eval x t n := by
  induction n with
  | zero => simp [eval]
  | succ n ih =>
    simp only [eval, ih, power_add]
    split <;> first | rfl | ac_rfl

theorem power_z (x : F) (n : Nat) : power (z x) n = z (power x n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, ih]; rfl

theorem eval_z (x y : F) (n : Nat) : eval x (z y) n = z (eval x y n) := by
  induction n with
  | zero => simp [eval, z, BitVec.zero_shiftLeft]
  | succ n ih => simp only [eval, ih, power_z]; split <;> simp only [z_add]

theorem eval_power (x y : F) (n i : Nat) :
    eval x (power y i) n = power (eval x y n) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [power, eval_z, ih]; rfl

theorem eval_zero (x : F) (n : Nat) : eval x 0 n = 0 := by
  simpa using eval_add x 0 0 n

theorem exchange (x y t : F) (n m : Nat) :
    eval x (eval y t m) n = eval y (eval x t n) m := by
  induction m with
  | zero => exact eval_zero x n
  | succ m ih => simp only [eval]; split <;> simp only [eval_add, ih, eval_power]

theorem shift_exact {w : Nat} (x : BitVec w) (n : Nat) (h : w + n ≤ 128) :
    power (x.setWidth 128) n = x.setWidth 128 <<< n := by
  induction n with
  | zero => simp [power, BitVec.shiftLeft_zero]
  | succ n ih =>
    rw [power, ih (by omega), z, BitVec.shiftLeft_add]
    have hh : (x.setWidth 128 <<< n).msb = false := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_of_ge x _ (by omega : w ≤ 128 - 1 - n)]
      simp
    simp [hh]

theorem basis (n : Nat) (h : n < 128) : power 1 n = (1 : F) <<< n :=
  shift_exact (1#1) n (by omega)

theorem eval_one (x : F) (n : Nat) (h : n ≤ 128) :
    eval x 1 n = (x.setWidth n).setWidth 128 := by
  induction n with
  | zero => rw [eval, BitVec.of_length_zero (x := x.setWidth 0), BitVec.setWidth_zero]; rfl
  | succ n ih =>
    rw [eval, ih (by omega), basis n (by omega)]
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i hi
    by_cases e : i = n
    · subst i; cases b : x.getLsbD n <;> simp [b, hi, ← BitVec.getLsbD_eq_getElem]
    · have t : (i < n+1) ↔ (i < n) := by omega
      have f : (decide (n ≤ i) && decide (i - n = 0)) = false := by simp; omega
      split <;> simp [hi, t, f] <;> grind

theorem mul_one (x : F) : mul x 1 = x := by
  simpa only [mul, BitVec.setWidth_eq] using eval_one x 128 (by decide)

theorem comm (x y : F) : mul x y = mul y x := by
  have e : mul x (mul y 1) = mul y (mul x 1) := exchange x y 1 128 128
  rwa [mul_one, mul_one] at e

theorem assoc (x y t : F) : mul (mul x y) t = mul x (mul y t) := by
  rw [comm _ t, comm y t]
  exact exchange t x y 128 128

theorem add_left (x y t : F) : mul (x ^^^ y) t = mul x t ^^^ mul y t := by
  rw [comm, comm x, comm y]; exact eval_add _ _ _ _

theorem add_right (x y t : F) : mul x (y ^^^ t) = mul x y ^^^ mul x t :=
  eval_add _ _ _ _

theorem pow_right (x y : F) (n : Nat) : mul x (power y n) = power (mul x y) n :=
  eval_power _ _ _ _

theorem pow_left (x y : F) (n : Nat) : mul (power x n) y = power (mul x y) n := by
  rw [comm, pow_right, comm]

end Poly

def lo (x : F) := x.extractLsb' 0 64
def hi (x : F) := x.extractLsb' 64 64
def widen (x : Limb) := x.setWidth 128

def raw (x y : Limb) : Nat → F
  | 0 => 0
  | n+1 => if x.getLsbD n then raw x y n ^^^ (widen y <<< n) else raw x y n

def clmul64 (x y : Limb) := raw x y 64

open Poly

theorem raw_eval (x y : Limb) (n : Nat) (h : n ≤ 64) :
    raw x y n = eval (widen x) (widen y) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [raw, eval, ih (by omega)]
    simp only [widen, BitVec.getLsbD_setWidth, decide_eq_true (by omega : n < 128),
      Bool.true_and, shift_exact y n (by omega)]

theorem eval_stop (x y : Limb) (n : Nat) (h : 64 ≤ n) :
    eval (widen x) (widen y) n = eval (widen x) (widen y) 64 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, eval, ite_eq_right, ih (by omega)]
    simp [widen, BitVec.getLsbD_of_ge x _ (by omega : 64 ≤ 64+k)]

theorem clmul64_eq (x y : Limb) : clmul64 x y = mul (widen x) (widen y) :=
  (raw_eval x y 64 (by decide)).trans (eval_stop x y 128 (by decide)).symm

theorem split128 (x : F) : widen (lo x) ^^^ power (widen (hi x)) 64 = x := by
  unfold widen
  rw [shift_exact _ _ (by decide)]
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi'
  by_cases h : i < 64
  · simp [lo, hi, hi', h]
  · simp [lo, hi, hi', h, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]

/-- Multiply by z^64, folding the outgoing limb by z^128 = z^7 + z^2 + z + 1. -/
def fold64 (x : F) : F := (x <<< 64) ^^^ clmul64 (hi x) 0x87

theorem modulus : power (power 1 64) 64 = widen 0x87 := by
  change z (power 1 127) = _
  rw [basis 127 (by decide)]
  rfl

theorem fold64_eq (x : F) : fold64 x = power x 64 := by
  have a : x <<< 64 = widen (lo x) <<< 64 := by
    apply BitVec.eq_of_getLsbD_eq_iff.mpr
    intro i h
    simp [lo, widen, h, show i - 64 < 64 by omega, show i - 64 < 128 by omega]
  have b (y : F) : mul y (widen 0x87) = power (power y 64) 64 := by
    rw [← modulus, pow_right, pow_right, mul_one]
  rw [fold64, a, clmul64_eq, b]
  have c : power (widen (lo x)) 64 = widen (lo x) <<< 64 := shift_exact _ _ (by decide)
  rw [← c, ← power_add, split128]

/-- Four schoolbook products and two high-limb reductions, in Horner order. -/
def gf128Mul (x y : F) : F :=
  clmul64 (lo x) (lo y) ^^^ fold64
    ((clmul64 (lo x) (hi y) ^^^ clmul64 (hi x) (lo y)) ^^^ fold64 (clmul64 (hi x) (hi y)))

theorem gf128Mul_eq (x y : F) : gf128Mul x y = mul x y := by
  unfold gf128Mul
  simp only [fold64_eq, clmul64_eq, power_add]
  conv => rhs; rw [← split128 x, ← split128 y]
  simp only [add_left, add_right, pow_left, pow_right, power_add]
  ac_rfl
#trjitt_verify_axioms z_add
#trjitt_verify_axioms power_add
#trjitt_verify_axioms eval_add
#trjitt_verify_axioms power_z
#trjitt_verify_axioms eval_z
#trjitt_verify_axioms eval_power
#trjitt_verify_axioms eval_zero
#trjitt_verify_axioms exchange
#trjitt_verify_axioms shift_exact
#trjitt_verify_axioms basis
#trjitt_verify_axioms eval_one
#trjitt_verify_axioms mul_one
#trjitt_verify_axioms comm
#trjitt_verify_axioms assoc
#trjitt_verify_axioms add_left
#trjitt_verify_axioms add_right
#trjitt_verify_axioms pow_right
#trjitt_verify_axioms pow_left
#trjitt_verify_axioms raw_eval
#trjitt_verify_axioms eval_stop
#trjitt_verify_axioms clmul64_eq
#trjitt_verify_axioms split128
#trjitt_verify_axioms modulus
#trjitt_verify_axioms fold64_eq
#trjitt_verify_axioms gf128Mul_eq
end Sinter.Splice
