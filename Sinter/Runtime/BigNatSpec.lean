-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Ir.Sem
import Trjitt.AxiomGate

/-! Little-endian radix 2^64 arithmetic. Each digit operation uses the
    semantics of the corresponding SinterSSA wide instructions. -/
set_option autoImplicit false
namespace Sinter.Runtime.BigNat
open Sinter.Ir

abbrev Limbs := List UInt64
local notation "radix" => (2^64 : Nat)
abbrev limit : Nat := 2^62

def toNat : Limbs → Nat
  | [] => 0
  | d :: ds => d.toNat + radix * toNat ds

def trim : Limbs → Limbs
  | [] => []
  | d :: ds =>
    let rest := trim ds
    if rest.isEmpty && d == 0 then [] else d :: rest

def canonical (xs : Limbs) : Prop := trim xs = xs

theorem toNat_trim (xs : Limbs) : toNat (trim xs) = toNat xs := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    simp only [trim]
    split
    · rename_i h
      simp at h
      rw [h.1] at ih
      rw [h.2, toNat, toNat, ← ih]
      rfl
    · simp only [toNat, ih]

theorem canonical_trim (xs : Limbs) : canonical (trim xs) := by
  unfold canonical
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    rw [trim]
    dsimp only
    split
    · rfl
    · rename_i h
      simp [trim, ih, h]

theorem trim_zero {xs : Limbs} (h : toNat xs = 0) : trim xs = [] := by
  induction xs with
  | nil => rfl
  | cons d ds ih =>
    rw [toNat] at h
    have hd : d = 0 := UInt64.toNat_inj.mp (by change d.toNat = 0; omega)
    rw [trim, ih (by omega), hd]
    rfl

theorem trim_unique (xs ys : Limbs) (h : toNat xs = toNat ys) : trim xs = trim ys := by
  induction xs generalizing ys with
  | nil => exact (trim_zero h.symm).symm
  | cons d ds ih =>
    cases ys with
    | nil => exact trim_zero h
    | cons e es =>
      simp only [toNat] at h
      have hd := d.toNat_lt
      have he := e.toNat_lt
      have de : d = e := UInt64.toNat_inj.mp (by omega)
      have ht := ih es (by omega)
      simp only [trim, de, ht]

theorem canonical_unique {xs ys : Limbs} (hx : canonical xs) (hy : canonical ys)
    (h : toNat xs = toNat ys) : xs = ys :=
  hx.symm.trans ((trim_unique xs ys h).trans hy)

def digits (n : Nat) : Limbs :=
  if h : n = 0 then [] else n.toUInt64 :: digits (n / radix)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem toNat_digits (n : Nat) : toNat (digits n) = n := by
  rw [digits]
  split
  · subst n; rfl
  · rw [toNat, toNat_digits (n / radix), Nat.toUInt64_eq, UInt64.toNat_ofNat']
    omega
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem digits_zero {n : Nat} (h : digits n = []) : n = 0 := by
  rw [← toNat_digits n, h]; rfl

theorem canonical_digits (n : Nat) : canonical (digits n) := by
  unfold canonical
  rw [digits]
  split
  · rfl
  · rw [trim, show trim (digits (n / radix)) = digits (n / radix) from canonical_digits _]
    dsimp only
    split
    · rename_i h
      simp at h
      have hz := digits_zero h.1
      have hn := congrArg UInt64.toNat h.2
      simp only [Nat.toUInt64_eq,UInt64.toNat_ofNat', UInt64.toNat_zero] at hn
      omega
    · rfl
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem adc (a b c : UInt64) (hc : c.toNat ≤ 1) :
    let p := evalWide .addCarry64 a b c
    p.1.toNat + radix * p.2.toNat = a.toNat + b.toNat + c.toNat ∧ p.2.toNat ≤ 1 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have he : (c &&& 1).toNat = c.toNat := by
    rw [UInt64.toNat_and]
    change c.toNat &&& (2^1 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  simp only [evalWide, he, UInt64.toNat_ofNat']
  omega

theorem sbb (a b c : UInt64) (hc : c.toNat ≤ 1) :
    let p := evalWide .subBorrow64 a b c
    p.1.toNat + b.toNat + c.toNat = a.toNat + radix * p.2.toNat ∧ p.2.toNat ≤ 1 := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have he : (c &&& 1).toNat = c.toNat := by
    rw [UInt64.toNat_and]
    change c.toNat &&& (2^1 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]; omega
  simp only [evalWide, UInt64.toNat_sub, he]
  split <;> simp <;> omega


def zipWide (op : WideOp) : Nat → Limbs → Limbs → UInt64 → Limbs × UInt64
  | 0, _, _, c => ([],c)
  | n+1, a, b, c =>
    let (d,next) := evalWide op (a.headD 0) (b.headD 0) c
    let (ds,last) := zipWide op n a.tail b.tail next
    (d :: ds, last)

theorem split_digit (xs : Limbs) :
    toNat xs = (xs.headD 0).toNat + radix * toNat xs.tail := by cases xs <;> rfl

theorem carry_chain (n : Nat) (a b : Limbs) (c : UInt64)
    (ha : a.length ≤ n) (hb : b.length ≤ n) (hc : c.toNat ≤ 1) :
    let r := zipWide .addCarry64 n a b c
    toNat (r.1 ++ [r.2]) = toNat a + toNat b + c.toNat := by
  induction n generalizing a b c with
  | zero =>
    simp at ha hb
    subst a b
    simp [zipWide, toNat]
  | succ n ih =>
    obtain ⟨eq,bit⟩ := adc (a.headD 0) (b.headD 0) c hc
    have step := ih a.tail b.tail _ (by simp; omega) (by simp; omega) bit
    simp only [zipWide, List.cons_append, toNat]
    have sa := split_digit a
    have := split_digit b
    omega

theorem borrow_chain (n : Nat) (a b : Limbs) (c : UInt64)
    (ha : a.length ≤ n) (hb : b.length ≤ n) (hc : c.toNat ≤ 1) :
    let r := zipWide .subBorrow64 n a b c
    (r.2 = 0 ↔ toNat b + c.toNat ≤ toNat a) ∧
      (r.2 = 0 → toNat r.1 + toNat b + c.toNat = toNat a) := by
  induction n generalizing a b c with
  | zero =>
    simp at ha hb
    subst a b
    simp [zipWide, toNat, ← UInt64.toNat_inj]
  | succ n ih =>
    have hd := (evalWide .subBorrow64 (a.headD 0) (b.headD 0) c).1.toNat_lt
    obtain ⟨eq,bit⟩ := sbb (a.headD 0) (b.headD 0) c hc
    obtain ⟨ord,step⟩ := ih a.tail b.tail _ (by simp; omega) (by simp; omega) bit
    have sa := split_digit a
    have sb := split_digit b
    simp only [zipWide, toNat]
    constructor
    · rw [ord]; omega
    · intro h
      have := step h
      omega

def add (a b : Limbs) : Limbs :=
  let r := zipWide .addCarry64 (max a.length b.length) a b 0
  trim (r.1 ++ [r.2])

def diff (a b : Limbs) := zipWide .subBorrow64 (max a.length b.length) a b 0

def sub (a b : Limbs) : Limbs :=
  let r := diff a b
  if r.2 = 0 then trim r.1 else []

def cmp (a b : Limbs) : Ordering :=
  if (diff a b).2 ≠ 0 then .lt else if (diff b a).2 ≠ 0 then .gt else .eq

theorem toNat_add (a b : Limbs) : toNat (add a b) = toNat a + toNat b := by
  unfold add
  rw [toNat_trim]
  exact carry_chain _ a b 0 (Nat.le_max_left ..) (Nat.le_max_right ..) (by decide)

theorem diff_correct (a b : Limbs) :
    ((diff a b).2 = 0 ↔ toNat b ≤ toNat a) ∧
    ((diff a b).2 = 0 → toNat (diff a b).1 + toNat b = toNat a) :=
  borrow_chain _ a b 0 (Nat.le_max_left ..) (Nat.le_max_right ..) (by decide)

theorem toNat_sub (a b : Limbs) : toNat (sub a b) = toNat a - toNat b := by
  obtain ⟨ord,eq⟩ := diff_correct a b
  simp only [sub]
  split
  · rename_i h
    rw [toNat_trim]
    have := eq h
    omega
  · rename_i h
    rw [ord] at h
    rw [toNat]; omega

theorem toNat_cmp (a b : Limbs) : cmp a b = compare (toNat a) (toNat b) := by
  simp only [cmp, ne_eq, (diff_correct a b).1, (diff_correct b a).1, Nat.compare_eq_ite_lt, Nat.not_le]

/-- One schoolbook step, accumulating a complete word and the carry from
    the preceding column. Both additions can independently carry. -/
def mac (x y z c : UInt64) : UInt64 × UInt64 :=
  let p := evalWide .umulWide64 x y 0
  let a := evalWide .addCarry64 p.1 z 0
  let b := evalWide .addCarry64 a.1 c 0
  (b.1, p.2 + a.2 + b.2)

theorem product_bound (x y : UInt64) : x.toNat * y.toNat ≤ (radix - 1) * (radix - 1) :=
  Nat.mul_le_mul (by have := x.toNat_lt; omega) (by have := y.toNat_lt; omega)

theorem wide_product (x y : UInt64) :
    let p := evalWide .umulWide64 x y 0
    p.1.toNat + radix * p.2.toNat = x.toNat * y.toNat := by
  have := product_bound x y
  simp only [evalWide, UInt64.toNat_ofNat']
  omega

theorem mac_correct (x y z c : UInt64) :
    (mac x y z c).1.toNat + radix * (mac x y z c).2.toNat =
      x.toNat * y.toNat + z.toNat + c.toNat := by
  have p := wide_product x y
  have h := product_bound x y
  have a := (adc (evalWide .umulWide64 x y 0).1 z 0 (by decide)).1
  have b := (adc (evalWide .addCarry64 (evalWide .umulWide64 x y 0).1 z 0).1 c 0 (by decide)).1
  have hz := z.toNat_lt
  have hc := c.toNat_lt
  simp only [UInt64.toNat_zero] at a b
  simp only [mac, UInt64.toNat_add]
  omega

def row (x : UInt64) : Limbs → Limbs → UInt64 → Limbs
  | [], zs, c => add zs [c]
  | y :: ys, zs, c =>
    let p := mac x y (zs.headD 0) c
    p.1 :: row x ys zs.tail p.2

theorem row_correct (x : UInt64) (ys zs : Limbs) (c : UInt64) :
    toNat (row x ys zs c) = x.toNat * toNat ys + toNat zs + c.toNat := by
  induction ys generalizing zs c with
  | nil => simp [row, toNat_add, toNat]
  | cons y ys ih =>
    simp only [row, toNat, ih, Nat.mul_add]
    rw [Nat.mul_left_comm x.toNat radix]
    have := mac_correct x y (zs.headD 0) c
    have eq := split_digit zs
    omega

def mul (a b : Limbs) : Limbs :=
  trim (a.foldr (fun x zs => row x b (0 :: zs) 0) [])

theorem toNat_mul (a b : Limbs) : toNat (mul a b) = toNat a * toNat b := by
  rw [mul, toNat_trim]
  induction a with
  | nil => simp [toNat]
  | cons d ds ih =>
    simp only [List.foldr_cons, row_correct, toNat, ih, Nat.add_mul, Nat.mul_assoc]
    simp


end Sinter.Runtime.BigNat
