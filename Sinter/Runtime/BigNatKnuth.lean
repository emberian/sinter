-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.BigNatNormalize

/-! One quotient word of Algorithm D. The low words of the subtraction
    stay in the window. Only the high word is needed to detect a borrow. -/
set_option autoImplicit false
namespace Sinter.Runtime.BigNat.Knuth
open Sinter.Ir
local notation "B" => (2^64 : Nat)

theorem wide_div (lo d hi : UInt64) (h : hi.toNat < d.toNat) :
    let qr := evalWide .udiv128 lo d hi
    qr.1.toNat = (lo.toNat + B * hi.toNat) / d.toNat ∧
    qr.2.toNat = (lo.toNat + B * hi.toNat) % d.toNat := by
  have hd : 0 < d.toNat := Nat.zero_lt_of_lt h
  have lt : (lo.toNat + B * hi.toNat) / d.toNat < B := by
    rw [Nat.div_lt_iff_lt_mul hd]
    have := lo.toNat_lt
    omega
  simp only [evalWide,h,↓reduceIte,UInt64.toNat_ofNat',Nat.mod_eq_of_lt lt,
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hd) d.toNat_lt),and_self]

def estimate (lo d hi : UInt64) := (evalWide .udiv128 lo d hi).1

theorem estimate_bounds (lo d hi : UInt64) (hd : 0 < d.toNat) :
    let q := (estimate lo d hi).toNat
    let num := lo.toNat + B * hi.toNat
    q * d.toNat ≤ num ∧ (q+1 = B ∨ num < (q+1)*d.toNat) := by
  dsimp only [estimate]
  by_cases h : hi.toNat < d.toNat
  · rw [(wide_div lo d hi h).1]
    exact ⟨Nat.div_mul_le_self _ _, Or.inr ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _))⟩
  · simp only [evalWide,h,↓reduceIte]
    change (B-1)*d.toNat ≤ _ ∧ _
    exact ⟨by omega,Or.inl rfl⟩

/-- D3. Truncation discards less than P from the divisor, hence at
    most B*P from the estimated product. Normalization gives B*P ≤ 2*v. -/
theorem trial_bounds (u v p q d : Nat) (hp : 0 < p) (size : u < B*v)
    (norm : 2^63*p ≤ v) (top : v/p = d) (hq : q < B)
    (lo : q*d ≤ u/p) (hi : q+1 = B ∨ u/p < (q+1)*d) :
    q*v ≤ u + 2*v ∧ u < q*v + v := by
  have dv := (Nat.le_div_iff_mul_le hp).mp (Nat.le_of_eq top.symm)
  have vd := (Nat.div_lt_iff_lt_mul hp).mp (show v/p < d+1 by omega)
  rw [Nat.succ_mul] at vd
  constructor
  · have hu := (Nat.le_div_iff_mul_le hp).mp lo
    have a := Nat.mul_le_mul_left q (Nat.le_of_lt vd)
    rw [Nat.mul_add, ← Nat.mul_assoc] at a
    have b := Nat.mul_le_mul_right p (Nat.le_of_lt hq)
    omega
  · rw [← Nat.succ_mul, Nat.succ_eq_add_one]
    rcases hi with e|h
    · rwa [e]
    · have h' := (Nat.div_lt_iff_lt_mul hp).mp h
      rw [Nat.mul_assoc] at h'
      exact Nat.lt_of_lt_of_le h' (Nat.mul_le_mul_left _ dv)

/-- D4. Incoming and outgoing borrow are full words. -/
def subDigit (x y q c : UInt64) : UInt64 × UInt64 :=
  let p := evalWide .umulWide64 q y 0
  let s := evalWide .addCarry64 p.1 c 0
  let t := evalWide .subBorrow64 x s.1 0
  (t.1, p.2 + s.2 + t.2)

theorem subDigit_value (x y q c : UInt64) :
    let r := subDigit x y q c
    r.1.toNat + q.toNat*y.toNat + c.toNat = x.toNat + B*r.2.toNat := by
  have mul := wide_product q y
  have bound := product_bound q y
  have a := (adc (evalWide .umulWide64 q y 0).1 c 0 (by decide)).1
  have b := (sbb x (evalWide .addCarry64 (evalWide .umulWide64 q y 0).1 c 0).1 0 (by decide)).1
  have ht := (evalWide .subBorrow64 x
    (evalWide .addCarry64 (evalWide .umulWide64 q y 0).1 c 0).1 0).1.toNat_lt
  have hc := c.toNat_lt
  simp only [UInt64.toNat_zero] at a b
  simp only [subDigit, UInt64.toNat_add]
  omega

def subMul (q : UInt64) : Limbs → Limbs → UInt64 → Limbs × UInt64
  | [], _, c => ([],c)
  | y :: ys, xs, c =>
    let t := subDigit (xs.headD 0) y q c
    let r := subMul q ys xs.tail t.2
    (t.1 :: r.1, r.2)

theorem subMul_value (q : UInt64) (v u : Limbs) (c : UInt64) :
    let r := subMul q v u c
    r.1.length = v.length ∧
    toNat r.1 + q.toNat * toNat v + c.toNat + B^v.length * toNat (u.drop v.length) =
      toNat u + B^v.length * r.2.toNat := by
  induction v generalizing u c with
  | nil => simp [subMul,toNat,Nat.add_comm]
  | cons y ys ih =>
    obtain ⟨len,eq⟩ := ih u.tail (subDigit (u.headD 0) y q c).2
    have a := subDigit_value (u.headD 0) y q c
    have b := split_digit u
    have e : u.drop (ys.length+1) = u.tail.drop ys.length := by cases u <;> simp
    simp only [subMul, List.length_cons, len, toNat, Nat.mul_add, e]
    rw [Nat.mul_left_comm q.toNat B, show B^(ys.length+1) = B*B^ys.length from Nat.pow_succ',
        Nat.mul_assoc B (B^ys.length), Nat.mul_assoc B (B^ys.length)]
    exact ⟨trivial,by omega⟩

theorem addBack_value (v r : Limbs) (h : r.length = v.length) :
    let a := zipWide .addCarry64 v.length r v 0
    a.1.length = v.length ∧ a.2.toNat ≤ 1 ∧
    toNat a.1 + B^v.length*a.2.toNat = toNat r + toNat v := by
  suffices ∀ (c : UInt64), c.toNat ≤ 1 →
      let a := zipWide .addCarry64 v.length r v c
      a.1.length = v.length ∧ a.2.toNat ≤ 1 ∧
      toNat a.1 + B^v.length*a.2.toNat = toNat r + toNat v + c.toNat from this 0 (by decide)
  induction v generalizing r with
  | nil => simp at h; subst r; simp [zipWide,toNat]
  | cons y ys ih =>
    cases r with
    | nil => simp at h
    | cons x xs =>
      intro c hc
      obtain ⟨a,b⟩ := adc x y c hc
      obtain ⟨len,lt,eq⟩ := ih xs (by simpa using h) _ b
      simp only [List.length_cons,zipWide,List.headD_cons,List.tail_cons,len,toNat]
      rw [show B^(ys.length+1) = B*B^ys.length from Nat.pow_succ', Nat.mul_assoc B (B^ys.length)]
      exact ⟨trivial,lt,by omega⟩

/-- D5–6. A nonzero high word is a negative difference modulo B.
    Adding v back also adds its carry to that high word. -/
def correct (v : Limbs) : Nat → UInt64 → UInt64 → Limbs → UInt64 × Limbs
  | 0, q, _, r => (q,r)
  | fuel+1, q, high, r =>
    if high = 0 then (q,r) else
      let a := zipWide .addCarry64 v.length r v 0
      correct v fuel (q-1) (high+a.2) a.1

private theorem correct_value (v : Limbs) (u fuel : Nat) (q high : UInt64) (r : Limbs)
    (debt : Nat) (len : r.length = v.length) (limit : debt < B)
    (sign : high.toNat = (B-debt)%B)
    (eq : u + B^v.length * debt = q.toNat * toNat v + toNat r)
    (lo : q.toNat * toNat v ≤ u + fuel * toNat v)
    (hi : u < q.toNat * toNat v + toNat v) :
    let out := correct v fuel q high r
    out.1.toNat * toNat v + toNat out.2 = u ∧ toNat out.2 < toNat v := by
  induction fuel generalizing q high r debt with
  | zero =>
    rw [correct]
    have b := size_bound r
    rw [len] at b
    have : debt = 0 := by
      apply Classical.byContradiction; intro h
      have a := Nat.mul_le_mul_left (B^v.length) (show 1 ≤ debt by omega)
      rw [Nat.mul_one] at a
      rw [Nat.zero_mul] at lo
      omega
    rw [this,Nat.mul_zero] at eq
    exact ⟨by dsimp only; omega,by dsimp only; omega⟩
  | succ fuel ih =>
    rw [correct]
    split
    · rename_i h
      rw [h,UInt64.toNat_zero] at sign
      have : debt = 0 := by omega
      rw [this,Nat.mul_zero] at eq
      exact ⟨by dsimp only; omega,by dsimp only; omega⟩
    · rename_i h
      have pos : 0 < debt := by
        rw [← UInt64.toNat_inj,UInt64.toNat_zero] at h
        omega
      have a := Nat.mul_le_mul_left (B^v.length) pos
      have b := size_bound r
      rw [len] at b
      have qp : 0 < q.toNat := by
        apply Classical.byContradiction; intro z
        rw [show q.toNat = 0 by omega,Nat.zero_mul] at eq
        omega
      have step : (q-1).toNat * toNat v + toNat v = q.toNat * toNat v := by
        rw [← Nat.succ_mul, UInt64.toNat_sub, UInt64.toNat_one]
        congr 1
        have := q.toNat_lt
        omega
      obtain ⟨length,bit,carry⟩ := addBack_value v r len
      let c := (zipWide .addCarry64 v.length r v 0).2
      have cle : c.toNat ≤ debt := Nat.le_trans bit pos
      apply ih _ _ _ (debt - c.toNat) length (by omega)
      · rw [UInt64.toNat_add,sign]
        change (_ + c.toNat) % B = _
        omega
      · rw [Nat.mul_sub]
        have := Nat.mul_le_mul_left (B^v.length) cle
        change _ + B^v.length * c.toNat = _ at carry
        omega
      · rw [Nat.succ_mul] at lo
        omega
      · omega

def step (v u : Limbs) (n : Nat) : UInt64 × Limbs :=
  let high := atWord u (n+1)
  let q := estimate (atWord u n) (atWord v n) high
  let t := subMul q v u 0
  correct v 2 q (high-t.2) t.1

theorem step_value (v u : Limbs) (n : Nat) (len : v.length = n+1)
    (norm : 2^63 * B^n ≤ toNat v) (small : toNat u < B*toNat v) :
    (step v u n).1.toNat * toNat v + toNat (step v u n).2 = toNat u ∧
    toNat (step v u n).2 < toNat v := by
  have hp : 0 < B^n := Nat.pow_pos (by decide)
  have top := top_value v n len
  have den : 0 < (atWord v n).toNat := by
    have a := (Nat.le_div_iff_mul_le hp).mpr norm
    omega
  have last : toNat u / B^(n+1) = (atWord u (n+1)).toNat := by
    have bv := size_bound v
    rw [len] at bv
    have ub : toNat u < B^(n+1+1) := by
      rw [show B^(n+1+1) = B * B^(n+1) from Nat.pow_succ']
      omega
    rw [word_value, Nat.div_eq_of_lt ub, Nat.mul_zero,Nat.add_zero]
  let high := atWord u (n+1)
  let q := estimate (atWord u n) (atWord v n) high
  have est := estimate_bounds (atWord u n) (atWord v n) high den
  have num := word_value u n
  rw [last] at num
  obtain ⟨lo,hi⟩ := trial_bounds _ _ _ _ _ hp small norm top q.toNat_lt
    (num.symm ▸ est.1) (by rw [num]; exact est.2)
  let t := subMul q v u 0
  obtain ⟨length,eq⟩ := subMul_value q v u 0
  have head : toNat (u.drop v.length) = high.toNat := by rw [← drop_value,len]; exact last
  rw [head,UInt64.toNat_zero,Nat.add_zero] at eq
  have b := size_bound v
  have le : high.toNat ≤ t.2.toNat := by
    apply Classical.byContradiction; intro h
    have ge := Nat.mul_le_mul_left (B^v.length) (show t.2.toNat+1 ≤ high.toNat by omega)
    rw [Nat.mul_succ] at ge
    unfold t at ge
    omega
  refine correct_value v _ 2 q (high-t.2) t.1 (t.2.toNat-high.toNat) length ?_ ?_ ?_ lo hi
  · have := t.2.toNat_lt; omega
  · rw [UInt64.toNat_sub]
    have := t.2.toNat_lt
    omega
  · rw [Nat.mul_sub]
    have := Nat.mul_le_mul_left (B^v.length) le
    unfold t at *
    omega

end Sinter.Runtime.BigNat.Knuth
