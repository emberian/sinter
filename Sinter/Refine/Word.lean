/- SPDX-License-Identifier: AGPL-3.0-only -/
import Init

/-! Bit operations used by the packed carrier. The structural instance
also witnesses that these laws are realizable without choice. -/
set_option autoImplicit false
namespace Sinter.Refine.Word

def bit (x i : Nat) := decide (x / 2^i % 2 = 1)

theorem bit_zero (x : Nat) : bit x 0 = decide (x % 2 = 1) := by
  simp only [bit, Nat.pow_zero, Nat.div_one]

theorem zero_bit (i : Nat) : bit 0 i = false := by
  simp only [bit, Nat.zero_div, Nat.zero_mod]; rfl

theorem bit_succ (x i : Nat) : bit x (i+1) = bit (x/2) i := by
  unfold bit
  rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm 2]

theorem bit_small {x i : Nat} (h : x < 2^i) : bit x i = false := by
  rw [bit, Nat.div_eq_of_lt h]; rfl

class Ops where
  band : UInt64 → UInt64 → UInt64
  bor : UInt64 → UInt64 → UInt64
  inv : UInt64 → UInt64
  ctz : UInt64 → Nat
  bit_band (x y : UInt64) {i : Nat} (h : i < 64) :
    bit (band x y).toNat i = (bit x.toNat i && bit y.toNat i)
  bit_bor (x y : UInt64) {i : Nat} (h : i < 64) :
    bit (bor x y).toNat i = (bit x.toNat i || bit y.toNat i)
  bit_inv (x : UInt64) {i : Nat} (h : i < 64) :
    bit (inv x).toNat i = !bit x.toNat i
  ctz_spec {x : UInt64} (hx : x ≠ 0) :
    ctz x < 64 ∧ bit x.toNat (ctz x) = true ∧ ∀ i, bit x.toNat i = true → ctz x ≤ i

namespace Portable

private def mix (f : Bool → Bool → Bool) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, x, y =>
    (if f (bit x 0) (bit y 0) then 1 else 0) + 2 * mix f n (x/2) (y/2)

private theorem mix_lt (f : Bool → Bool → Bool) (n x y : Nat) : mix f n x y < 2^n := by
  induction n generalizing x y with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [mix, Nat.pow_succ, Nat.mul_comm (2^n)]
    have h := Nat.mul_le_mul_left 2 (ih (x/2) (y/2))
    rw [Nat.mul_succ] at h
    rw [Nat.add_comm]
    apply Nat.lt_of_lt_of_le _ h
    apply Nat.add_lt_add_left
    split <;> decide

private theorem bit_mix (f : Bool → Bool → Bool) {n i : Nat} (h : i < n) (x y : Nat) :
    bit (mix f n x y) i = f (bit x i) (bit y i) := by
  induction n generalizing x y i with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    rw [mix]
    cases i with
    | zero =>
      rw [bit_zero, Nat.add_mul_mod_self_left]
      cases f (bit x 0) (bit y 0) <;> rfl
    | succ i =>
      rw [bit_succ, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt
        (show (if f (bit x 0) (bit y 0) then 1 else 0) < 2 by split <;> decide),
        Nat.zero_add, ih (Nat.lt_of_succ_lt_succ h), bit_succ, bit_succ]

def band (x y : UInt64) : UInt64 :=
  UInt64.ofNatLT _ (mix_lt and 64 x.toNat y.toNat)

def bor (x y : UInt64) : UInt64 :=
  UInt64.ofNatLT _ (mix_lt or 64 x.toNat y.toNat)

def inv (x : UInt64) : UInt64 :=
  UInt64.ofNatLT _ (mix_lt (fun a _ => !a) 64 x.toNat 0)

theorem bit_band (x y : UInt64) {i : Nat} (h : i < 64) :
    bit (band x y).toNat i = (bit x.toNat i && bit y.toNat i) := bit_mix and h _ _

theorem bit_bor (x y : UInt64) {i : Nat} (h : i < 64) :
    bit (bor x y).toNat i = (bit x.toNat i || bit y.toNat i) := bit_mix or h _ _

theorem bit_inv (x : UInt64) {i : Nat} (h : i < 64) :
    bit (inv x).toNat i = !bit x.toNat i := bit_mix (fun a _ => !a) h _ 0

end Portable

private theorem bit_pow (i j : Nat) : bit (2^i) j = decide (i = j) := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => rw [bit_succ, show 2^0/2 = 0 by rfl, zero_bit]; rfl
  | succ i ih =>
    rw [Nat.pow_succ, Nat.mul_comm]
    cases j with
    | zero =>
      rw [bit_zero, ← Nat.zero_add (2 * 2^i), Nat.add_mul_mod_self_left]; rfl
    | succ j =>
      rw [bit_succ, Nat.mul_div_cancel_left _ (by decide), ih, decide_eq_decide]
      exact (Nat.succ.injEq i j).symm.to_iff

@[inline] def mask (i : Fin 64) : UInt64 :=
  1 <<< UInt64.ofNatLT i.val (Nat.lt_trans i.isLt (by decide))

theorem bit_mask (i : Fin 64) (j : Nat) : bit (mask i).toNat j = decide (i.val = j) := by
  have h : 2^i.val < 2^64 := by
    apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt)
    rw [Nat.pow_succ, Nat.mul_two]
    exact Nat.lt_add_of_pos_right (Nat.two_pow_pos _)
  rw [mask, UInt64.toNat_shiftLeft, UInt64.toNat_ofNatLT, Nat.mod_eq_of_lt i.isLt,
      show (1 : UInt64).toNat = 1 by rfl, Nat.one_shiftLeft, Nat.mod_eq_of_lt h, bit_pow]

namespace Portable

-- The loop is only entered on a nonzero word. A fuel of x is sufficient
-- for the structural specification, including the runtime's zero case.
private def zeros : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => if x = 0 ∨ x % 2 = 1 then 0 else zeros n (x/2) + 1

def ctz (x : @& Nat) := zeros x x

private theorem first (n x : Nat) (hx : 0 < x) (hn : x ≤ n) :
    bit x (zeros n x) = true ∧ ∀ i, bit x i = true → zeros n x ≤ i := by
  induction n generalizing x with
  | zero => exact (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le hx hn)).elim
  | succ n ih =>
    rw [zeros]
    split
    · rename_i h
      exact ⟨by rw [bit_zero]; exact decide_eq_true (h.resolve_left (Nat.ne_of_gt hx)),
        fun _ _ => Nat.zero_le _⟩
    · rename_i h
      have he := (Nat.mod_two_eq_zero_or_one x).resolve_right (fun e => h (.inr e))
      have eq := Nat.mod_add_div x 2
      rw [he, Nat.zero_add, Nat.two_mul] at eq
      have pos : 0 < x/2 := Nat.pos_of_ne_zero fun e => by
        rw [e] at eq; exact Nat.ne_of_gt hx eq.symm
      have lt : x/2 < x := Nat.lt_of_lt_of_eq (Nat.lt_add_of_pos_right pos) eq
      obtain ⟨a,b⟩ := ih _ pos (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le lt hn))
      refine ⟨by rw [bit_succ]; exact a, ?_⟩
      rintro (_|i) hi
      · rw [bit_zero,he] at hi; contradiction
      · rw [bit_succ] at hi; exact Nat.succ_le_succ (b i hi)

theorem ctz_spec {x : UInt64} (hx : x ≠ 0) :
    ctz x.toNat < 64 ∧ bit x.toNat (ctz x.toNat) = true ∧
      ∀ i, bit x.toNat i = true → ctz x.toNat ≤ i := by
  have h := first x.toNat x.toNat (Nat.pos_of_ne_zero fun e => hx (UInt64.toNat_inj.mp e)) (Nat.le_refl _)
  refine ⟨?_,h⟩
  apply Nat.lt_of_not_ge
  intro le
  exact Bool.noConfusion (h.1.symm.trans (bit_small
    (Nat.lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) le))))

@[instance_reducible] def ops : Ops :=
  ⟨band,bor,inv,fun x => ctz x.toNat,bit_band,bit_bor,bit_inv,ctz_spec⟩

end Portable

private theorem borrow (i x : Nat) (hi : bit x i = true) :
    bit (x-1) i = true ↔ ∃ j < i, bit x j = true := by
  induction i generalizing x with
  | zero =>
    rw [bit_zero] at hi
    have eq := Nat.mod_add_div x 2
    rw [of_decide_eq_true hi] at eq
    rw [← eq, Nat.add_comm 1, Nat.add_sub_cancel, bit_zero,
        ← Nat.zero_add (2 * (x/2)), Nat.add_mul_mod_self_left]
    exact ⟨fun h => by contradiction, fun ⟨_,lt,_⟩ => (Nat.not_lt_zero _ lt).elim⟩
  | succ i ih =>
    rw [bit_succ] at hi ⊢
    have eq := Nat.mod_add_div x 2
    rcases Nat.mod_two_eq_zero_or_one x with he | ho
    · rw [he,Nat.zero_add,Nat.two_mul] at eq
      have pos : 0 < x/2 := Nat.pos_of_ne_zero fun e => by
        rw [e,zero_bit] at hi; contradiction
      have sub : (x-1)/2 = x/2-1 := by
        have e : 1 + 2 * (x/2-1) = x-1 := by
          apply Nat.add_right_cancel (m := 1)
          rw [Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) (Nat.lt_of_lt_of_eq
            (Nat.lt_add_of_pos_right pos) eq)), Nat.add_comm 1, Nat.add_assoc,
            show 1+1 = 2 by rfl, ← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel pos, Nat.two_mul, eq]
        rw [← e,Nat.add_mul_div_left _ _ (by decide),show 1/2 = 0 by rfl,Nat.zero_add]
      rw [sub,ih _ hi]
      constructor
      · exact fun ⟨j,lt,h⟩ => ⟨j+1,Nat.succ_lt_succ lt,by rw [bit_succ,h]⟩
      · rintro ⟨_|j,lt,h⟩
        · rw [bit_zero,he] at h; contradiction
        · exact ⟨j,Nat.lt_of_succ_lt_succ lt,by rw [bit_succ] at h; exact h⟩
    · rw [ho,Nat.add_comm 1] at eq
      have e : x - 1 = 2 * (x/2) := congrArg (· - 1) eq.symm |>.trans (Nat.add_sub_cancel _ _)
      rw [e,Nat.mul_div_cancel_left _ (by decide)]
      exact ⟨fun _ => ⟨0,Nat.zero_lt_succ _,by rw [bit_zero]; exact decide_eq_true ho⟩,fun _ => hi⟩

open Ops
variable [Ops]

@[inline] def blsr (x : UInt64) := band x (x-1)

theorem bit_blsr {x : UInt64} (hx : x ≠ 0) {i : Nat} (hi : i < 64) :
    bit (blsr x).toNat i = true ↔ bit x.toNat i = true ∧ ctz x < i := by
  have pos : 0 < x.toNat := Nat.pos_of_ne_zero fun e => hx (UInt64.toNat_inj.mp e)
  have sub : (x-1).toNat = x.toNat - 1 := by
    rw [UInt64.toNat_sub,show (1 : UInt64).toNat = 1 by rfl, Nat.add_comm (2^64 - 1), ← Nat.add_sub_assoc (by decide : 1 ≤ 2^64), Nat.add_comm x.toNat, Nat.add_sub_assoc pos, Nat.add_mod_left,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le ..) x.toNat_lt)]
  obtain ⟨_,firstBit,least⟩ := ctz_spec hx
  rw [blsr,bit_band _ _ hi,sub,Bool.and_eq_true]
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨j,lt,hj⟩ := (borrow i _ b).mp h
    exact ⟨b,Nat.lt_of_le_of_lt (least j hj) lt⟩
  · exact fun ⟨b,lt⟩ => ⟨b,(borrow i _ b).mpr ⟨_,lt,firstBit⟩⟩

end Sinter.Refine.Word
