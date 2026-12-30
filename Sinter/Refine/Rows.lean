/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Refine.BitSet

/-! The list model is confined to the proof layer. Membership determines a
whole row, even when the model contains duplicates or uses another order. -/
set_option autoImplicit false
namespace Sinter.Refine.BitSet
open Word Sinter.Ir
variable {n : Nat}

private theorem digit_ext (w x y : Nat) (hx : x < 2^w) (hy : y < 2^w)
    (bits : ∀ i < w, bit x i = bit y i) : x = y := by
  induction w generalizing x y with
  | zero =>
    exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hx)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hy)).symm
  | succ w ih =>
    have low := bits 0 (Nat.zero_lt_succ _)
    rw [bit_zero,bit_zero,decide_eq_decide] at low
    have rem : x % 2 = y % 2 := by
      rcases Nat.mod_two_eq_zero_or_one x with e|e
      · exact e.trans ((Nat.mod_two_eq_zero_or_one y).resolve_right
          (fun h => Nat.zero_ne_one (e.symm.trans (low.mpr h)))).symm
      · exact e.trans (low.mp e).symm
    rw [Nat.pow_succ] at hx hy
    have high := ih (x/2) (y/2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hx)
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr hy) (fun i hi => by
        rw [← bit_succ,← bit_succ,bits _ (Nat.succ_lt_succ hi)])
    exact (Nat.mod_add_div x 2).symm.trans ((congr (congrArg Nat.add rem)
      (congrArg (2 * ·) high)).trans (Nat.mod_add_div y 2))

theorem ext_mem {a b : BitSet n} (width : n ≤ 1024) (h : ∀ r : VReg, r ∈ a ↔ r ∈ b) :
    a = b := by
  have same : a.words = b.words := by
    apply Array.ext (a.hSize.trans b.hSize.symm)
    intro j ha hb
    have hj : j < n := a.hSize ▸ ha
    apply UInt64.toNat_inj.mp
    apply digit_ext 64 _ _ (UInt64.toNat_lt _) (UInt64.toNat_lt _)
    intro i hi
    have lt : i + 64*j < 2^16 := by
      rw [Nat.add_comm]
      have h := Nat.mul_le_mul_left 64 (Nat.lt_of_lt_of_le hj width)
      rw [Nat.mul_succ] at h
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hi _) h
    have eq : (i+64*j).toUInt16.toNat = i+64*j := Nat.mod_eq_of_lt lt
    have m := h (i+64*j).toUInt16
    change mem _ _ = true ↔ mem _ _ = true at m
    simp only [mem,lane,eq,Nat.add_mul_div_left _ _ (by decide : 0 < 64),
      Nat.div_eq_of_lt hi,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,
      dite_eq_left hj,test_eq] at m
    exact Bool.eq_iff_iff.mpr m
  cases a; cases b; cases same; rfl

variable [Ops]

def pack (n : Nat) (xs : List VReg) := xs.foldr (fun x a => a.insert x) (empty n)

theorem mem_pack (n : Nat) (xs : List VReg) (r : VReg) :
    r ∈ pack n xs ↔ r ∈ xs ∧ r.toNat / 64 < n := by
  induction xs with
  | nil =>
    exact ⟨fun h => (mem_empty n r h).elim,fun h => (List.not_mem_nil h.1).elim⟩
  | cons x xs ih =>
    change r ∈ (pack n xs).insert x ↔ _
    rw [mem_insert,ih,List.mem_cons]
    constructor
    · rintro (⟨a,b⟩|⟨rfl,b⟩)
      · exact ⟨.inr a,b⟩
      · exact ⟨.inl rfl,b⟩
    · rintro ⟨rfl|m,b⟩
      · exact .inr ⟨rfl,b⟩
      · exact .inl ⟨m,b⟩

theorem pack_eq {xs : List VReg} {a : BitSet n} (width : n ≤ 1024)
    (h : ListBitSetRel xs a) : pack n xs = a := by
  apply ext_mem width
  intro r
  rw [mem_pack,show r ∈ xs ↔ r ∈ a from h r]
  exact ⟨And.left,fun m => ⟨m,by
    change mem _ _ = true at m
    unfold mem at m
    split at m
    · assumption
    · contradiction⟩⟩

end Sinter.Refine.BitSet
