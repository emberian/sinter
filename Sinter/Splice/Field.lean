-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Splice.GF128

/-! A field certificate for the concrete modulus. In the quotient ring,
D(x) = x² + x is linear and divisible by x. A chain of length 128 ending
at 1 therefore gives a basis in which every nonzero vector divides 1.
Only the single chain endpoint is a closed computation. The cardinality
argument below never enumerates the field during checking or execution. -/
set_option autoImplicit false
namespace Sinter.Splice.Field
open Poly

def delta (x : F) := gf128Mul x x ^^^ x
def iter (x : F) : Nat → F
  | 0 => x
  | n+1 => delta (iter x n)

def seed : F := 1 <<< 121

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem chain : iter seed 127 = 1 := by decide +kernel
#trjitt_verify_axioms chain

theorem delta_add (x y : F) : delta (x ^^^ y) = delta x ^^^ delta y := by
  have h (a b c : F) : (a ^^^ b) ^^^ (b ^^^ c) = a ^^^ c := by
    rw [BitVec.xor_assoc, ← BitVec.xor_assoc b, BitVec.xor_self, BitVec.zero_xor]
  simp only [delta, gf128Mul_eq, add_left, add_right]
  rw [comm y x, h]
  ac_rfl

theorem iter_add (x y : F) (n : Nat) : iter (x ^^^ y) n = iter x n ^^^ iter y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, ih, delta_add]; rfl

theorem iter_iter (x : F) (n m : Nat) : iter (iter x n) m = iter x (n+m) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [iter, ih]; rfl

theorem delta_zero : delta 0 = 0 := by
  simpa using (delta_add 0 0)
theorem delta_one : delta 1 = 0 := by rw [delta, gf128Mul_eq, mul_one, BitVec.xor_self]; rfl

theorem divides (x : F) (n : Nat) : ∃ y, mul x y = iter x n := by
  induction n with
  | zero => exact ⟨1,mul_one x⟩
  | succ n ih =>
    obtain ⟨y,e⟩ := ih
    exact ⟨mul y (iter x n) ^^^ y, by rw [add_right, ← assoc, e, iter, delta, gf128Mul_eq]⟩

private def layer (n : Nat) := iter seed (127-n)

private theorem top (n : Nat) (h : n < 128) : iter (layer n) n = 1 := by
  rw [layer, iter_iter, Nat.sub_add_cancel (by omega : n ≤ 127), chain]

private def span : Nat → List F
  | 0 => [0]
  | n+1 => span n ++ (span n).map (fun x => x ^^^ layer n)

private theorem size (n : Nat) : (span n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [span, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

private theorem basis (n : Nat) (h : n ≤ 128) :
    (span n).Nodup ∧ ∀ x ∈ span n, iter x n = 0 ∧ (x = 0 ∨ ∃ k, iter x k = 1) := by
  induction n with
  | zero =>
    simp only [span, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
      and_self, true_and, List.mem_singleton]
    rintro _ rfl
    exact ⟨rfl, Or.inl rfl⟩
  | succ n ih =>
    obtain ⟨nd,prop⟩ := ih (by omega)
    have next : ∀ x ∈ (span n).map (fun y => y ^^^ layer n), iter x n = 1 := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      rw [iter_add, (prop y hy).1, top n h]
      simp
    rw [span]
    constructor
    · apply List.nodup_append.mpr
      refine ⟨nd, List.Pairwise.map _ ?_ nd, ?_⟩
      · intro a b ne e
        exact ne ((BitVec.xor_left_inj _).mp e)
      · intro x hx y hy e
        have t := next y hy
        rw [← e, (prop x hx).1] at t
        exact (by decide : (0 : F) ≠ 1) t
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact ⟨by rw [iter, (prop x hx).1, delta_zero], (prop x hx).2⟩
      · exact ⟨by rw [iter, next x hx, delta_one], Or.inr ⟨n,next x hx⟩⟩

private theorem full (x : F) : x ∈ span 128 := by
  apply Classical.byContradiction
  intro hx
  have nd := List.nodup_cons.mpr ⟨hx,(basis 128 (by decide)).1⟩
  have sub : x :: span 128 ⊆ (List.finRange (2^128)).map (fun i => (⟨i⟩ : F)) := by
    intro y _
    exact List.mem_map.mpr ⟨y.toFin,List.mem_finRange _,rfl⟩
  have bad := nd.length_le_of_subset sub
  rw [List.length_cons, size, List.length_map, List.length_finRange] at bad
  omega

theorem nonzero_unit (x : F) (hx : x ≠ 0) :
    ∃ y, gf128Mul x y = 1 ∧ gf128Mul y x = 1 := by
  obtain ⟨n,hn⟩ := ((basis 128 (by decide)).2 x (full x)).2.resolve_left hx
  obtain ⟨y,e⟩ := divides x n
  exact ⟨y, by rw [gf128Mul_eq,e,hn], by rw [gf128Mul_eq,comm,e,hn]⟩

/-- #tooth The unit conclusion really requires excluding zero. -/
theorem zero_not_unit (x : F) : gf128Mul 0 x ≠ 1 := by
  rw [gf128Mul_eq,comm]
  change eval x 0 128 ≠ _
  rw [eval_zero]
  decide

#trjitt_verify_axioms delta_add
#trjitt_verify_axioms iter_add
#trjitt_verify_axioms iter_iter
#trjitt_verify_axioms delta_zero
#trjitt_verify_axioms delta_one
#trjitt_verify_axioms divides
#trjitt_verify_axioms top
#trjitt_verify_axioms size
#trjitt_verify_axioms basis
#trjitt_verify_axioms full
#trjitt_verify_axioms nonzero_unit
#trjitt_verify_axioms zero_not_unit
end Sinter.Splice.Field
