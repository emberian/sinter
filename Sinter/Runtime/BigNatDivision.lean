-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.BigNatSpec

set_option autoImplicit false
namespace Sinter.Runtime.BigNat

/-- Restoring division, consuming the high bits first. The recursion
    argument is just the incoming bit stream. All arithmetic on the
    partial quotient and remainder runs over little-endian limbs. -/
def restore (d : Limbs) (n : Nat) : Limbs × Limbs :=
  if h : n = 0 then ([],[]) else
    let p := restore d (n / 2)
    let r := add (add p.2 p.2) [(n%2).toUInt64]
    let q := add p.1 p.1
    if cmp r d = .lt then (q,r) else (add q [1],sub r d)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem restore_invariant (d : Limbs) (hd : 0 < toNat d) (n : Nat) :
    let p := restore d n
    toNat d * toNat p.1 + toNat p.2 = n ∧ toNat p.2 < toNat d := by
  rw [restore]
  split
  · subst n; simp [toNat,hd]
  · obtain ⟨eq,lt⟩ := restore_invariant d hd (n/2)
    have bit : toNat [(n%2).toUInt64] = n%2 := by
      rw [toNat,toNat,Nat.toUInt64_eq,UInt64.toNat_ofNat']; omega
    have one : toNat [1] = 1 := rfl
    simp only [toNat_cmp,Nat.compare_eq_ite_lt,toNat_add,bit]
    split
    · simp only [↓reduceIte, toNat_add,bit,Nat.mul_add]
      omega
    · have h : (if toNat d < toNat (restore d (n/2)).2 +
          toNat (restore d (n/2)).2 + n%2 then Ordering.gt else .eq) ≠ .lt := by
        split <;> decide
      simp only [h,↓reduceIte,toNat_sub,toNat_add,bit,one,Nat.mul_add,Nat.mul_one]
      omega
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def divMod (a d : Limbs) : Limbs × Limbs :=
  if toNat d = 0 then ([],trim a) else restore d (toNat a)

theorem toNat_divMod (a d : Limbs) :
    let p := divMod a d
    toNat p.1 = toNat a / toNat d ∧ toNat p.2 = toNat a % toNat d := by
  rw [divMod]
  split
  · rename_i h
    simp [h,toNat,toNat_trim]
  · have hd : 0 < toNat d := by omega
    obtain ⟨eq,lt⟩ := restore_invariant d hd (toNat a)
    dsimp only
    constructor
    · conv => rhs; lhs; rw [← eq]
      rw [Nat.mul_add_div hd,Nat.div_eq_of_lt lt,Nat.add_zero]
    · conv => rhs; lhs; rw [← eq]
      rw [Nat.mul_add_mod,Nat.mod_eq_of_lt lt]

/-- The word operations agree with restoring division even at the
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

theorem tooth_restoring :
    divMod [3,1] [0,1] = ([1],[3]) ∧
    divMod [0,0,1] [] = ([],[0,0,1]) ∧
    divMod [3,1] [0,1] ≠ ([],[3]) := by decide +kernel

end Sinter.Runtime.BigNat
