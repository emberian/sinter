-- SPDX-License-Identifier: AGPL-3.0-only
/-! Cover a finite decision while leaving its payload arbitrary. A proof
for each selector value can itself be a second such decision. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.Selector

def Agreement (f g : Nat → Nat) : Nat → Prop
  | 0 => True
  | n+1 => Agreement f g n ∧ f n = g n

theorem within (f g : Nat → Nat) (k : Nat) (agree : Agreement f g k) (i : Nat)
    (ok : i < k) : f i = g i := by
  induction k with
  | zero => exact False.elim (Nat.not_lt_zero _ ok)
  | succ k ih =>
    rw [Agreement] at agree
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ok) with lt | eq
    · exact ih agree.1 lt
    · rw [eq]
      exact agree.2

theorem onMod (f g : Nat → Nat) (k : Nat) (x : Nat)
    (agree : Agreement f g (k+1)) : f (x%(k+1)) = g (x%(k+1)) :=
  within f g (k+1) agree _ (Nat.mod_lt _ (Nat.succ_pos _))

end Sinter.Core.Observation.Selector
