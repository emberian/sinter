-- SPDX-License-Identifier: AGPL-3.0-only
/-! Certificates for factoring weighted sums over Nat. The head
multiplier and common base may be arbitrary dynamic expressions. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.Affine

/-- A certificate step for a weighted sum over offsets of the same
    dynamic base. Neither the base nor the head multiplier must be known. -/
theorem weighted (p x n b i w left : Nat) (h : left = p * (x+n) + b) :
    left + (p+i) * w = p * (x+(n+w)) + (b+i*w) := by
  rw [h, ← Nat.add_assoc x n w, Nat.mul_add p (x+n) w, Nat.add_mul p i w]
  rw [Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm b]

theorem weightedStart (p x : Nat) : p*x = p * (x+0) + 0 := rfl

end Sinter.Core.Observation.Affine
