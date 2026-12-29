/- SPDX-License-Identifier: AGPL-3.0-only -/
namespace Support

def slow (x : Nat) := Nat.add x (Nat.succ Nat.zero)
def fast (x : Nat) := Nat.succ x
@[csimp] theorem replaceSlow : slow = fast := Eq.refl fast

unsafe def plusTwo (x : Nat) := Nat.add x 2
@[implemented_by plusTwo] def logical (x : Nat) := Nat.add x 1

end Support
