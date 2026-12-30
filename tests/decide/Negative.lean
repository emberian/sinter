-- SPDX-License-Identifier: AGPL-3.0-only
def liarAnswer : Bool := true
@[implemented_by liarAnswer] def logicalFalse : Bool := false
noncomputable def unchosen : Bool := Classical.choice (show Nonempty Bool from ⟨true⟩)
axiom unknownBit : Bool
-- Each declaration must independently fail. The gate checks the line numbers.
example : False := by decide
example : logicalFalse = true := by decide +kernel
example : true = logicalFalse := rfl
example : unchosen = true := rfl
example : unknownBit = false := rfl
example : (340282366920938463463374607431768211456 : Nat) = 0 := by decide +kernel
