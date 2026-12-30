-- SPDX-License-Identifier: AGPL-3.0-only
set_option maxRecDepth 65536
set_option exponentiation.threshold 512
set_option maxHeartbeats 4000000
example : 2^63 + 2^63 = (2^64 : Nat) := by decide
example : Nat.beq ((2^130 + 1) * (2^130 + 1)) (2^260 + 2^131 + 1) = true := rfl
def wideIdentities : Bool :=
  (List.range 512).all fun i =>
    let a := 2^(i+129)
    Nat.beq ((a+1)*(a+1)) (a*a + a*2 + 1)
example : wideIdentities = true := by decide +kernel
