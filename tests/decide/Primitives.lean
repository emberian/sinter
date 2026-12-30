-- SPDX-License-Identifier: AGPL-3.0-only
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace Primitives
def cycle (b : Bool) := (List.range 200).foldl (fun a _ => !a) b

example : cycle (Nat.beq (Nat.toUInt16 65539).toNat 3) = true := rfl
example : cycle (Nat.beq (Nat.toUInt64 18446744073709551617).toNat 1) = true := rfl
example : cycle (Nat.beq (ByteArray.empty.push 42).size 1) = true := rfl
example : cycle (Nat.beq "λ🐾".utf8ByteSize 6) = true := rfl
example : cycle (Nat.beq ((nat_lit 18446744073709551616) * (nat_lit 18446744073709551616))
    (nat_lit 340282366920938463463374607431768211456)) = true := rfl
end Primitives
