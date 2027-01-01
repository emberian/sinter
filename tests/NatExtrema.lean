-- SPDX-License-Identifier: AGPL-3.0-only
set_option autoImplicit false
namespace NatExtrema

-- Lowering the comparison must preserve the computed child in the
-- selected arm. A second traversal per level is exponential here.
def largest : List Nat → Nat
  | [] => 0
  | x :: xs => max x (largest xs)

def smallest : List Nat → Nat
  | [] => 1000
  | x :: xs => min (smallest xs) x

def chain (n : Nat) : Nat :=
  let xs := List.range n
  largest xs + 10000 * smallest xs.reverse

def wide (n : Nat) : Nat :=
  let x := 2^63 + n
  let y := (2^63 : Nat) + 11
  let z := (2^80 : Nat) + n
  (max x y - 2^63) + 100 * (min x y - 2^63) +
    10000 * (max x z - 2^80) + 1000000 * (min x z - 2^63)

section
local instance : Max Nat := ⟨fun x y => x + y + 7⟩
local instance : Min Nat := ⟨fun x y => x * y + 5⟩
def custom (n : Nat) : Nat := max n 2 + 100 * min 3 n
end

#guard chain 0 == 10000000 && chain 70 == 69
#guard wide 9 == 9090911
#guard custom 4 == 1713
end NatExtrema
