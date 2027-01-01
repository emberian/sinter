-- SPDX-License-Identifier: AGPL-3.0-only
set_option autoImplicit false
namespace NatRangeDriver
def scan : Nat → Nat → Nat
  | 0, s => s
  | n+1, s =>
    scan n (((s+(if (s+n)%5 == 1 then 13 else 19))+7)%97)
def app (x : Nat) := scan x 17
def huge (x : Nat) := scan x (2^80+13)
def seed (x : Nat) := scan 9 x
end NatRangeDriver
