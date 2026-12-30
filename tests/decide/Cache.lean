-- SPDX-License-Identifier: AGPL-3.0-only
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
namespace Cache
structure Row where
  key : Nat
  active : Bool

def rows : Array Row :=
  ((List.range 256).map fun i => Row.mk i (Nat.beq (i % 2) 1)).toArray

def active (key : Nat) : Bool :=
  rows.toList.any fun row => Nat.beq key row.key && row.active

example : active (nat_lit 202) = false := rfl
example : active (nat_lit 203) = true := rfl
example : active (nat_lit 204) = false := rfl
example : active (nat_lit 205) = true := rfl
example : active (nat_lit 256) = false := rfl
end Cache
