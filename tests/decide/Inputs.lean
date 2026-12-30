-- SPDX-License-Identifier: AGPL-3.0-only
namespace Reflection
def yes : Bool := true
def no : Bool := false
def nested : Bool := Bool.and (Bool.not no) (Bool.or no yes)
def liarImpl : Bool := true
@[implemented_by liarImpl] def liar : Bool := false
def throughLiar : Bool := Bool.not liar
@[extern "sinter_untrusted"] def external : Bool := true
def usesExternal : Bool := external
axiom uncertain : Bool
noncomputable def usesAxiom : Bool := uncertain
opaque sealed : Bool := true
def usesOpaque : Bool := sealed
noncomputable def choice : Bool := Classical.choice (show Nonempty Bool from ⟨true⟩)
def takesArg (x : Bool) := x
def number : Nat := 42
end Reflection

-- Raw kernel literals leave the arithmetic visible in a minimal export.
namespace Reflection
def carry : Bool :=
  Nat.beq (Nat.add (nat_lit 9223372036854775808) (nat_lit 9223372036854775808))
    (nat_lit 18446744073709551616)

def wide : Bool :=
  Nat.beq (Nat.mul (nat_lit 18446744073709551616) (nat_lit 18446744073709551616))
    (nat_lit 340282366920938463463374607431768211456)

def wrapped : Bool :=
  Nat.beq (Nat.add (nat_lit 9223372036854775808) (nat_lit 9223372036854775808)) (nat_lit 0)
end Reflection
