-- SPDX-License-Identifier: AGPL-3.0-only
/-! Compare the conversion primitives to the installed stock Lean runtime.
    The live word is supplied by argv at run time. -/
set_option autoImplicit false
namespace NaN
def literal (_ : Nat) : Nat := (Float.ofBits 0x7fffffffffffffff).toBits.toNat
def live (n : Nat) : Nat := (Float.ofBits n.toUInt64).toBits.toNat
@[noinline] def bits (x : Float) : UInt64 := x.toBits
@[noinline] def value (x : UInt64) : Float := Float.ofBits x
def through (n : Nat) : Nat := (bits (value n.toUInt64)).toNat
opaque fromBits (x : UInt64) : Float := Float.ofBits x
opaque asBits (x : Float) : UInt64 := x.toBits
def hidden (n : Nat) : Nat := (asBits (fromBits n.toUInt64)).toNat
def computed (n : Nat) : Nat :=
  let x := value n.toUInt64
  (bits (x / x)).toNat
def read32 (n : Nat) : Nat := (Float32.ofBits n.toUInt32).toBits.toNat
end NaN

def main (args : List String) : IO Unit := do
  let n := (args.headD "0").toNat!
  IO.println (NaN.literal n)
  IO.println (NaN.live n)
  IO.println (NaN.through n)
  IO.println (NaN.hidden n)
  IO.println (NaN.computed n)
  IO.println (NaN.read32 n)
