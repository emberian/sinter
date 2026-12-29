/- SPDX-License-Identifier: AGPL-3.0-only -/
def refs (n : Nat) : Nat := runST fun s => do
  let x ← ST.mkRef (σ := s) n
  let y ← ST.mkRef (σ := s) (n + 1)
  let z := x
  z.modify fun a => a + 3
  let first ← x.get
  y.set (first + 2)
  let old ← x.swap 0
  return old + (← y.get) + (← x.get)

def floatOps (n : Nat) : Nat :=
  let x := Float.ofNat n
  let y := Float.sqrt (x * x)
  let z := (y + 8 - 2) / 2
  if z ≤ x then
    if -x < z then
      if (Float.ofBits z.toBits) == z then z.toUInt64.toNat else 101
    else 102
  else 103

structure Point where
  x : Float
  n : Nat

@[noinline] def makePoint (n : Nat) : Point :=
  ⟨-(Float.ofNat n), n⟩

def signBit (n : Nat) : Nat :=
  let pt := makePoint n
  let floats := (Array.mkEmpty 1).push pt.x
  (UInt64.shiftRight (Float.toBits floats[0]!) 63).toNat

def saturated (n : Nat) : Nat :=
  let value := Float.ofBits (UInt64.ofNat n)
  (UInt64.shiftRight value.toUInt64 32).toNat

def unsigned (n : Nat) : Nat :=
  let word := UInt64.add 9223372036854775808 (UInt64.ofNat n)
  (UInt64.shiftRight word.toFloat.toBits 32).toNat

def unordered (n : Nat) : Nat :=
  let x := Float.ofBits (UInt64.ofNat n)
  let y := Float.ofNat 0
  if x == x then 11 else if x < y then 12 else if x ≤ y then 13 else 14

def zero : Nat := 42
def identity (n : Nat) : Nat := n
def digits (a b c d e : Nat) : Nat :=
  (((a * 10 + b) * 10 + c) * 10 + d) * 10 + e
def octets (n : Nat) : Array UInt8 := Array.replicate n (UInt8.ofNat 65)
def wrongArg (p : Nat × Nat) : Nat := p.1
def wrongResult (n : Nat) : Float := Float.ofNat n
