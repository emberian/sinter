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

-- Stock Lean canonicalizes NaNs at the public bit-conversion boundary.
def floatPayload (n : Nat) : Nat :=
  let x := Float.ofBits (UInt64.add 0x7ff8000000000000 (UInt64.ofNat n))
  (UInt64.land (Float.sqrt (x + 1)).toBits 65535).toNat

-- Exercise both wide instantiations in one module, including the empty
-- fold, a scanned list of full words, and a negative Float accumulator.
def wideLists (n : Nat) : Nat :=
  let xs := List.range n
  let ws := xs.map fun i => UInt64.add 0x8000000000000000 (UInt64.ofNat i)
  let fs := xs.map fun i => -(Float.ofNat (i+1))
  let a := ws.foldl (fun h w => h + w) (0x8000000000000000 : UInt64)
  let b := fs.foldl (fun h f => h + f) (-1 : Float)
  (UInt64.shiftRight a 63).toNat * 2 + (UInt64.shiftRight b.toBits 63).toNat

-- Keep a callback open over a raw capture. The second fold uses a
-- named function and the same list, including its boxed elements.
def wideCapture (n : Nat) : Nat :=
  let k := UInt64.add 0x8000000000000000 (UInt64.ofNat n)
  let xs := (List.range n).map fun i => k + UInt64.ofNat i
  let a := xs.foldl (fun h x => h + x + k) k
  let b := xs.foldl UInt64.add k
  (UInt64.shiftRight a 63).toNat * 2 + (UInt64.shiftRight b 63).toNat

-- A single append still uses the List recursor. The depth is well
-- beyond the point where two calls per tail can complete.
def appendFold (n : Nat) : Nat :=
  (List.range n ++ [n]).foldl (fun h x => h + x) 0

def wideSigned (n : Nat) : Nat :=
  let xs := List.range n
  let a := xs.foldl (fun h i => USize.add h (USize.ofNat i)) (0x8000000000000000 : USize)
  let b := xs.foldl (fun h i => Int.sub h (Int.ofNat i)) (Int.negSucc 0)
  (UInt64.shiftRight a.toUInt64 63).toNat * 100 + b.natAbs
