/- SPDX-License-Identifier: AGPL-3.0-only -/

def rangeWords (a : Array UInt64) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for i in [:a.size] do
    s := s + a[i]!
  return s

def rangeBytes (a : ByteArray) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for i in [:a.size] do
    s := s + a[i]!.toUInt64
  return s

def inclusive (a : Array Nat) : Nat := Id.run do
  let mut s := 0
  for i in [:a.size + 1] do
    s := s + a[i]!
  return s

partial def sumUntil (i stop acc : Nat) : Nat :=
  if i < stop then sumUntil (i+1) stop (acc+i) else acc

partial def countUntil (i stop acc : Nat) : Nat :=
  if i < stop then countUntil (i+1) stop (acc+1) else acc

partial def scan (a : Array Nat) (i : Nat) (s : UInt64) : UInt64 :=
  if i < a.size then scan a (i+1) (s + a[i]!.toUInt64) else s

partial def overwrite (a : Array Nat) (i : Nat) : Array Nat :=
  if i < a.size then overwrite (a.set! i (a[i]! + 1)) (i+1) else a

def cow (x : Nat) : Nat × Nat :=
  let a := #[x, x+1]
  let b := overwrite a 0
  (a[0]!, b[0]! + b[1]!)

def checkedBang (x : Nat) : Nat := inclusive #[x,x+1,x+2]

partial def inclusiveDefault (a : Array Nat) (i acc : Nat) : Nat :=
  if i ≤ a.size then inclusiveDefault a (i+1) (acc + a.getD i 37) else acc

def checkInclusive (x : Nat) : Nat := inclusiveDefault #[x,x+1,x+2] 0 0

def arrayWord (n : Nat) : Nat :=
  (rangeWords (Array.replicate n (7 : UInt64))).toNat

def byteWord (n : Nat) : Nat :=
  (rangeBytes (ByteArray.mk (Array.replicate n 5))).toNat

noncomputable def triangle (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i acc => Nat.add acc i) n

def foldSum (n : Nat) : Nat := n.fold (fun i _ s => s + i) 0

def countRange (n : Nat) : Nat := Id.run do
  let mut count := 0
  for _ in [:n] do
    count := count + 1
  return count

def compareBytes (a : ByteArray) : UInt64 := Id.run do
  let mut mask : UInt64 := 0
  for i in [:a.size] do
    mask := mask ^^^ a[i]!.toUInt64
  return mask

def foldDigits (n : Nat) : Nat := n.fold (fun i _ a => a*10+i) 1

partial def strideThree (i stop : Nat) : Nat :=
  if i < stop then strideThree (i+3) stop else i

def prefixSum (a : Array Nat) (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [:n] do
    s := s + a[i]!
  return s

def firstN (n : Nat) := prefixSum #[11,22,33,44] n

partial def rangeUGet (a : Array UInt64) (i : Nat) (s : UInt64) : UInt64 :=
  if h : i < a.size then
    let x := a.uget i.toUSize (Nat.lt_of_le_of_lt USize.toNat_ofNat_le h)
    rangeUGet a (i+1) (s+x)
  else s

def checkUGet (n : Nat) := (rangeUGet (Array.replicate n 13) 0 0).toNat

def proofUGet (a : Array UInt64) : UInt64 := Id.run do
  let mut s : UInt64 := 0
  for h : i in [:a.size] do
    s := s + a.uget i.toUSize (Nat.lt_of_le_of_lt USize.toNat_ofNat_le h.2.1)
  return s

def proofSum (n : Nat) := (proofUGet (Array.replicate n 17)).toNat
