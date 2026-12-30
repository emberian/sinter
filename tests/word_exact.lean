-- SPDX-License-Identifier: AGPL-3.0-only
-- Each output is checked against independent integer calculations.
def narrow (x y k : Nat) : Nat × Nat :=
  let a := BitVec.ofNat 13 x
  let b := BitVec.ofNat 13 y
  (((~~~(a*b - b) ||| a) + b).rotateLeft k |>.toNat,
   ((a <<< k) ^^^ (b >>> k)).toNat)

def lane (x y k : Nat) : Nat × Nat :=
  let a := BitVec.ofNat 64 x
  let b := BitVec.ofNat 64 y
  (((~~~a &&& b) + a*b).rotateLeft k |>.toNat,
   ((a <<< k) ^^^ (b >>> k)).toNat)

def digest (x y : Nat) : Nat × Nat :=
  let a := BitVec.ofNat 256 x
  let b := BitVec.ofNat 256 y
  let c := (a ^^^ b) &&& (~~~b ||| a)
  let d := c.extractLsb' 0 64 ++ c.extractLsb' 64 64 ++
    c.extractLsb' 128 64 ++ c.extractLsb' 192 64
  (if c == a then 1 else 0, d.toNat)

def dynamicLane (n x : Nat) : BitVec n := BitVec.ofNat n x

def throughFin (n : Nat) (a : BitVec n) := a.toFin.val

def boundary (x : Nat) : Nat × Nat :=
  let a := dynamicLane 64 x
  let b := dynamicLane 256 x
  (throughFin 64 a + ((BitVec.ofNat 0 x).rotateLeft 0).toNat, throughFin 256 b)

def aliasLane (x y : Nat) : Nat × Nat :=
  let a := Array.replicate 3 (BitVec.ofNat 64 x)
  let b := a.set! 1 (BitVec.ofNat 64 y)
  let c := b.set! 1 (~~~b[1]!)
  (a[1]!.toNat, (c[1]! ^^^ c[2]!).toNat)

def digestRotate (x : Nat) : Nat × Nat :=
  let a := BitVec.ofNat 256 x
  ((a.rotateLeft 13).toNat, (a.rotateLeft 448).toNat)

def literalEq (x : Nat) : Nat × Nat :=
  let a := BitVec.ofNat 64 x
  (if (0x8000000000000000 : BitVec 64) == 0 then 1 else 0,
   if a == 0x8000000000000000 then 1 else 0)

def correctAdd (a b : Nat) : Nat :=
  let s := a+b
  if s ≥ 97 then s-97 else s

def correctSub (a b : Nat) : Nat :=
  if a ≥ b then a-b else 97-(b-a)

def corrections (a b : Nat) := (correctAdd a b, correctSub a b)
