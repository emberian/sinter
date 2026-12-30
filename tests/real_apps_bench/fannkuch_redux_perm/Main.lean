-- SPDX-License-Identifier: AGPL-3.0-only
/- Prefix rotations enumerate permutations in the order specified
   by fannkuch-redux. The alternating sign uses this order, rather
   than lexicographic rank. -/

def factorial (n : Nat) : Nat := Id.run do
  let mut result := 1
  for i in [:n] do
    result := result * (i+1)
  return result

def identityPerm (n : Nat) : Array Nat := Id.run do
  let mut a := Array.mkEmpty n
  for i in [:n] do
    a := a.push i
  return a

-- Permutations use zero-based values. Rotate positions 0 through k
-- left by one. Carrying past digit k resets that digit to zero.
def rotateLeft (a : Array Nat) (k : Nat) : Array Nat := Id.run do
  let x := a[0]!
  let mut a := a
  for i in [:k] do
    a := a.set! i a[i+1]!
  return a.set! k x

structure Permutation where
  values : Array Nat
  rotations : Array Nat
  deriving Inhabited

def firstPerm (n : Nat) : Permutation :=
  ⟨identityPerm n, Array.replicate n 0⟩

def nextPerm (p : Permutation) : Permutation := Id.run do
  let mut a := p.values
  let mut counts := p.rotations
  for k in [1:a.size] do
    a := rotateLeft a k
    let digit := counts[k]!+1
    if digit <= k then
      counts := counts.set! k digit
      break
    counts := counts.set! k 0
  return ⟨a,counts⟩

-- Each reversal consumes the current scratch permutation. The original
-- is shared with the generator only until the first write.
def flipPrefix (a : Array Nat) (last : Nat) : Array Nat := Id.run do
  let mut a := a
  for i in [:(last+1)/2] do
    let j := last-i
    let x := a[i]!
    let y := a[j]!
    a := a.set! i y
    a := a.set! j x
  return a

partial def countFlips (a : Array Nat) (count : Nat) : Nat :=
  let k := a[0]!
  if k = 0 then count
  else if a[k]! = 0 then count+1
  else countFlips (flipPrefix a k) (count+1)

structure Score where
  checksum : Int := 0
  maximum : Nat := 0
  visited : Nat := 0
  deriving Inhabited

def Score.update (s : Score) (flips : Nat) : Score :=
  let value := Int.ofNat flips
  let signed := if s.visited % 2 = 0 then value else -value
  { checksum := s.checksum + signed
    maximum := max s.maximum flips
    visited := s.visited+1 }

def isIdentity (a : Array Nat) : Bool := Id.run do
  for i in [:a.size] do
    if a[i]! != i then return false
  return true

def solve (n : Nat) : Option Score := Id.run do
  let total := factorial n
  let mut p := firstPerm n
  let mut score : Score := {}
  for _ in [:total] do
    let flips := countFlips p.values 0
    score := score.update flips
    p := nextPerm p
  -- A complete traversal must wrap around exactly to the start.
  if !isIdentity p.values || score.visited != total then
    return none
  for digit in p.rotations do
    if digit != 0 then return none
  return some score

def printScore (n : Nat) (score : Score) : IO Unit := do
  IO.println score.checksum
  IO.println ("Pfannkuchen(" ++ toString n ++ ") = " ++ toString score.maximum)

def parseSize (args : List String) : Option Nat :=
  match args with
  | [] => some 10
  | [s] => s.toNat?
  | _ => none

def main (args : List String) : IO UInt32 := do
  let some n := parseSize args
    | IO.eprintln "usage: fannkuch [size]"
      return 2
  if n = 0 || n > 12 then
    IO.eprintln "size must be in 1..12"
    return 2
  match solve n with
  | none =>
    IO.eprintln "permutation cycle failed to close"
    return 1
  | some score =>
    printScore n score
    return 0
