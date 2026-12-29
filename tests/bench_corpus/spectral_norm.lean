-- SPDX-License-Identifier: AGPL-3.0-only
-- Implicit dense matrix with entries indexed along successive diagonals.
def entry (i j : Nat) : Float :=
  1 / Float.ofNat ((i+j)*(i+j+1)/2 + i + 1)

partial def row (x : Array Float) (transpose : Bool) (i j : Nat) (s : Float) : Float :=
  if j = x.size then s else
    let a := if transpose then entry j i else entry i j
    row x transpose i (j+1) (s + a*x[j]!)

partial def matvec (x : Array Float) (transpose : Bool) (y : Array Float) : Array Float :=
  if y.size = x.size then y else
    matvec x transpose (y.push (row x transpose y.size 0 0))

def ata (x : Array Float) :=
  matvec (matvec x false (Array.mkEmpty x.size)) true (Array.mkEmpty x.size)

partial def dot (x y : Array Float) (i : Nat) (s : Float) : Float :=
  if i = x.size then s else dot x y (i+1) (s + x[i]!*y[i]!)

partial def power (k : Nat) (x : Array Float) : Float :=
  let y := ata x
  let z := ata y
  if k = 1 then Float.sqrt (dot z y 0 0 / dot y y 0 0)
  else power (k-1) z

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  (power 10 (Array.replicate n 1)).toBits
