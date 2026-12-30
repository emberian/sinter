-- SPDX-License-Identifier: AGPL-3.0-only
-- Exact field operations. A product occupies up to 128 bits before reduction.
namespace Field

def p : Nat := 0xffffffff00000001

def add (a b : Nat) : Nat :=
  let s := a+b
  if s ≥ p then s-p else s

def sub (a b : Nat) : Nat :=
  if a ≥ b then a-b else p-(b-a)

def mul (a b : Nat) := (a*b) % p

def pow (a n : Nat) : Nat := Id.run do
  let mut x := a
  let mut e := n
  let mut y := 1
  while e > 0 do
    if e%2 == 1 then y := mul y x
    x := mul x x
    e := e/2
  return y

def inverse (a : Nat) := pow a (p-2)

end Field

def bitReverse (a : Array Nat) : Array Nat := Id.run do
  let mut xs := a
  let mut j := 0
  for i in [1:xs.size] do
    let mut bit := xs.size / 2
    while j &&& bit != 0 do
      j := j ^^^ bit
      bit := bit >>> 1
    j := j ^^^ bit
    if i < j then xs := xs.swapIfInBounds i j
  return xs

def ntt (coeffs : Array Nat) (inv : Bool) : Array Nat := Id.run do
  let n := coeffs.size
  let mut a := bitReverse coeffs
  let mut width := 2
  while width ≤ n do
    let omega := Field.pow 7 ((Field.p-1)/width)
    let root := if inv then Field.inverse omega else omega
    let half := width/2
    for group in [:n/width] do
      let base := group*width
      let mut w := 1
      for j in [:half] do
        let i := base+j
        let u := a[i]!
        let v := Field.mul w a[i+half]!
        a := a.set! i (Field.add u v)
        a := a.set! (i+half) (Field.sub u v)
        w := Field.mul w root
    width := width*2
  if inv then
    let scale := Field.inverse n
    for i in [:n] do a := a.set! i (Field.mul a[i]! scale)
  return a

def cyclicProduct (a b : Array Nat) : Array Nat := Id.run do
  let mut fa := ntt a false
  let fb := ntt b false
  for i in [:fa.size] do
    fa := fa.set! i (Field.mul fa[i]! fb[i]!)
  return ntt fa true

-- Independent direct convolution at selected coefficients, including wrap.
def coefficient (a b : Array Nat) (k : Nat) : Nat := Id.run do
  let mut acc := 0
  for i in [:a.size] do
    let j := (k+a.size-i)%a.size
    acc := Field.add acc (Field.mul a[i]! b[j]!)
  return acc

def polynomial (n seed : Nat) : Array Nat := Id.run do
  let mut a := Array.mkEmpty n
  let mut x := seed
  for i in [:n] do
    x := Field.add (Field.mul x 6364136223846793005) (i+1)
    a := a.push x
  return a

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  let len := 8192
  let root := Field.pow 7 ((Field.p-1)/len)
  if Field.pow root (len/2) != Field.p-1 then return 0
  let mut h : UInt64 := 17
  for round in [:n] do
    let a := polynomial len (round+23)
    let b := polynomial len (n+round*13)
    let c := cyclicProduct a b
    for k in #[0,1,197,4095,8191] do
      if c[k]! != coefficient a b k then return 0
    for x in c do
      h := (h ^^^ x.toUInt64)*1099511628211
  return h
