-- SPDX-License-Identifier: AGPL-3.0-only
-- Fixed witness schedule for reproducibility. Passing these rounds means
-- probable prime, with no claim of a primality proof at these widths.
def powMod (base exponent modulus : Nat) : Nat := Id.run do
  let mut x := base % modulus
  let mut e := exponent
  let mut a := 1 % modulus
  while e > 0 do
    if e &&& 1 == 1 then a := (a*x) % modulus
    x := (x*x) % modulus
    e := e >>> 1
  return a

def factorTwos (n : Nat) : Nat × Nat := Id.run do
  let mut d := n
  let mut s := 0
  while d > 0 && d%2 == 0 do
    s := s+1
    d := d >>> 1
  return (s,d)

def passes (n a s d : Nat) : Bool := Id.run do
  if a%n == 0 then return true
  let mut x := powMod a d n
  if x == 1 || x == n-1 then return true
  for _ in [1:s] do
    x := x*x % n
    if x == n-1 then return true
    if x == 1 then return false
  return false

def probablePrime (n : Nat) : Bool := Id.run do
  if n < 2 then return false
  if n%2 == 0 then return n == 2
  let (s,d) := factorTwos (n-1)
  for a in #[2,3,5,7,11,13,17,19] do
    if !passes n a s d then return false
  return true

structure Bezout where
  gcd : Nat
  u : Int
  v : Int

-- Both rows represent signed linear combinations of the original inputs.
def xgcd (a b : Nat) : Bezout := Id.run do
  let mut r := a
  let mut t := b
  let mut u : Int := 1
  let mut v : Int := 0
  let mut x : Int := 0
  let mut y : Int := 1
  while t != 0 do
    let q := Int.ofNat (r/t)
    let rem := r%t
    let nx := u-q*x
    let ny := v-q*y
    r := t
    t := rem
    u := x
    v := y
    x := nx
    y := ny
  return ⟨r,u,v⟩

def crt (a p b q : Nat) : Option Nat := do
  let z := xgcd p q
  guard (z.gcd == 1 && z.u*p + z.v*q == 1)
  let delta := (Int.ofNat b - Int.ofNat a)*z.u
  let k := (delta % Int.ofNat q).toNat
  let t := a + k*p
  guard (t%p == a && t%q == b && t < p*q)
  return t

def foldLimbs (seed : UInt64) (n : Nat) : UInt64 := Id.run do
  let mut x := n
  let mut h := seed
  while x > 0 do
    h := (h ^^^ x.toUInt64)*1099511628211
    x := x >>> 64
  return h

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  let p := 2^256 - 2^32 - 977
  let q := 2^521 - 1
  if !probablePrime p || !probablePrime q then return 0
  let mut h : UInt64 := 14695981039346656037
  let mut seed := 2^1023 + n*123456789 + 1
  for i in [:n] do
    let candidate := 2^1024 - (2*i+109)
    let flag := probablePrime candidate
    let exponent := (seed >>> 513) + i + 1
    let a := powMod seed exponent p
    let b := powMod seed exponent q
    let some x := crt a p b q | return 0
    if x != powMod seed exponent (p*q) then return 0
    let z := xgcd candidate seed
    if z.u*candidate + z.v*seed != Int.ofNat z.gcd then return 0
    seed := (x <<< 247) + (candidate % q) + 3
    h := foldLimbs (h*2 + if flag then 1 else 0) x
    h := foldLimbs h z.u.natAbs
  return h
