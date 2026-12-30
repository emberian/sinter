-- SPDX-License-Identifier: AGPL-3.0-only
inductive R where
  | zero
  | eps
  | lit (c : Nat)
  | alt (x y : R)
  | both (x y : R)
  | neg (x : R)
  | seq (x y : R)
  | star (x : R)
  deriving Inhabited

def tagR : R → Nat
  | .zero => 0
  | .eps => 1
  | .lit _ => 2
  | .alt .. => 3
  | .both .. => 4
  | .neg _ => 5
  | .seq .. => 6
  | .star _ => 7

-- Structural ordering avoids dependence on allocation order or hash collisions.
partial def orderR (x y : R) : Nat :=
  if tagR x != tagR y then (if tagR x < tagR y then 0 else 2) else
  match x, y with
  | .lit a, .lit b => if a = b then 1 else if a < b then 0 else 2
  | .neg a, .neg b | .star a, .star b => orderR a b
  | .alt a b, .alt c d | .both a b, .both c d | .seq a b, .seq c d =>
    let o := orderR a c
    if o = 1 then orderR b d else o
  | _, _ => 1

def negR : R → R
  | .neg x => x
  | x => .neg x

-- Sorted right spines implement associative, commutative, idempotent union.
partial def plusR (x y : R) : R :=
  match x, y with
  | .zero, _ => y
  | _, .zero => x
  | .alt a b, _ => plusR a (plusR b y)
  | _, .alt a b =>
    let c := orderR x a
    if c = 1 then y else if c = 0 then .alt x y else .alt a (plusR x b)
  | _, _ =>
    let c := orderR x y
    if c = 1 then x else if c = 0 then .alt x y else .alt y x

def andR (x y : R) : R :=
  match x, y with
  | .zero, _ | _, .zero => .zero
  | .neg .zero, _ => y
  | _, .neg .zero => x
  | _, _ =>
    let c := orderR x y
    if c = 1 then x else if c = 0 then .both x y else .both y x

def catR (x y : R) : R :=
  match x, y with
  | .zero, _ | _, .zero => .zero
  | .eps, _ => y
  | _, .eps => x
  | _, _ => .seq x y

partial def nullable : R → Bool
  | .eps | .star _ => true
  | .zero | .lit _ => false
  | .alt x y => nullable x || nullable y
  | .neg x => !(nullable x)
  | .seq x y | .both x y => nullable x && nullable y

partial def deriv (c : Nat) : R → R
  | .zero | .eps => .zero
  | .lit d => if c = d then .eps else .zero
  | .alt x y => plusR (deriv c x) (deriv c y)
  | .both x y => andR (deriv c x) (deriv c y)
  | .neg x => negR (deriv c x)
  | .star x => catR (deriv c x) (.star x)
  | .seq x y =>
    let t := catR (deriv c x) y
    if nullable x then plusR t (deriv c y) else t

-- Count prefixes ending in 01 or 001, excluding those ending in 101.
-- Repeatedly differentiate the entire expression, without a DFA cache.
partial def scanR (x : R) (n seed h : Nat) : Nat :=
  if n = 0 then h else
    let s := seed * 16807 % 2147483647
    let y := deriv (s%2) x
    scanR y (n-1) s ((h*31 + (if nullable y then 1 else 0)) % 1000000007)

@[export macro_entry] def bench (n : Nat) : Nat :=
  let a := R.lit 0
  let b := R.lit 1
  let anyWord := R.star (plusR a b)
  let ab := catR a b
  let pattern := catR anyWord (plusR ab (catR a ab))
  scanR (andR pattern (negR (catR anyWord (catR b ab)))) n 31 7
