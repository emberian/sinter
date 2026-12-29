-- SPDX-License-Identifier: AGPL-3.0-only
-- DPLL with fixed-point unit propagation and chronological backtracking.
-- A literal is 2*variable + sign. Assignment codes are 0 unknown, 1 true, 2 false.
structure Clause where
  a : Nat
  b : Nat
  c : Nat
  deriving Inhabited

inductive Status where
  | satisfied
  | conflict
  | forceFirst
  | forceSecond
  | forceThird
  | binary
  | ternary

def truth (a : Array Nat) (lit : Nat) : Nat :=
  let bit := a[lit/2]!
  if bit = 0 then 0 else if bit = 1+lit%2 then 1 else 2

def classify (x y z : Nat) : Status :=
  if x = 1 || y = 1 || z = 1 then .satisfied else
  if x = 0 then
    if y = 0 then (if z = 0 then .ternary else .binary)
    else if z = 0 then .binary else .forceFirst
  else if y = 0 then (if z = 0 then .binary else .forceSecond)
  else if z = 0 then .forceThird else .conflict

partial def propagate (cs : Array Clause) (a : Array Nat) (i : Nat) (dirty : Bool) :
    Option (Array Nat) :=
  if i = cs.size then (if dirty then propagate cs a 0 false else some a) else
    let c := cs[i]!
    let state := classify (truth a c.a) (truth a c.b) (truth a c.c)
    match state with
    | .conflict => none
    | .forceFirst => propagate cs (a.set! (c.a/2) (1+c.a%2)) (i+1) true
    | .forceSecond => propagate cs (a.set! (c.b/2) (1+c.b%2)) (i+1) true
    | .forceThird => propagate cs (a.set! (c.c/2) (1+c.c%2)) (i+1) true
    | _ => propagate cs a (i+1) dirty

partial def solve (cs : Array Clause) (a : Array Nat) (i : Nat) : Nat :=
  if i = a.size then 1 else
    match propagate cs a 0 false with
    | none => 0
    | some b =>
      if b[i]! = 0 then
        let pos := solve cs (b.set! i 1) i
        if pos = 0 then solve cs (b.set! i 2) i else pos
      else
        -- Zero denotes a conflict further down the branch. Encode only a
        -- complete model, with a leading 1 followed by ternary truth codes.
        let model := solve cs b (i+1)
        if model = 0 then 0 else 3*model + b[i]!

def rand (s : Nat) := s*48271%2147483647

partial def formula (n s : Nat) (a : Array Clause) : Array Clause :=
  if n = 0 then a else
    let x := rand s
    let y := rand x
    let z := rand y
    if x/2%18 = y/2%18 || y/2%18 = z/2%18 || x/2%18 = z/2%18 then formula n z a
    else formula (n-1) z (a.push ⟨x%36,y%36,z%36⟩)

partial def trials (n : Nat) (h : UInt64) : UInt64 :=
  if n = 0 then h else
    let m := solve (formula 76 (n+17) (Array.mkEmpty 76)) (Array.replicate 18 0) 0
    trials (n-1) (h*131 + UInt64.ofNat m)

@[export corpus_entry] def bench (n : Nat) : UInt64 := trials n 1
