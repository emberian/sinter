-- SPDX-License-Identifier: AGPL-3.0-only
import Std.Data.HashMap

-- IDs make constant-time keys. The edges themselves are shared Lean values,
-- so keeping two roots alive retains the actual common subgraphs.
inductive BDD where
  | bot
  | top
  | node (id level : Nat) (low high : BDD)
  deriving Inhabited

namespace BDD

def id : BDD → Nat
  | .bot => 0
  | .top => 1
  | .node i .. => i

def level : BDD → Nat
  | .node _ v .. => v
  | _ => 1000000

def split (b : BDD) (v : Nat) : BDD × BDD :=
  match b with
  | .node _ x l h => if x == v then (l,h) else (b,b)
  | _ => (b,b)

def eval (bits : Nat) : BDD → Bool
  | .bot => false
  | .top => true
  | .node _ v l h => if bits.testBit v then eval bits h else eval bits l

end BDD

inductive Op where
  | conj | disj | xor
  deriving BEq, Hashable

structure Manager where
  unique : Std.HashMap (Nat × Nat × Nat) BDD := {}
  memo : Std.HashMap (Op × Nat × Nat) BDD := {}
  productCache : Std.HashMap (Nat × Nat) BDD := {}
  next : Nat := 2
  hits : Nat := 0
  deriving Inhabited

abbrev Build := StateM Manager

def mkNode (v : Nat) (a b : BDD) : Build BDD := do
  if a.id == b.id then return a
  let key := (v,a.id,b.id)
  if let some d := (← get).unique.get? key then return d
  let i := (← get).next
  let d := BDD.node i v a b
  modify fun m => { m with unique := m.unique.insert key d, next := i+1 }
  return d

def terminal (op : Op) (x y : Bool) : Bool :=
  match op with
  | .conj => x && y
  | .disj => x || y
  | .xor => x != y

partial def combine (op : Op) (a b : BDD) : Build BDD := do
  if a.id < 2 && b.id < 2 then
    return if terminal op (a.id == 1) (b.id == 1) then .top else .bot
  let key := (op,min a.id b.id,max a.id b.id)
  if let some d := (← get).memo.get? key then
    modify fun m => { m with hits := m.hits+1 }
    return d
  let v := min a.level b.level
  let (l,h) := a.split v
  let (x,y) := b.split v
  let low ← combine op l x
  let high ← combine op h y
  let d ← mkNode v low high
  modify fun m => { m with memo := m.memo.insert key d }
  return d

-- Fused relational product. The cache is scoped to one quantifier mask.
partial def existsAnd (mask : Nat) (a b : BDD) : Build BDD := do
  if a.id == 0 || b.id == 0 then return .bot
  if a.id == 1 && b.id == 1 then return .top
  let key := (min a.id b.id,max a.id b.id)
  if let some d := (← get).productCache.get? key then return d
  let v := min a.level b.level
  let (l,h) := a.split v
  let (x,y) := b.split v
  let low ← existsAnd mask l x
  let high ← existsAnd mask h y
  let d ← if mask.testBit v then combine .disj low high else mkNode v low high
  modify fun m => { m with productCache := m.productCache.insert key d }
  return d

def project (mask : Nat) (a b : BDD) : Build BDD := do
  modify fun m => { m with productCache := {}, memo := {} }
  existsAnd mask a b

-- Interleave input and output bits. Relate each output to its input XOR a
-- constant and project even variables out of the odd-parity input set.
def productTrial (width seed : Nat) : Build UInt64 := do
  let mut parity := BDD.bot
  let mut relation := BDD.top
  let mut expected := BDD.bot
  let mut mask := 0
  let mut roots := #[]
  for i in [:width] do
    let x ← mkNode (2*i) .bot .top
    let y ← mkNode (2*i+1) .bot .top
    mask := mask ||| (1 <<< (2*i))
    parity ← combine .xor parity x
    let z ← if seed.testBit i then combine .xor y .top else pure y
    expected ← combine .xor expected z
    let same ← combine .xor (← combine .xor x z) .top
    relation ← combine .conj relation same
    roots := roots.push relation
  let image ← project mask parity relation
  if image.id != expected.id then return 0
  let preimage ← project (mask <<< 1) image relation
  if preimage.id != parity.id then return 0
  let m ← get
  let mut h := (m.next*31+m.hits).toUInt64
  -- Retain intermediate roots past a bulk drop of all three tables.
  set ({} : Manager)
  for r in roots do
    h := h*131 + r.id.toUInt64 + if r.eval seed then 1 else 0
  for i in [:32] do
    h := h*17 + if image.eval (i*7919+seed) then 1 else 0
  return h

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  let mut h : UInt64 := 7
  for i in [:n] do
    let k : UInt64 := (productTrial (12+i%9) (i*73+11)).run' {}
    if k == 0 then return 0
    h := h*65599 + k
  return h
