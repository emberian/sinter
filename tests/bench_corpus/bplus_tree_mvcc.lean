-- SPDX-License-Identifier: AGPL-3.0-only
-- Pages have 8..16 slots except at the root. Each child has an inclusive
-- upper fence, so a range query can prune whole subtrees at both ends.
abbrev Row := Nat × Nat

inductive Page where
  | leaf (items : Array Row)
  | branch (hi : Array Nat) (kids : Array Page)
  deriving Inhabited

namespace Page

def slots : Page → Nat
  | .leaf rows => rows.size
  | .branch hi _ => hi.size

def high : Page → Nat
  | .leaf rows => rows.back!.1
  | .branch hi _ => hi.back!

def node (xs : Array Page) := branch (xs.map high) xs

def lowerBound (n k : Nat) (atKey : Nat → Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := n
  while lo < hi do
    let mid := (lo+hi)/2
    if atKey mid < k then lo := mid+1 else hi := mid
  return lo

def select (hi : Array Nat) (k : Nat) : Nat :=
  min (hi.size-1) (lowerBound hi.size k fun i => hi[i]!)

def divide (p : Page) : Page × Option Page :=
  if p.slots ≤ 16 then (p, none) else
  let m := p.slots/2
  match p with
  | .leaf a => (.leaf (a.extract 0 m), some (.leaf (a.extract m a.size)))
  | .branch _ a => (node (a.extract 0 m), some (node (a.extract m a.size)))

partial def upsert (p : Page) (k v : Nat) : Page × Option Page :=
  match p with
  | .leaf rows =>
    let i := lowerBound rows.size k fun j => rows[j]!.1
    let a := if i < rows.size && rows[i]!.1 == k then rows.set! i (k,v)
             else rows.insertIdx! i (k,v)
    divide (.leaf a)
  | .branch hi kids =>
    let i := select hi k
    let (child, extra) := kids[i]!.upsert k v
    let a := kids.set! i child
    divide (node (match extra with | none => a | some b => a.insertIdx! (i+1) b))

def put (p : Page) (k v : Nat) : Page :=
  match p.upsert k v with
  | (a, none) => a
  | (a, some b) => node #[a,b]

-- Redistribute two siblings evenly if their concatenation won't fit.
def repair (kids : Array Page) (i : Nat) : Page := Id.run do
  if kids[i]!.slots ≥ 8 then return node kids
  let j := i - 1
  let packed := match kids[j]!, kids[j+1]! with
    | .leaf a, .leaf b => leaf (a ++ b)
    | .branch _ a, .branch _ b => node (a ++ b)
    | _, _ => panic! "inconsistent depth"
  let (l, r) := packed.divide
  let xs := kids.set! j l
  return node (match r with | none => xs.eraseIdx! (j+1) | some b => xs.set! (j+1) b)

partial def erase (p : Page) (k : Nat) : Page :=
  match p with
  | .leaf rows =>
    let i := lowerBound rows.size k fun j => rows[j]!.1
    if i < rows.size && rows[i]!.1 == k then .leaf (rows.eraseIdx! i) else p
  | .branch hi kids =>
    let i := select hi k
    repair (kids.modify i (·.erase k)) i

def delete (p : Page) (k : Nat) : Page :=
  match p.erase k with
  | .branch _ kids => if kids.size == 1 then kids[0]! else node kids
  | q => q

partial def scan (p : Page) (lo hi : Nat) (h : UInt64) : UInt64 := Id.run do
  let mut acc := h
  match p with
  | .leaf rows =>
    for (k,v) in rows do
      if k ≥ hi then break
      if k ≥ lo then acc := (acc*65599 + k.toUInt64)*131 + v.toUInt64
  | .branch keys kids =>
    for i in [select keys lo:kids.size] do
      acc := kids[i]!.scan lo hi acc
      if keys[i]! ≥ hi then break
  return acc

partial def valid (p : Page) (root : Bool) : Bool := Id.run do
  if p.slots > 16 || (!root && p.slots < 8) then return false
  match p with
  | .leaf rows =>
    for i in [1:rows.size] do
      if rows[i-1]!.1 ≥ rows[i]!.1 then return false
  | .branch hi kids =>
    if hi != kids.map high || kids.size < 2 then return false
    for i in [:kids.size] do
      if i > 0 && hi[i-1]! ≥ hi[i]! then return false
      if !kids[i]!.valid false then return false
  return true

end Page

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  let mut root := Page.leaf #[]
  let mut versions := #[]
  for epoch in [:16] do
    for j in [:n] do
      let k := (37*(epoch*n+j)) % (16*n)
      root := root.put k (epoch*100003 + j)
    versions := versions.push root
  for j in [:12*n] do
    root := root.delete ((37*j) % (16*n))
    if j % 5 == 0 then root := root.put ((37*j+1) % (16*n)) (j+17)
  if !root.valid true then return 0
  let mut h := root.scan 0 (16*n) 1
  for old in versions do
    if !old.valid true then return 0
    for i in [:64] do
      let lo := (i*157) % (16*n)
      h := old.scan lo (lo+n/3+1) h
  return h
