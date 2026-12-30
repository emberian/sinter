-- SPDX-License-Identifier: AGPL-3.0-only
abbrev Lit := Int
abbrev Clause := Array Lit
abbrev CNF := Array Clause

structure Addition where
  id : Nat
  clause : Clause
  hints : Array Nat
  deriving Inhabited

def slot (l : Lit) := 2*l.natAbs + if l < 0 then 1 else 0

-- Check a deletion-free LRAT stream, positive hints only (RUP).
-- Clause IDs are one-based. Each hint must force a literal or finish
-- the refutation under the negation of the newly added clause.
def checkStep (db : CNF) (vars : Nat) (step : Addition) : Bool := Id.run do
  if step.id != db.size+1 then return false
  let mut vals := Array.replicate (vars+1) (0 : Lit)
  for l in step.clause do
    if l == 0 || l.natAbs > vars then return false
    vals := vals.set! l.natAbs (-l)
  for j in [:step.hints.size] do
    let id := step.hints[j]!
    if id == 0 || id > db.size then return false
    let mut unit : Lit := 0
    for l in db[id-1]! do
      let v := vals[l.natAbs]!
      if v == l then return false
      if v == 0 then
        if unit != 0 then return false
        unit := l
    if unit == 0 then return j+1 == step.hints.size
    vals := vals.set! unit.natAbs unit
  return false

def verify (original : CNF) (vars : Nat) (trace : Array Addition) : Bool := Id.run do
  let mut db := original
  for a in trace do
    if !checkStep db vars a then return false
    db := db.push a.clause
  return !trace.isEmpty && trace.back!.clause.isEmpty

-- Split module
structure Solver where
  db : CNF
  watches : Array (List Nat)
  val : Array Lit
  level : Array Nat
  reason : Array Nat
  activity : Array Float
  trail : Array Lit := #[]
  head : Nat := 0
  depth : Nat := 0
  bump : Float := 1.0
  deriving Inhabited

namespace Solver

def watch (s : Solver) (l : Lit) (id : Nat) : Solver :=
  { s with watches := s.watches.modify (slot l) (id :: ·) }

def add (s : Solver) (c : Clause) : Solver := Id.run do
  let id := s.db.size+1
  let mut t := { s with db := s.db.push c }
  for l in c.take 2 do t := t.watch l id
  return t

def assign (s : Solver) (l : Lit) (why : Nat) : Solver :=
  { s with
    val := s.val.set! l.natAbs l, trail := s.trail.push l,
    level := s.level.set! l.natAbs s.depth, reason := s.reason.set! l.natAbs why }

-- Watched positions are always 0 and 1. Keep unprocessed watchers on
-- conflict, since this database survives backjumps and restarts.
def propagate (s : Solver) : Solver × Nat := Id.run do
  let mut t := s
  while t.head < t.trail.size do
    let bad := -t.trail[t.head]!
    let mut pending := t.watches[slot bad]!
    t := { t with head := t.head+1, watches := t.watches.set! (slot bad) [] }
    while !pending.isEmpty do
      let id := pending.head!
      pending := pending.tail!
      let c := t.db[id-1]!
      let j := if c[0]! == bad then 0 else 1
      let other := c[1-j]!
      if t.val[other.natAbs]! != other then
        let mut k := 2
        while k < c.size && t.val[c[k]!.natAbs]! == -c[k]! do k := k+1
        if k < c.size then
          t := { t with db := t.db.set! (id-1) (c.swapIfInBounds j k) }
          t := t.watch c[k]! id
          continue
        if t.val[other.natAbs]! == -other then
          let rest := (id :: pending) ++ t.watches[slot bad]!
          return ({ t with watches := t.watches.set! (slot bad) rest },id)
        t := t.assign other id
      t := t.watch bad id
  return (t,0)

def backjump (s : Solver) (depth : Nat) : Solver := Id.run do
  let mut trail := s.trail
  let mut vals := s.val
  while !trail.isEmpty && s.level[trail.back!.natAbs]! > depth do
    vals := vals.set! trail.back!.natAbs 0
    trail := trail.pop
  return { s with val := vals, trail, depth, head := min s.head trail.size }

def resolve (a b : Clause) (pivot : Nat) : Clause := Id.run do
  let mut out := a.filter (·.natAbs != pivot)
  for l in b do
    if l.natAbs != pivot && !out.contains l then out := out.push l
  return out

-- Resolve in reverse trail order down to one current-level literal.
-- Replaying the reasons backwards gives the unit propagation hints.
def analyze (s : Solver) (conflict : Nat) : Addition × Nat := Id.run do
  let mut c := s.db[conflict-1]!
  let mut ids := #[conflict]
  for l in s.trail.reverse do
    let here := c.filter fun x => s.level[x.natAbs]! == s.depth
    if s.depth > 0 && here.size == 1 then break
    if !c.contains (-l) then continue
    let id := s.reason[l.natAbs]!
    c := resolve c s.db[id-1]! l.natAbs
    ids := ids.push id
  c := c.qsort fun x y => s.level[x.natAbs]! > s.level[y.natAbs]!
  let target := if c.size < 2 then 0 else s.level[c[1]!.natAbs]!
  return (⟨s.db.size+1,c,ids.reverse⟩,target)

def choose (s : Solver) : Nat := Id.run do
  let mut best := 0
  for i in [1:s.val.size] do
    if s.val[i]! == 0 && (best == 0 || s.activity[i]! > s.activity[best]!) then best := i
  return best

def learn (s : Solver) (a : Addition) (depth : Nat) : Solver := Id.run do
  let mut scores := s.activity
  for l in a.clause do scores := scores.modify l.natAbs (· + s.bump)
  -- Growing the bump is equivalent to decaying all previous scores.
  let t := { s with activity := scores, bump := s.bump / 0.95 }
  return ((t.backjump depth).add a.clause).assign a.clause[0]! a.id

end Solver

def solve (cnf : CNF) (vars : Nat) : Option (Array Addition) := Id.run do
  let zeros := Array.replicate (vars+1) 0
  let mut s : Solver := {
    db := #[], watches := Array.replicate (2*vars+2) [],
    val := Array.replicate (vars+1) 0, level := zeros, reason := zeros,
    activity := Array.replicate (vars+1) 0 }
  for c in cnf do s := s.add c
  let mut trace := #[]
  let mut restart := 8
  repeat
    let (t,bad) := s.propagate
    s := t
    if bad == 0 then
      if trace.size ≥ restart then
        s := s.backjump 0
        restart := restart*2
        continue
      let x := s.choose
      if x == 0 then return none
      s := { s with depth := s.depth+1 }
      s := s.assign (Int.ofNat x) 0
    else
      let (a,level) := s.analyze bad
      trace := trace.push a
      if a.clause.isEmpty then return some trace
      s := s.learn a level

-- Split module
def pigeonhole (n : Nat) : CNF := Id.run do
  let holes := n-1
  let lit := fun i j => Int.ofNat (1+i*holes+j)
  let mut clauses := #[]
  for i in [:n] do
    clauses := clauses.push (Array.ofFn fun j : Fin holes => lit i j.val)
    for k in [:i] do
      for j in [:holes] do clauses := clauses.push #[-lit i j,-lit k j]
  return clauses

-- Odd total charge on a cycle. One vertex demands unequal incident bits.
def tseitin (n : Nat) : CNF := Id.run do
  let mut cs := #[]
  for i in [:n] do
    let x := Int.ofNat (1+i)
    let y := Int.ofNat (1+(i+1)%n)
    let b := if i == 0 then -y else y
    cs := (cs.push #[-x,b]).push #[x,-b]
  return cs

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  let mut h : UInt64 := 7
  for (cnf,vars) in #[(pigeonhole n,n*(n-1)),(tseitin (n*7),n*7)] do
    let some trace := solve cnf vars | return 0
    if !verify cnf vars trace then return 0
    if verify cnf vars (trace.modify 0 fun a => { a with hints := #[] }) then return 0
    for a in trace do
      h := a.clause.foldl (fun z l => z*257 + (slot l).toUInt64) (h*131+a.id.toUInt64)
      h := a.hints.foldl (fun z id => z*65599 + id.toUInt64) h
  return h
