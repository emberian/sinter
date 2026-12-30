-- SPDX-License-Identifier: AGPL-3.0-only
import CnfIo

-- Signed assignment by variable. Reasons are one-based clause IDs,
-- with zero reserved for a decision.
structure Trail where
  vals : Array Int
  levels : Array Nat
  reasons : Array Nat
  order : Clause := #[]
  depth : Nat := 0
  deriving Inhabited

def blank (n : Nat) : Trail :=
  ⟨Array.replicate (n+1) 0,Array.replicate (n+1) 0,Array.replicate (n+1) 0,#[],0⟩

def assign (t : Trail) (lit : Int) (reason : Nat) : Trail :=
  let v := lit.natAbs
  { t with
    vals := t.vals.set! v lit
    levels := t.levels.set! v t.depth
    reasons := t.reasons.set! v reason
    order := t.order.push lit }

inductive Status where
  | openClause
  | unit (lit : Int)
  | conflict
  deriving Inhabited

def inspectClause (c : Clause) (t : Trail) : Status := Id.run do
  let mut pending := 0
  for l in c do
    let value := t.vals[l.natAbs]!
    if value = l then return .openClause
    if value = 0 then
      if pending != 0 then return .openClause
      pending := l
  return if pending = 0 then .conflict else .unit pending

-- Repeat scans to a fixed point. Record propagated clause IDs in
-- forward order, including the final conflicting clause.
partial def propagate (db : Database) (t : Trail) (ids : Array Nat) :
    Trail × Array Nat × Bool := Id.run do
  let mut t := t
  let mut ids := ids
  let start := t.order.size
  for i in [:db.size] do
    match inspectClause db[i]! t with
    | .openClause => continue
    | .conflict => return (t,ids.push (i+1),true)
    | .unit l =>
      t := assign t l (i+1)
      ids := ids.push (i+1)
  if t.order.size = start then return (t,ids,false)
  return propagate db t ids

def resolveLit (a b : Clause) (pivot : Nat) : Clause := Id.run do
  let mut result := #[]
  for lit in a ++ b do
    if lit.natAbs != pivot && !result.contains lit then result := result.push lit
  return result

-- Walk the implication graph backwards to the first unique implication
-- point. Jump to the highest remaining non-current decision level.
def analyze (db : Database) (t : Trail) (conflict : Clause) : Clause × Nat := Id.run do
  if t.depth = 0 then return (#[],0)
  let mut c := conflict
  for lit in t.order.reverse do
    if (c.filter (fun l => t.levels[l.natAbs]! == t.depth)).size <= 1 then break
    if c.contains (-lit) then
      let reason := t.reasons[lit.natAbs]!
      c := resolveLit c db[reason-1]! lit.natAbs
  let mut target := 0
  for lit in c do
    let d := t.levels[lit.natAbs]!
    if d < t.depth then target := max target d
  return (c,target)

def undo (t : Trail) (level : Nat) : Trail := Id.run do
  let mut u := blank (t.vals.size-1)
  for lit in t.order do
    let d := t.levels[lit.natAbs]!
    if d > level then break
    u := assign { u with depth := d } lit t.reasons[lit.natAbs]!
  return u

-- LRAT addition lines use positive RUP hints only. Re-propagating
-- under the negated clause avoids relying on earlier decisions.
def proofLine (db : Database) (n : Nat) (learned : Clause) : IO String := do
  let mut assumptions := blank n
  for l in learned do assumptions := assign assumptions (-l) 0
  let (_,ids,true) := propagate db assumptions #[] | throw (IO.userError "non-RUP lemma")
  return s!"{db.size+1} {spaced learned} 0 {spaced ids} 0\n"

inductive Answer where
  | sat (model : Clause)
  | unsat (proof : String)
  deriving Inhabited

partial def solve (db : Database) (trail : Trail) (proof : String) : IO Answer := do
  let (t,ids,conflict) := propagate db trail #[]
  if conflict then
    let (c,level) := analyze db t db[ids.back!-1]!
    let proof := proof ++ (← proofLine db (t.vals.size-1) c)
    if c.isEmpty then return .unsat proof
    solve (db.push c) (undo t level) proof
  else
    for v in [1:t.vals.size] do
      if t.vals[v]! = 0 then
        return ← solve db (assign { t with depth := t.depth+1 } v 0) proof
    return .sat (t.vals.extract 1 t.vals.size)
