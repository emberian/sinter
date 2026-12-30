-- SPDX-License-Identifier: AGPL-3.0-only
import Std.Data.HashMap

inductive Op where
  | add | mul | xor | band
  deriving BEq, Hashable, Inhabited

inductive ENode where
  | atom (id : Nat)
  | bin (op : Op) (a b : Nat)
  deriving BEq, Hashable, Inhabited

-- IDs index immutable enodes. Reverse use lists live on representatives.
structure Graph where
  nodes : Array ENode := #[]
  parent : Array Nat := #[]
  weight : Array Nat := #[]
  uses : Array (Array Nat) := #[]
  table : Std.HashMap ENode Nat := {}
  dirty : Array Nat := #[]
  merges : Nat := 0
  deriving Inhabited

abbrev Build := StateM Graph

partial def findRoot (i : Nat) : Build Nat := do
  let p := (← get).parent[i]!
  if p == i then return i
  let r ← findRoot p
  modify fun g => { g with parent := g.parent.set! i r }
  return r

def canonical (e : ENode) : Build ENode := do
  match e with
  | .atom _ => return e
  | .bin op a b => return .bin op (← findRoot a) (← findRoot b)

def intern (e : ENode) : Build Nat := do
  let key ← canonical e
  if let some i := (← get).table.get? key then return ← findRoot i
  let i := (← get).nodes.size
  modify fun g => { g with
    parent := g.parent.push i, weight := g.weight.push 1
    nodes := g.nodes.push key, uses := g.uses.push #[]
    table := g.table.insert key i }
  if let .bin _ a b := key then
    for j in #[a,b] do
      modify fun g => { g with uses := g.uses.modify j (·.push i) }
  return i

def mergeClasses (i j : Nat) : Build Unit := do
  let u ← findRoot i
  let v ← findRoot j
  if u == v then return
  let weights := (← get).weight
  let (x,y) := if weights[u]! ≥ weights[v]! then (u,v) else (v,u)
  modify fun g => { g with
    parent := g.parent.set! y x
    weight := g.weight.set! x (weights[x]! + weights[y]!)
    uses := (g.uses.set! x (g.uses[x]! ++ g.uses[y]!)).set! y #[]
    dirty := g.dirty ++ g.uses[y]!
    merges := g.merges + 1 }

-- Keys containing retired IDs can never be queried again. Canonicalizing
-- each affected parent may itself change the representatives of its users.
def rebuild : Build Unit := do
  while !(← get).dirty.isEmpty do
    let i := (← get).dirty.back!
    modify fun g => { g with dirty := g.dirty.pop }
    let e ← canonical (← get).nodes[i]!
    match (← get).table.get? e with
    | some j => mergeClasses i j
    | none => modify fun g => { g with table := g.table.insert e i }

-- Split module
def rewrite (i zero one : Nat) : Build Unit := do
  let .bin op a b ← canonical (← get).nodes[i]! | return
  let z ← findRoot zero
  let u ← findRoot one
  -- All four operators commute. Only distribute over the original sums
  -- represented by the right-hand child, avoiding unbounded expansion.
  mergeClasses i (← intern (.bin op b a))
  match op with
  | .add => if b == z then mergeClasses i a
  | .mul =>
    if b == u then mergeClasses i a
    if b == z then mergeClasses i z
    if let .bin .add l r := (← get).nodes[b]! then
      let x ← intern (.bin .mul a l)
      let y ← intern (.bin .mul a r)
      mergeClasses i (← intern (.bin .add x y))
  | .xor =>
    if a == b then mergeClasses i z
    if b == z then mergeClasses i a
  | .band =>
    if a == b then mergeClasses i a
    if b == z then mergeClasses i z

def saturate (zero one : Nat) : Build Nat := do
  let mut rounds := 0
  repeat
    let size := (← get).nodes.size
    let before := (← get).merges
    for i in [:size] do rewrite i zero one
    rebuild
    rounds := rounds+1
    if size == (← get).nodes.size && before == (← get).merges then break
  return rounds

inductive Expr where
  | atom (id : Nat)
  | bin (op : Op) (l r : Expr)
  deriving Inhabited

structure Plan where
  cost : Nat
  tree : Expr
  deriving Inhabited

def candidate (best : Array (Option Plan)) (node : ENode) : Option Plan := do
  match node with
  | .atom i => return ⟨1,.atom i⟩
  | .bin op a b =>
    let l ← best[a]!
    let r ← best[b]!
    let cost := if op == .mul then 3 else 1
    return ⟨l.cost+r.cost+cost,.bin op l.tree r.tree⟩

-- Positive costs let a finite tree seed a cyclic e-class. Keep relaxing
-- parent costs until a whole pass makes no improvement.
def extractPlans : Build (Array (Option Plan)) := do
  let mut work := #[]
  for i in [:(← get).nodes.size] do
    work := work.push (← findRoot i, ← canonical (← get).nodes[i]!)
  let mut best := Array.replicate work.size none
  repeat
    let mut changed := false
    for (root,node) in work do
      let some p := candidate best node | continue
      if best[root]!.all (fun old => p.cost < old.cost) then
        best := best.set! root (some p)
        changed := true
    if !changed then break
  return best

def interpret : Expr → UInt64
  | .atom i => i.toUInt64
  | .bin op l r =>
    let a := interpret l
    let b := interpret r
    match op with
    | .add => a+b
    | .mul => a*b
    | .xor => a ^^^ b
    | .band => a &&& b

-- Split module
def problem (n : Nat) : Build UInt64 := do
  let z ← intern (.atom 0)
  let u ← intern (.atom 1)
  let mut queries := #[]
  for i in [:n] do
    let x ← intern (.atom (i+2))
    let y ← intern (.atom (i+3))
    let a ← intern (.bin .add x z)
    let b ← intern (.bin .mul y u)
    let diff ← intern (.bin .xor a x)
    let sum ← intern (.bin .add a b)
    let prod ← intern (.bin .mul x sum)
    let mask ← intern (.bin .band prod prod)
    let goal ← intern (.bin .xor mask diff)
    let simple ← intern (.bin .mul x (← intern (.bin .add x y)))
    queries := queries.push (goal,simple,(i+2)*(2*i+5))
  let rounds ← saturate z u
  let best ← extractPlans
  let mut h := rounds.toUInt64
  for (goal,simple,value) in queries do
    let root ← findRoot goal
    if root != (← findRoot simple) then return 0
    let some plan := best[root]! | return 0
    let answer := interpret plan.tree
    if answer != value.toUInt64 || plan.cost != 7 then return 0
    h := h*65599 + answer
  return h + (← get).merges.toUInt64

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  (problem n).run' {}
