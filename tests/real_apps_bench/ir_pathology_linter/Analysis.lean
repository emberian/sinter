-- SPDX-License-Identifier: AGPL-3.0-only
import IrAst

abbrev Graph := Std.HashMap String (Array String)

def callGraph (fs : Array Func) : Graph := Id.run do
  let mut graph : Graph := {}
  for f in fs do
    let mut edges := #[]
    for b in f.blocks do
      for op in b.ops do
        if let .call g := op then edges := edges.push g
    graph := graph.insert f.name edges
  return graph

def recursiveCall (graph : Graph) (start : String) : Bool := Id.run do
  let mut seen : Std.HashMap String Bool := {}
  let mut todo := graph.getD start #[]
  while !todo.isEmpty do
    let g := todo.back!
    todo := todo.pop
    if g = start then return true
    if seen.contains g then continue
    seen := seen.insert g true
    todo := todo ++ graph.getD g #[]
  return false

abbrev Edges := Array (Array Nat)
abbrev BlockSet := Array Bool

def predecessors (f : Func) : Edges := Id.run do
  let mut pred := Array.replicate f.blocks.size #[]
  for b in f.blocks do
    for v in b.succ do
      pred := pred.set! v (pred[v]!.push b.id)
  return pred

-- Standard forward fixed point. The entry has no strict dominators.
def dominators (pred : Edges) : Array BlockSet := Id.run do
  let n := pred.size
  let all := Array.replicate n true
  let mut dom := (Array.replicate n all).set! 0 ((Array.replicate n false).set! 0 true)
  let mut changed := true
  while changed do
    changed := false
    for i in [1:n] do
      let mut row := all
      for p in pred[i]! do
        for j in [:n] do
          if !dom[p]![j]! then row := row.set! j false
      row := row.set! i true
      if row != dom[i]! then
        changed := true
        dom := dom.set! i row
  return dom

-- A back edge targets a dominator. Merge all latches of one header
-- before computing depth so a second latch does not add a loop level.
def loopDepths (f : Func) : Array Nat := Id.run do
  let pred := predecessors f
  let dom := dominators pred
  let n := pred.size
  let mut depths := Array.replicate n 0
  for h in [:n] do
    let mut todo := pred[h]!.filter (fun p => dom[p]![h]!)
    if todo.isEmpty then continue
    let mut members := (Array.replicate n false).set! h true
    while !todo.isEmpty do
      let v := todo.back!
      todo := todo.pop
      if members[v]! then continue
      members := members.set! v true
      todo := todo ++ pred[v]!
    for i in [:n] do
      if members[i]! then depths := depths.set! i (depths[i]!+1)
  return depths

structure Finding where
  fn : String
  block : Nat
  depth : Nat
  code : String
  operand : String
  recursive : Bool

def analyze (f : Func) (graph : Graph) : Array Finding := Id.run do
  let depths := loopDepths f
  let recursive := recursiveCall graph f.name
  let mut shared : Std.HashMap String Bool := {}
  let mut grows : Std.HashMap String Bool := {}
  for b in f.blocks do
    for op in b.ops do
      match op with
      | .share x => shared := shared.insert x true
      | .append x => grows := grows.insert x true
      | _ => continue
  let mut results := #[]
  for b in f.blocks do
    let depth := depths[b.id]!
    if depth = 0 then continue
    let emit := fun code x => Finding.mk f.name b.id depth code x recursive
    for op in b.ops do
      match op with
      | .copy x =>
        if grows.contains x then
          results := results.push (emit "quadratic-array-copy" x)
      | .alloc x =>
        unless shared.contains x do
          results := results.push (emit "unshared-allocation" x)
      | _ => continue
  return results
