-- SPDX-License-Identifier: AGPL-3.0-only
import Std.Data.HashSet
import Std.Data.HashMap

inductive Symbol where
  | nt (id : Nat)
  | tok (c : Char)
  deriving BEq, Inhabited

structure Rule where
  lhs : Nat
  rhs : Array Symbol
  deriving Inhabited

-- S -> E, E -> E + E | E * E | n. Deliberately no precedence.
def grammar : Array Rule := #[
  ⟨0,#[.nt 1]⟩,
  ⟨1,#[.nt 1,.tok '+',.nt 1]⟩,
  ⟨1,#[.nt 1,.tok '*',.nt 1]⟩,
  ⟨1,#[.tok 'n']⟩]

structure Item where
  rule : Nat
  dot : Nat
  origin : Nat
  deriving Inhabited, BEq, Hashable

def Item.next (i : Item) := grammar[i.rule]!.rhs[i.dot]?
def Item.advance (i : Item) : Item := { i with dot := i.dot+1 }

structure Column where
  agenda : Array Item := #[]
  seen : Std.HashSet Item := {}
  -- Each completed child records a distinct packed alternative.
  children : Std.HashMap Item (Array Item) := {}
  deriving Inhabited

def Column.add (col : Column) (item : Item) (child : Option Item := none) : Column := Id.run do
  let mut c := col
  if !c.seen.contains item then
    c := { c with seen := c.seen.insert item, agenda := c.agenda.push item }
  if let some sub := child then
    let links := c.children.getD item #[]
    c := { c with children := c.children.insert item (links.push sub) }
  return c

abbrev Chart := Array Column

def parse (input : Array Char) : Chart := Id.run do
  let mut chart := Array.replicate (input.size+1) (default : Column)
  chart := chart.modify 0 (·.add ⟨0,0,0⟩)
  for pos in [:chart.size] do
    let mut atPos := chart[pos]!
    let mut head := 0
    while head < atPos.agenda.size do
      let item := atPos.agenda[head]!
      head := head+1
      match item.next with
      | some (.nt id) =>
        for r in [:grammar.size] do
          if grammar[r]!.lhs == id then atPos := atPos.add ⟨r,0,pos⟩
      | some (.tok c) =>
        if input[pos]? == some c then
          chart := chart.modify (pos+1) (·.add item.advance)
      | none =>
        -- No nullable rules, so all waiting columns are already closed.
        let symbol := Symbol.nt grammar[item.rule]!.lhs
        for waiter in chart[item.origin]!.agenda do
          if waiter.next == some symbol then
            atPos := atPos.add waiter.advance (some item)
    chart := chart.set! pos atPos
  return chart

abbrev Memo := Std.HashMap (Nat × Item) Nat

-- Count after recognition so late alternatives also contribute. A packed
-- edge multiplies the prefix count by the count of its completed child.
partial def count (chart : Chart) (stop : Nat) (item : Item) : StateM Memo Nat := do
  if item.dot == 0 then return 1
  if let some v := (← get).get? (stop,item) then return v
  let prev := { item with dot := item.dot-1 }
  let mut total := 0
  match prev.next with
  | some (.tok _) => total ← count chart (stop-1) prev
  | some (.nt _) =>
    for child in chart[stop]!.children.getD item #[] do
      let left ← count chart child.origin prev
      let right ← count chart stop child
      total := total + left*right
  | none => return 0
  modify (·.insert (stop,item) total)
  return total

def catalan (k : Nat) : Nat := Id.run do
  let mut c := 1
  for i in [:k] do c := c*2*(2*i+1)/(i+2)
  return c

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  let mut input := #['n']
  for i in [1:n] do
    input := (input.push (if i%3 == 0 then '*' else '+')).push 'n'
  let chart := parse input
  let goal : Item := ⟨0,1,0⟩
  if !chart.back!.seen.contains goal then return 0
  let (trees,cache) := (count chart input.size goal).run {}
  if trees != catalan (n-1) then return 0
  let mut h := trees.toUInt64
  for col in chart do h := h*131 + col.seen.size.toUInt64
  return h*131 + cache.size.toUInt64
