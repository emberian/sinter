-- SPDX-License-Identifier: AGPL-3.0-only
abbrev Tokens := Array String

inductive Edit where
  | keep (s : String)
  | insert (s : String)
  | delete (s : String)
  deriving Inhabited

-- k = x - y is a signed diagonal. Row d stores only the d+1 reachable
-- diagonals -d,-d+2,...,d. On equal reach prefer deletion.
abbrev Trace := Array (Array Nat)

def down (prev : Array Nat) (d i : Nat) : Bool :=
  i == 0 || (i < d && prev[i-1]! < prev[i]!)

def forward (a b : Tokens) : Trace := Id.run do
  let mut trace := #[]
  let mut prev := #[0]
  for d in [:a.size+b.size+1] do
    let mut row := Array.mkEmpty (d+1)
    for i in [:d+1] do
      let k := Int.ofNat (2*i) - Int.ofNat d
      let mut x := if down prev d i then prev[i]! else prev[i-1]! + 1
      let mut y := (Int.ofNat x - k).toNat
      while x < a.size && y < b.size && a[x]! == b[y]! do
        x := x+1
        y := y+1
      row := row.push x
      if x == a.size && y == b.size then return trace.push row
    trace := trace.push row
    prev := row
  return trace

def reconstruct (a b : Tokens) (trace : Trace) : Array Edit := Id.run do
  let mut x := a.size
  let mut y := b.size
  let mut d := trace.size-1
  let mut script := #[]
  while d > 0 do
    let i := (x+d-y)/2
    let prev := trace[d-1]!
    let insertion := down prev d i
    let j := if insertion then i else i-1
    let px := prev[j]!
    let py := px+(d-1)-2*j
    while x > px && y > py do
      x := x-1
      y := y-1
      script := script.push (Edit.keep a[x]!)
    if insertion then script := script.push (.insert b[py]!)
    else script := script.push (.delete a[px]!)
    x := px
    y := py
    d := d-1
  while x > 0 do
    x := x-1
    script := script.push (.keep a[x]!)
  return script.reverse

def invert : Edit → Edit
  | .keep t => .keep t
  | .insert t => .delete t
  | .delete t => .insert t

def patch (a : Tokens) (script : Array Edit) : Option Tokens := do
  let mut i := 0
  let mut out := #[]
  for op in script do
    match op with
    | .insert s => out := out.push s
    | .keep s =>
      guard (a[i]? == some s)
      out := out.push s
      i := i+1
    | .delete s =>
      guard (a[i]? == some s)
      i := i+1
  guard (i == a.size)
  return out

def revisions (n : Nat) : Tokens × Tokens := Id.run do
  let words := #["def","loop","(","i",":","Nat",")",":=","λ","x","=>","x","+","1"]
  let mut a := #[]
  let mut b := #[]
  for i in [:n] do
    let t := if i%14 == 1 then "loop" ++ toString (i/14) else words[i%14]!
    a := a.push t
    if i%29 == 0 then b := b.push "private"
    if i%23 != 5 then b := b.push (if i%31 == 6 then "UInt64" else t)
  return (a,b)

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  let (a,b) := revisions n
  let trace := forward a b
  let ops := reconstruct a b trace
  if patch a ops != some b || patch b (ops.map invert) != some a then return 0
  let mut edits := 0
  let mut h : UInt64 := 17
  for op in ops do
    match op with
    | .keep t => h := h*131 + hash t
    | .insert t =>
      h := h*257 + hash t
      edits := edits+1
    | .delete t =>
      h := h*65599 + hash t
      edits := edits+1
  if edits+1 != trace.size || (forward b a).size != trace.size then return 0
  return h
