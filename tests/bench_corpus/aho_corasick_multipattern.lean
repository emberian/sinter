-- SPDX-License-Identifier: AGPL-3.0-only
import Std.Data.HashMap

structure Vertex where
  next : Std.HashMap Char Nat := {}
  fail : Nat := 0
  output : Nat := 0
  terminal : Array Nat := #[]
  deriving Inhabited

abbrev Trie := Array Vertex

def insertPattern (g : Trie) (s : String) (id : Nat) : Trie := Id.run do
  let mut nodes := g
  let mut p := 0
  for c in s do
    match nodes[p]!.next.get? c with
    | some q => p := q
    | none =>
      let q := nodes.size
      nodes := nodes.modify p fun v => { v with next := v.next.insert c q }
      nodes := nodes.push {}
      p := q
  return nodes.modify p fun v => { v with terminal := v.terminal.push id }

def transition (g : Trie) (p : Nat) (c : Char) : Nat := Id.run do
  let mut state := p
  repeat
    if let some q := g[state]!.next.get? c then return q
    if state == 0 then return 0
    state := g[state]!.fail

-- A FIFO ensures every shorter suffix has its failure and output links
-- before a child needs them. Zero is both root and end-of-output chain.
def linkTrie (trie : Trie) : Trie := Id.run do
  let mut g := trie
  let mut queue := #[]
  for (_,q) in g[0]!.next do queue := queue.push q
  let mut head := 0
  while head < queue.size do
    let v := g[queue[head]!]!
    head := head+1
    for (c,q) in v.next do
      let f := transition g v.fail c
      let o := if g[f]!.terminal.isEmpty then g[f]!.output else f
      g := g.modify q fun u => { u with fail := f, output := o }
      queue := queue.push q
  return g

structure MatchStream where
  current : Nat := 0
  offset : Nat := 0
  counts : Array Nat
  digest : UInt64 := 14695981039346656037

def feed (g : Trie) (st : MatchStream) (s : String) : MatchStream := Id.run do
  let mut p := st.current
  let mut i := st.offset
  let mut counts := st.counts
  let mut h := st.digest
  for c in s do
    i := i+1
    p := transition g p c
    let mut q := p
    while q != 0 do
      for id in g[q]!.terminal do
        h := (h ^^^ (id*65537+i).toUInt64)*1099511628211
        counts := counts.modify id (·+1)
      q := g[q]!.output
  return ⟨p,i,counts,h⟩

def keys : Array String := Id.run do
  let mut words := #["東京", "京", "警告", "告", "evt", "vé"]
  for base in #["evt", "café", "警告", "東京", "vé"] do
    for i in [:64] do words := words.push (base ++ toString i)
  return words

def buildTrie (words : Array String) : Trie := Id.run do
  let mut g : Trie := #[{}]
  for i in [:words.size] do
    g := insertPattern g words[i]! i
  return linkTrie g

def logLine (i : Nat) : String :=
  "警告" ++ toString (i%64) ++ "東京" ++ toString (i*3%64) ++
    " evt" ++ toString (i*13%64) ++ " café" ++ toString (i%17) ++ " vé2\n"

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  let words := keys
  let g := buildTrie words
  let mut st : MatchStream := { counts := Array.replicate words.size 0 }
  for i in [:n] do
    let line := logLine i
    let cut := i % line.length
    st := feed g st (line.take cut).toString
    st := feed g st (line.drop cut).toString
  -- Both two-character words and their one-character suffix must be seen
  -- exactly once per record, including records cut through a keyword.
  for i in [:6] do
    if st.counts[i]! != n then return 0
  return st.counts.foldl (fun h c => h*131 + c.toUInt64) st.digest
