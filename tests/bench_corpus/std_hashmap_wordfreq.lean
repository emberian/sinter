-- SPDX-License-Identifier: AGPL-3.0-only
import Std

abbrev Counts := Std.HashMap String Nat
abbrev Index := Std.TreeMap String Nat

def vocabulary := #["Lean", "kernel", "café", "résumé", "λ", "αβ", "東京", "大阪",
                    "mølle", "水", "coöperate", "façade", "κόσμος", "добро", "élan"]

-- Tickets share a small vocabulary and a much longer tail of identifiers.
def ticket (i : Nat) : String := Id.run do
  let mut s := "Lean: café, "
  for j in [:11] do
    let k := i*73 + j*31 + i*j
    let token := vocabulary[k % vocabulary.size]!
    s := s ++ token
    if j % 3 == 0 then s := s ++ "_" ++ toString (k % 991)
    s := s.push (if j % 2 == 0 then ' ' else ',')
  return s ++ "東京!\n"

def wordChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c.toNat > 127

def addToken (counts : Counts) (word : String) : Counts :=
  if word.isEmpty then counts
  else counts.alter word fun n => some (n.getD 0 + 1)

def tokenize (counts : Counts) (s : String) : Counts := Id.run do
  let mut acc := counts
  let mut token := ""
  for c in s do
    if wordChar c then
      token := token.push c.toLower
    else
      acc := addToken acc token
      token := ""
  return addToken acc token

def shard (start n : Nat) : Counts := Id.run do
  let mut counts : Counts := {}
  for i in [start:n:4] do
    counts := tokenize counts (ticket i)
  return counts

def merge (left right : Counts) : Counts :=
  right.fold (fun acc k v => acc.insert k (acc.getD k 0 + v)) left

structure Entry where
  word : String
  freq : Nat
  deriving Inhabited

def beforeEntry (a b : Entry) : Bool :=
  a.freq > b.freq || (a.freq == b.freq && a.word < b.word)

-- Maintain a bounded sorted shortlist, breaking ties by Unicode order.
def shortlist (limit : Nat) (top : Array Entry) (e : Entry) : Array Entry := Id.run do
  if top.size == limit && !beforeEntry e top.back! then return top
  let mut i := top.size
  while i > 0 && beforeEntry e top[i-1]! do
    i := i - 1
  let out := top.insertIdx! i e
  return if out.size > limit then out.pop else out

def ordered (counts : Counts) : Index :=
  counts.fold (fun t k v => t.insert k v) {}

def summarize (idx : Index) (counts : Counts) (n : Nat) : Option (Array Entry) := do
  let mut total := 0
  let mut top := #[]
  for (word, freq) in idx do
    guard (counts.get? word == some freq)
    total := total + freq
    top := shortlist 32 top ⟨word, freq⟩
  guard (total == n*14 && idx.size == counts.size)
  return top

def mixWord (h : UInt64) (e : Entry) : UInt64 := Id.run do
  let mut x := h
  for b in e.word.toUTF8 do
    x := (x ^^^ b.toUInt64) * 1099511628211
  return (x ^^^ e.freq.toUInt64) * 1099511628211

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  let a := shard 0 n
  let b := shard 1 n
  let c := shard 2 n
  let d := shard 3 n
  let counts := merge (merge a b) (merge c d)
  let idx := ordered counts
  if idx.getD "lean" 0 < n then return 0
  let some best := summarize idx counts n | return 0
  let mut h := best.foldl mixWord 14695981039346656037
  for (k, v) in idx do
    h := mixWord h ⟨k, v⟩
  -- Query earlier maps after merging to keep the original buckets live.
  for e in best do
    for m in #[a, b, c, d] do
      h := h * 131 + (m.getD e.word 0).toUInt64
  return h
