-- SPDX-License-Identifier: AGPL-3.0-only
-- A block uses a 257-symbol alphabet. Symbol 256 introduces a
-- 12-bit distance and 8-bit length. Numeric ties are broken by symbol.
inductive Tree where
  | leaf (symbol : Nat)
  | fork (left right : Tree)
  deriving Inhabited

abbrev Weighted := Nat × Tree

def enqueue (x : Weighted) : List Weighted → List Weighted
  | [] => [x]
  | y::ys => if x.1 <= y.1 then x::y::ys else y::enqueue x ys

partial def combine : List Weighted → Tree
  | [] => .leaf 0
  | [(_,t)] => t
  | (x,l)::(y,r)::ts => combine (enqueue (x+y,.fork l r) ts)

def lengths (t : Tree) (depth : Nat) (a : Array Nat) : Array Nat :=
  match t with
  | .leaf c => a.set! c (max 1 depth)
  | .fork l r => lengths r (depth+1) (lengths l (depth+1) a)

def codeLengths (freq : Array Nat) : Array Nat := Id.run do
  let mut forest := []
  for c in [:freq.size] do
    if freq[c]! > 0 then forest := enqueue (freq[c]!, .leaf c) forest
  return lengths (combine forest) 0 (Array.replicate freq.size 0)

structure Book where
  codes : Array Nat
  first : Array Nat
  count : Array Nat
  start : Array Nat
  symbols : Array Nat
  deriving Inhabited

def canonical (lens : Array Nat) : Option Book := do
  let mut codes := Array.replicate lens.size 0
  let mut symbols := #[]
  let mut first := #[0]
  let mut count := #[0]
  let mut start := #[0]
  let mut next := 0
  let longest := lens.foldl max 0
  guard (longest <= 32)
  for width in [1:longest+1] do
    next := 2*next
    first := first.push next
    start := start.push symbols.size
    for c in [:lens.size] do
      if lens[c]! != width then continue
      guard (next < 2^width)
      codes := codes.set! c next
      symbols := symbols.push c
      next := next+1
    count := count.push (next - first[width]!)
  return ⟨codes,first,count,start,symbols⟩

structure Writer where
  bytes : ByteArray := ByteArray.empty
  bits : Nat := 0
  used : Nat := 0

def Writer.put (w : Writer) (value width : Nat) : Writer := Id.run do
  let mut used := w.used+width
  let mut bytes := w.bytes
  let mut bits := w.bits * 2^width + value
  while used >= 8 do
    used := used-8
    bytes := bytes.push (bits >>> used).toUInt8
    bits := bits % (2^used)
  return ⟨bytes,bits,used⟩

def Writer.finish (w : Writer) : ByteArray :=
  if w.used = 0 then w.bytes else w.bytes.push (w.bits <<< (8-w.used)).toUInt8

def readBits (src : ByteArray) (pos width : Nat) : Option Nat := do
  guard (pos+width <= 8*src.size)
  let mut value := 0
  for i in [pos:pos+width] do
    value := value*2 + (src[i/8]!.toNat >>> (7-i%8)) % 2
  return value

def decodeSymbol (book : Book) (src : ByteArray) (pos : Nat) : Option (Nat × Nat) := do
  let mut value := 0
  for width in [1:book.first.size] do
    value := 2*value + (← readBits src (pos+width-1) 1)
    let base := book.first[width]!
    if value >= base && value < base + book.count[width]! then
      return (book.symbols[book.start[width]! + value-base]!,pos+width)
  none
