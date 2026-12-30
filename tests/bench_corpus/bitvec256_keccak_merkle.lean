-- SPDX-License-Identifier: AGPL-3.0-only
-- SHA3-256 with a 136-byte rate. Nodes and leaves fit in one padded block.
abbrev Lane := BitVec 64
abbrev Digest := BitVec 256

def rc : Array Lane := #[
  0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
  0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
  0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
  0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
  0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
  0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008]

def rho := #[0,1,62,28,27, 36,44,6,55,20, 3,10,43,25,39,
             41,45,15,21,8, 18,2,61,56,14]

def keccakF (state : Array Lane) : Array Lane := Id.run do
  let mut a := state
  let mut b := Array.replicate 25 (0 : Lane)
  let mut c := Array.replicate 5 (0 : Lane)
  for constant in rc do
    for x in [:5] do
      c := c.set! x (a[x]! ^^^ a[x+5]! ^^^ a[x+10]! ^^^ a[x+15]! ^^^ a[x+20]!)
    -- Fuse theta with rho and pi, writing into scratch in permuted order.
    for x in [:5] do
      let d := c[(x+4)%5]! ^^^ c[(x+1)%5]!.rotateLeft 1
      for y in [:5] do
        let i := x+5*y
        let j := y+5*((2*x+3*y)%5)
        b := b.set! j ((a[i]! ^^^ d).rotateLeft rho[i]!)
    for y in [:5] do
      for x in [:5] do
        let i := x+5*y
        let mask := (~~~b[(x+1)%5+5*y]!) &&& b[(x+2)%5+5*y]!
        a := a.set! i (b[i]! ^^^ mask)
    a := a.set! 0 (a[0]! ^^^ constant)
  return a

def sponge (words : Array Lane) : Digest := Id.run do
  let mut state := Array.replicate 25 (0 : Lane)
  for i in [:words.size] do state := state.set! i words[i]!
  state := state.set! words.size 6
  state := state.modify 16 (· ^^^ 0x8000000000000000)
  let a := keccakF state
  return a[3]! ++ a[2]! ++ a[1]! ++ a[0]!

def lanes (d : Digest) : Array Lane :=
  #[d.extractLsb' 0 64, d.extractLsb' 64 64, d.extractLsb' 128 64, d.extractLsb' 192 64]

def parentHash (l r : Digest) := sponge (lanes l ++ lanes r)

def leafHash (i : Nat) : Digest :=
  sponge #[BitVec.ofNat 64 i, BitVec.ofNat 64 (i*i+37), 0x123456789abcdef0]

abbrev Tree := Array (Array Digest)

def build (count : Nat) : Tree := Id.run do
  let mut leaves := Array.mkEmpty count
  for i in [:count] do leaves := leaves.push (leafHash i)
  let mut levels := #[leaves]
  while levels.back!.size > 1 do
    let prev := levels.back!
    let mut next := #[]
    for i in [0:prev.size:2] do
      next := next.push (parentHash prev[i]! prev[min (i+1) (prev.size-1)]!)
    levels := levels.push next
  return levels

def proof (t : Tree) (index : Nat) : Array Digest := Id.run do
  let mut path := #[]
  let mut i := index
  for j in [:t.size-1] do
    let row := t[j]!
    path := path.push row[min (i ^^^ 1) (row.size-1)]!
    i := i/2
  return path

def verify (root leaf : Digest) (index : Nat) (path : Array Digest) : Bool := Id.run do
  let mut cur := leaf
  let mut i := index
  for sibling in path do
    cur := if i%2 == 0 then parentHash cur sibling else parentHash sibling cur
    i := i/2
  return i == 0 && cur == root

@[export corpus_entry] def bench (n : Nat) : UInt64 := Id.run do
  -- Empty-message known answer, displayed as a little-endian integer.
  if sponge #[] != 0x4a43f8804b0ad882fa493be44dff80f562d661a05647c15166d71ebff8c6ffa7 then return 0
  if n == 0 then return 0
  let tree := build n
  let root := tree.back![0]!
  if tree.back!.size != 1 then return 0
  let mut h := root
  for i in [:n] do
    let path := proof tree i
    let leaf := tree[0]![i]!
    if !verify root leaf i path then return 0
    if i == 0 && verify root (leaf ^^^ 1) i path then return 0
    h := h.rotateLeft 13 ^^^ leaf
  return (lanes h).foldl (fun a w => a*131 + w.toNat.toUInt64) 17
