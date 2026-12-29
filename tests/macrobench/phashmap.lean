-- SPDX-License-Identifier: AGPL-3.0-only
-- Lean 4 compile_bench/phashmap.lean (Apache-2.0), standalone bitmap HAMT.
-- Keys are their own 64-bit hashes. Five-bit groups disambiguate any
-- distinct pair within 13 levels, including runs of shared prefixes.
inductive Trie where
  | empty
  | leaf (key value : UInt64)
  | branch (bits : UInt32) (children : Array Trie)
  deriving Inhabited

def advance (x : UInt64) := UInt64.mul (UInt64.add x 1) 3787392781

def bitAt (x : UInt64) (shift : Nat) : UInt32 :=
  let p := UInt64.land (UInt64.shiftRight x (UInt64.ofNat shift)) 31
  UInt32.shiftLeft 1 (UInt32.ofNat p.toNat)

partial def popcount (x : UInt32) (n : Nat) : Nat :=
  if x = 0 then n else popcount (UInt32.land x (UInt32.sub x 1)) (n+1)

def rank (bits bit : UInt32) : Nat :=
  popcount (UInt32.land bits (UInt32.sub bit 1)) 0

partial def moveDown (a : Array Trie) (i j : Nat) (x : Trie) : Array Trie :=
  if i = j then a.set! i x
  else moveDown (a.set! j a[j-1]!) i (j-1) x

partial def insert (t : Trie) (k v : UInt64) (shift : Nat) : Trie :=
  match t with
  | .empty => .leaf k v
  | .leaf old _ =>
    if k = old then .leaf k v else
      let bit := bitAt old shift
      let a := (Array.mkEmpty 2).push t
      insert (.branch bit a) k v shift
  | .branch bits a =>
    let bit := bitAt k shift
    let i := rank bits bit
    if UInt32.land bits bit = 0 then
      .branch (UInt32.lor bits bit) (moveDown (a.push .empty) i a.size (.leaf k v))
    else .branch bits (a.set! i (insert a[i]! k v (shift+5)))

partial def lookup (t : Trie) (k : UInt64) (shift : Nat) : Nat :=
  match t with
  | .empty => 0
  | .leaf x v => if k = x then (UInt64.mod v 65521).toNat + 1 else 0
  | .branch bits a =>
    let bit := bitAt k shift
    if UInt32.land bits bit = 0 then 0
    else lookup a[rank bits bit]! k (shift+5)

partial def populate (t : Trie) (n : Nat) (k delta : UInt64) : Trie :=
  if n = 0 then t else populate (insert t k (UInt64.add k delta) 0) (n-1) (advance k) delta

partial def queryBoth (s t : Trie) (n : Nat) (k : UInt64) (h : Nat) : Nat :=
  if n = 0 then h else
    let v := lookup t k 0 + 7 * lookup s k 0 + lookup t (UInt64.xor k 65536) 0
    queryBoth s t (n-1) (advance k) ((h*31 + v) % 1000000007)

@[export macro_entry] def bench (n : Nat) : Nat :=
  let seed := UInt64.ofNat n
  let s := populate .empty n seed 0
  let t := populate s (n/2) seed 1
  queryBoth s t n seed 0
