-- SPDX-License-Identifier: AGPL-3.0-only
-- Radix-16 hash trie. Singleton subtrees stay compressed as leaves.
-- The multiplicative hash is injective on the benchmark key domain.
inductive Trie where
  | empty
  | leaf (key value : Nat)
  | branch (children : Array Trie)
  deriving Inhabited

def digit (key divisor : Nat) : Nat := ((key*2654435761)%4294967296)/divisor%16

partial def put (t : Trie) (key value divisor : Nat) : Trie :=
  match t with
  | .empty => .leaf key value
  | .leaf k _ =>
    if k = key then .leaf key value else
      let a := (Array.replicate 16 Trie.empty).set! (digit k divisor) t
      put (.branch a) key value divisor
  | .branch a =>
    let i := digit key divisor
    .branch (a.set! i (put a[i]! key value (divisor*16)))

partial def find (t : Trie) (key divisor : Nat) : Nat :=
  match t with
  | .empty => 0
  | .leaf k v => if key = k then v else 0
  | .branch a => find a[digit key divisor]! key (divisor*16)

partial def fill (t : Trie) (n step delta : Nat) : Trie :=
  if n = 0 then t else fill (put t (n*step) (n+delta) 1) (n-1) step delta

partial def probe (old new : Trie) (n : Nat) (h : UInt64) : UInt64 :=
  if n = 0 then h else
    let x := find old n 1 + 31*find new n 1 + find new (n+17) 1
    probe old new (n-1) (h*131+UInt64.ofNat x)

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  let t := fill .empty n 1 0
  let u := fill t (n/3) 3 n
  probe t u n 1
