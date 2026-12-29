-- SPDX-License-Identifier: AGPL-3.0-only
-- Port of Lean 4 compile_bench/hashmap.lean (Apache-2.0).
-- The radar random iterator and insert / contains / erase+insert workloads.
inductive Bucket where
  | nil
  | cons (key value : UInt64) (rest : Bucket)
  deriving Inhabited

def advance (x : UInt64) := UInt64.mul (UInt64.add x 1) 3787392781

def indexOfKey (x : UInt64) (capacity : Nat) : Nat :=
  (UInt64.mod (UInt64.xor x (UInt64.shiftRight x 32)) (UInt64.ofNat capacity)).toNat

partial def erase (k : UInt64) (b : Bucket) : Bucket :=
  match b with
  | .nil => .nil
  | .cons x v t => if k = x then t else .cons x v (erase k t)

partial def lookup (k : UInt64) (b : Bucket) : Nat :=
  match b with
  | .nil => 0
  | .cons x v t => if k = x then (UInt64.mod v 65521).toNat + 1 else lookup k t

partial def populate (n : Nat) (k : UInt64) (a : Array Bucket) : Array Bucket :=
  if n = 0 then a else
    let i := indexOfKey k a.size
    let b := erase k a[i]!
    populate (n-1) (advance k) (a.set! i (.cons k k b))

partial def replaceAll (n : Nat) (k : UInt64) (a : Array Bucket) : Array Bucket :=
  if n = 0 then a else
    let i := indexOfKey k a.size
    let b := erase k a[i]!
    replaceAll (n-1) (advance k) (a.set! i (.cons k (advance k) b))

partial def probe (n : Nat) (k : UInt64) (a : Array Bucket) (sum : Nat) : Nat :=
  if n = 0 then sum else
    let miss := UInt64.xor k 4294967296
    let hit := lookup k a[indexOfKey k a.size]!
    let other := lookup miss a[indexOfKey miss a.size]!
    probe (n-1) (advance k) a (sum + hit + other)

@[export macro_entry] def bench (n : Nat) : Nat :=
  let seed := UInt64.ofNat n
  let a := populate n seed (Array.replicate (n / 2 + 1) Bucket.nil)
  let before := probe n seed a 0
  probe n seed (replaceAll n seed a) before
