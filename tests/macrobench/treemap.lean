-- SPDX-License-Identifier: AGPL-3.0-only
-- Lean 4 compile_bench/treemap.lean (Apache-2.0). Standalone AVL
-- implementation, with the original generator and a retained snapshot.
inductive MapTree where
  | leaf
  | node (height : Nat) (l : MapTree) (k v : UInt64) (r : MapTree)
  deriving Inhabited

def height (t : MapTree) : Nat :=
  match t with
  | .leaf => 0
  | .node h .. => h

def joinTree (l : MapTree) (k v : UInt64) (r : MapTree) : MapTree :=
  let x := height l
  let y := height r
  .node ((if x < y then y else x)+1) l k v r

def balance (l : MapTree) (k v : UInt64) (r : MapTree) : MapTree :=
  if height r + 1 < height l then
    match l with
    | .leaf => .leaf
    | .node _ a x y b =>
      if height a < height b then
        match b with
        | .leaf => .leaf
        | .node _ c u w d => joinTree (joinTree a x y c) u w (joinTree d k v r)
      else joinTree a x y (joinTree b k v r)
  else if height l + 1 < height r then
    match r with
    | .leaf => .leaf
    | .node _ a x y b =>
      if height b < height a then
        match a with
        | .leaf => .leaf
        | .node _ c u w d => joinTree (joinTree l k v c) u w (joinTree d x y b)
      else joinTree (joinTree l k v a) x y b
  else joinTree l k v r

partial def insert (t : MapTree) (k v : UInt64) : MapTree :=
  match t with
  | .leaf => .node 1 .leaf k v .leaf
  | .node h a x y b =>
    if k < x then balance (insert a k v) x y b
    else if x < k then balance a x y (insert b k v)
    else .node h a x v b

partial def lookup (t : MapTree) (k : UInt64) : Nat :=
  match t with
  | .leaf => 0
  | .node _ a x y b =>
    if k < x then lookup a k else if x < k then lookup b k
    else (UInt64.mod y 65521).toNat + 1

def advance (x : UInt64) := UInt64.mul (UInt64.add x 1) 3787392781

partial def populate (t : MapTree) (n : Nat) (k delta : UInt64) : MapTree :=
  if n = 0 then t else populate (insert t k (UInt64.add k delta)) (n-1) (advance k) delta

partial def queryBoth (s t : MapTree) (n : Nat) (k : UInt64) (h : Nat) : Nat :=
  if n = 0 then h else
    let v := lookup t k + 7 * lookup s k + lookup t (UInt64.xor k 65536)
    queryBoth s t (n-1) (advance k) ((h*31 + v) % 1000000007)

@[export macro_entry] def bench (n : Nat) : Nat :=
  let seed := UInt64.ofNat n
  let s := populate .leaf n seed 0
  let t := populate s (n/2) seed 1
  queryBoth s t n seed 0
