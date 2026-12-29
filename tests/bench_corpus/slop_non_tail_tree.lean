-- SPDX-License-Identifier: AGPL-3.0-only
inductive Tree where
  | leaf (x : Nat)
  | node (l r : Tree)
  deriving Inhabited

partial def build (depth seed : Nat) : Tree :=
  if depth = 0 then .leaf seed else
    .node (build (depth-1) ((seed*13+1)%65521)) (build (depth-1) ((seed*31+7)%65521))

partial def Tree.map (f : Nat → Nat) (t : Tree) : Tree :=
  match t with
  | .leaf x => .leaf (f x)
  | .node l r => .node (l.map f) (r.map f)

partial def Tree.fold (t : Tree) : UInt64 :=
  match t with
  | .leaf x => UInt64.ofNat x
  | .node l r => l.fold*131 + r.fold*17

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  let t := build n 11
  let u := t.map fun x => x*x + 7
  let v := u.map fun x => (x*31)%65521
  v.fold + t.fold
