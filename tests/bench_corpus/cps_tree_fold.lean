-- SPDX-License-Identifier: AGPL-3.0-only
inductive Tree where
  | leaf (value : Nat)
  | fork (l r : Tree)
  deriving Inhabited

inductive Fringe where
  | done
  | more (value : Nat) (resume : Unit → Fringe)
  deriving Inhabited

-- The continuation retains the unexplored right siblings.
partial def walk (t : Tree) (k : Unit → Fringe) : Fringe :=
  match t with
  | .leaf x => .more x k
  | .fork l r => walk l (fun _ => walk r k)

partial def sameFringe (a b : Fringe) (h : UInt64) : UInt64 :=
  match a,b with
  | .done,.done => h
  | .more x f,.more y g =>
    if x = y then sameFringe (f ()) (g ()) (h*131 + UInt64.ofNat x) else 0
  | _,_ => 0

partial def make (start n divisor : Nat) : Tree :=
  if n = 1 then .leaf ((start*48271)%65521) else
    let l := (n+divisor-1)/divisor
    .fork (make start l divisor) (make (start+l) (n-l) divisor)

@[export corpus_entry] def bench (n : Nat) : UInt64 :=
  let left := walk (make 0 n 2) (fun _ => .done)
  let right := walk (make 0 n 3) (fun _ => .done)
  sameFringe left right 1
