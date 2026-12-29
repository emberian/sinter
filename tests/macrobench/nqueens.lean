-- SPDX-License-Identifier: AGPL-3.0-only
-- Koka nqueens.kk (Microsoft, MIT). Depth-first enumeration with shared
-- partial placements and bit masks for columns and the two diagonals.
inductive Placement where
  | empty
  | queen (column : UInt32) (previous : Placement)
  deriving Inhabited

partial def valid (q d : Nat) (p : Placement) : Bool :=
  match p with
  | .empty => true
  | .queen b rest =>
    let x := b.toNat
    if x = q then false else if x + d = q then false
    else if q + d = x then false else valid q (d+1) rest

partial def verify (p : Placement) : Nat :=
  match p with
  | .empty => 1
  | .queen q rest => if valid q.toNat 1 rest then verify rest else 0

partial def search (mask cols left right free : UInt32) (p : Placement) : Nat :=
  if cols = mask then verify p
  else if free = 0 then 0
  else
    let b := UInt32.land free (UInt32.neg free)
    let c := UInt32.lor cols b
    let l := UInt32.shiftLeft (UInt32.lor left b) 1
    let r := UInt32.shiftRight (UInt32.lor right b) 1
    let next := UInt32.land mask (UInt32.complement (UInt32.lor c (UInt32.lor l r)))
    let x := search mask c l r next (.queen (columnOf b 1) p)
    x + search mask cols left right (UInt32.xor free b) p
where
  columnOf (b col : UInt32) : UInt32 :=
    if b = 1 then col else columnOf (UInt32.shiftRight b 1) (UInt32.add col 1)

@[export macro_entry] def bench (n : Nat) : Nat :=
  let m := UInt32.sub (UInt32.shiftLeft 1 (UInt32.ofNat n)) 1
  search m 0 0 0 m .empty
