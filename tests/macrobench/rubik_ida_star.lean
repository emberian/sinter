-- SPDX-License-Identifier: AGPL-3.0-only
-- 15-puzzle. The state stores tile numbers in row-major order, zero is
-- the hole. Maintain Manhattan distance by updating only the moved tile.
def delta (x y : Nat) := (x-y) + (y-x)
def dist (x y : Nat) := delta (x/4) (y/4) + delta (x%4) (y%4)

partial def estimate (a : Array Nat) (i h : Nat) : Nat :=
  if i = 16 then h else
    let t := a[i]!
    estimate a (i+1) (if t = 0 then h else h + dist i (t-1))

def stepTo (i d : Nat) : Nat :=
  if d = 0 then i+4 else if d = 1 then i+1
  else if d = 2 then (if i < 4 then 16 else i-4)
  else if i = 0 then 16 else i-1

-- A success returns the length. A cutoff returns the next f bound.
partial def visit (a : Array Nat) (hole prev g h bound : Nat) : Nat :=
  if g+h > bound then g+h else if h = 0 then g else
    moves 0 100
where
  moves (d best : Nat) : Nat :=
    if d = 4 then best else
      let j := stepTo hole d
      if j >= 16 || j == prev || dist hole j != 1 then moves (d+1) best
      else
        let goal := a[j]! - 1
        let next := (a.set! hole a[j]!).set! j 0
        let found := visit next j hole (g+1) (h - dist j goal + dist hole goal) bound
        if found <= bound then found else moves (d+1) (min best found)

partial def solve (a : Array Nat) (hole h bound : Nat) : Nat :=
  let v := visit a hole 16 0 h bound
  if v <= bound then v else solve a hole h v

partial def scramble (a : Array Nat) (i prev n seed : Nat) : Nat :=
  if n = 0 then
    let h := estimate a 0 0
    solve a i h h
  else
    let s := (seed * 48271) % 2147483647
    let j := stepTo i (s % 4)
    if j >= 16 || j == prev || dist i j != 1 then scramble a i prev n s
    else scramble ((a.set! i a[j]!).set! j 0) j i (n-1) s

@[export macro_entry] def bench (n : Nat) : Nat :=
  scramble #[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,0] 15 16 n 12345
