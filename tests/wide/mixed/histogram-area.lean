-- SPDX-License-Identifier: AGPL-3.0-only
-- Largest rectangle in a histogram via a stack of open intervals.
abbrev OpenBars := List (Nat × Nat)

def closeBars (pos h start best : Nat) : OpenBars → OpenBars × Nat
  | [] => ([(start,h)],best)
  | (a,b)::xs =>
    if b > h then closeBars pos h a (max best ((pos-a)*b)) xs
    else if h == b then ((a,b)::xs,best)
    else ((start,h)::(a,b)::xs,best)

def bench (n : Nat) : Nat := Id.run do
  let mut bars : OpenBars := []
  let mut seed := n+53
  let mut area := 0
  for i in [:n+1] do
    seed := (seed*48271+17)%2147483647
    let h := if i == n then 0 else seed%1009
    let (next,v) := closeBars i h i area bars
    bars := next
    area := v
  return area
