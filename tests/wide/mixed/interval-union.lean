-- SPDX-License-Identifier: AGPL-3.0-only
-- Merge overlapping acquisition intervals in ascending start order.
def spans (n : Nat) : List (Nat × Nat) := Id.run do
  let mut start := 0
  let mut seed := n+11
  let mut intervals := []
  for _ in [:n] do
    seed := (seed*48271+13)%2147483647
    start := start + seed%67
    intervals := (start,start+1+seed/67%93)::intervals
  return intervals.reverse

def bench (n : Nat) : Nat := Id.run do
  let mut stop := 0
  let mut covered := 0
  let mut groups := 0
  for (a,b) in spans n do
    if stop == 0 || stop < a then groups := groups + 1
    covered := covered + (b - max a stop)
    stop := max stop b
  return covered * 131 + groups
