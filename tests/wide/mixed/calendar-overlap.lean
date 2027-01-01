-- SPDX-License-Identifier: AGPL-3.0-only
-- Difference arrays for a booking calendar. Score all occupied slots.
def bench (n : Nat) : Nat := Id.run do
  let days := 2003 + n/13
  let mut starts := Array.replicate days 0
  let mut stops := Array.replicate days 0
  let mut seed := n+23
  for _ in [:n] do
    seed := (seed*48271+1)%2147483647
    let a := seed%(days-91)
    let b := a + 1 + seed/991%90
    starts := starts.set! a (starts[a]! + 1)
    stops := stops.set! b (stops[b]! + 1)
  let mut used := 0
  let mut load := 0
  for i in [:days] do
    used := used + starts[i]! - stops[i]!
    load := load + used*used
  return load
