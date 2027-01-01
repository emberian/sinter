-- SPDX-License-Identifier: AGPL-3.0-only
-- Unit-cost edit distance. Keep only the last row and the current diagonal.
def symbols (n seed : Nat) : Array Nat := Id.run do
  let mut state := seed
  let mut xs := #[]
  for _ in [:n] do
    state := (state*16807+5)%2147483647
    xs := xs.push (state%7)
  return xs

def bench (n : Nat) : Nat := Id.run do
  let a := symbols n (n+31)
  let b := symbols (n+23) (n+101)
  let mut row := Array.range (b.size+1)
  for i in [:a.size] do
    let mut diagonal := row[0]!
    row := row.set! 0 (i+1)
    for j in [:b.size] do
      let above := row[j+1]!
      let replaceCost := if a[i]! == b[j]! then 0 else 1
      let cell := min (diagonal+replaceCost) (1 + min above row[j]!)
      row := row.set! (j+1) cell
      diagonal := above
  return row[b.size]!
