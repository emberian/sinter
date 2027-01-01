-- SPDX-License-Identifier: AGPL-3.0-only
-- Compress a categorical column, merge adjacent equal values, then
-- answer a weighted range aggregate directly on the compressed column.
def compress (n : Nat) : List (Nat × Nat) := Id.run do
  let mut seed := n+73
  let mut rows := []
  for _ in [:n] do
    seed := (seed*48271+7)%2147483647
    let value := seed%16
    let size := 1+seed/16%70
    match rows with
    | [] => rows := [(value,size)]
    | (v,k)::rest =>
      if value == v then rows := (v,k+size)::rest
      else rows := (value,size)::rows
  return rows.reverse

def bench (n : Nat) : Nat := Id.run do
  let mut index := 0
  let mut sum := 0
  for (value,k) in compress n do
    let overlap := min (index+k) (29*n) - max index (3*n)
    sum := sum + overlap*value
    index := index+k
  return sum
