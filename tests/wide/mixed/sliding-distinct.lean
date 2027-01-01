-- SPDX-License-Identifier: AGPL-3.0-only
-- Cardinality of the last 257 observations at every stream position.
def bench (n : Nat) : Nat := Id.run do
  let mut window := Array.replicate 257 0
  let mut count := Array.replicate 1021 0
  let mut distinct := 0
  let mut total := 0
  let mut seed := n+3
  for i in [:n] do
    seed := (seed*48271+1)%2147483647
    let x := seed%1021
    let pos := i%257
    if i >= 257 then
      let old := window[pos]!
      count := count.set! old (count[old]! - 1)
      if count[old]! == 0 then distinct := distinct - 1
    if count[x]! == 0 then distinct := distinct + 1
    count := count.set! x (count[x]! + 1)
    window := window.set! pos x
    total := total + distinct
  return total
