-- SPDX-License-Identifier: AGPL-3.0-only
-- Post asks at price levels. Buys cross all levels up to a limit.
def bench (n : Nat) : Nat := Id.run do
  let mut asks := Array.replicate 64 0
  let mut seed := n+13
  let mut cost := 0
  for _ in [:n] do
    seed := (seed*48271+17)%2147483647
    let price := seed%64
    let qty := 1+seed/64%17
    if seed/1088%5 < 3 then
      asks := asks.set! price (asks[price]! + qty)
    else
      let mut need := qty * 2
      for p in [:price+1] do
        let fill := min need asks[p]!
        if fill != 0 then
          cost := cost + fill * (p+1)
          asks := asks.set! p (asks[p]! - fill)
          need := need - fill
          if need == 0 then break
  return 31*cost + asks.foldl (· + ·) 0
