-- SPDX-License-Identifier: AGPL-3.0-only
-- Running lower median of an eight-bit sensor using two levels of bins.
def bench (n : Nat) : Nat := Id.run do
  let mut fine := Array.replicate 256 0
  let mut coarse := Array.replicate 16 0
  let mut seed := n+7
  let mut total := 0
  for i in [:n] do
    seed := (seed*16807+1)%2147483647
    let x := seed%256
    fine := fine.set! x (fine[x]! + 1)
    coarse := coarse.set! (x/16) (coarse[x/16]! + 1)
    let mut rank := i/2
    let mut base := 0
    for j in [:16] do
      if rank < coarse[j]! then
        base := 16*j
        break
      rank := rank - coarse[j]!
    for j in [base:base+16] do
      if rank < fine[j]! then
        total := total + j
        break
      rank := rank - fine[j]!
  return total
