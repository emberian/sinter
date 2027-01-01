-- SPDX-License-Identifier: AGPL-3.0-only
-- Tokenize a decimal stream with variable-length numbers and adjacent
-- separators. Preserve the last unterminated number as well.
def bench (n : Nat) : Nat := Id.run do
  let mut input := ByteArray.empty
  let mut seed := n+83
  for _ in [:n] do
    seed := (seed*16807+11)%2147483647
    let t := seed%14
    input := input.push (if t < 10 then (48+t).toUInt8 else 44)
  let mut value := 0
  let mut total := 0
  for byte in input do
    if byte == 44 then
      total := total + value
      value := 0
    else
      value := (10*value+(byte.toNat-48))%1000003
  return total+value
