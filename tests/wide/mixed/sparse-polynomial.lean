-- SPDX-License-Identifier: AGPL-3.0-only
-- Multiply two sparse polynomials with colliding exponents. Evaluate
-- the resulting dense coefficient vector at a runtime-selected point.
abbrev Terms := Array (Nat × Nat)

def terms (n seed : Nat) : Terms := Id.run do
  let mut state := seed
  let mut rows := #[]
  for _ in [:n] do
    state := (state*48271+7)%2147483647
    rows := rows.push (state%8192,state/8192%127+1)
  return rows

def bench (n : Nat) : Nat := Id.run do
  let mut coeff := Array.replicate 16383 0
  let right := terms n (n+139)
  for (i,a) in terms n (n+107) do
    for (j,b) in right do
      coeff := coeff.set! (i+j) ((coeff[i+j]! + a*b)%1000003)
  let x := n%71+3
  let mut value := 0
  for i in [:coeff.size] do
    value := (value*x+coeff[coeff.size-1-i]!)%1000003
  return value
