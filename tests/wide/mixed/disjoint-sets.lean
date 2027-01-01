-- SPDX-License-Identifier: AGPL-3.0-only
-- Union by size implies logarithmic depth. Keep identity and sizes in separate arrays.
def reprOf (parent : Array Nat) (i : Nat) : Nat → Nat
  | 0 => i
  | k+1 => if parent[i]! == i then i else reprOf parent parent[i]! k

def bench (n : Nat) : Nat := Id.run do
  let count := 67+n/2
  let mut parent := Array.range count
  let mut sizes := Array.replicate count 1
  let mut seed := n+61
  let mut score := 0
  for _ in [:n] do
    seed := (seed*48271+17)%2147483647
    let x := reprOf parent (seed%count) count
    seed := (seed*48271+17)%2147483647
    let y := reprOf parent (seed%count) count
    if x != y then
      let (small,large) := if sizes[x]! > sizes[y]! then (y,x) else (x,y)
      parent := parent.set! small large
      sizes := sizes.set! large (sizes[small]!+sizes[large]!)
      score := score + sizes[large]!
  return score
