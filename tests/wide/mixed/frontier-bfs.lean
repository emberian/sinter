-- SPDX-License-Identifier: AGPL-3.0-only
-- The first edge forms a spanning cycle. The other two create shortcuts.
def bench (n : Nat) : Nat := Id.run do
  if n == 0 then return 0
  let mut dist := (Array.replicate n n).set! 0 0
  let mut queue := #[0]
  let mut score := 0
  for head in [:n] do
    let v := queue[head]!
    let next := dist[v]!+1
    for u in [(v+1)%n, (v*47+13)%n, (v*131+97)%n] do
      if dist[u]! == n then
        dist := dist.set! u next
        queue := queue.push u
        score := score + next * (u%101+1)
  return score
