-- SPDX-License-Identifier: AGPL-3.0-only
-- Minimum seam energy through rows of a generated grayscale image.
-- A seam can advance straight, diagonally left, or diagonally right.
def bench (n : Nat) : Nat := Id.run do
  let mut previous := Array.replicate 97 0
  let mut current := Array.replicate 97 0
  let mut state := n+41
  for _ in [:n] do
    for j in [:97] do
      state := (state*48271+7)%2147483647
      let best := min previous[j]! (min previous[j-1]! previous[min (j+1) 96]!)
      current := current.set! j (best + state%256)
    let old := previous
    previous := current
    current := old
  return (previous.foldl min previous[0]!) * 113 + previous[48]!
