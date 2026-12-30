-- SPDX-License-Identifier: AGPL-3.0-only
set_option maxRecDepth 131072
set_option maxHeartbeats 256000000

namespace IndexSweep

inductive Cell where
  | empty
  | occupied (key : Nat)

def cells : Array Cell :=
  ((List.range 2000).map fun i => Cell.occupied (i * i + 3)).toArray

def sweep : Bool :=
  let xs := cells.toList
  (List.range 2000).all fun i =>
    let j := i % 750
    match xs.drop j with
    | .occupied k :: _ => Nat.beq k (j * j + 3)
    | _ => false

example : sweep = true := by decide +kernel
end IndexSweep
