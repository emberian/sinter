-- SPDX-License-Identifier: AGPL-3.0-only
-- Check 2,000 different keys. Each page bounds the kernel's cache of
-- intermediate List.drop reductions. Include the final short page.
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 256000000

namespace Paged

inductive Cell where
  | empty
  | occupied (key : Nat)

def page (base count : Nat) : Array Cell :=
  ((List.range count).map fun i => Cell.occupied (base + i)).toArray

def checkPage (base count : Nat) : Bool :=
  let xs := (page base count).toList
  (List.range count).all fun i =>
    match xs.drop i with
    | .occupied k :: _ => Nat.beq k (base + i)
    | _ => false

example : checkPage 0 768 = true := by decide +kernel
example : checkPage 768 768 = true := by decide +kernel
example : checkPage 1536 464 = true := by decide +kernel
end Paged
