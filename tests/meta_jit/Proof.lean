/- SPDX-License-Identifier: AGPL-3.0-only -/
import ProofBuilder

open CongruenceTree

set_option maxHeartbeats 0 in
theorem liftAddition (x y : Nat) (h : x = y) : tree x 14 = tree y 14 := by
  tree_congr h depth 14
