/- SPDX-License-Identifier: AGPL-3.0-only -/
import ProofBuilder

open CongruenceTree

set_option maxHeartbeats 0 in
theorem rewriteAddition (x y : Nat) (h : y = x) : tree x 16 = tree y 16 := by
  rewrite_add_tree h depth 16
