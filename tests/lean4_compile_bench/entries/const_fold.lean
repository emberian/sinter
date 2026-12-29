-- SPDX-License-Identifier: AGPL-3.0-only
def bench (n : Nat) : Nat × Nat :=
  let e := mkExpr n 1
  (eval e, eval (constFolding (reassoc e)))
