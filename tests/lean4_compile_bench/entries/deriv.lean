-- SPDX-License-Identifier: AGPL-3.0-only
def start (_ : Nat) : Expr :=
  let x := Var "x"
  pow x x

def bench (f : Expr) : UInt32 × Expr :=
  let result := d "x" f
  (count result, result)
