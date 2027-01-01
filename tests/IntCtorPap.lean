-- SPDX-License-Identifier: AGPL-3.0-only
-- Generic constructors use ctorBox. Int constructors must use the signed
-- numeric representation even when passed to Option.map as a function.
def bench (n : Nat) : Nat :=
  let a := (some n).map Int.ofNat |>.getD 0
  let b := (some n).map Int.negSucc |>.getD 0
  let c := (toString n).toInt?.getD 0
  let d := ("-" ++ toString n).toInt?.getD 0
  if a == Int.ofNat n && b == Int.negSucc n && c == a && d == -a then n + 1 else 0
