/- SPDX-License-Identifier: AGPL-3.0-only -/

-- The fallback always disagrees with the reference, including at input zero.
@[extern "l_real__scalar__bench"] def real_scalar_bench (_ : Nat) : Nat := 0

#eval show IO Unit from do
  for n in [:101] do
    unless real_scalar_bench n == n * (n + 1) / 2 + n + 6 do
      throw (IO.userError s!"scalar mismatch at {n}")
  IO.println "[PASS] Lean --load-dynlib (0..100)"
