/- SPDX-License-Identifier: AGPL-3.0-only -/
def bench (n : Nat) : Except String Nat :=
  (run (test n)).1
