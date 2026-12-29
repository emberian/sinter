-- SPDX-License-Identifier: AGPL-3.0-only
def bench (i : Nat) : Array UInt32 :=
  let xs := mkRandomArray i (UInt32.ofNat i) Array.empty
  qsort xs (fun a b => a < b)
