-- SPDX-License-Identifier: AGPL-3.0-only
-- The same range and accumulator as the IO loop, with a structural counter.
def accumulate (i acc : Nat) : Nat → Nat
  | 0 => acc
  | n+1 => accumulate (i+1) ((acc + i * 4294967296) % 1000000007) n

def bench (n : Nat) := accumulate 0 0 n
