-- SPDX-License-Identifier: AGPL-3.0-only

/-! A dense producer used through two open wrappers. The entry determines
    whether the lookup is guaranteed to succeed or guaranteed to miss. -/
namespace CallerRetry

def lookup (count : Nat) (payload : Nat → Nat) (slot : Nat) : Option Nat :=
  (((List.range count).map payload).drop slot).head?

def price (count slot : Nat) := (lookup count (fun i => i*i+7) slot).getD 13
def invoice (count slot : Nat) := price count slot + 3

def inside (n i : Nat) := invoice (n+1) (i % (n+1))
def outside (n : Nat) := invoice n (n+9)
def fixedMiss (i : Nat) := price 3 7 + i
def guarded (n i : Nat) := if n ≤ i then price n i else price n (i+1)

end CallerRetry
