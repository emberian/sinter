-- SPDX-License-Identifier: AGPL-3.0-only
/-! Well-founded functions can elaborate to a bare application of
    WellFounded.Nat.fix. Their entry ABI still takes the final argument. -/
set_option autoImplicit false

namespace NatFixTest

def digits (n : Nat) : Nat :=
  if n < 10 then 1 else digits (n / 10) + 1
termination_by n
decreasing_by omega

-- A recursive worker must carry its free variables on every descent.
def offset (k n : Nat) : Nat :=
  if n < 10 then k else offset k (n / 10) + 1
termination_by n
decreasing_by omega

-- Keep the dynamic dispatch and its partial argument list.
def callback (n : Nat) : Nat :=
  let f := if n % 2 == 0 then digits else offset (n % 7 + 2)
  f n + f (n / 10)

-- Capturing a full-width value must preserve the upper bit.
def wide (k : UInt64) (n : Nat) : Nat :=
  if n < 10 then (k + 0x8000000000000000).toNat else wide k (n / 10) + 1
termination_by n
decreasing_by omega

def cap (n : Nat) : Nat := wide (n.toUInt64 + 0x8000000000000000) n

-- The result has a scanned payload that surviving callers can inspect.
def decimal (n : Nat) : List Nat :=
  if n < 10 then [n] else decimal (n / 10) ++ [n % 10]
termination_by n
decreasing_by omega

def rebuild (n : Nat) := (decimal n).foldl (fun acc d => acc * 10 + d) 0

#guard digits 1000 == 4 && digits 9000 == 4
#guard callback 123 == 15 && callback 0 == 2
#guard cap 1234 == 1237
#guard rebuild 10990 == 10990

end NatFixTest
