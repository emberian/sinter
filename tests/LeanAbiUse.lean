/- SPDX-License-Identifier: AGPL-3.0-only -/
-- Loaded by the interpreter with no implementation IR available.
namespace LeanAbiTest
@[extern "l_LeanAbiTest_select"] opaque select (bits : @& Array Bool) (xs : @& Array Nat) : Array Nat
@[extern "l_LeanAbiTest_appendHex"] opaque appendHex (xs : @& ByteArray) (n : @& Nat) : ByteArray
@[extern "l_LeanAbiTest_valid"] opaque valid (xs : @& ByteArray) : Bool
@[extern "l_LeanAbiTest_count"] opaque count (xs : @& Array Nat) (limit : @& Nat) (pol : Bool) : Nat
@[extern "l_LeanAbiTest_fanin"] opaque fanin (xs : @& Array Nat) (invert : Bool) : Nat
@[extern "l_LeanAbiTest_add"] opaque add (x y : @& Nat) : Nat
@[extern "l_LeanAbiTest_choose"] opaque choose (b : Bool) (a c : @& Array Bool) : Array Bool

@[extern "l_LeanAbiTest_mixed"] opaque mixed (a : @& Nat) (b : Bool) (c : @& ByteArray)
    (d : @& Array Bool) (e : @& Nat) : Nat

@[extern "l_LeanAbiTest_noop"] opaque noop (x : @& Nat) : Nat
@[extern "l_LeanAbiTest_sameBytes"] opaque sameBytes (x : @& ByteArray) : ByteArray
@[extern "l_LeanAbiTest_sameNats"] opaque sameNats (x : @& Array Nat) : Array Nat

#eval show IO Unit from do
  let bits := #[true, false, true, true, true]
  let xs := #[2^62-1, 0, 2^62, 2^63, 2^145+1]
  unless select bits xs == #[2^62-1, 2^62, 2^63, 2^145+1] && select #[] xs == #[] do
    throw (IO.userError "Lean.Array.mask mismatch")
  for b in [true, false] do
    unless choose b bits bits == bits && choose b bits #[] == (if b then bits else #[]) do
      throw (IO.userError "array alias mismatch")
    unless count #[1,2,3,4,5] 8 b == (if b then 3 else 2) do
      throw (IO.userError "Std.Sat.CNF membership mismatch")
    unless fanin #[8,9,5] b == (if b then 4 else 6) do
      throw (IO.userError "Std.Sat.AIG polarity mismatch")
  for n in [0, 1, 2^62-1, 2^62, 2^63-1, 2^63, 2^64-1, 2^131+7] do
    unless add n n == n + n && add n 1 == n + 1 do
      throw (IO.userError "Nat promotion mismatch")
  for (s,ok) in [("",true), ("a%20b%2F",true), ("%",false), ("%1",false), ("%2z",false)] do
    unless valid s.toUTF8 == ok do throw (IO.userError "invalid percent escape result")
  let original := "λ".toUTF8
  unless mixed (2^80) true original bits 42 == 2^80 + 7 &&
      mixed 7 false original bits (2^83) == 2^83 + 7 do
    throw (IO.userError "five argument mismatch")
  unless appendHex original 65535 == "λffff".toUTF8 && original == "λ".toUTF8 do
    throw (IO.userError "ByteArray mutation or result mismatch")
  let kept := select bits xs
  let keptBytes := appendHex original 4096
  for i in [:256] do
    let n := 2^(61 + i % 91) + i
    let ys := #[i, n, i+1]
    unless noop n == n && sameNats ys == ys && sameBytes original == original &&
        select #[true, true] ys == #[i, n] && appendHex ByteArray.empty 15 == "f".toUTF8 do
      throw (IO.userError "arena reuse mismatch")
  unless kept == #[2^62-1, 2^62, 2^63, 2^145+1] && keptBytes == "λ1000".toUTF8 do
    throw (IO.userError "retained result changed")
  IO.println "Lean ABI checks passed"
end LeanAbiTest
