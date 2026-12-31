/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Data.Array
import Std.Sat.AIG.Basic
import Std.Sat.CNF.Basic
import Std.Http.Data.URI.Encoding
import Std.Http.Internal.Encode

namespace LeanAbiTest

def select (bits : @& Array Bool) (xs : @& Array Nat) : Array Nat :=
  Lean.Array.mask bits xs

def appendHex (xs : @& ByteArray) (n : @& Nat) : ByteArray :=
  Std.Http.Internal.appendHex xs n

def valid (xs : @& ByteArray) : Bool := Std.Http.URI.isValidPercentEncoding xs

def count (xs : @& Array Nat) (limit : @& Nat) (pol : Bool) : Nat := Id.run do
  let mut clause := Std.Sat.CNF.Clause.empty
  for x in xs do clause := clause.add x (x % 2 == 1)
  let mut n := 0
  for i in [0:limit] do
    if clause.contains (i, pol) then n := n + 1
  return n

def fanin (xs : @& Array Nat) (invert : Bool) : Nat := Id.run do
  let mut sum := 0
  for x in xs do
    let f := (Std.Sat.AIG.Fanin.ofRaw x).flip invert
    if f.invert then sum := sum + f.gate
  return sum

def add (x y : @& Nat) : Nat := x + y
def choose (b : Bool) (a c : @& Array Bool) : Array Bool := if b then a else c
def mixed (a : @& Nat) (b : Bool) (c : @& ByteArray) (d : @& Array Bool) (e : @& Nat) : Nat :=
  (if b then a else e) + c.size + d.size
def noop (x : @& Nat) : Nat := x
def sameBytes (x : @& ByteArray) : ByteArray := x
def sameNats (x : @& Array Nat) : Array Nat := x
def wide (x : UInt64) := x + 1
def tooMany (a b c d e f : Nat) := a + b + c + d + e + f

end LeanAbiTest
