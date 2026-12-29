/- SPDX-License-Identifier: AGPL-3.0-only -/
def sub64 (x y : UInt64) := UInt64.sub x y
def sub32 (x y : UInt32) := UInt32.sub x y
def subSize (x y : USize) := USize.sub x y
def subNat (x y : Nat) := Nat.sub x y
def shift32 (x y : UInt32) := UInt32.shiftLeft x y
def tdiv (x y : Int) := Int.tdiv x y
def tmod (x y : Int) := Int.tmod x y
def ediv (x y : Int) := Int.ediv x y
def emod (x y : Int) := Int.emod x y
def intLt (x y : Int) := decide (x < y)
def intLe (x y : Int) := decide (x ≤ y)
def intEq (x y : Int) := decide (x = y)
def emptyArray (n : Nat) : Array Nat := Array.mkEmpty n
def pushArray (a : Array Nat) (x : Nat) := Array.push a x
def setArray (a : Array Nat) (i v : Nat) := a.set! i v
def swapArray (a : Array Nat) (i j : Nat) := a.swapIfInBounds i j
def repeatArray (n : Nat) (x : Nat) := Array.replicate n x
def sharedSet (a : Array Nat) (x : Nat) : Array Nat × Array Nat :=
  (a, a.set! 0 x)
def sharedPush (a : Array Nat) (x : Nat) : Array Nat × Array Nat :=
  (a, a.push x)
def sharedSwap (a : Array Nat) : Array Nat × Array Nat :=
  (a, a.swapIfInBounds 0 1)
partial def partialSum (n : Nat) : Nat :=
  if n = 0 then 0 else n + partialSum (n-1)
unsafe def plusTwo (n : Nat) : Nat := Nat.add n 2
@[implemented_by plusTwo] def implemented (n : Nat) : Nat := Nat.add n 1
def div32 (x y : UInt32) := UInt32.div x y
def mod32 (x y : UInt32) := UInt32.mod x y
def le32 (x y : UInt32) := decide (x ≤ y)
def eq32 (x y : UInt32) := decide (x = y)
def lt32 (x y : UInt32) := decide (x < y)
def shr32 (x y : UInt32) := UInt32.shiftRight x y
def round32 (x : Nat) := (UInt32.ofNat x).toNat
def divSize (x y : USize) := USize.div x y
def modSize (x y : USize) := USize.mod x y
def shrSize (x y : USize) := USize.shiftRight x y
def intCtor (x : Nat) := Int.negSucc x
def intCalc (x y : Int) := Int.sub (Int.add (Int.mul x y) x) (Int.neg y)
def wideArray (x y : UInt64) : UInt64 :=
  let a := (Array.replicate 2 x).push y
  let b := (a.set! 0 y).swapIfInBounds 0 1
  UInt64.xor b[0]! b[1]!
def signedArray (x : Int) : Int :=
  let a := (Array.mkEmpty 1).push x
  a[0]!

def optionCase (n : Nat) : Nat :=
  let x := if n == 0 then none else some n
  Option.casesOn (motive := fun _ => Nat) x 17 (fun a => a + 4)

-- Keep the direct recursor in the olean for the Sinter native test.
-- Lean's own code generator rejects direct applications of Option.rec.
noncomputable def optionRec (n : Nat) : Nat :=
  let x := if n == 0 then none else some n
  Option.rec (motive := fun _ => Nat) 19 (fun a => a + 6) x
