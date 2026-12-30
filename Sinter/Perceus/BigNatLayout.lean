-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ArrayLayout
import Sinter.Runtime.BigNatSpec

set_option autoImplicit false
namespace Sinter.Perceus

/-- Negative boxed magnitudes have their own tag. Positive magnitudes
    share the Nat tag. Neither tag owns any scanned slots. -/
def bigNatObjTag : UInt16 := 0xFFFB
def bigNegObjTag : UInt16 := 0xFFF9

inductive NumOp where
  | add | sub | mul | div | mod | eq | lt | le | shl | shr | band | bor | bxor
  | fromWord | low
  | intOfNat | negSucc | neg | abs | iadd | isub | imul | ieq | ilt | ile
  | tdiv | tmod | ediv | emod
  | mulMod | addMod | testBit | setBit | maskBit | addOnce | subWrap | mulModBarrett | toFloat
  deriving DecidableEq, Repr, Inhabited

namespace NumOp

def all : List NumOp :=
  [.add,.sub,.mul,.div,.mod,.eq,.lt,.le,.shl,.shr,.band,.bor,.bxor,.fromWord,.low,
   .intOfNat,.negSucc,.neg,.abs,.iadd,.isub,.imul,.ieq,.ilt,.ile,.tdiv,.tmod,.ediv,.emod,
   .mulMod,.addMod,.testBit,.setBit,.maskBit,.addOnce,.subWrap,.mulModBarrett,.toFloat]

def arity : NumOp → Nat
  | .intOfNat | .negSucc | .abs | .neg | .fromWord | .low | .toFloat => 1
  | .mulMod | .addMod | .addOnce | .subWrap => 3
  | .mulModBarrett => 5
  | _ => 2

def rcFree : NumOp → Bool
  | .eq | .lt | .le | .ieq | .ilt | .ile | .low | .toFloat | .testBit => true
  | _ => false

/-- Projection into the scalar-only pure and RC interpreters. An out-of-domain
    value is refused, never converted modulo the host word size. -/
def evalSmall (op : NumOp) (xs : List UInt64) : Option UInt64 := do
  guard (xs.length == op.arity)
  let a := xs.headD 0
  let b := xs[1]?.getD 0
  let x := a.toNat
  let y := b.toNat
  let i := a.toInt64.toInt
  let j := b.toInt64.toInt
  let nat := fun n : Nat => if n < 2^62 then some n.toUInt64 else none
  let int := fun n : Int => if -(2^61) ≤ n && n < 2^61 then some n.toInt64.toUInt64 else none
  let test := fun c : Bool => some (if c then (1 : UInt64) else 0)
  match op with
  | .add => nat (x+y)
  | .sub => nat (x-y)
  | .mul => nat (x*y)
  | .div => nat (x/y)
  | .mod => nat (x%y)
  | .mulMod | .mulModBarrett => nat ((x*y) % xs[2]!.toNat)
  | .addMod => nat ((x+y) % xs[2]!.toNat)
  | .addOnce => nat (if x+y ≥ xs[2]!.toNat then x+y-xs[2]!.toNat else x+y)
  | .subWrap => nat (if x ≥ y then x-y else xs[2]!.toNat-(y-x))
  | .testBit => test (x.testBit y)
  | .setBit => if y < 62 then nat (x ||| (1 <<< y)) else none
  | .maskBit => if y < 64 then nat (x &&& (1 <<< y)) else some 0
  | .shl => if x == 0 then some 0 else if y < 62 then nat (x <<< y) else none
  | .shr => nat (x >>> y)
  | .band => nat (x &&& y)
  | .bor => nat (x ||| y)
  | .bxor => nat (x ^^^ y)
  | .eq | .ieq => test (a == b)
  | .lt => test (x < y)
  | .le => test (x ≤ y)
  | .fromWord => nat x
  | .low => some a
  | .toFloat => some a.toFloat.toBits
  | .intOfNat => int x
  | .negSucc => int (Int.negSucc x)
  | .neg => int (-i)
  | .abs => nat i.natAbs
  | .iadd => int (i+j)
  | .isub => int (i-j)
  | .imul => int (i*j)
  | .ilt => test (i < j)
  | .ile => test (i ≤ j)
  | .tdiv => int (i.tdiv j)
  | .tmod => int (i.tmod j)
  | .ediv => int (i/j)
  | .emod => int (i%j)

end NumOp

namespace NumLayout
/-- Four domain procedures and thirteen Incinerator procedures follow the array ABI. -/
def len : UInt16 := ArrayLayout.get + 18
def read : UInt16 := len + 1
def alloc : UInt16 := len + 2
def finish : UInt16 := len + 3
def compareMag : UInt16 := len + 4
def sign : UInt16 := len + 5
def pack : UInt16 := len + 6
def returnWord : UInt16 := len + 7
def base : UInt16 := len + 8
def index (op : NumOp) : UInt16 := base + (NumOp.all.idxOf op).toUInt16
def count : Nat := base.toNat + NumOp.all.length
end NumLayout
end Sinter.Perceus

namespace Sinter.Perceus
open Sinter.Runtime.BigNat

/-- The pure interpreter stores an untagged payload. The runtime reserves bit
    63 for signed arithmetic and bit 0 for the tag. Boxed digits are raw. -/
inductive NatPayload where
  | small (x : UInt64)
  | boxed (ds : Limbs)
  deriving DecidableEq, Repr

def NatPayload.encode (n : Nat) : NatPayload :=
  if n < limit then .small n.toUInt64 else .boxed (digits n)

def NatPayload.decode : NatPayload → Nat
  | .small x => x.toNat
  | .boxed ds => toNat ds

theorem NatPayload.roundtrip (n : Nat) : (encode n).decode = n := by
  unfold encode
  split
  · rw [decode, Nat.toUInt64_eq, UInt64.toNat_ofNat']
    unfold limit at *
    omega
  · exact toNat_digits n

/-- Exact operations share the numeric ABI. The pure model uses the proved
    carry, borrow and product chains, independently of machine word primops. -/
inductive NatArith where
  | add | sub | mul
  deriving DecidableEq, Repr, Inhabited

def NatArith.numOp : NatArith → NumOp
  | .add => .add
  | .sub => .sub
  | .mul => .mul

def NatArith.compute (op : NatArith) (a b : Nat) : Nat :=
  match op with
  | .add => a + b
  | .sub => a - b
  | .mul => a * b

def NatArith.limbs (op : NatArith) (a b : Nat) : Limbs :=
  match op with
  | .add => Runtime.BigNat.add (digits a) (digits b)
  | .sub => Runtime.BigNat.sub (digits a) (digits b)
  | .mul => Runtime.BigNat.mul (digits a) (digits b)

theorem NatArith.correct (op : NatArith) (a b : Nat) :
    toNat (op.limbs a b) = op.compute a b := by
  cases op <;> simp [limbs, compute, toNat_add, toNat_sub, toNat_mul, toNat_digits]

/-- #tooth. Killing the carry or truncating to a word changes the answer. -/
theorem tooth_nat_carry :
    NatArith.add.limbs (2^63) (2^63) = [0,1] ∧
    NatPayload.encode (2^63 + 2^63) = .boxed [0,1] ∧
    toNat [0] ≠ 2^63 + 2^63 ∧
    NatArith.mul.limbs (2^64+1) (2^64+1) = [1,2,1] ∧
    toNat [1,2] ≠ (2^64+1)*(2^64+1) := by decide +kernel

end Sinter.Perceus
