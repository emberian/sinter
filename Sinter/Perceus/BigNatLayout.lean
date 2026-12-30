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
  deriving DecidableEq, Repr, Inhabited

namespace NumOp

def all : List NumOp :=
  [.add,.sub,.mul,.div,.mod,.eq,.lt,.le,.shl,.shr,.band,.bor,.bxor,.fromWord,.low,
   .intOfNat,.negSucc,.neg,.abs,.iadd,.isub,.imul,.ieq,.ilt,.ile,.tdiv,.tmod,.ediv,.emod]

def arity : NumOp → Nat
  | .intOfNat | .negSucc | .abs | .neg | .fromWord | .low => 1
  | _ => 2

def rcFree : NumOp → Bool
  | .eq | .lt | .le | .ieq | .ilt | .ile | .low => true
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
def base : UInt16 := len + 7
def index (op : NumOp) : UInt16 := base + (NumOp.all.idxOf op).toUInt16
def count : Nat := base.toNat + NumOp.all.length
end NumLayout
end Sinter.Perceus
