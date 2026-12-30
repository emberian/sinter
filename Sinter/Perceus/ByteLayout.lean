/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.BigNatLayout

namespace Sinter.Perceus

/-- Same prefix as Array, with byte counts and no scanned payload. -/
def byteArrayTag : UInt16 := 0xfffc

/-- Runtime argument order puts the COW destination first. The boolean
    list marks unboxed scalar arguments. All other arguments are offsets. -/
inductive ByteOp where
  | reserve | push | get | set | pack | unpack | copy | extract | append
  | equal | charOfNat | pushChar | ofList | toList | length | reprNat
  | valid | listArray | arrayList
  deriving DecidableEq, Repr, Inhabited

namespace ByteOp
def first : UInt16 := NumLayout.count.toUInt16
def prepare : UInt16 := first + 19

def abi : ByteOp → UInt16 × List Bool
  | .reserve => (0,[true])
  | .push => (1,[false,true])
  | .get => (2,[false,true])
  | .set => (3,[false,true,true])
  | .pack => (4,[false])
  | .unpack => (5,[false])
  | .copy => (6,[false,false,true,true,true])
  | .extract => (7,[false,true,true])
  | .append => (8,[false,false])
  | .equal => (9,[false,false])
  | .charOfNat => (10,[true])
  | .pushChar => (11,[false,true])
  | .ofList => (12,[false])
  | .toList => (13,[false])
  | .length => (14,[false])
  | .reprNat => (15,[true])
  | .valid => (16,[false])
  | .listArray => (17,[false])
  | .arrayList => (18,[false])

def idx (op : ByteOp) : UInt16 := first + op.abi.1
def consumes : ByteOp → Bool
  | .push | .set | .copy | .append | .pushChar => true
  | _ => false

def scalar : ByteOp → Bool
  | .get | .equal | .charOfNat | .length | .valid => true
  | _ => false
end ByteOp
end Sinter.Perceus
