-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObjectHeader

namespace Sinter.Perceus

/-- Arrays have dynamic scan counts. Their header uses neither static count byte.
    Only the first size slots own references, even when capacity is larger. -/
def arrayObjTag : UInt16 := 0xFFFD

/-- Raw slabs use logical size and capacity. The high byte records the
    stride in words. The scan byte is always zero, including during CoW. -/
def rawArrayObjTag : UInt16 := 0xfff8

def rawArrayHeader (stride : Nat) : UInt64 :=
  packSplitObjHdr 1 rawArrayObjTag 0 stride.toUInt8

/-- Operations carry the statically selected stride. A read returns one
    scalar, so projections do not create interior pointers or RC roots. -/
inductive FlatOp where
  | reserve | literal | replicate | push | set | swap
  | read (field : Nat) (fallback : Option UInt64)
  deriving DecidableEq, Repr, Inhabited

def FlatOp.consumes : FlatOp → Bool
  | .push | .set | .swap => true
  | _ => false

namespace ArrayLayout
def sizeOff : UInt32 := 8
def capOff : UInt32 := 16
def dataOff : UInt32 := 24
def freeHead : UInt32 := 120
def alloc : UInt16 := 7
def prepare : UInt16 := 8
def push : UInt16 := 9
def set : UInt16 := 10
def swap : UInt16 := 11
def replicate : UInt16 := 12
def get : UInt16 := 13
end ArrayLayout
end Sinter.Perceus
