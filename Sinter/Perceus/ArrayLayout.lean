-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObjectHeader

namespace Sinter.Perceus

/-- Arrays have dynamic scan counts. Their header uses neither static count byte.
    Only the first size slots own references, even when capacity is larger. -/
def arrayObjTag : UInt16 := 0xFFFD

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
