-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ByteLayout

/-! The freestanding process has only domain zero. Instrumented images
use otherwise idle control rows, below the immutable object table. -/
set_option autoImplicit false
namespace Sinter.Runtime.Flight

def base : UInt32 := 256
def magic : UInt64 := 0x315246544e4953 -- SINTFR1, little endian
def seconds : UInt32 := base + 8
def nanos : UInt32 := base + 16

inductive Event where
  | queuePeak | reuseHits | reuseMisses | cowInPlace | cowClones | cowWords
  | growths | growthWords | pap | applyN | add | mul | div | mod
  | immortalClones | immortalWords | reuseMismatch | allocatorCount | reuseImmutable
  deriving DecidableEq, Repr

def Event.offset (e : Event) : UInt32 := base + 24 + 8 * e.ctorIdx.toUInt32

/-- One row for each stride (2^4 through 2^12), one for buffers and
one for simultaneous heap totals. Each row is eight machine words. -/
def rows : UInt32 := base + 192
def row (i : Nat) : UInt32 := rows + 64 * i.toUInt32
def total : UInt32 := row 10
def frameSize : Nat := (row 11 - base).toNat

inductive Field where
  | liveBytes | liveCells | peakBytes | peakCells | allocatedBytes | allocatedCells | freedCells | freedBytes
  deriving DecidableEq, Repr

def Field.offset (f : Field) : UInt32 := 8 * f.ctorIdx.toUInt32

/-- Optional SSA procedures follow the process port. -/
def allocIdx : UInt16 := Perceus.ByteOp.prepare + 2
def freeIdx : UInt16 := allocIdx + 1
def queueIdx : UInt16 := allocIdx + 2

end Sinter.Runtime.Flight
