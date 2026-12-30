/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.SinterSsa

/-! Append-only machine code and fixed-width relocations. All offsets are
absolute byte offsets in the module. A relocation points at the first
byte of the field being replaced, including the opcode for AArch64. -/

set_option autoImplicit false
namespace Sinter.Backend
open Sinter.Ir

inductive Target where
  | func (index : Nat)
  | block (func index : Nat)
  deriving Inhabited

inductive Reloc where
  | rel32
  | table32 (base : Nat)
  | imm26 (opcode : UInt32)
  | imm19 (opcode : UInt32)
  deriving Inhabited

structure Fixup where
  offset : Nat
  target : Target
  kind : Reloc
  deriving Inhabited

structure CodeBuf where
  bytes : ByteArray
  fixups : Array Fixup := #[]
  obs : Array ObserveEntry := #[]
  deriving Inhabited

/-- A displacement is relative to the first byte of the table on both ISAs. -/
def relative32 (base dest : Nat) : Option Int :=
  let delta := (dest : Int) - base
  if -2147483648 ≤ delta && delta < 2147483648 then some delta else none

theorem relative32_sound {base dest : Nat} {d : Int}
    (h : relative32 base dest = some d) :
    -2147483648 ≤ d ∧ d < 2147483648 ∧ (base : Int) + d = dest := by
  simp only [relative32] at h
  split at h
  · rename_i fits
    simp only [Bool.and_eq_true, decide_eq_true_eq] at fits
    injection h
    omega
  · contradiction

#trjitt_verify_axioms relative32_sound

def tableDeltas (fn : SinterFunc) (offs : Array Nat) (base : Nat)
    (off n : UInt16) : Option (List Int) := do
  let ts ← fn.getTable off n
  ts.mapM fun t => do relative32 base (← offs[t.toNat]?)

namespace CodeBuf

/-- Read a 32-bit little-endian word from `bs` at byte offset `off` (`0` if OOB). -/
@[inline] def readU32LE (bs : ByteArray) (off : Nat) : UInt32 :=
  if h : off + 4 ≤ bs.size then
    (bs[off]'(by omega)).toUInt32 |||
    ((bs[off + 1]'(by omega)).toUInt32 <<< 8) |||
    ((bs[off + 2]'(by omega)).toUInt32 <<< 16) |||
    ((bs[off + 3]'(by omega)).toUInt32 <<< 24)
  else
    0

@[inline] def empty (capacity := 0) : CodeBuf :=
  { bytes := ByteArray.emptyWithCapacity capacity }

@[inline] def size (b : CodeBuf) := b.bytes.size

@[inline] def push8 (b : CodeBuf) (x : UInt8) : CodeBuf :=
  { b with bytes := b.bytes.push x }

@[inline] def push2 (b : CodeBuf) (x y : UInt8) : CodeBuf :=
  { b with bytes := (b.bytes.push x).push y }

@[inline] def push3 (b : CodeBuf) (x y z : UInt8) : CodeBuf :=
  { b with bytes := ((b.bytes.push x).push y).push z }

@[inline] def push4 (b : CodeBuf) (x y z t : UInt8) : CodeBuf :=
  { b with bytes := (((b.bytes.push x).push y).push z).push t }

@[inline] def pushU16LE (b : CodeBuf) (v : UInt16) : CodeBuf :=
  b.push2 v.toUInt8 (v >>> 8).toUInt8

@[inline] def pushU32LE (b : CodeBuf) (v : UInt32) : CodeBuf :=
  b.push4 v.toUInt8 (v >>> 8).toUInt8 (v >>> 16).toUInt8 (v >>> 24).toUInt8

@[inline] def pushU64LE (b : CodeBuf) (v : UInt64) : CodeBuf :=
  (b.pushU32LE v.toUInt32).pushU32LE (v >>> 32).toUInt32

@[inline] def put (b : CodeBuf) (data : ByteArray) : CodeBuf :=
  { b with bytes := b.bytes ++ data }

@[inline] def zeros (b : CodeBuf) (n : Nat) : CodeBuf :=
  b.put ⟨Array.replicate n 0⟩

@[inline] def padTo (b : CodeBuf) (n : Nat) : CodeBuf :=
  b.zeros (n - b.size)

@[inline] def patchU32LE (b : CodeBuf) (i : Nat) (v : UInt32) : CodeBuf :=
  { b with bytes := (((b.bytes.set! i v.toUInt8).set! (i+1) (v >>> 8).toUInt8).set!
    (i+2) (v >>> 16).toUInt8).set! (i+3) (v >>> 24).toUInt8 }

@[simp] theorem push_size (b : CodeBuf) (x : UInt8) :
    (b.push8 x).size = b.size + 1 := by simp [push8, size]

@[simp] theorem patchU32LE_size (b : CodeBuf) (i : Nat) (v : UInt32) :
    (b.patchU32LE i v).size = b.size := by simp [patchU32LE, size]

theorem patchU32LE_outside (b : CodeBuf) (i j : Nat) (v : UInt32)
    (h : j < i ∨ i + 4 ≤ j) :
    (b.patchU32LE i v).bytes[j]! = b.bytes[j]! := by
  simp (disch := omega) only [patchU32LE, ByteArray.getElem!_set!_ne]

theorem patchU32LE_at (b : CodeBuf) (i : Nat) (v : UInt32) (h : i + 4 ≤ b.size) :
    let a := (b.patchU32LE i v).bytes
    a[i]! = v.toUInt8 ∧ a[i+1]! = (v >>> 8).toUInt8 ∧
    a[i+2]! = (v >>> 16).toUInt8 ∧ a[i+3]! = (v >>> 24).toUInt8 := by
  unfold size at h
  simp (disch := (try simp only [ByteArray.size_set!]) <;> omega) only [patchU32LE,
    ByteArray.getElem!_set!]
  simp

#trjitt_verify_axioms push_size
#trjitt_verify_axioms patchU32LE_size
#trjitt_verify_axioms patchU32LE_outside
#trjitt_verify_axioms patchU32LE_at

/-- Consume the table separately so the loop never retains a second
reference to the growing image. Reject truncated or misaligned targets. -/
def resolve (b : CodeBuf) (entries : Array Nat) (blocks : Array (Array Nat)) :
    Option CodeBuf := do
  let ⟨bytes, fixes, obs⟩ := b
  let mut out : CodeBuf := { bytes, obs }
  for f in fixes.toList do
    guard (f.offset + 4 ≤ out.size)
    let dest ← match f.target with
      | .func i => entries[i]?
      | .block i j => do pure (← (← blocks[i]?)[j]?)
    let d : Int := (dest : Int) - f.offset
    let w ← match f.kind with
      | .table32 base => do
        guard (base ≤ f.offset && (f.offset - base) % 4 == 0)
        let delta ← relative32 base dest
        pure (Int32.ofInt delta).toUInt32
      | .rel32 => do
        guard (-2147483648 ≤ d - 4 ∧ d - 4 < 2147483648)
        pure (Int32.ofInt (d - 4)).toUInt32
      | .imm26 op => do
        guard (d % 4 = 0 ∧ -134217728 ≤ d ∧ d < 134217728)
        pure (op ||| ((Int32.ofInt (d / 4)).toUInt32 &&& 0x3ffffff))
      | .imm19 op => do
        guard (d % 4 = 0 ∧ -1048576 ≤ d ∧ d < 1048576)
        pure (op ||| (((Int32.ofInt (d / 4)).toUInt32 &&& 0x7ffff) <<< 5))
    out := out.patchU32LE f.offset w
  return out

end CodeBuf

/-- A sized encoder for a single instruction or local sequence. Composition
threads the destination through the writers. The erased law lets the ISA
proofs inspect a slice without materializing that slice during emission. -/
structure Encoding where
  length : Nat
  write : CodeBuf → CodeBuf
  writes : ∀ b, (write b).bytes.data.toList =
    b.bytes.data.toList ++ (write (CodeBuf.empty 0)).bytes.data.toList
  sized : (write (CodeBuf.empty 0)).size = length

namespace Encoding

@[inline] def emit (e : Encoding) (b : CodeBuf) : CodeBuf :=
  e.write b

theorem emit_eq_write : emit = write := rfl

#trjitt_verify_axioms emit_eq_write

def view (e : Encoding) := (e.write (CodeBuf.empty 0)).bytes.data.toList

theorem view_length (e : Encoding) : e.view.length = e.length := by
  rw [view, Array.length_toList]
  exact e.sized

private theorem nil_writes (b : CodeBuf) :
    b.bytes.data.toList = b.bytes.data.toList ++ (CodeBuf.empty 0).bytes.data.toList := by
  simp [CodeBuf.empty]

@[inline] def nil : Encoding := ⟨0, id, nil_writes, rfl⟩

private theorem one_writes (x : UInt8) (b : CodeBuf) :
    (b.push8 x).bytes.data.toList =
      b.bytes.data.toList ++ ((CodeBuf.empty 0).push8 x).bytes.data.toList := by
  simp [CodeBuf.push8, CodeBuf.empty]

@[inline] def one (x : UInt8) : Encoding :=
  ⟨1, (·.push8 x), one_writes x, rfl⟩

private theorem two_writes (x y : UInt8) (b : CodeBuf) :
    (b.push2 x y).bytes.data.toList =
      b.bytes.data.toList ++ ((CodeBuf.empty 0).push2 x y).bytes.data.toList := by
  simp [CodeBuf.push2, CodeBuf.empty, List.append_assoc]

@[inline] def two (x y : UInt8) : Encoding :=
  ⟨2, (·.push2 x y), two_writes x y, rfl⟩

private theorem three_writes (x y z : UInt8) (b : CodeBuf) :
    (b.push3 x y z).bytes.data.toList =
      b.bytes.data.toList ++ ((CodeBuf.empty 0).push3 x y z).bytes.data.toList := by
  simp [CodeBuf.push3, CodeBuf.empty, List.append_assoc]

@[inline] def three (x y z : UInt8) : Encoding :=
  ⟨3, (·.push3 x y z), three_writes x y z, rfl⟩

private theorem four_writes (x y z t : UInt8) (b : CodeBuf) :
    (b.push4 x y z t).bytes.data.toList =
      b.bytes.data.toList ++ ((CodeBuf.empty 0).push4 x y z t).bytes.data.toList := by
  simp [CodeBuf.push4, CodeBuf.empty, List.append_assoc]

@[inline] def four (x y z t : UInt8) : Encoding :=
  ⟨4, (·.push4 x y z t), four_writes x y z t, rfl⟩

@[inline] def word (v : UInt32) : Encoding :=
  ⟨4, (·.pushU32LE v), four_writes v.toUInt8 (v >>> 8).toUInt8 (v >>> 16).toUInt8
    (v >>> 24).toUInt8, rfl⟩

@[inline] def fix (target : Target) (kind : Reloc) : Encoding :=
  ⟨4, fun b =>
    let fixes := b.fixups.push ⟨b.size, target, kind⟩
    CodeBuf.pushU32LE { b with fixups := fixes } 0,
    four_writes 0 0 0 0, rfl⟩

private theorem append_writes (a b : Encoding) (d : CodeBuf) :
    (b.write (a.write d)).bytes.data.toList =
      d.bytes.data.toList ++ (b.write (a.write (CodeBuf.empty 0))).bytes.data.toList := by
  rw [b.writes, a.writes, b.writes (a.write _), List.append_assoc]

private theorem append_sized (a b : Encoding) :
    (b.write (a.write (CodeBuf.empty 0))).size = a.length + b.length := by
  change (b.write (a.write _)).bytes.data.toList.length = _
  rw [b.writes, List.length_append]
  change a.view.length + b.view.length = _
  rw [view_length, view_length]

@[inline] def append (a b : Encoding) : Encoding :=
  ⟨a.length + b.length, fun dst => b.write (a.write dst), append_writes a b, append_sized a b⟩

instance : Append Encoding := ⟨append⟩
@[inline] def isEmpty (e : Encoding) := e.length == 0

@[simp] theorem view_nil : nil.view = [] := rfl
@[simp] theorem view_append (a b : Encoding) : (a ++ b).view = a.view ++ b.view :=
  b.writes (a.write (CodeBuf.empty 0))

@[inline] def _root_.List.encode {α : Type} (xs : List α) (f : α → Encoding) : Encoding :=
  xs.foldr (fun x acc => f x ++ acc) nil

@[simp] theorem view_encode {α : Type} (xs : List α) (f : α → Encoding) :
    (xs.encode f).view = xs.flatMap (fun x => (f x).view) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (f x ++ xs.encode f).view = _
    rw [view_append, ih, List.flatMap_cons]

#trjitt_verify_axioms view_length
#trjitt_verify_axioms view_append
#trjitt_verify_axioms view_encode
/-- A forward table entry uses the table PC, independent of the address of
    its own displacement. Replay always supplies the complete offset map. -/
def table (fn : SinterFunc) (offs : Array Nat) (pc : Nat) (off n : UInt16)
    (emitFor : Option Nat) : Option Encoding := do
  match emitFor with
  | some fi =>
    let ts ← fn.getTable off n
    return ts.encode fun t => fix (.block fi t.toNat) (.table32 pc)
  | none =>
    let ds ← tableDeltas fn offs pc off n
    return ds.encode fun d => word (Int32.ofInt d).toUInt32

end Encoding

/-- Append an `Encoding` in $O(|e|)$ cons steps without quadratic `ByteArray.push`
    reallocation during pure-kernel `decide +kernel` reduction. -/
@[inline] def CodeBuf.appendChunk (e : Encoding) (cursor : Nat)
    (revChunks : List (List UInt8)) (fixes : Array Fixup) :
    Nat × List (List UInt8) × Array Fixup :=
  let sub := e.write (CodeBuf.empty 0)
  let fixes' := sub.fixups.toList.foldl
    (fun acc f => acc.push { f with offset := cursor + f.offset }) fixes
  (cursor + e.length, sub.bytes.data.toList :: revChunks, fixes')

end Sinter.Backend
