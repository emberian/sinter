/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.Slab
import Sinter.Backend.CodeBuf

/-!
# Zero-C Host `EM_X86_64` ELF64 Shared-Object Writer (`Sinter.Object.Elf64Host`)

Writes standalone host Linux x86-64 `ET_DYN` shared libraries (`.so`) loadable directly by
`dlopen` / `dlsym` (`ld-linux-x86-64.so.2`) with:
- **Zero `DT_NEEDED` entries** (`ldd` reports `statically linked` — zero `libc`, zero
  `libleanshared`, zero `mimalloc` imports).
- Three page-aligned (`0x1000`) `PT_LOAD` segments (`PF_R` headers/symbol tables, `PF_R | PF_X`
  machine code, and `PF_R | PF_W` `.dynamic` table for glibc in-place `l_addr` relocation),
  plus `PT_DYNAMIC` and non-executable `PT_GNU_STACK`.
- Headers, symbol records and strings are written into contiguous buffers.
-/

set_option autoImplicit false

namespace Sinter.Object.Elf64Host

/-- An exported C-ABI function symbol in the emitted `.so`: `(name, codeOffset, codeByteSize)`. -/
structure ElfExport where
  name    : String
  codeOff : Nat
  size    : Nat
  deriving DecidableEq, Repr, Inhabited

open Sinter.Backend

@[inline] def alignUp (align n : Nat) : Nat :=
  let rem := n % align
  if rem == 0 then n else n + (align - rem)

def phdr (b : CodeBuf) (kind flags : UInt32) (off addr file mem align : UInt64) :=
  b.pushU32LE kind |>.pushU32LE flags |>.pushU64LE off |>.pushU64LE addr |>.pushU64LE addr
    |>.pushU64LE file |>.pushU64LE mem |>.pushU64LE align

-- Byte projections used by the standalone startup stub and trace format.
def u16Bytes (v : UInt16) := ((CodeBuf.empty 2).pushU16LE v).bytes.data.toList
def u32Bytes (v : UInt32) := ((CodeBuf.empty 4).pushU32LE v).bytes.data.toList
def u64Bytes (v : UInt64) := ((CodeBuf.empty 8).pushU64LE v).bytes.data.toList
def phdrBytes (kind flags : UInt32) (off addr file mem align : UInt64) :=
  (phdr (CodeBuf.empty 56) kind flags off addr file mem align).bytes.data.toList

def soHeader (capacity : Nat) (entry : UInt64) :=
  -- e_ident, ET_DYN, EM_X86_64, EV_CURRENT
  let b := (CodeBuf.empty capacity).put ⟨#[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 62, 0, 1, 0, 0, 0]⟩
  -- Program headers start at 64. Five 56-byte entries, no section table.
  (b.pushU64LE entry).put ⟨#[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 64, 0, 56, 0, 5, 0, 0, 0, 0, 0, 0, 0]⟩

def buildEhdrList (entry : UInt64) := (soHeader 64 entry).bytes.data.toList

-- Normalize the entry-dependent header once. Repeated field reads can
-- then reduce on the explicit prefix without unfolding the buffer.
theorem header_bytes (e : UInt64) : buildEhdrList e =
    [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 62, 0, 1, 0, 0, 0,
     e.toUInt32.toUInt8, (e.toUInt32 >>> 8).toUInt8, (e.toUInt32 >>> 16).toUInt8, (e.toUInt32 >>> 24).toUInt8,
     (e >>> 32).toUInt32.toUInt8, ((e >>> 32).toUInt32 >>> 8).toUInt8,
     ((e >>> 32).toUInt32 >>> 16).toUInt8, ((e >>> 32).toUInt32 >>> 24).toUInt8,
     64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 64, 0, 56, 0, 5, 0, 0, 0, 0, 0, 0, 0] := by
  simp only [buildEhdrList, soHeader, CodeBuf.pushU64LE, CodeBuf.pushU32LE,
    CodeBuf.push4, CodeBuf.put, CodeBuf.empty, ByteArray.toList_data_append,
    ByteArray.data_push, Array.toList_push]
  rfl

def dynamic (symOff strOff strSize : Nat) :=
  (CodeBuf.empty 96).pushU64LE 4 |>.pushU64LE 352
    |>.pushU64LE 5 |>.pushU64LE strOff.toUInt64
    |>.pushU64LE 6 |>.pushU64LE symOff.toUInt64
    |>.pushU64LE 10 |>.pushU64LE strSize.toUInt64
    |>.pushU64LE 11 |>.pushU64LE 24 |>.pushU64LE 0 |>.pushU64LE 0

/-- The hash table has one bucket and one link for each exported symbol.
Each name is encoded once. Its byte offset is known when writing dynsym. -/
def tables (exports : List ElfExport) (n textOff symOff : Nat) : ByteArray := Id.run do
  let mut b := (CodeBuf.empty (textOff - 352)).pushU32LE 1 |>.pushU32LE (n+1).toUInt32
    |>.pushU32LE (if n == 0 then 0 else 1) |>.pushU32LE 0
  for i in [:n] do
    b := b.pushU32LE (if i+1 < n then (i+2).toUInt32 else 0)
  b := (b.padTo (symOff - 352)).zeros 24
  let mut strings := (CodeBuf.empty (16 * n + 1)).push8 0
  for ex in exports do
    b := b.pushU32LE strings.size.toUInt32 |>.push2 0x12 0 |>.pushU16LE 1
      |>.pushU64LE (textOff + ex.codeOff).toUInt64 |>.pushU64LE ex.size.toUInt64
    strings := (strings.put ex.name.toUTF8).push8 0
  return (b.put strings.bytes).bytes

def segments (roEnd textOff textSize dynOff : Nat) :=
  let t := textOff.toUInt64
  let d := dynOff.toUInt64
  let sz := textSize.toUInt64
  let b := phdr (CodeBuf.empty 288) 1 4 0 0 roEnd.toUInt64 roEnd.toUInt64 4096
  let b := phdr b 1 5 t t sz sz 4096
  let b := phdr b 1 6 d d 96 96 4096
  let b := phdr b 2 6 d d 96 96 8
  (phdr b 0x6474e551 6 0 0 0 0 16).pushU64LE 0

/-- Read-only metadata, executable text and writable dynamic entries
occupy distinct pages. No external dependency entries are emitted. -/
def writeHostElf64So (exports : List ElfExport) (codeBytes : ByteArray)
    (rodata : ByteArray := ByteArray.empty) : ByteArray :=
  let code := if codeBytes.size == 0 then ((CodeBuf.empty 1).push8 0xC3).bytes else codeBytes
  let n := exports.length
  let strSize := exports.foldl (fun k e => k + e.name.utf8ByteSize + 1) 1
  let symOff := alignUp 8 (352 + 16 + 4 * n)
  let strOff := symOff + 24 * (n+1)
  let roOff := alignUp 16 (strOff + strSize)
  let roEnd := roOff + rodata.size
  let textOff := alignUp 4096 roEnd
  let dynOff := alignUp 4096 (textOff + code.size)
  let entry := textOff + (exports.head?.map (·.codeOff)).getD 0
  let b := soHeader (dynOff + 96) entry.toUInt64
  let b := b.put (segments roEnd textOff code.size dynOff).bytes
  let b := (b.put (tables exports n textOff symOff)).zeros (roOff - (strOff + strSize))
  let b := (b.put rodata).zeros (textOff - roEnd)
  let b := (b.put code).zeros (dynOff - (textOff + code.size))
  (b.put (dynamic symOff strOff strSize).bytes).bytes

/-- Byte-reader view `Nat → BitVec 8` over `ByteArray` using structural `List.drop` head read. -/
def rdByteList (bs : List UInt8) (i : Nat) : BitVec 8 :=
  match bs.drop i with
  | b :: _ => b.toBitVec
  | []     => 0#8

def rdByte (img : ByteArray) (i : Nat) : BitVec 8 :=
  rdByteList img.data.toList i

/-- Read the requested byte directly during native certificate replay.
    An out-of-range read has exactly the list model's zero result. -/
def rdByteDirect (img : ByteArray) (i : Nat) : BitVec 8 :=
  if h : i < img.size then img[i].toBitVec else 0#8

@[csimp] theorem rdByte_direct : @rdByte = @rdByteDirect := by
  -- Avoid the choice-dependent generic optional-index lemmas in a compiler rewrite.
  funext img i
  have aux (bs : List UInt8) (n : Nat) :
      rdByteList bs n = if h : n < bs.length then bs[n].toBitVec else 0#8 := by
    induction bs generalizing n with
    | nil =>
      cases n <;> rfl
    | cons b bs ih =>
      cases n with
      | zero => rfl
      | succ n =>
        change rdByteList bs n = _
        rw [ih]
        split
        · rename_i h
          rw [dite_eq_left (show n + 1 < (b :: bs).length from Nat.succ_lt_succ h)]
          rfl
        · rename_i h
          rw [dite_eq_right (show ¬n + 1 < (b :: bs).length from fun hs => h (Nat.lt_of_succ_lt_succ hs))]
  exact aux img.data.toList i

-- ELF virtual reads near the dynamic table would each traverse >8 KiB
-- of padding. Share prefixes in 256-byte chunks during kernel reduction.
private def fastRead : Nat → List UInt8 → Nat → BitVec 8
  | 0, bs, i => rdByteList bs i
  | k+1, bs, i => if i < 256 then rdByteList bs i else fastRead k (bs.drop 256) (i - 256)

private theorem fastRead_ok (k : Nat) (bs : List UInt8) (i : Nat) :
    fastRead k bs i = rdByteList bs i := by
  induction k generalizing bs i with
  | zero => rfl
  | succ k ih =>
    rw [fastRead]
    split
    · rfl
    · rw [ih,rdByteList, List.drop_drop, Nat.add_sub_of_le (by omega : 256 ≤ i)]
      rfl

def fastByte (b : ByteArray) (i : Nat) := fastRead 64 b.data.toList i

theorem rdFast : rdByte = fastByte := by funext b i; exact (fastRead_ok _ _ _).symm

/-- Read only the fields required by the standalone checks. The ISA proofs
    identify these little-endian fields with the Linux model's projections. -/
def field (rd : Nat → BitVec 8) (off : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (rd off).toNat + 256 * field rd (off + 1) n

def hasMagic (rd : Nat → BitVec 8) :=
  rd 0 == 0x7f && rd 1 == 0x45 && rd 2 == 0x4c && rd 3 == 0x46

/-- Audit checker verifying an ELF64 image is a standalone `EM_X86_64` `ET_DYN` shared object
    with ZERO `DT_NEEDED` (`tag == 1`) runtime dependencies (`0` `libc`/`libleanshared`/`mimalloc`). -/
def checkStandaloneHostElf64 (img : ByteArray) : Bool :=
  let rd := rdByteDirect img
  if !hasMagic rd then false else
  let count := field rd 56 2
  if !(field rd 16 2 == 3 && field rd 18 2 == 62 && field rd 54 2 == 56 && count > 0) then false else
  let offsets := (List.range count).map fun i => field rd 32 8 + 56 * i
  match offsets.find? (fun off => field rd off 4 == 2) with
  | none => false
  | some ph =>
    let n := field rd (ph + 32) 8 / 16
    let start := field rd (ph + 8) 8
    let tags := (List.range n).map fun i => field rd (start + 16 * i) 8
    let active := tags.takeWhile (· != 0)
    active.contains 4 && active.contains 5 && active.contains 6 && !active.contains 1

end Sinter.Object.Elf64Host
