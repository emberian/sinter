/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.CodeBuf
import Trjitt.AxiomGate
import Trjitt.ByteBounds
import ZellicX86.Spec.Elf
import ZellicX86.Spec.ExecCode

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

open ZellicX86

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

private def phdr (b : CodeBuf) (kind flags : UInt32) (off addr file mem align : UInt64) :=
  b.pushU32LE kind |>.pushU32LE flags |>.pushU64LE off |>.pushU64LE addr |>.pushU64LE addr
    |>.pushU64LE file |>.pushU64LE mem |>.pushU64LE align

-- Byte projections used by the standalone startup stub and trace format.
def u16Bytes (v : UInt16) := ((CodeBuf.empty 2).pushU16LE v).bytes.data.toList
def u32Bytes (v : UInt32) := ((CodeBuf.empty 4).pushU32LE v).bytes.data.toList
def u64Bytes (v : UInt64) := ((CodeBuf.empty 8).pushU64LE v).bytes.data.toList
def phdrBytes (kind flags : UInt32) (off addr file mem align : UInt64) :=
  (phdr (CodeBuf.empty 56) kind flags off addr file mem align).bytes.data.toList

private def header (capacity : Nat) (entry : UInt64) :=
  -- e_ident, ET_DYN, EM_X86_64, EV_CURRENT
  let b := (CodeBuf.empty capacity).put ⟨#[0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 62, 0, 1, 0, 0, 0]⟩
  -- Program headers start at 64. Five 56-byte entries, no section table.
  (b.pushU64LE entry).put ⟨#[64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 64, 0, 56, 0, 5, 0, 0, 0, 0, 0, 0, 0]⟩

private def buildEhdrList (entry : UInt64) := (header 64 entry).bytes.data.toList

-- Normalize the entry-dependent header once. Repeated field reads can
-- then reduce on the explicit prefix without unfolding the buffer.
private theorem header_bytes (e : UInt64) : buildEhdrList e =
    [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 62, 0, 1, 0, 0, 0,
     e.toUInt32.toUInt8, (e.toUInt32 >>> 8).toUInt8, (e.toUInt32 >>> 16).toUInt8, (e.toUInt32 >>> 24).toUInt8,
     (e >>> 32).toUInt32.toUInt8, ((e >>> 32).toUInt32 >>> 8).toUInt8,
     ((e >>> 32).toUInt32 >>> 16).toUInt8, ((e >>> 32).toUInt32 >>> 24).toUInt8,
     64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
     0, 0, 0, 0, 64, 0, 56, 0, 5, 0, 0, 0, 0, 0, 0, 0] := by
  simp only [buildEhdrList, header, CodeBuf.pushU64LE, CodeBuf.pushU32LE,
    CodeBuf.push4, CodeBuf.put, CodeBuf.empty, ByteArray.toList_data_append,
    ByteArray.data_push, Array.toList_push]
  rfl

private def dynamic (symOff strOff strSize : Nat) :=
  (CodeBuf.empty 96).pushU64LE 4 |>.pushU64LE 352
    |>.pushU64LE 5 |>.pushU64LE strOff.toUInt64
    |>.pushU64LE 6 |>.pushU64LE symOff.toUInt64
    |>.pushU64LE 10 |>.pushU64LE strSize.toUInt64
    |>.pushU64LE 11 |>.pushU64LE 24 |>.pushU64LE 0 |>.pushU64LE 0

/-- The hash table has one bucket and one link for each exported symbol.
Each name is encoded once. Its byte offset is known when writing dynsym. -/
private def tables (exports : List ElfExport) (n textOff symOff : Nat) : ByteArray := Id.run do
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

private def segments (roEnd textOff textSize dynOff : Nat) :=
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
  let b := header (dynOff + 96) entry.toUInt64
  let b := b.put (segments roEnd textOff code.size dynOff).bytes
  let b := (b.put (tables exports n textOff symOff)).zeros (roOff - (strOff + strSize))
  let b := (b.put rodata).zeros (textOff - roEnd)
  let b := (b.put code).zeros (dynOff - (textOff + code.size))
  (b.put (dynamic symOff strOff strSize).bytes).bytes

/-- Byte-reader view `Nat → ZellicX86.Byte` over `ByteArray` using structural `List.drop` head read. -/
def rdByteList (bs : List UInt8) (i : Nat) : ZellicX86.Byte :=
  match bs.drop i with
  | b :: _ => b.toBitVec
  | []     => 0#8

def rdByte (img : ByteArray) (i : Nat) : ZellicX86.Byte :=
  rdByteList img.data.toList i

/-- Read the requested byte directly during native certificate replay.
    An out-of-range read has exactly the list model's zero result. -/
def rdByteDirect (img : ByteArray) (i : Nat) : ZellicX86.Byte :=
  if h : i < img.size then img[i].toBitVec else 0#8

theorem rdByte_direct : @rdByte = @rdByteDirect := by
  funext img i
  have aux (bs : List UInt8) :
      rdByteList bs i = (bs[i]?.getD 0).toBitVec := by
    rw [← List.head?_drop]
    unfold rdByteList
    cases bs.drop i <;> rfl
  rw [rdByte, aux, Array.getElem?_toList]
  unfold rdByteDirect
  split
  · rename_i h
    rw [Array.getElem?_eq_getElem (show i < img.data.size from h)]
    rfl
  · rename_i h
    rw [Array.getElem?_eq_none (show img.data.size ≤ i from Nat.le_of_not_gt h)]
    rfl

#trjitt_verify_axioms rdByte_direct

/-- Audit checker verifying an ELF64 image is a standalone `EM_X86_64` `ET_DYN` shared object
    with ZERO `DT_NEEDED` (`tag == 1`) runtime dependencies (`0` `libc`/`libleanshared`/`mimalloc`). -/
def checkStandaloneHostElf64 (img : ByteArray) : Bool :=
  let rd := rdByteDirect img
  if !elfMagic rd then false else
  let h := ElfHeader.read rd
  if !(h.type == ET_DYN && h.machine == EM_X86_64 && h.phentsize == phdrSize && h.phnum > 0) then false else
  let phs := readPhdrs rd h.phoff h.phnum
  match phs.find? (·.type == PT_DYNAMIC) with
  | none => false
  | some dynPh =>
    let n := dynPh.filesz / 16
    let tags := (List.range n).map fun i => leNat rd (dynPh.offset + 16 * i) 8
    let activeTags := tags.takeWhile (· != DT_NULL)
    activeTags.contains DT_HASH &&
    activeTags.contains DT_STRTAB &&
    activeTags.contains DT_SYMTAB &&
    !activeTags.contains 1

/-! ## Universal Header Theorems (`\x7fELF`, `ET_DYN`, `EM_X86_64`) -/

private theorem ehdr_prefix_exists (exports : List ElfExport) (code rodata : ByteArray) :
    ∃ entryOff tail, (writeHostElf64So exports code rodata).data.toList =
      buildEhdrList entryOff ++ tail := by
  simp only [writeHostElf64So, CodeBuf.zeros, CodeBuf.put, ByteArray.toList_data_append,
    List.append_assoc]
  exact ⟨_, _, rfl⟩

/-- Universal theorem: `writeHostElf64So` always begins with `\x7fELF` (`ZellicX86.elfMagic = true`). -/
theorem writeHostElf64So_elfMagic (exports : List ElfExport) (code rodata : ByteArray) :
    elfMagic (rdByte (writeHostElf64So exports code rodata)) = true := by
  obtain ⟨entryOff, tail, hEq⟩ := ehdr_prefix_exists exports code rodata
  unfold rdByte
  rw [hEq, header_bytes]
  rfl

private theorem rdByteList_append_left (pre tail : List UInt8) (i : Nat) (h : i < pre.length) :
    rdByteList (pre ++ tail) i = rdByteList pre i := by
  unfold rdByteList
  rw [List.drop_append_of_le_length (Nat.le_of_lt h)]
  cases hdrop : pre.drop i with
  | nil =>
    have hlen := congrArg List.length hdrop
    rw [List.length_drop, List.length_nil] at hlen
    omega
  | cons b rest =>
    rfl

private theorem buildEhdrList_length (entryOff : UInt64) :
    (buildEhdrList entryOff).length = 64 := by rw [header_bytes]; rfl

private theorem leNat_congr (rd1 rd2 : Nat → ZellicX86.Byte) (off len : Nat)
    (h : ∀ i, i < off + len → rd1 i = rd2 i) :
    leNat rd1 off len = leNat rd2 off len := by
  induction len generalizing off with
  | zero => rfl
  | succ n ih =>
    unfold leNat
    rw [h off (by omega), ih (off + 1) (fun i hi => h i (by omega))]

set_option maxHeartbeats 2000000 in
private theorem header_fields (rd : Nat → ZellicX86.Byte) (entryOff : UInt64)
    (hrd : ∀ i, i < 64 → rd i = rdByteList (buildEhdrList entryOff) i) :
    let h := ElfHeader.read rd
    h.type = ET_DYN ∧ h.machine = EM_X86_64 ∧ h.phoff = 64 ∧ h.phentsize = 56 ∧ h.phnum = 5 := by
  have read (off len : Nat) (h : off + len ≤ 64) :
      leNat rd off len = leNat (rdByteList (buildEhdrList entryOff)) off len :=
    leNat_congr _ _ _ _ (fun i hi => hrd i (Nat.lt_of_lt_of_le hi h))
  change leNat rd 16 2 = ET_DYN ∧ leNat rd 18 2 = EM_X86_64 ∧
    leNat rd 32 8 = 64 ∧ leNat rd 54 2 = 56 ∧ leNat rd 56 2 = 5
  rw [read 16 2 (by decide), read 18 2 (by decide), read 32 8 (by decide),
      read 54 2 (by decide), read 56 2 (by decide), header_bytes]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Universal theorem: `writeHostElf64So` always writes `e_type = ET_DYN (3)` and `e_machine = EM_X86_64 (62)`. -/
theorem writeHostElf64So_type_machine (exports : List ElfExport) (code rodata : ByteArray) :
    let h := ElfHeader.read (rdByte (writeHostElf64So exports code rodata))
    h.type = ET_DYN ∧ h.machine = EM_X86_64 ∧ h.phoff = 64 ∧ h.phentsize = 56 ∧ h.phnum = 5 := by
  obtain ⟨entryOff, tail, hEq⟩ := ehdr_prefix_exists exports code rodata
  apply header_fields _ entryOff
  intro i hi
  unfold rdByte
  rw [hEq]
  exact rdByteList_append_left _ _ _ (by rw [buildEhdrList_length]; exact hi)

#trjitt_verify_axioms writeHostElf64So_elfMagic
#trjitt_verify_axioms writeHostElf64So_type_machine

/-! ## Concrete Two-Symbol `ZellicX86.dynSymbol`, `execSegments`, & `#tooth` Refusal Proofs -/

/-- Concrete two-symbol x86-64 shared object (`mach_add42` at `+0`, `mach_double` at `+8`). -/
def sampleHostSo : ByteArray :=
  let code := ByteArray.mk { toList := [0x48, 0x8D, 0x47, 0x2A, 0xC3, 0x90, 0x90, 0x90,
                                        0x48, 0x8D, 0x04, 0x3F, 0xC3] }
  writeHostElf64So
    [{ name := "mach_add42", codeOff := 0, size := 5 },
     { name := "mach_double", codeOff := 8, size := 5 }]
    code

/-- Mutated shared object (`#tooth`): injects a `DT_NEEDED` (`tag = 1`, e.g. `libc.so.6`) entry
    into `.dynamic` at offset `0x2000 = 8192`. -/
def sampleImpureDtNeededSo : ByteArray :=
  ByteArray.mk { toList := sampleHostSo.data.toList.set 8192 1 }

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
theorem sampleHostSo_standalone_valid :
    checkStandaloneHostElf64 sampleHostSo = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
theorem sampleHostSo_dynSymbol_roundtrip :
    ZellicX86.dynSymbol (rdByte sampleHostSo) [0x6d#8, 0x61#8, 0x63#8, 0x68#8, 0x5f#8, 0x61#8, 0x64#8, 0x64#8, 0x34#8, 0x32#8] = some 0x1000 ∧
    ZellicX86.dynSymbol (rdByte sampleHostSo) [0x6d#8, 0x61#8, 0x63#8, 0x68#8, 0x5f#8, 0x64#8, 0x6f#8, 0x75#8, 0x62#8, 0x6c#8, 0x65#8] = some 0x1008 := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
theorem sampleHostSo_execSegment_roundtrip :
    (let rd := rdByte sampleHostSo
     let h := ZellicX86.ElfHeader.read rd
     let segs := ZellicX86.execSegments rd (ZellicX86.readPhdrs rd h.phoff h.phnum)
     segs.length == 1 &&
     match segs.head? with
     | some (vaddr, bytes) => vaddr == 0x1000#64 && bytes.length == 13
     | none => false) = true := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
theorem tooth_dt_needed_libc_refused :
    checkStandaloneHostElf64 sampleImpureDtNeededSo = false := by decide +kernel

#trjitt_verify_axioms sampleHostSo_standalone_valid
#trjitt_verify_axioms sampleHostSo_dynSymbol_roundtrip
#trjitt_verify_axioms sampleHostSo_execSegment_roundtrip
#trjitt_verify_axioms tooth_dt_needed_libc_refused

end Sinter.Object.Elf64Host
