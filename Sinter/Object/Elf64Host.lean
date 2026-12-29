/- SPDX-License-Identifier: AGPL-3.0-only -/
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
- Linear-time `List UInt8` construction (Tomar `2611.00373` kernel-WHNF friendly, zero quadratic
  `ByteArray.push` chains) with proved universal `ZellicX86.elfMagic`, `ZellicX86.ElfHeader.read`,
  `ZellicX86.dynSymbol`, `ZellicX86.execSegments`, and `#tooth` `DT_NEEDED` refusal theorems.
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

@[inline] def u16Bytes (v : UInt16) : List UInt8 :=
  [(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8]

@[inline] def u32Bytes (v : UInt32) : List UInt8 :=
  [(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8,
   ((v >>> 16) &&& 0xFF).toUInt8, ((v >>> 24) &&& 0xFF).toUInt8]

@[inline] def u64Bytes (v : UInt64) : List UInt8 :=
  u32Bytes v.toUInt32 ++ u32Bytes (v >>> 32).toUInt32

@[inline] def alignUp (align n : Nat) : Nat :=
  let rem := n % align
  if rem == 0 then n else n + (align - rem)

/-- 56-byte `Elf64_Phdr` as a `List UInt8`. -/
def phdrBytes (ptype pflags : UInt32) (poff pvaddr pfilesz pmemsz palign : UInt64) : List UInt8 :=
  u32Bytes ptype ++ u32Bytes pflags ++
  u64Bytes poff ++ u64Bytes pvaddr ++ u64Bytes pvaddr ++
  u64Bytes pfilesz ++ u64Bytes pmemsz ++ u64Bytes palign

/-- Build `.dynstr` and return `(dynstrBytes, listOfNameOffsets)`. -/
def buildDynstr (exports : List ElfExport) : List UInt8 × List UInt32 :=
  exports.foldl (init := ([0], [])) fun (buf, offs) ex =>
    let nameOff := buf.length.toUInt32
    let utf8 := ex.name.toUTF8.data.toList
    (buf ++ utf8 ++ [0], offs ++ [nameOff])

/-- Build `.dynsym` (`24 B` null entry + `24 B` `STB_GLOBAL | STT_FUNC` entry per export). -/
def buildDynsym (textVaddr : Nat) (exports : List ElfExport) (nameOffs : List UInt32) : List UInt8 :=
  let sym0 := List.replicate 24 (0 : UInt8)
  (exports.zip nameOffs).foldl (init := sym0) fun buf (ex, nmOff) =>
    buf ++ u32Bytes nmOff ++ [0x12, 0] ++ u16Bytes 1 ++
    u64Bytes (textVaddr + ex.codeOff).toUInt64 ++ u64Bytes ex.size.toUInt64

/-- Build 1-bucket SysV `.hash` table (`nbucket = 1`, `nchain = 1 + n`). -/
def buildSysvHash (numExports : Nat) : List UInt8 :=
  let nchain := numExports + 1
  let head := u32Bytes 1 ++ u32Bytes nchain.toUInt32 ++
              u32Bytes (if numExports == 0 then 0 else 1) ++ u32Bytes 0
  (List.range numExports).foldl (init := head) fun acc i =>
    let nextIdx := if i + 1 < numExports then (i + 2).toUInt32 else 0
    acc ++ u32Bytes nextIdx

/-- Build 96-byte `.dynamic` table with ZERO `DT_NEEDED` tags (`DT_NEEDED = 1` absent). -/
def buildDynamic (hashOff strOff symOff strSize : Nat) : List UInt8 :=
  u64Bytes 4  ++ u64Bytes hashOff.toUInt64 ++
  u64Bytes 5  ++ u64Bytes strOff.toUInt64 ++
  u64Bytes 6  ++ u64Bytes symOff.toUInt64 ++
  u64Bytes 10 ++ u64Bytes strSize.toUInt64 ++
  u64Bytes 11 ++ u64Bytes 24 ++
  u64Bytes 0  ++ u64Bytes 0

/-- Build 64-byte `Elf64_Ehdr` separately so universal header theorems never unfold segment padding. -/
def buildEhdrList (entryOff : UInt64) : List UInt8 :=
  [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   3, 0, 62, 0, 1, 0, 0, 0] ++
  u64Bytes entryOff ++
  [64, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 64, 0, 56, 0, 5, 0,
   0, 0, 0, 0, 0, 0]

/-- Emit the exact `List UInt8` image of a standalone Linux x86-64 `ET_DYN` `.so` (`EM_X86_64 = 62`). -/
def buildHostElf64SoList (exports : List ElfExport) (codeList roList : List UInt8) : List UInt8 :=
  let code := if codeList.isEmpty then [0xC3] else codeList
  let (dynstr, nameOffs) := buildDynstr exports
  let hashBytes := buildSysvHash exports.length
  let hashOff := 352 -- 64 (Ehdr) + 5 * 56 (Phdrs = 280) = 344 -> aligned to 352
  let symOff  := alignUp 8 (hashOff + hashBytes.length)
  let symSize := 24 * (exports.length + 1)
  let strOff  := symOff + symSize
  let roOff   := alignUp 16 (strOff + dynstr.length)
  let roEnd   := roOff + roList.length
  let textOff := alignUp 4096 roEnd
  let dynsym  := buildDynsym textOff exports nameOffs
  let dynOff  := alignUp 4096 (textOff + code.length)
  let dynSec  := buildDynamic hashOff strOff symOff dynstr.length
  let entryOff := match exports with | e0 :: _ => textOff + e0.codeOff | [] => textOff
  let ehdr := buildEhdrList entryOff.toUInt64
  let phdrs : List UInt8 :=
    phdrBytes 1 4 0 0 roEnd.toUInt64 roEnd.toUInt64 4096 ++
    phdrBytes 1 5 textOff.toUInt64 textOff.toUInt64 code.length.toUInt64 code.length.toUInt64 4096 ++
    phdrBytes 1 6 dynOff.toUInt64 dynOff.toUInt64 dynSec.length.toUInt64 dynSec.length.toUInt64 4096 ++
    phdrBytes 2 6 dynOff.toUInt64 dynOff.toUInt64 dynSec.length.toUInt64 dynSec.length.toUInt64 8 ++
    phdrBytes 0x6474e551 6 0 0 0 0 16
  let preHash := ehdr ++ phdrs
  let pad1 := List.replicate (hashOff - preHash.length) 0
  let cur1 := hashOff + hashBytes.length
  let pad2 := List.replicate (symOff - cur1) 0
  let cur2 := symOff + dynsym.length
  let pad3 := List.replicate (strOff - cur2) 0
  let cur3 := strOff + dynstr.length
  let pad4 := List.replicate (roOff - cur3) 0
  let cur4 := roOff + roList.length
  let pad5 := List.replicate (textOff - cur4) 0
  let cur5 := textOff + code.length
  let pad6 := List.replicate (dynOff - cur5) 0
  ehdr ++ (phdrs ++ pad1 ++ hashBytes ++ pad2 ++ dynsym ++ pad3 ++ dynstr ++
           pad4 ++ roList ++ pad5 ++ code ++ pad6 ++ dynSec)

/-- Emit a complete standalone Linux x86-64 `ET_DYN` `.so` binary (`EM_X86_64 = 62`). -/
def writeHostElf64So (exports : List ElfExport) (codeBytes : ByteArray)
    (rodata : ByteArray := ByteArray.empty) : ByteArray :=
  ByteArray.mk { toList := buildHostElf64SoList exports codeBytes.data.toList rodata.data.toList }

/-- Byte-reader view `Nat → ZellicX86.Byte` over `ByteArray` using structural `List.drop` head read. -/
def rdByteList (bs : List UInt8) (i : Nat) : ZellicX86.Byte :=
  match bs.drop i with
  | b :: _ => b.toBitVec
  | []     => 0#8

def rdByte (img : ByteArray) (i : Nat) : ZellicX86.Byte :=
  rdByteList img.data.toList i

/-- Read the requested byte directly during native certificate replay.
    An out-of-range read has exactly the list model's zero result. -/
private def rdByteDirect (img : ByteArray) (i : Nat) : ZellicX86.Byte :=
  if h : i < img.size then img[i].toBitVec else 0#8

@[csimp] private theorem rdByte_direct : @rdByte = @rdByteDirect := by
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
  let rd := rdByte img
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
  unfold writeHostElf64So buildHostElf64SoList
  exact ⟨_, _, rfl⟩

/-- Universal theorem: `writeHostElf64So` always begins with `\x7fELF` (`ZellicX86.elfMagic = true`). -/
theorem writeHostElf64So_elfMagic (exports : List ElfExport) (code rodata : ByteArray) :
    elfMagic (rdByte (writeHostElf64So exports code rodata)) = true := by
  obtain ⟨entryOff, tail, hEq⟩ := ehdr_prefix_exists exports code rodata
  unfold rdByte
  rw [hEq]
  unfold buildEhdrList
  simp only [List.cons_append]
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
    (buildEhdrList entryOff).length = 64 := rfl

private theorem leNat_congr (rd1 rd2 : Nat → ZellicX86.Byte) (off len : Nat)
    (h : ∀ i, i < off + len → rd1 i = rd2 i) :
    leNat rd1 off len = leNat rd2 off len := by
  induction len generalizing off with
  | zero => rfl
  | succ n ih =>
    unfold leNat
    rw [h off (by omega), ih (off + 1) (fun i hi => h i (by omega))]

set_option maxHeartbeats 2000000 in
/-- Universal theorem: `writeHostElf64So` always writes `e_type = ET_DYN (3)` and `e_machine = EM_X86_64 (62)`. -/
theorem writeHostElf64So_type_machine (exports : List ElfExport) (code rodata : ByteArray) :
    let h := ElfHeader.read (rdByte (writeHostElf64So exports code rodata))
    h.type = ET_DYN ∧ h.machine = EM_X86_64 ∧ h.phoff = 64 ∧ h.phentsize = 56 ∧ h.phnum = 5 := by
  obtain ⟨entryOff, tail, hEq⟩ := ehdr_prefix_exists exports code rodata
  have hrd : ∀ i, i < 64 →
      rdByte (writeHostElf64So exports code rodata) i = rdByteList (buildEhdrList entryOff) i := by
    intro i hi
    unfold rdByte
    rw [hEq]
    exact rdByteList_append_left (buildEhdrList entryOff) tail i (by rw [buildEhdrList_length]; exact hi)
  have h16 : leNat (rdByte (writeHostElf64So exports code rodata)) 16 2 = ET_DYN :=
    (leNat_congr _ (rdByteList (buildEhdrList entryOff)) 16 2 (fun i hi => hrd i (by omega))).trans rfl
  have h18 : leNat (rdByte (writeHostElf64So exports code rodata)) 18 2 = EM_X86_64 :=
    (leNat_congr _ (rdByteList (buildEhdrList entryOff)) 18 2 (fun i hi => hrd i (by omega))).trans rfl
  have h32 : leNat (rdByte (writeHostElf64So exports code rodata)) 32 8 = 64 :=
    (leNat_congr _ (rdByteList (buildEhdrList entryOff)) 32 8 (fun i hi => hrd i (by omega))).trans rfl
  have h54 : leNat (rdByte (writeHostElf64So exports code rodata)) 54 2 = 56 :=
    (leNat_congr _ (rdByteList (buildEhdrList entryOff)) 54 2 (fun i hi => hrd i (by omega))).trans rfl
  have h56 : leNat (rdByte (writeHostElf64So exports code rodata)) 56 2 = 5 :=
    (leNat_congr _ (rdByteList (buildEhdrList entryOff)) 56 2 (fun i hi => hrd i (by omega))).trans rfl
  exact ⟨h16, h18, h32, h54, h56⟩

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
    checkStandaloneHostElf64 sampleHostSo = true := rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
theorem sampleHostSo_dynSymbol_roundtrip :
    ZellicX86.dynSymbol (rdByte sampleHostSo) [0x6d#8, 0x61#8, 0x63#8, 0x68#8, 0x5f#8, 0x61#8, 0x64#8, 0x64#8, 0x34#8, 0x32#8] = some 0x1000 ∧
    ZellicX86.dynSymbol (rdByte sampleHostSo) [0x6d#8, 0x61#8, 0x63#8, 0x68#8, 0x5f#8, 0x64#8, 0x6f#8, 0x75#8, 0x62#8, 0x6c#8, 0x65#8] = some 0x1008 :=
  ⟨rfl, rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
theorem sampleHostSo_execSegment_roundtrip :
    (let rd := rdByte sampleHostSo
     let h := ZellicX86.ElfHeader.read rd
     let segs := ZellicX86.execSegments rd (ZellicX86.readPhdrs rd h.phoff h.phnum)
     segs.length == 1 &&
     match segs.head? with
     | some (vaddr, bytes) => vaddr == 0x1000#64 && bytes.length == 13
     | none => false) = true := rfl

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
theorem tooth_dt_needed_libc_refused :
    checkStandaloneHostElf64 sampleImpureDtNeededSo = false := rfl

#trjitt_verify_axioms sampleHostSo_standalone_valid
#trjitt_verify_axioms sampleHostSo_dynSymbol_roundtrip
#trjitt_verify_axioms sampleHostSo_execSegment_roundtrip
#trjitt_verify_axioms tooth_dt_needed_libc_refused

end Sinter.Object.Elf64Host
