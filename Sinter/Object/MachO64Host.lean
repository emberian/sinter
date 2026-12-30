/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.Slab
import Sinter.Backend.CodeBuf

/-!
# Zero-C Host `CPU_TYPE_ARM64` Mach-O64 `MH_DYLIB` Shared-Object Writer (`Sinter.Object.MachO64Host`)

Writes standalone Apple Silicon macOS ARM64 `MH_DYLIB` dynamic libraries (`.dylib`) loadable
directly by Apple `dyld4` (`dlopen` / `dlsym` after `codesign -s -`) with:
- **Zero `LC_LOAD_DYLIB` commands** (zero `libSystem.B.dylib`, zero `libc`, zero `libleanshared`,
  zero `mimalloc` imports!).
- `16 KB` (`0x4000`) page-aligned `LC_SEGMENT_64` segments (`__TEXT` mapped `R|X` at `0x0`,
  `__LINKEDIT` mapped `R` at `alignUp 0x4000`), `LC_ID_DYLIB`, `LC_UUID`, `LC_DYLD_EXPORTS_TRIE`,
  `LC_SYMTAB`, `LC_DYSYMTAB`, and `LC_BUILD_VERSION`.
- Headers, symbol records and strings are written into contiguous buffers.
-/

set_option autoImplicit false

namespace Sinter.Object.MachO64Host

/-- An exported C-ABI function symbol in the emitted `.dylib` (without leading `_`). -/
structure MachOExport where
  name    : String
  codeOff : Nat
  deriving DecidableEq, Repr, Inhabited

def MH_MAGIC_64          : UInt32 := 0xFEEDFACF
def CPU_TYPE_ARM64       : UInt32 := 0x0100000C
def MH_DYLIB             : UInt32 := 6
def LC_SYMTAB            : UInt32 := 0x02
def LC_DYSYMTAB          : UInt32 := 0x0B
def LC_LOAD_DYLIB        : UInt32 := 0x0C
def LC_ID_DYLIB          : UInt32 := 0x0D
def LC_SEGMENT_64        : UInt32 := 0x19
def LC_UUID              : UInt32 := 0x1B
def LC_BUILD_VERSION     : UInt32 := 0x32
def LC_DYLD_EXPORTS_TRIE : UInt32 := 0x80000033

def arm64PageSize    : Nat := 0x4000 -- 16 KiB on Apple Silicon
def defaultCodeStart : Nat := 0x400

open Sinter.Backend

@[inline] def alignUp (align n : Nat) : Nat :=
  let rem := n % align
  if rem == 0 then n else n + (align - rem)

def fixed16 (b : CodeBuf) (name : String) :=
  let data := name.toUTF8.extract 0 16
  (b.put data).zeros (16 - data.size)

private def leb (b : CodeBuf) (v : Nat) : Nat → CodeBuf
  | 0 => b.push8 (v.toUInt8 &&& 127)
  | k+1 =>
    let low := v.toUInt8 &&& 127
    if v < 128 then b.push8 low else leb (b.push8 (low ||| 128)) (v / 128) k

/-- The edge strings and fixed-width child references determine the
root size before the terminal records are appended. -/
def linkEdit (start : Nat) (exports : List MachOExport) :
    ByteArray × Nat × Nat := Id.run do
  let n := exports.length
  let names := exports.foldl (fun sz e => sz + e.name.utf8ByteSize + 2) 0
  let root := 2 + names + 2 * n
  let mut trie := (CodeBuf.empty (root + 24*n + names + 16)).push2 0 n.toUInt8
  let mut terms := CodeBuf.empty (6 * n)
  let mut syms := CodeBuf.empty (16 * n)
  let mut strings := (CodeBuf.empty (names + 8)).push8 0
  for e in exports do
    let name := e.name.toUTF8
    let child := root + terms.size
    trie := trie.push8 95 |>.put name |>.push8 0
      |>.push2 (child.toUInt8 ||| 128) ((child / 128).toUInt8 &&& 127)
    let addr := start + e.codeOff
    let width := min 11 (addr.log2 / 7 + 1)
    terms := (leb (terms.push2 (width + 1).toUInt8 0) addr 10).push8 0
    syms := syms.pushU32LE strings.size.toUInt32 |>.push4 0x0f 1 0 0 |>.pushU64LE addr.toUInt64
    strings := strings.push8 95 |>.put name |>.push8 0
  trie := trie.put terms.bytes
  let trieSize := alignUp 8 trie.size
  let strSize := alignUp 8 strings.size
  let b := trie.padTo trieSize |>.put syms.bytes |>.put (strings.padTo strSize).bytes
  return (b.bytes, trieSize, strSize)

/-- Both segments and the variable-length install name. -/
def segmentCommands (installName : String) (codeStart codeSize textSize linkSize : Nat) : CodeBuf :=
  let vmSize := alignUp arm64PageSize (max 1 linkSize)
  let idSize := alignUp 8 (25 + installName.utf8ByteSize)
  let b := (CodeBuf.empty (392 + idSize)).pushU32LE LC_SEGMENT_64 |>.pushU32LE 152
  let b := fixed16 b "__TEXT" |>.pushU64LE 0 |>.pushU64LE textSize.toUInt64
    |>.pushU64LE 0 |>.pushU64LE textSize.toUInt64
    |>.pushU32LE 5 |>.pushU32LE 5 |>.pushU32LE 1 |>.pushU32LE 0
  let b := fixed16 (fixed16 b "__text") "__TEXT"
    |>.pushU64LE codeStart.toUInt64 |>.pushU64LE codeSize.toUInt64
    |>.pushU32LE codeStart.toUInt32 |>.pushU32LE 2 |>.pushU64LE 0 |>.pushU32LE 0x80000400
    |>.zeros 12 |>.pushU32LE LC_SEGMENT_64 |>.pushU32LE 72
  let b := fixed16 b "__LINKEDIT" |>.pushU64LE textSize.toUInt64 |>.pushU64LE vmSize.toUInt64
    |>.pushU64LE textSize.toUInt64 |>.pushU64LE linkSize.toUInt64
    |>.pushU32LE 1 |>.pushU32LE 1 |>.pushU64LE 0
  let b := b.pushU32LE LC_ID_DYLIB |>.pushU32LE idSize.toUInt32
    |>.pushU32LE 24 |>.pushU32LE 2 |>.pushU32LE 0x10000 |>.pushU32LE 0x10000
    |>.put installName.toUTF8 |>.zeros (idSize - (24 + installName.utf8ByteSize))
  b

/-- Fixed-size commands after LC_ID_DYLIB. -/
def linkCommands (b : CodeBuf) (n textSize trieSize strSize : Nat) : ByteArray :=
  let symOff := textSize + trieSize
  let strOff := symOff + 16*n
  let b := b.pushU32LE LC_UUID |>.pushU32LE 24
  let b := fixed16 b "MACH1KHZARM64DY0"
    |>.pushU32LE LC_DYLD_EXPORTS_TRIE |>.pushU32LE 16
    |>.pushU32LE textSize.toUInt32 |>.pushU32LE trieSize.toUInt32
    |>.pushU32LE LC_SYMTAB |>.pushU32LE 24 |>.pushU32LE symOff.toUInt32 |>.pushU32LE n.toUInt32
    |>.pushU32LE strOff.toUInt32 |>.pushU32LE strSize.toUInt32
    |>.pushU32LE LC_DYSYMTAB |>.pushU32LE 80 |>.zeros 12
    |>.pushU32LE n.toUInt32 |>.pushU32LE n.toUInt32 |>.zeros 52
  let b := b.pushU32LE LC_BUILD_VERSION |>.pushU32LE 24 |>.pushU32LE 1
    |>.pushU32LE 0x000F0000 |>.pushU32LE 0x000F0000 |>.pushU32LE 0
  b.bytes

def commands (installName : String) (n codeStart codeSize textSize linkSize trieSize
    strSize : Nat) : ByteArray :=
  linkCommands (segmentCommands installName codeStart codeSize textSize linkSize)
    n textSize trieSize strSize

def dylibHeader (capacity size : Nat) :=
  (CodeBuf.empty capacity).pushU32LE MH_MAGIC_64 |>.pushU32LE CPU_TYPE_ARM64
    |>.pushU32LE 0 |>.pushU32LE MH_DYLIB |>.pushU32LE 8 |>.pushU32LE size.toUInt32
    |>.pushU32LE 0x00100085 |>.pushU32LE 0

def writeHostMachO64Dylib (installName : String) (exports : List MachOExport)
    (codeBytes : ByteArray) : ByteArray :=
  let code := if codeBytes.size == 0 then ((CodeBuf.empty 4).pushU32LE 0xD65F03C0).bytes else codeBytes
  let start := max defaultCodeStart (32 + 392 + alignUp 8 (25 + installName.utf8ByteSize))
  let text := alignUp arm64PageSize (start + code.size)
  let link := linkEdit start exports
  let cmds := commands installName exports.length start code.size text link.1.size link.2.1 link.2.2
  let b := (dylibHeader (text + link.1.size) cmds.size).put cmds |>.zeros (start - (32 + cmds.size))
  let b := (b.put code).zeros (text - (start + code.size))
  (b.put link.1).bytes

/-! ## Pure-Lean Mach-O64 Validator & Symbol-Table Loader Model (`List.drop` WHNF Friendly) -/

def rdU32List (bs : List UInt8) (off : Nat) : UInt32 :=
  match bs.drop off with
  | b0 :: b1 :: b2 :: b3 :: _ =>
    b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
  | _ => 0

def rdU64List (bs : List UInt8) (off : Nat) : UInt64 :=
  (rdU32List bs off).toUInt64 ||| ((rdU32List bs (off + 4)).toUInt64 <<< 32)

structure ParsedMachODylib where
  numCmds         : Nat
  hasUuid         : Bool
  hasExportsTrie  : Bool
  numLoadedDylibs : Nat
  textAligned16K  : Bool
  symOff          : Nat
  numSyms         : Nat
  strOff          : Nat
  strSize         : Nat
  deriving DecidableEq, Repr

def scanLoadCmdsWith (rd32 : Nat → UInt32) (rd64 : Nat → UInt64) (totalLen : Nat) :
    Nat → Nat → ParsedMachODylib → Option ParsedMachODylib
  | 0, _, acc => some acc
  | k + 1, off, acc =>
    if off + 8 > totalLen then none else
    let cmd     := rd32 off
    let cmdSize := (rd32 (off + 4)).toNat
    if cmdSize < 8 || off + cmdSize > totalLen then none else
    let acc' :=
      if cmd == LC_LOAD_DYLIB then
        { acc with numLoadedDylibs := acc.numLoadedDylibs + 1 }
      else if cmd == LC_UUID then
        { acc with hasUuid := true }
      else if cmd == LC_DYLD_EXPORTS_TRIE then
        { acc with hasExportsTrie := true }
      else if cmd == LC_SEGMENT_64 && cmdSize ≥ 72 then
        let vmsize := (rd64 (off + 32)).toNat
        let aligned := (vmsize > 0 && vmsize % arm64PageSize == 0)
        { acc with textAligned16K := acc.textAligned16K && aligned }
      else if cmd == LC_SYMTAB && cmdSize == 24 then
        { acc with
          symOff  := (rd32 (off + 8)).toNat
          numSyms := (rd32 (off + 12)).toNat
          strOff  := (rd32 (off + 16)).toNat
          strSize := (rd32 (off + 20)).toNat }
      else acc
    scanLoadCmdsWith rd32 rd64 totalLen k (off + cmdSize) acc'

/-- Parse and validate an ARM64 `MH_DYLIB` image (list spec for kernel proofs). -/
def parseMachO64Dylib (img : ByteArray) : Option ParsedMachODylib :=
  let bs := img.data.toList
  let total := bs.length
  if total < 32 then none else
  let magic    := rdU32List bs 0
  let cputype  := rdU32List bs 4
  let filetype := rdU32List bs 12
  let ncmds    := (rdU32List bs 16).toNat
  let szcmds   := (rdU32List bs 20).toNat
  if !(magic == MH_MAGIC_64 && cputype == CPU_TYPE_ARM64 && filetype == MH_DYLIB) then none else
  if 32 + szcmds > total then none else
  scanLoadCmdsWith (rdU32List bs) (rdU64List bs) total ncmds 32 {
    numCmds := ncmds, hasUuid := false, hasExportsTrie := false,
    numLoadedDylibs := 0, textAligned16K := true,
    symOff := 0, numSyms := 0, strOff := 0, strSize := 0 }

private def rdU64Direct (img : ByteArray) (off : Nat) : UInt64 :=
  (CodeBuf.readU32LE img off).toUInt64 ||| ((CodeBuf.readU32LE img (off + 4)).toUInt64 <<< 32)

/-- Direct `ByteArray` header & load-command validator (zero `img.data.toList` copy). -/
private def parseMachO64DylibDirect (img : ByteArray) : Option ParsedMachODylib :=
  let total := img.size
  if total < 32 then none else
  let magic    := CodeBuf.readU32LE img 0
  let cputype  := CodeBuf.readU32LE img 4
  let filetype := CodeBuf.readU32LE img 12
  let ncmds    := (CodeBuf.readU32LE img 16).toNat
  let szcmds   := (CodeBuf.readU32LE img 20).toNat
  if !(magic == MH_MAGIC_64 && cputype == CPU_TYPE_ARM64 && filetype == MH_DYLIB) then none else
  if 32 + szcmds > total then none else
  scanLoadCmdsWith (CodeBuf.readU32LE img) (rdU64Direct img) total ncmds 32 {
    numCmds := ncmds, hasUuid := false, hasExportsTrie := false,
    numLoadedDylibs := 0, textAligned16K := true,
    symOff := 0, numSyms := 0, strOff := 0, strSize := 0 }

private theorem list_drop_eq_cons4 {α : Type} (xs : List α) (off : Nat) (h : off + 4 ≤ xs.length) :
    xs.drop off = xs[off] :: xs[off + 1] :: xs[off + 2] :: xs[off + 3] :: xs.drop (off + 4) := by
  have h0 : xs.drop off = xs[off] :: xs.drop (off + 1) := List.drop_eq_getElem_cons (by omega)
  have h1 : xs.drop (off + 1) = xs[off + 1] :: xs.drop (off + 2) := List.drop_eq_getElem_cons (by omega)
  have h2 : xs.drop (off + 2) = xs[off + 2] :: xs.drop (off + 3) := List.drop_eq_getElem_cons (by omega)
  have h3 : xs.drop (off + 3) = xs[off + 3] :: xs.drop (off + 4) := List.drop_eq_getElem_cons (by omega)
  rw [h0, h1, h2, h3]

private theorem rdU32List_eq_readU32LE (img : ByteArray) (off : Nat) :
    rdU32List img.data.toList off = CodeBuf.readU32LE img off := by
  unfold rdU32List CodeBuf.readU32LE
  have hlen : img.data.toList.length = img.size := Array.length_toList
  by_cases h : off + 4 ≤ img.size
  · rw [dite_eq_left h, list_drop_eq_cons4 img.data.toList off (by omega)]
    rfl
  · rw [dite_eq_right h]
    have hdLen : (img.data.toList.drop off).length < 4 := by
      rw [List.length_drop, hlen]; omega
    cases hd : img.data.toList.drop off with
    | nil => rfl
    | cons a l1 =>
      cases l1 with
      | nil => rfl
      | cons b l2 =>
        cases l2 with
        | nil => rfl
        | cons c l3 =>
          cases l3 with
          | nil => rfl
          | cons d l4 =>
            rw [hd] at hdLen; simp at hdLen; omega

private theorem parseMachO64Dylib_direct : @parseMachO64Dylib = @parseMachO64DylibDirect := by
  funext img
  have h32 : rdU32List img.data.toList = CodeBuf.readU32LE img := by
    funext off; exact rdU32List_eq_readU32LE img off
  have h64 : rdU64List img.data.toList = rdU64Direct img := by
    funext off; unfold rdU64List rdU64Direct; rw [h32]
  unfold parseMachO64Dylib parseMachO64DylibDirect
  dsimp only
  have hlen : img.data.toList.length = img.size := Array.length_toList
  rw [h32, h64, hlen]

/-- Check that a `.dylib` is a standalone, 16 KB-aligned ARM64 `MH_DYLIB` with ZERO `LC_LOAD_DYLIB` deps. -/
def checkStandaloneMachO64 (img : ByteArray) : Bool :=
  match parseMachO64Dylib img with
  | none => false
  | some p =>
    p.hasUuid && p.hasExportsTrie && p.textAligned16K && p.numLoadedDylibs == 0 && p.numSyms > 0

def checkStandaloneMachO64Direct (img : ByteArray) : Bool :=
  match parseMachO64DylibDirect img with
  | none => false
  | some p =>
    p.hasUuid && p.hasExportsTrie && p.textAligned16K && p.numLoadedDylibs == 0 && p.numSyms > 0

theorem checkStandaloneMachO64Direct_eq : checkStandaloneMachO64Direct = checkStandaloneMachO64 := by
  funext img
  unfold checkStandaloneMachO64Direct checkStandaloneMachO64
  rw [parseMachO64Dylib_direct]

/-- Look up an exported C symbol `cName` (matching `"_" ++ cName` in `LC_SYMTAB`) and return its `n_value`. -/
def lookupMachOSym (img : ByteArray) (cNameBytes : List UInt8) : Option UInt64 :=
  let bs := img.data.toList
  let total := bs.length
  match parseMachO64Dylib img with
  | none => none
  | some p =>
    let target := (0x5F : UInt8) :: cNameBytes.concat 0
    let symRegion := bs.drop p.symOff
    let strRegion := bs.drop p.strOff
    (List.range p.numSyms).findSome? fun i =>
      let eOff := 16 * i
      if p.symOff + eOff + 16 > total then none else
      let entry := symRegion.drop eOff
      let strIdx := (rdU32List entry 0).toNat
      let nType  := (entry.drop 4).headD 0
      if nType == 0x0F && strIdx + target.length ≤ p.strSize && p.strOff + strIdx + target.length ≤ total then
        let actual := (strRegion.drop strIdx).take target.length
        if actual == target then some (rdU64List entry 8) else none
      else none

/-! ## Universal Header Proof, Multi-Export Symbol Round-Trip, & `#tooth` Refusal -/

/-- Universal theorem: `writeHostMachO64Dylib` always writes `MH_MAGIC_64`, `CPU_TYPE_ARM64`, and `MH_DYLIB`. -/
theorem writeHostMachO64Dylib_header (installName : String) (exports : List MachOExport) (code : ByteArray) :
    let bs := (writeHostMachO64Dylib installName exports code).data.toList
    rdU32List bs 0 = MH_MAGIC_64 ∧ rdU32List bs 4 = CPU_TYPE_ARM64 ∧ rdU32List bs 12 = MH_DYLIB := by
  simp only [writeHostMachO64Dylib, CodeBuf.put, CodeBuf.zeros, ByteArray.toList_data_append,
    List.append_assoc]
  exact ⟨rfl, rfl, rfl⟩

/-- Two-symbol ARM64 `.dylib` (`mach_add42` at `+0`, `mach_sub1` at `+8`). -/
def sampleHostDylib : ByteArray :=
  let code := ((CodeBuf.empty 16).pushU32LE 0x9100A800 |>.pushU32LE 0xD65F03C0
    |>.pushU32LE 0xD1000400 |>.pushU32LE 0xD65F03C0).bytes
  writeHostMachO64Dylib "@rpath/libsinter_sbpf.dylib"
    [{ name := "mach_add42", codeOff := 0 },
     { name := "mach_sub1",  codeOff := 8 }]
    code

/-- Mutated `.dylib` (`#tooth`): retags `LC_UUID` (offset `32 + 152 + 72 + 56 = 312`) to `LC_LOAD_DYLIB` (`0x0C`). -/
def sampleImpureLoadDylib : ByteArray :=
  ByteArray.mk { toList := sampleHostDylib.data.toList.set 312 0x0C }

set_option maxRecDepth 200000 in
theorem sampleHostDylib_standalone_valid :
    checkStandaloneMachO64 sampleHostDylib = true := rfl

set_option maxRecDepth 200000 in
theorem sampleHostDylib_sym_roundtrip :
    lookupMachOSym sampleHostDylib [0x6d, 0x61, 0x63, 0x68, 0x5f, 0x61, 0x64, 0x64, 0x34, 0x32] = some 0x400 ∧
    lookupMachOSym sampleHostDylib [0x6d, 0x61, 0x63, 0x68, 0x5f, 0x73, 0x75, 0x62, 0x31] = some 0x408 :=
  ⟨rfl, rfl⟩

set_option maxRecDepth 200000 in
theorem tooth_lc_load_dylib_refused :
    checkStandaloneMachO64 sampleImpureLoadDylib = false := rfl

end Sinter.Object.MachO64Host
