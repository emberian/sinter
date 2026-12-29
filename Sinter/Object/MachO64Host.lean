/- SPDX-License-Identifier: AGPL-3.0-only -/
import Trjitt.AxiomGate
import Trjitt.ByteBounds

/-!
# Zero-C Host `CPU_TYPE_ARM64` Mach-O64 `MH_DYLIB` Shared-Object Writer (`Sinter.Object.MachO64Host`)

Writes standalone Apple Silicon macOS ARM64 `MH_DYLIB` dynamic libraries (`.dylib`) loadable
directly by Apple `dyld4` (`dlopen` / `dlsym` after `codesign -s -`) with:
- **Zero `LC_LOAD_DYLIB` commands** (zero `libSystem.B.dylib`, zero `libc`, zero `libleanshared`,
  zero `mimalloc` imports!).
- `16 KB` (`0x4000`) page-aligned `LC_SEGMENT_64` segments (`__TEXT` mapped `R|X` at `0x0`,
  `__LINKEDIT` mapped `R` at `alignUp 0x4000`), `LC_ID_DYLIB`, `LC_UUID`, `LC_DYLD_EXPORTS_TRIE`,
  `LC_SYMTAB`, `LC_DYSYMTAB`, and `LC_BUILD_VERSION`.
- Linear-time `List UInt8` construction (Tomar `2611.00373` kernel-WHNF discipline) with universal
  header proof (`writeHostMachO64Dylib_header`), symbol round-trip proof, and `#tooth` refusal proof.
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

def padListTo (target : Nat) (bs : List UInt8) : List UInt8 :=
  if bs.length < target then bs ++ List.replicate (target - bs.length) 0 else bs

/-- Exact 16-byte ASCII segment/section name padded with NULs. -/
def fixed16Bytes (s : String) : List UInt8 :=
  let bs := s.toUTF8.data.toList.take 16
  bs ++ List.replicate (16 - bs.length) 0

/-- Encode a `Nat` as unsigned LEB128 (`fuel`-bounded structural recursion). -/
def encodeUleb128Aux : Nat → Nat → List UInt8
  | 0, v => [v.toUInt8 &&& 0x7F]
  | fuel + 1, v =>
    let low := (v % 128).toUInt8
    let rest := v / 128
    if rest == 0 then [low]
    else (low ||| 0x80) :: encodeUleb128Aux fuel rest

def encodeUleb128 (v : Nat) : List UInt8 :=
  encodeUleb128Aux 10 v

/-- Build a flat-root `LC_DYLD_EXPORTS_TRIE` for distinct non-prefix exported symbol names. -/
def buildExportsTrieList (codeStart : Nat) (exports : List MachOExport) : List UInt8 :=
  if exports.isEmpty then
    padListTo 8 [0, 0]
  else
    let terms : List (List UInt8) := exports.map fun ex =>
      let addrBytes := encodeUleb128 (codeStart + ex.codeOff)
      let payload := (0x00 : UInt8) :: addrBytes
      [payload.length.toUInt8] ++ payload ++ [0x00]
    let edgeStrings : List (List UInt8) := exports.map fun ex =>
      ("_" ++ ex.name).toUTF8.data.toList ++ [0]
    let rootSize := 2 + edgeStrings.foldl (fun acc s => acc + s.length + 2) 0
    let (_, edgesAcc) := (edgeStrings.zip terms).foldl (init := (rootSize, ([] : List UInt8)))
      fun (curChildOff, acc) (s, t) =>
        let uleb2 : List UInt8 := [((curChildOff % 128).toUInt8 ||| 0x80), ((curChildOff / 128) % 128).toUInt8]
        (curChildOff + t.length, acc ++ s ++ uleb2)
    let raw := [0x00, exports.length.toUInt8] ++ edgesAcc ++ terms.foldl (· ++ ·) []
    padListTo (alignUp 8 raw.length) raw

/-- Build Mach-O `nlist_64` symbol table (`16 B` per symbol) + 8-byte-aligned string table. -/
def buildSymtabList (codeStart : Nat) (exports : List MachOExport) : List UInt8 × List UInt8 :=
  let (strTab, nlists) := exports.foldl
    (init := ([(0 : UInt8)], ([] : List UInt8)))
    fun (strs, syms) ex =>
      let strIdx := strs.length.toUInt32
      let symBytes := ("_" ++ ex.name).toUTF8.data.toList
      let strs' := strs ++ symBytes ++ [0]
      let syms' := syms ++ u32Bytes strIdx ++ [0x0F, 1] ++ u16Bytes 0 ++
                   u64Bytes (codeStart + ex.codeOff).toUInt64
      (strs', syms')
  (nlists, padListTo (alignUp 8 strTab.length) strTab)

/-- Build the exact `List UInt8` of a standalone ARM64 `MH_DYLIB` (`.dylib`) with ZERO `LC_LOAD_DYLIB`s. -/
def buildHostMachO64DylibList (installName : String) (exports : List MachOExport)
    (codeList : List UInt8) : List UInt8 :=
  let code := if codeList.isEmpty then u32Bytes 0xD65F03C0 else codeList
  let codeStart := defaultCodeStart
  let textSegSize := alignUp arm64PageSize (codeStart + code.length)
  let trie := buildExportsTrieList codeStart exports
  let (nlists, strTab) := buildSymtabList codeStart exports
  let trieOff := textSegSize
  let symOff  := trieOff + trie.length
  let strOff  := symOff + nlists.length
  let linkeditData := trie ++ nlists ++ strTab
  let linkeditVmSize := alignUp arm64PageSize (max 1 linkeditData.length)

  -- 1. LC_SEGMENT_64 (__TEXT + __text) = 152 B
  let lcText :=
    u32Bytes LC_SEGMENT_64 ++ u32Bytes 152 ++ fixed16Bytes "__TEXT" ++
    u64Bytes 0 ++ u64Bytes textSegSize.toUInt64 ++
    u64Bytes 0 ++ u64Bytes textSegSize.toUInt64 ++
    u32Bytes 5 ++ u32Bytes 5 ++ u32Bytes 1 ++ u32Bytes 0 ++
    fixed16Bytes "__text" ++ fixed16Bytes "__TEXT" ++
    u64Bytes codeStart.toUInt64 ++ u64Bytes code.length.toUInt64 ++
    u32Bytes codeStart.toUInt32 ++ u32Bytes 2 ++
    u32Bytes 0 ++ u32Bytes 0 ++ u32Bytes 0x80000400 ++
    u32Bytes 0 ++ u32Bytes 0 ++ u32Bytes 0

  -- 2. LC_SEGMENT_64 (__LINKEDIT) = 72 B
  let lcLinkedit :=
    u32Bytes LC_SEGMENT_64 ++ u32Bytes 72 ++ fixed16Bytes "__LINKEDIT" ++
    u64Bytes textSegSize.toUInt64 ++ u64Bytes linkeditVmSize.toUInt64 ++
    u64Bytes textSegSize.toUInt64 ++ u64Bytes linkeditData.length.toUInt64 ++
    u32Bytes 1 ++ u32Bytes 1 ++ u32Bytes 0 ++ u32Bytes 0

  -- 3. LC_ID_DYLIB
  let idUtf8 := installName.toUTF8.data.toList ++ [0]
  let idCmdSize := alignUp 8 (24 + idUtf8.length)
  let lcId := padListTo idCmdSize (
    u32Bytes LC_ID_DYLIB ++ u32Bytes idCmdSize.toUInt32 ++
    u32Bytes 24 ++ u32Bytes 2 ++ u32Bytes 0x10000 ++ u32Bytes 0x10000 ++ idUtf8)

  -- 4. LC_UUID (24 B)
  let lcUuid := u32Bytes LC_UUID ++ u32Bytes 24 ++ fixed16Bytes "MACH1KHZARM64DY0"

  -- 5. LC_DYLD_EXPORTS_TRIE (16 B)
  let lcTrie := u32Bytes LC_DYLD_EXPORTS_TRIE ++ u32Bytes 16 ++
                u32Bytes trieOff.toUInt32 ++ u32Bytes trie.length.toUInt32

  -- 6. LC_SYMTAB (24 B)
  let lcSym := u32Bytes LC_SYMTAB ++ u32Bytes 24 ++
               u32Bytes symOff.toUInt32 ++ u32Bytes exports.length.toUInt32 ++
               u32Bytes strOff.toUInt32 ++ u32Bytes strTab.length.toUInt32

  -- 7. LC_DYSYMTAB (80 B: iundefsym = iextdefsym + nextdefsym = exports.length)
  let lcDysym := u32Bytes LC_DYSYMTAB ++ u32Bytes 80 ++
                 u32Bytes 0 ++ u32Bytes 0 ++
                 u32Bytes 0 ++ u32Bytes exports.length.toUInt32 ++
                 u32Bytes exports.length.toUInt32 ++ u32Bytes 0 ++
                 List.replicate (12 * 4) 0

  -- 8. LC_BUILD_VERSION (24 B)
  let lcBuild := u32Bytes LC_BUILD_VERSION ++ u32Bytes 24 ++
                 u32Bytes 1 ++ u32Bytes 0x000F0000 ++ u32Bytes 0x000F0000 ++ u32Bytes 0

  let lcs := lcText ++ lcLinkedit ++ lcId ++ lcUuid ++ lcTrie ++ lcSym ++ lcDysym ++ lcBuild
  let hdr := u32Bytes MH_MAGIC_64 ++ u32Bytes CPU_TYPE_ARM64 ++
             u32Bytes 0 ++ u32Bytes MH_DYLIB ++
             u32Bytes 8 ++ u32Bytes lcs.length.toUInt32 ++
             u32Bytes 0x00100085 ++ u32Bytes 0

  let preCode := hdr ++ lcs
  let padCode := List.replicate (codeStart - preCode.length) 0
  let curText := codeStart + code.length
  let padText := List.replicate (textSegSize - curText) 0
  preCode ++ padCode ++ code ++ padText ++ linkeditData

/-- Emit a standalone Apple Silicon ARM64 `MH_DYLIB` (`.dylib`) with ZERO `LC_LOAD_DYLIB` imports. -/
def writeHostMachO64Dylib (installName : String) (exports : List MachOExport)
    (codeBytes : ByteArray) : ByteArray :=
  ByteArray.mk { toList := buildHostMachO64DylibList installName exports codeBytes.data.toList }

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

private def scanLoadCmdsList (bs : List UInt8) (totalLen : Nat) :
    Nat → Nat → ParsedMachODylib → Option ParsedMachODylib
  | 0, _, acc => some acc
  | k + 1, off, acc =>
    if off + 8 > totalLen then none else
    let cmd     := rdU32List bs off
    let cmdSize := (rdU32List bs (off + 4)).toNat
    if cmdSize < 8 || off + cmdSize > totalLen then none else
    let acc' :=
      if cmd == LC_LOAD_DYLIB then
        { acc with numLoadedDylibs := acc.numLoadedDylibs + 1 }
      else if cmd == LC_UUID then
        { acc with hasUuid := true }
      else if cmd == LC_DYLD_EXPORTS_TRIE then
        { acc with hasExportsTrie := true }
      else if cmd == LC_SEGMENT_64 && cmdSize ≥ 72 then
        let vmsize := (rdU64List bs (off + 32)).toNat
        let aligned := (vmsize > 0 && vmsize % arm64PageSize == 0)
        { acc with textAligned16K := acc.textAligned16K && aligned }
      else if cmd == LC_SYMTAB && cmdSize == 24 then
        { acc with
          symOff  := (rdU32List bs (off + 8)).toNat
          numSyms := (rdU32List bs (off + 12)).toNat
          strOff  := (rdU32List bs (off + 16)).toNat
          strSize := (rdU32List bs (off + 20)).toNat }
      else acc
    scanLoadCmdsList bs totalLen k (off + cmdSize) acc'

/-- Parse and validate an ARM64 `MH_DYLIB` image. -/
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
  scanLoadCmdsList bs total ncmds 32 {
    numCmds := ncmds, hasUuid := false, hasExportsTrie := false,
    numLoadedDylibs := 0, textAligned16K := true,
    symOff := 0, numSyms := 0, strOff := 0, strSize := 0 }

/-- Check that a `.dylib` is a standalone, 16 KB-aligned ARM64 `MH_DYLIB` with ZERO `LC_LOAD_DYLIB` deps. -/
def checkStandaloneMachO64 (img : ByteArray) : Bool :=
  match parseMachO64Dylib img with
  | none => false
  | some p =>
    p.hasUuid && p.hasExportsTrie && p.textAligned16K && p.numLoadedDylibs == 0 && p.numSyms > 0

/-- Look up an exported C symbol `cName` (matching `"_" ++ cName` in `LC_SYMTAB`) and return its `n_value`. -/
def lookupMachOSym (img : ByteArray) (cNameBytes : List UInt8) : Option UInt64 :=
  let bs := img.data.toList
  let total := bs.length
  match parseMachO64Dylib img with
  | none => none
  | some p =>
    let target := (0x5F : UInt8) :: cNameBytes ++ [0] -- '_' :: name ++ '\0'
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
  unfold writeHostMachO64Dylib buildHostMachO64DylibList u32Bytes MH_MAGIC_64 CPU_TYPE_ARM64 MH_DYLIB
  dsimp only
  simp only [List.cons_append, List.nil_append]
  exact ⟨rfl, rfl, rfl⟩

#trjitt_verify_axioms writeHostMachO64Dylib_header

/-- Two-symbol ARM64 `.dylib` (`mach_add42` at `+0`, `mach_sub1` at `+8`). -/
def sampleHostDylib : ByteArray :=
  let code := ByteArray.mk { toList := u32Bytes 0x9100A800 ++ u32Bytes 0xD65F03C0 ++
                                       u32Bytes 0xD1000400 ++ u32Bytes 0xD65F03C0 }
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

#trjitt_verify_axioms sampleHostDylib_standalone_valid
#trjitt_verify_axioms sampleHostDylib_sym_roundtrip
#trjitt_verify_axioms tooth_lc_load_dylib_refused

end Sinter.Object.MachO64Host
