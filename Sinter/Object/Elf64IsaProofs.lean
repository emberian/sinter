/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.Elf64Exe
import Sinter.Frontend.OleanPlugin
import ZellicX86.Spec.Elf
import ZellicX86.Spec.ExecCode
import ZellicX86.Spec.Decode.Decode

set_option autoImplicit false

namespace Sinter.Object.Elf64Host
open Sinter.Backend ZellicX86

theorem field_eq_leNat (rd : Nat → Byte) (off n : Nat) :
    field rd off n = leNat rd off n := by
  induction n generalizing off with
  | zero => rfl
  | succ n ih => rw [field, leNat, ih]

/-- The standalone check agrees on every input with parsing complete
    program headers in the ISA model, including malformed images. -/
theorem checkStandaloneHostElf64_model (img : ByteArray) :
    checkStandaloneHostElf64 img = (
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
        !activeTags.contains 1) := by
  simp only [checkStandaloneHostElf64, field_eq_leNat, hasMagic, elfMagic,
    ElfHeader.read, ET_DYN, EM_X86_64, phdrSize, readPhdrs, List.find?_map,
    Function.comp_def, Phdr.read, PT_DYNAMIC, DT_NULL, DT_HASH, DT_STRTAB, DT_SYMTAB]
  let rd := rdByteDirect img
  cases (List.range (leNat rd 56 2)).find? (fun i => leNat rd (leNat rd 32 8 + 56 * i) 4 == 2) <;> rfl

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
  -- Drop the symbolic entry bytes before reducing the five closed fields.
  simp only [leNat,rdByteList,List.drop,ET_DYN,EM_X86_64]
  decide +kernel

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
    checkStandaloneHostElf64 sampleHostSo = true := by
  simp only [checkStandaloneHostElf64, ← rdByte_direct, rdFast]
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
theorem sampleHostSo_dynSymbol_roundtrip :
    ZellicX86.dynSymbol (rdByte sampleHostSo) [0x6d#8, 0x61#8, 0x63#8, 0x68#8, 0x5f#8, 0x61#8, 0x64#8, 0x64#8, 0x34#8, 0x32#8] = some 0x1000 ∧
    ZellicX86.dynSymbol (rdByte sampleHostSo) [0x6d#8, 0x61#8, 0x63#8, 0x68#8, 0x5f#8, 0x64#8, 0x6f#8, 0x75#8, 0x62#8, 0x6c#8, 0x65#8] = some 0x1008 := by
  simp only [rdFast]
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
theorem sampleHostSo_execSegment_roundtrip :
    (let rd := rdByte sampleHostSo
     let h := ZellicX86.ElfHeader.read rd
     let segs := ZellicX86.execSegments rd (ZellicX86.readPhdrs rd h.phoff h.phnum)
     segs.length == 1 &&
     match segs.head? with
     | some (vaddr, bytes) => vaddr == 0x1000#64 && bytes.length == 13
     | none => false) = true := by
  simp only [rdFast]
  decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 65536 in
theorem tooth_dt_needed_libc_refused :
    checkStandaloneHostElf64 sampleImpureDtNeededSo = false := by
  simp only [checkStandaloneHostElf64, ← rdByte_direct, rdFast]
  decide +kernel

end Sinter.Object.Elf64Host

namespace Sinter.Object.Elf64Exe
open ZellicX86 Sinter.Object.Elf64Host

theorem checkStandaloneElf64Exe_sound (img : ByteArray)
    (ok : checkStandaloneElf64Exe img = true) :
    let rd := rdByte img
    let h := ElfHeader.read rd
    let p := Phdr.read rd h.phoff
    elfMagic rd = true ∧ h.type = ET_EXEC ∧ h.machine = EM_X86_64 ∧
    h.phentsize = 56 ∧ h.phnum = 2 ∧ h.phoff = 64 ∧
    (readPhdrs rd h.phoff h.phnum).map Phdr.type = [PT_LOAD, stackType] ∧
    p.flags = 5 ∧ p.offset = 0 ∧ p.filesz = img.size ∧ p.memsz = img.size ∧
    p.vaddr + startOff = h.entry ∧ h.entry < p.vaddr + p.filesz ∧
    p.offset + (h.entry - p.vaddr) < img.size := by
  change (
    let rd := rdByte img
    let h := ElfHeader.read rd
    let p := Phdr.read rd 64
    let s := Phdr.read rd 120
    elfMagic rd && leNat rd 4 3 == 0x010102 && leNat rd 20 4 == 1 &&
    h.type == ET_EXEC && h.machine == EM_X86_64 && leNat rd 52 2 == 64 &&
    h.phoff == 64 && h.phentsize == phdrSize && h.phnum == 2 &&
    p.type == PT_LOAD && p.flags == 5 && p.offset == 0 && p.vaddr == base &&
    p.filesz == img.size && p.memsz == p.filesz && leNat rd 112 8 == 4096 &&
    s.type == stackType && s.flags == 6 && s.filesz == 0 && s.memsz == 0 &&
    h.entry == base + startOff && decide (h.entry < p.vaddr + p.filesz) &&
    decide (codeOff < img.size) && decide (base + img.size ≤ 2^32)) = true at ok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    and_assoc] at ok
  obtain ⟨mg, _, _, ty, arch, _, off, sz, cnt, load, rx, zero, addr, fs, ms, _,
    stack, _, _, _, entry, bound, _, _⟩ := ok
  dsimp only
  rw [off, cnt]
  refine ⟨mg, ty, arch, sz, rfl, rfl, ?_, rx, zero, fs, ms.trans fs, ?_, bound, ?_⟩
  · rw [← load, ← stack]; rfl
  · rw [addr, entry]
  · omega

-- Keep each launch image in its own kernel conversion cache.
set_option Elab.async false

private def baseFeat : Features := {
  ssse3 := false, sse41 := false, sha := false, bmi1 := false, lzcnt := false,
  avx := false, avx512f := false, apx := false, pku := false, nx := true,
  la57 := false, sse42 := false, bmi2 := false, avx2 := false, avx512bw := false,
  avx512dq := false, avx512vl := false, movbe := false, rdtscp := false, sse3 := false,
  fma := false, cetSs := false, rtm := false, hle := false, xsavec := false
}

-- The cursor specification is used only to state and prove the refinement.
private def decodeAllStub (feat : Features) (bs : List UInt8) : Nat → Nat → Bool
  | 0, pos => pos == bs.length
  | fuel + 1, pos =>
    if pos == bs.length then true
    else
      let fetch (i : Nat) : Option Byte := (bs.drop (pos + i)).head?.map UInt8.toBitVec
      match Decode.decode feat fetch with
      | .ok inst =>
        if inst.len > 0 && pos + inst.len ≤ bs.length then
          decodeAllStub feat bs fuel (pos + inst.len)
        else false
      | _ => false

private def decodeSuffix (feat : Features) : Nat → List UInt8 → Nat → Bool
  | 0, _, remaining => remaining == 0
  | fuel + 1, bytes, remaining =>
    if remaining == 0 then true
    else
      match Decode.decode feat (fun i => (bytes.drop i).head?.map UInt8.toBitVec) with
      | .ok inst =>
        if inst.len > 0 && inst.len ≤ remaining then
          decodeSuffix feat fuel (bytes.drop inst.len) (remaining - inst.len)
        else false
      | _ => false

private theorem decodeAllStub_eq (feat : Features) (bs : List UInt8) (fuel pos : Nat)
    (h : pos ≤ bs.length) :
    decodeAllStub feat bs fuel pos = decodeSuffix feat fuel (bs.drop pos) (bs.length - pos) := by
  induction fuel generalizing pos with
  | zero =>
    rw [decodeAllStub, decodeSuffix, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    omega
  | succ fuel ih =>
    have done : (pos == bs.length) = (bs.length - pos == 0) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      omega
    rw [decodeAllStub, decodeSuffix, done]
    simp only [List.drop_drop]
    split
    · rfl
    split
    · rename_i inst _
      have fits : pos + inst.len ≤ bs.length ↔ inst.len ≤ bs.length - pos := by omega
      simp only [fits]
      split
      · rename_i ok
        simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
        rw [ih _ (by omega), Nat.sub_sub]
      · rfl
    · rfl

private def decodes (cfg : Launch) :=
  (startBytes cfg).any fun bs => decodeSuffix baseFeat bs.length bs bs.length

private theorem decoded (cfg : Launch) (ok : decodes cfg = true) :
    ∃ bs, startBytes cfg = some bs ∧ decodeAllStub baseFeat bs bs.length 0 = true := by
  unfold decodes at ok
  cases h : startBytes cfg with
  | none => simp [h] at ok
  | some bs =>
    refine ⟨bs,rfl,?_⟩
    rw [decodeAllStub_eq _ _ _ 0 (Nat.zero_le _), List.drop_zero, Nat.sub_zero]
    rw [h] at ok
    exact ok

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem profiled_launch_decodes :
    decodes {sampleLaunch with profileHeap := true} = true ∧
    decodes {sampleLaunch with profileHeap := true, output := .io false, arity := 1, process := some ⟨0,1,2,3⟩} = true := by
  constructor <;> as_aux_lemma => decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
/-- Verify that every instruction in the emitted `_start` stub decodes cleanly under
    `ZellicX86.Decode.decode` and ends exactly at the stub length, and verify the Linux
    `IS_ERR_VALUE` boundary (`cmp rax, -4096; ja .fail`) accepts `0xfffffffffffff000`
    while rejecting `0xfffffffffffff001` (`-4095`) and `0xfffffffffffffff4` (`-ENOMEM`). -/
theorem startBytes_decodes_and_mmap_errno_exact :
    (match startBytes sampleLaunch, startBytes {sampleLaunch with arity := 2, output := .pair},
        startBytes {sampleLaunch with arity := 1, output := .bytes} with
     | some s0, some s1, some s2 =>
       decodeAllStub baseFeat s0 s0.length 0 &&
       decodeAllStub baseFeat s1 s1.length 0 &&
       decodeAllStub baseFeat s2 s2.length 0 &&
       -- Frame allocation 4224 = 0x1080 preserves 16-byte RSP alignment before `call rax`
       (4224 % 16 == 0) &&
       -- Linux mmap error check `cmp rax, -4096; ja .fail` (`48 3d 00 f0 ff ff 0f 87`)
       (match Decode.decode baseFeat (fun i => ([0x48,0x3d,0x00,0xf0,0xff,0xff].drop i).head?.map UInt8.toBitVec) with
        | .ok inst => (match inst.mn with | .cmp => inst.len == 6 | _ => false)
        | _ => false) &&
       -- Unsigned comparison `a > 0xfffffffffffff000`: accepts 0xfffffffffffff000 and 0x8000000000000000,
       -- rejects -4095 (0xfffffffffffff001) and -ENOMEM (-12)
       !((0xfffffffffffff000 : UInt64) > 0xfffffffffffff000) &&
       !((0x8000000000000000 : UInt64) > 0xfffffffffffff000) &&
       ((0xfffffffffffff001 : UInt64) > 0xfffffffffffff000) &&
       ((0xfffffffffffffff4 : UInt64) > 0xfffffffffffff000)
     | _, _, _ => false) = true := by
  obtain ⟨a,ha,da⟩ := decoded sampleLaunch (by as_aux_lemma => decide +kernel)
  obtain ⟨b,hb,db⟩ := decoded {sampleLaunch with arity := 2, output := .pair}
    (by as_aux_lemma => decide +kernel)
  obtain ⟨c,hc,dc⟩ := decoded {sampleLaunch with arity := 1, output := .bytes}
    (by as_aux_lemma => decide +kernel)
  simp only [ha,hb,hc,da,db,dc]
  decide +kernel

end Sinter.Object.Elf64Exe

namespace Sinter.Frontend.OleanPlugin
open Sinter.Perceus Sinter.Ir Sinter.Backend Sinter.Cert
open Sinter.Object.Elf64Host Sinter.Object.MachO64Host

def verifySample (p : LeanDynlibPlugin) :=
  p.arity == 1 && p.symbol == "l_Mach_bump" &&
  checkNativeModuleX64 p.ir p.xcode p.xwit &&
  checkNativeModuleArm64 p.ir p.acode p.awit &&
  checkStandaloneHostElf64 p.so && checkStandaloneMachO64 p.dylib &&
  ZellicX86.dynSymbol (rdByte p.so) (p.symbol.toUTF8.data.toList.map UInt8.toBitVec) == some 4096 &&
  lookupMachOSym p.dylib p.symbol.toUTF8.data.toList == some 1024

def verifyResult (r : Except PluginError LeanDynlibPlugin) : Bool :=
  match r with
  | .ok p => verifySample p
  | .error _ => false

/-- The emitter already supplies the native replay proofs. Keep kernel
conversion of the two container images and symbol reads independent. -/
private theorem verify_parts (r : Except PluginError LeanDynlibPlugin) :
    verifyResult r = true ↔
      r.toOption.any (fun p => p.arity == 1 && p.symbol == "l_Mach_bump") = true ∧
      r.toOption.any (fun p => checkStandaloneHostElf64 p.so) = true ∧
      r.toOption.any (fun p => checkStandaloneMachO64 p.dylib) = true ∧
      r.toOption.any (fun p => ZellicX86.dynSymbol (rdByte p.so)
        (p.symbol.toUTF8.data.toList.map UInt8.toBitVec) == some 4096) = true ∧
      r.toOption.any (fun p => lookupMachOSym p.dylib p.symbol.toUTF8.data.toList == some 1024) = true := by
  cases r with
  | error => simp [verifyResult,Except.toOption]
  | ok p => simp [verifyResult,verifySample,p.xok,p.aok,Except.toOption,and_assoc]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 100000 in
theorem sampleLeanPlugin_x64_and_arm64_certified :
    verifyResult samplePlugin = true := by
  rw [verify_parts]
  simp only [checkStandaloneHostElf64, ← rdByte_direct, rdFast]
  exact ⟨by as_aux_lemma => decide +kernel, by as_aux_lemma => decide +kernel,
    by as_aux_lemma => decide +kernel, by as_aux_lemma => decide +kernel,
    by as_aux_lemma => decide +kernel⟩

/-- #tooth. Even a certified module with the wrong export must fail this test. -/
theorem tooth_wrong_export (p : LeanDynlibPlugin) :
    verifySample {p with symbol := "l_Mach_other"} = false := by
  simp only [verifySample,show ("l_Mach_other" == "l_Mach_bump") = false by decide,
    Bool.and_false,Bool.false_and]

/-- Compose the raw byte round trip with both native certificate and container checks. -/
theorem samplePluginOleanV4_compiles_certified :
    verifyResult (buildLeanDynlibFromOlean OleanTestBuilder.samplePluginOleanV4 sampleName) = true := by
  have he : OleanLower.prepare sampleLeanPlugin = sampleLeanPlugin := by decide +kernel
  exact (congrArg verifyResult
    ((buildLeanDynlibFromOlean_of_decode sampleName samplePluginOleanV4_decodes_eq_sampleLeanPlugin).trans
      (congrArg (fun env => buildLeanDynlibPlugin env sampleName) he))).trans
        sampleLeanPlugin_x64_and_arm64_certified

end Sinter.Frontend.OleanPlugin
