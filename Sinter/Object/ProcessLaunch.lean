-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Object.Elf64IsaProofs
import Sinter.Object.Elf64Exe
import Sinter.Perceus.Anf
import ZellicX86.Spec.Decode.Decode

/-! Derive the process entry and its bytes from the writer alone. This
    module is a proof client, outside the compiler's execution path. -/
set_option autoImplicit false
namespace Sinter.Object.NativePorts
open Sinter.Backend
namespace X64Asm
open ZellicX86

private def features : Features := {
  ssse3 := false, sse41 := false, sha := false, bmi1 := false, lzcnt := false,
  avx := false, avx512f := false, apx := false, pku := false, nx := true,
  la57 := false, sse42 := false, bmi2 := false, avx2 := false, avx512bw := false,
  avx512dq := false, avx512vl := false, movbe := false, rdtscp := false, sse3 := false,
  fma := false, cetSs := false, rtm := false, hle := false, xsavec := false
}

private def decode (e : Encoding) :=
  Decode.decode features fun i => e.view[i]?.map UInt8.toBitVec

def dispatchPair (i : Nat) (l : Label) : Bool :=
  match decode (cmpI32 X64.rsi i), decode (je l) with
  | .ok a, .ok b =>
    match a.mn,b.mn with
    | .cmp,.jcc cc => cc == 4 && a.len == 3 && b.len == 6
    | _,_ => false
  | _,_ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
theorem dispatch_decode :
    selectors.length = 30 ∧ selectors[8]? = some .argv ∧
    selectors[28]? = some .getEnv ∧ selectors[29]? = some .realPath ∧
    selectors.zipIdx.all (fun (l,i) => dispatchPair i l) = true := by decide +kernel

theorem syscall_decode :
    (match decode syscall with
     | .ok i => match i.mn with | .syscall => i.len == 2 | _ => false
     | _ => false) = true := by decide +kernel

end X64Asm
end Sinter.Object.NativePorts

namespace Sinter.Object.Elf64Exe
open ZellicX86 Sinter.Object.Elf64Host

private def selectors : List UInt8 → List UInt8 → Bool
  | [], 0x0f :: 0x0b :: _ => true
  | op :: ops, 0x83 :: 0xfe :: imm :: 0x0f :: 0x84 :: _ :: _ :: _ :: _ :: rest =>
    op == imm && selectors ops rest
  | _, _ => false

open Sinter.Perceus in
set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
/-- Check the actual cmp esi,imm8 / je rel32 chain from the end of
    the prologue to ud2. Slot 8 belongs to argv alone. -/
theorem port_selectors {text : List UInt8} (h : NativePorts.X64Asm.linuxPort = some text) :
    let before : List ProcessOp := [.write,.readFile,.writeFile,.nanos,.append,.decimal,.parseNat,.length]
    let after : List ProcessOp := [.openHandle,.readHandle,.writeBytes,.getLine,.isEof,
      .readBinFile,.writeBinFile,.createDir,.createDirAll,.removeFile,.metadata,
      .symlinkMetadata,.pathExists,.isDir,.readDir,.closeHandle,.getpid,.rename,.chmod,.getEnv,.realPath]
    let codes := before.map ProcessOp.code ++ [8] ++ after.map ProcessOp.code
    codes = (List.range 30).map Nat.toUInt8 ∧
      selectors codes (text.drop NativePorts.X64Asm.introBytes.length) = true := by
  obtain ⟨p,_,rfl⟩ := Option.map_eq_some_iff.mp h
  simp only [NativePorts.X64Asm.portText, List.append_assoc, List.drop_left]
  exact ⟨by decide +kernel, by rfl⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 16384 in
theorem process_entry (cfg : Launch) (code img : ByteArray)
    (w : writeStandaloneElf64Exe cfg code = some img) :
    let rd := rdByte img
    let h := ElfHeader.read rd
    h.type = ET_EXEC ∧ h.machine = EM_X86_64 ∧ h.entry = base + startOff ∧
    h.phoff = 64 ∧ h.phnum = 2 ∧ h.phentsize = 56 ∧
    (∃ stub, startBytes cfg = some stub ∧
      (img.data.toList.drop (h.entry - base)).take stub.length = stub) ∧
    img.data.toList.drop codeOff = code.data.toList := by
  obtain ⟨⟨stub,pad,hs,hlen,plen,bytes⟩, _, _⟩ := writeStandaloneElf64Exe_sound cfg code img w
  dsimp only
  let front : List UInt8 :=
    [0x7f, 0x45, 0x4c, 0x46, 2, 1, 1] ++ List.replicate 9 0 ++
    u16Bytes 2 ++ u16Bytes 62 ++ u32Bytes 1 ++ u64Bytes (base + startOff).toUInt64 ++
    u64Bytes 64 ++ u64Bytes 0 ++ u32Bytes 0 ++ u16Bytes 64 ++ u16Bytes 56 ++
    u16Bytes 2 ++ List.replicate 6 0
  have fixed : img.data.toList.take 64 = front := by
    let n := (codeOff + code.size).toUInt64
    have full : img.data.toList = front ++ phdrBytes 1 5 0 base.toUInt64 n n 4096 ++
        phdrBytes stackType.toUInt32 6 0 0 0 0 16 ++ stub ++ List.replicate pad 0 ++ code.data.toList :=
      bytes
    rw [full, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc]
    exact List.take_left' (by rfl)
  have read (i : Nat) (hi : i < 64) : rdByte img i = rdByteList front i := by
    unfold rdByte rdByteList
    rw [← fixed, List.drop_take]
    cases img.data.toList.drop i with
    | nil => simp
    | cons b bs =>
      obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 64 - i ≠ 0)
      rw [h]
      rfl
  have field (off n : Nat) (h : off + n ≤ 64) :
      leNat (rdByte img) off n = leNat (rdByteList front) off n := by
    induction n generalizing off with
    | zero => rfl
    | succ n ih =>
      unfold leNat
      rw [read off (by omega), ih (off+1) (by omega)]
  have entry : (ElfHeader.read (rdByte img)).entry = base + startOff :=
    (field 24 8 (by decide)).trans (by unfold front; decide +kernel)
  rw [entry, Nat.add_sub_cancel_left]
  refine ⟨(field 16 2 (by decide)).trans (by unfold front; decide +kernel),
    (field 18 2 (by decide)).trans (by unfold front; decide +kernel), rfl,
    (field 32 8 (by decide)).trans (by unfold front; decide +kernel),
    (field 56 2 (by decide)).trans (by unfold front; decide +kernel),
    (field 54 2 (by decide)).trans (by unfold front; decide +kernel),⟨stub,hs,?_⟩,?_⟩
  · rw [bytes, List.append_assoc, List.append_assoc,
        List.drop_left' hlen, List.take_left]
  · rw [bytes]
    apply List.drop_left'
    simp only [List.length_append, List.length_replicate, hlen, plen]


set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
/-- #tooth. A changed entry byte misses the stub even if the text is
    untouched. The witness checks the writer's actual process branch. -/
theorem tooth_process_entry :
    let cfg : Launch := ⟨1,.io true,0,1,2,0,0,some ⟨3,4,5,6⟩,false⟩
    let code := ByteArray.mk ⟨List.replicate 7 0xc3⟩
    let img := (writeStandaloneElf64Exe cfg code).getD ByteArray.empty
    let entry := fun bs => (ElfHeader.read (rdByteList bs)).entry
    entry img.data.toList = base + startOff ∧
    entry (img.data.toList.set 24 0) ≠ base + startOff := by decide +kernel

end Sinter.Object.Elf64Exe
