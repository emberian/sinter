/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.Elf64Host
import Sinter.Object.MachO64Host

/-! Standalone containers for a single exported function. The tag checks
only read the headers and dynamic table. The machine instructions between
them can be arbitrary, provided they fit in the first code page. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace Sinter.Cert.UpfrontObjects
open Sinter.Object Sinter.Backend

def symbol := "sinter_entry"
def installName := "@rpath/libsinter_verified.dylib"
def elf (code : ByteArray) :=
  Elf64Host.writeHostElf64So [⟨symbol,0,code.size⟩] code
def macho (code : ByteArray) :=
  MachO64Host.writeHostMachO64Dylib installName [⟨symbol,0⟩] code

open Elf64Host

private theorem dyn_read (pre suf : List UInt8) (hp : pre.length = 8192) :
    rdByteList (pre ++ suf) = fun i =>
      if i < 8192 then rdByteList pre i else rdByteList suf (i-8192) := by
  funext i
  split
  · rename_i hi
    unfold rdByteList
    rw [List.drop_append_of_le_length (by omega)]
    cases h : pre.drop i with
    | nil =>
      have := congrArg List.length h
      simp only [List.length_drop,List.length_nil] at this
      omega
    | cons => rfl
  · unfold rdByteList
    have he : (pre ++ suf).drop i = suf.drop (i-8192) := by
      conv => lhs; arg 1; rw [show i = pre.length + (i - 8192) by omega]
      rw [← List.drop_drop, List.drop_left]
    rw [he]

local elab "header_rfl" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some (_, _, rhs) := (← Lean.instantiateMVars (← g.getType)).consumeMData.eq?
    | throwError "expected an equality"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  return []

private theorem bytes_nonempty (code : ByteArray) (pos : 0 < code.size) :
    code.data.toList.isEmpty = false := by
  have hl : code.data.toList.length = code.size := Array.length_toList
  cases he : code.data.toList with
  | nil => rw [he, List.length_nil] at hl; omega
  | cons => rfl

private theorem size_nonzero (code : ByteArray) (pos : 0 < code.size) : (code.size == 0) = false := by
  apply Bool.eq_false_iff.mpr
  intro he
  have h := bytes_nonempty code pos
  have empty : code.data.toList.isEmpty := List.isEmpty_iff_length_eq_zero.mpr
    (Array.length_toList.trans (beq_iff_eq.mp he))
  rw [h] at empty
  contradiction

private theorem code_region (pre body pad after : List UInt8) (n : Nat)
    (len : pre.length = n) :
    ((((pre ++ body) ++ pad) ++ after).drop n).take body.length = body := by
  subst n
  rw [List.append_assoc, List.append_assoc, List.drop_left, List.take_left]

/-- Extracting the text range of either file recovers the exact byte stream
    supplied to the writer, including the prologue and return. -/
theorem elf_text (code : ByteArray) (pos : 0 < code.size) :
    ((elf code).data.toList.drop 4096).take code.size = code.data.toList := by
  have hn := size_nonzero code pos
  rw [show code.size = code.data.toList.length from Array.length_toList.symm]
  simp only [elf,writeHostElf64So, hn, Bool.false_eq_true, ↓reduceIte,
    CodeBuf.zeros, CodeBuf.put, ByteArray.toList_data_append, Array.toList_replicate]
  apply code_region
  simp only [List.length_append, List.length_replicate]
  header_rfl

theorem macho_text (code : ByteArray) (pos : 0 < code.size) :
    ((macho code).data.toList.drop 1024).take code.size = code.data.toList := by
  have hn := size_nonzero code pos
  rw [show code.size = code.data.toList.length from Array.length_toList.symm]
  simp only [macho,MachO64Host.writeHostMachO64Dylib, hn, Bool.false_eq_true, ↓reduceIte,
    CodeBuf.zeros, CodeBuf.put, ByteArray.toList_data_append, Array.toList_replicate]
  apply code_region
  simp only [List.length_append, List.length_replicate]
  header_rfl

#trjitt_verify_axioms elf_text
#trjitt_verify_axioms macho_text

theorem elf_ok (code : ByteArray) (pos : 0 < code.size) (lim : code.size ≤ 4096) :
    checkStandaloneHostElf64 (elf code) = true := by
  have hn := size_nonzero code pos
  have off : alignUp 4096 (4096 + code.size) = 8192 := by
    rw [alignUp]
    simp only [beq_iff_eq]
    split <;> omega
  unfold checkStandaloneHostElf64
  rw [← rdByte_direct, show rdByte (elf code) = rdByteList (elf code).data.toList from rfl]
  simp only [elf,writeHostElf64So, hn, Bool.false_eq_true, ↓reduceIte,
    CodeBuf.zeros, CodeBuf.put, ByteArray.toList_data_append, Array.toList_replicate]
  let xs : List ElfExport := [⟨symbol,0,code.size⟩]
  have page : alignUp 4096 (alignUp 16 (alignUp 8 (352 + 16 + 4 * xs.length) +
        24 * (xs.length+1) + xs.foldl (fun k e => k + e.name.utf8ByteSize + 1) 1) +
        ByteArray.empty.size) = 4096 := by header_rfl
  rw [page,off]
  rw [dyn_read _ _ (by
    simp only [List.length_append, List.length_replicate]
    refine Eq.trans (b := 4096 + code.data.toList.length + (8192 - (4096 + code.size))) ?_ ?_
    · header_rfl
    have h : code.data.toList.length = code.size := Array.length_toList
    omega)]
  header_rfl

theorem macho_ok (code : ByteArray) (pos : 0 < code.size) (lim : code.size ≤ 4096) :
    MachO64Host.checkStandaloneMachO64 (macho code) = true := by
  have hn := size_nonzero code pos
  have start : max MachO64Host.defaultCodeStart
      (32 + 392 + MachO64Host.alignUp 8 (25 + installName.utf8ByteSize)) =
      MachO64Host.defaultCodeStart := by header_rfl
  have off : MachO64Host.alignUp MachO64Host.arm64PageSize
      (MachO64Host.defaultCodeStart + code.size) = 16384 := by
    rw [MachO64Host.alignUp,MachO64Host.arm64PageSize,MachO64Host.defaultCodeStart]
    simp only [beq_iff_eq]
    split <;> omega
  unfold MachO64Host.checkStandaloneMachO64 MachO64Host.parseMachO64Dylib
  simp only [macho,MachO64Host.writeHostMachO64Dylib,
    hn, Bool.false_eq_true, ↓reduceIte, start, off, CodeBuf.zeros, CodeBuf.put,
    ByteArray.toList_data_append, Array.toList_replicate]
  have pad (pre : Nat) (hpre : pre = 1024) :
      pre + code.data.toList.length + (16384 - (MachO64Host.defaultCodeStart + code.size)) = 16384 := by
    unfold MachO64Host.defaultCodeStart
    have h : code.data.toList.length = code.size := Array.length_toList
    omega
  simp only [List.length_append,List.length_replicate]
  rw [pad _ (by header_rfl)]
  header_rfl

#trjitt_verify_axioms elf_ok
#trjitt_verify_axioms macho_ok
end Sinter.Cert.UpfrontObjects
