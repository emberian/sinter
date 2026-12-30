/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.Arm64
import Arm.Exec

set_option autoImplicit false

namespace Sinter.Backend.Arm64
open Sinter.Ir Sinter.Backend

/-! ## 5. Authoritative `LNSym` (`Arm.Decode.decode_raw_inst` & `Arm.Exec.stepi`) Certification -/

/-- `LNSym` decoder certification for our spatial-SFI `AND X13, X13, X14` mask word, `ADD X0, X13, X14`,
    `SUB X0, X13, X14`, and `RET` (`0xD65F03C0`). -/
theorem decode_arm64_and64_x13_x14 :
    decode_raw_inst (encAndReg true x13 x13 x14).toBitVec =
      some (.DPR (.Logical_shifted_reg
        { sf := 1#1, opc := 0b00#2, shift := 0b00#2, N := 0#1,
          Rm := 14#5, imm6 := 0#6, Rn := 13#5, Rd := 13#5 })) := by
  decide +kernel

theorem decode_arm64_add64_x0_x13_x14 :
    decode_raw_inst (encAddReg true x0 x13 x14).toBitVec =
      some (.DPR (.Add_sub_shifted_reg
        { sf := 1#1, op := 0#1, S := 0#1, shift := 0b00#2,
          Rm := 14#5, imm6 := 0#6, Rn := 13#5, Rd := 0#5 })) := by
  decide +kernel

theorem decode_arm64_sub64_x0_x13_x14 :
    decode_raw_inst (encSubReg true x0 x13 x14).toBitVec =
      some (.DPR (.Add_sub_shifted_reg
        { sf := 1#1, op := 1#1, S := 0#1, shift := 0b00#2,
          Rm := 14#5, imm6 := 0#6, Rn := 13#5, Rd := 0#5 })) := by
  decide +kernel

theorem decode_arm64_ret :
    decode_raw_inst encRet.toBitVec =
      some (.BR (.Uncond_branch_reg
        { opc := 0b0010#4, op2 := 0b11111#5, op3 := 0b000000#6, Rn := 30#5, op4 := 0b00000#5 })) := by
  decide +kernel

/-- Full `LNSym` `Arm.Exec.stepi` execution theorem for our branchless spatial-SFI `AND X13, X13, X14`
    mask instruction: in ANY error-free `ArmState` `s` where `fetch_inst (read_pc s) s` holds
    `(encAndReg true x13 x13 x14).toBitVec`, `stepi s` advances `PC` by 4 bytes, updates `X13` to
    `read_gpr 64 13#5 s &&& read_gpr 64 14#5 s`, leaves `read_err = .None`, preserves `X18` (Apple Darwin!),
    `X19` (`arenas`), `X29` (`fp`), `X30` (`lr`), `SP` (`31#5`), and leaves memory `s.mem` untouched! -/
theorem step_arm64_and64_x13_x14 (s : ArmState)
    (herr : read_err s = StateError.None)
    (hfetch : fetch_inst (read_pc s) s = some (encAndReg true x13 x13 x14).toBitVec) :
    let s' := stepi s
    read_err s' = StateError.None ∧
    read_pc s' = read_pc s + 4#64 ∧
    r (StateField.GPR 13#5) s' = (r (StateField.GPR 13#5) s &&& r (StateField.GPR 14#5) s) ∧
    r (StateField.GPR 18#5) s' = r (StateField.GPR 18#5) s ∧
    r (StateField.GPR 19#5) s' = r (StateField.GPR 19#5) s ∧
    r (StateField.GPR 29#5) s' = r (StateField.GPR 29#5) s ∧
    r (StateField.GPR 30#5) s' = r (StateField.GPR 30#5) s ∧
    r (StateField.GPR 31#5) s' = r (StateField.GPR 31#5) s ∧
    s'.mem = s.mem := by
  unfold stepi
  dsimp only
  rw [herr]
  dsimp only
  rw [hfetch]
  dsimp only
  rw [decode_arm64_and64_x13_x14]
  dsimp only
  unfold exec_inst DPR.exec_logical_shifted_reg
  dsimp only
  simp [state_simp_rules, minimal_theory, bitvec_rules]
  exact herr

/-! ## 6. Large stack frames

The pinned Arm.Decode.DataProcRegInst lacks the extended-register class.
Keep the missing case separate and explicit. Only decode 64-bit ADD/SUB with
S=0, option=011 (UXTX), imm3=000, using Arm's bit matcher and ArmState. -/

structure AddSubUXTX where
  op : BitVec 1
  Rm : BitVec 5
  Rn : BitVec 5
  Rd : BitVec 5
  deriving DecidableEq

open BitVec in
def decodeAddSubUXTX (word : BitVec 32) : Option AddSubUXTX :=
  match_bv word with
  | [1, op:1, 0, 01011001, Rm:5, 011000, Rn:5, Rd:5] => some { op, Rm, Rn, Rd }
  | _ => none

def AddSubUXTX.exec (i : AddSubUXTX) (s : ArmState) : ArmState :=
  let a := read_gpr 64 i.Rn s
  let b := read_gpr_zr 64 i.Rm s
  write_gpr 64 i.Rd (if i.op = 1#1 then a - b else a + b) (write_pc (read_pc s + 4#64) s)

private def frameWord (bs : Encoding) (off : Nat) : BitVec 32 :=
  (Sinter.Ir.Slab.baReadU32LE (bs.write (CodeBuf.empty 0)).bytes off).toBitVec

theorem large_frame_adjustments (fb : Nat) (h : 4096 ≤ fb) :
    emitSubSp fb = encMovImm64 x13 fb.toUInt64 ++ Encoding.word 0xCB2D63FF ∧
    emitAddSp fb = encMovImm64 x13 fb.toUInt64 ++ Encoding.word 0x8B2D63FF := by
  simp only [emitSubSp, emitAddSp, ite_eq_right (show ¬ fb ≤ 4080 by omega)]
  exact ⟨rfl, rfl⟩

theorem decode_arm64_sub_sp_ext :
    (emitSubSp 4096).view = (Encoding.word 0xD282000D ++ Encoding.word 0xCB2D63FF).view ∧
    decodeAddSubUXTX (frameWord (emitSubSp 4096) 4) = some ⟨1#1, 13#5, 31#5, 31#5⟩ :=
  ⟨rfl, by decide +kernel⟩

theorem decode_arm64_add_sp_ext :
    (emitAddSp 4096).view = (Encoding.word 0xD282000D ++ Encoding.word 0x8B2D63FF).view ∧
    decodeAddSubUXTX (frameWord (emitAddSp 4096) 4) = some ⟨0#1, 13#5, 31#5, 31#5⟩ :=
  ⟨rfl, by decide +kernel⟩

/-- Record the precise boundary of the upstream decoder for both emitted words. -/
theorem arm_decode_sp_ext_unsupported :
    decode_raw_inst (frameWord (emitSubSp 4096) 4) = none ∧
    decode_raw_inst (frameWord (emitAddSp 4096) 4) = none := by decide +kernel

/-- Interpret MOVZ with Arm.Exec and the following UXTX word with the decoder above. -/
private def adjustedSp (bs : Encoding) (s : ArmState) : Option (BitVec 64) := do
  let mov ← decode_raw_inst (frameWord bs 0)
  let adj ← decodeAddSubUXTX (frameWord bs 4)
  return read_gpr 64 31#5 (adj.exec (exec_inst mov s))

theorem step_arm64_large_frame (s : ArmState) :
    adjustedSp (emitSubSp 4096) s = some (read_gpr 64 31#5 s - 4096#64) ∧
    adjustedSp (emitAddSp 4096) s = some (read_gpr 64 31#5 s + 4096#64) := by
  have mov : decode_raw_inst 0xD282000D#32 =
      some (.DPI (.Move_wide_imm { sf := 1#1, opc := 0b10#2, hw := 0#2,
                                   imm16 := 4096#16, Rd := 13#5 })) := by decide +kernel
  unfold adjustedSp
  rw [decode_arm64_sub_sp_ext.2, decode_arm64_add_sp_ext.2,
      show frameWord (emitSubSp 4096) 0 = 0xD282000D#32 from rfl,
      show frameWord (emitAddSp 4096) 0 = 0xD282000D#32 from rfl, mov]
  simp [AddSubUXTX.exec, exec_inst, DPI.exec_move_wide_imm, state_simp_rules,
    minimal_theory, bitvec_rules]
  <;> rfl

/-- Probe 3. The old SUB decodes as shifted-register, reads XZR and discards
    its result. The only state change is advancing the program counter. -/
theorem tooth_shifted_reg_31_is_xzr_not_sp (s : ArmState) :
    let old := (encSubReg true xsp xsp x13).toBitVec
    decodeAddSubUXTX old = none ∧
    decode_raw_inst old = some (.DPR (.Add_sub_shifted_reg
      { sf := 1#1, op := 1#1, S := 0#1, shift := 0#2,
        Rm := 13#5, imm6 := 0#6, Rn := 31#5, Rd := 31#5 })) ∧
    (decode_raw_inst old).map (fun i => exec_inst i s) = some (write_pc (read_pc s + 4#64) s) := by
  dsimp only
  exact ⟨by decide +kernel, by decide +kernel, rfl⟩

end Sinter.Backend.Arm64
