/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.NativeIsaSim

/-! The compare core, independent of operand allocation and spill traffic. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

namespace Sinter.Assurance.Compare
open Sinter.Ir Sinter.Backend Sinter.Cert.Compositional
open Trjitt.Tactics.LnsymSim

private abbrev reg (d : UInt8) := BitVec.ofNat 5 d.toNat
private abbrev cond (cc : CmpCond) := BitVec.ofNat 4 (Arm64.armCondCode cc).toNat
private abbrev bytes (w : UInt32) := (Encoding.word w).view

private theorem field (d : UInt8) :
    ((d &&& 31).toUInt32).toBitVec = (reg d).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [UInt32.toNat_toBitVec,UInt8.toNat_toUInt32,UInt8.toNat_and,reg,
    show (31 : UInt8).toNat = 2^5 - 1 from rfl,Nat.and_two_pow_sub_one_eq_mod,
    BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  omega

private theorem decodeSelect (d : UInt8) (cc : CmpCond) :
    decode_raw_inst (Arm64.encCsel64 d 13 31 (Arm64.armCondCode cc)).toBitVec =
      some (.DPR (.Conditional_select {
        sf := 1, op := 0, S := 0, Rm := 31, cond := cond cc, op2 := 0, Rn := 13, Rd := reg d })) := by
  have shape : (Arm64.encCsel64 d 13 31 (Arm64.armCondCode cc)).toBitVec =
      0x9a9f0000#32 ||| ((cond cc).setWidth 32 <<< 12) ||| 0x1a0#32 ||| (reg d).setWidth 32 := by
    change ((0x9a9f0000 : UInt32) ||| ((Arm64.armCondCode cc &&& 15) <<< 12) |||
      0x1a0 ||| (d &&& 31).toUInt32).toBitVec = _
    simp only [UInt32.toBitVec_or,field]
    cases cc <;> rfl
  rw [shape]
  generalize reg d = dst
  generalize cond cc = c
  trjitt_lnsym_decode

private theorem decodeCmp (wide : Bool) (a b : UInt8) :
    decode_raw_inst (Arm64.encCmpReg wide a b).toBitVec =
      some (.DPR (.Add_sub_shifted_reg {
        sf := BitVec.ofBool wide, op := 1, S := 1, shift := 0,
        Rm := reg b, imm6 := 0, Rn := reg a, Rd := 31 })) := by
  have shape : (Arm64.encCmpReg wide a b).toBitVec =
      (if wide then 0xeb00001f#32 else 0x6b00001f#32) |||
      ((reg b).setWidth 32 <<< 16) ||| ((reg a).setWidth 32 <<< 5) := by
    change ((if wide then 0xeb00001f else 0x6b00001f : UInt32) |||
      ((b &&& 31).toUInt32 <<< 16) ||| ((a &&& 31).toUInt32 <<< 5)).toBitVec = _
    simp only [UInt32.toBitVec_or,UInt32.toBitVec_shiftLeft,field]
    cases wide <;> rfl
  rw [shape]
  generalize reg a = rn
  generalize reg b = rm
  cases wide <;> simp only [Bool.false_eq_true,↓reduceIte,BitVec.ofBool] <;> trjitt_lnsym_decode

/-- Any incoming flags, including those set by the fused CMP-immediate
    path. MOVZ preserves them for CSEL. Only X13 and the destination change. -/
theorem materialize (s : ArmState) (pc : Nat) (d : UInt8) (cc : CmpCond)
    (dst : d.toNat < 31) (ok : read_err s = .None) (pos : read_pc s = BitVec.ofNat 64 pc)
    (loaded : ArmBytesAt s pc (Arm64.encCset64 d cc).view) :
    let t := stepi (stepi s)
    read_err t = .None ∧ read_pc t = BitVec.ofNat 64 (pc+8) ∧
    t.program = s.program ∧ t.mem = s.mem ∧
    read_gpr 64 (reg d) t = (if ConditionHolds (cond cc) s then 1 else 0) ∧
    ∀ i, i ≠ reg d → i ≠ 13 → read_gpr 64 i t = read_gpr 64 i s := by
  have ne : reg d ≠ 31#5 := by
    intro e
    have := congrArg BitVec.toNat e
    simp [reg,Nat.mod_eq_of_lt (by omega : d.toNat < 32)] at this
    omega
  have shape : (Arm64.encCset64 d cc).view =
      bytes 0xd280002d ++ bytes (Arm64.encCsel64 d 13 31 (Arm64.armCondCode cc)) := by
    rw [Arm64.encCset64,Arm64.materializeCond,Encoding.view_append]
    rfl
  rw [shape] at loaded
  obtain ⟨fetch,tail⟩ := loaded.head_wBytes
  have dz : decode_raw_inst 0xd280002d#32 =
      some (.DPI (.Move_wide_imm {sf := 1,opc := 2,hw := 0,imm16 := 1,Rd := 13})) := by decide +kernel
  have first := stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ ok pos fetch dz
  have mid : stepi s = write_pc (read_pc s + 4) (write_gpr 64 13 1 s) := by
    rw [first]
    simp [exec_inst,state_simp_rules,minimal_theory,bitvec_rules] <;> rfl
  have state : read_err (stepi s) = .None ∧ read_pc (stepi s) = BitVec.ofNat 64 (pc+4) ∧
      (stepi s).program = s.program := by
    rw [mid]
    unfold read_pc at pos
    unfold read_err at ok
    simp [state_simp_rules,minimal_theory,BitVec.ofNat_add,ok,pos]
  have second := stepi_eq_of_fetch_inst_of_decode_raw_inst (stepi s) _ _ _ state.1 state.2.1
    (tail.of_program_eq state.2.2).single_wBytes (decodeSelect d cc)
  have flags : ConditionHolds (cond cc) (stepi s) = ConditionHolds (cond cc) s := by
    rw [mid]
    with_unfolding_all rfl
  dsimp only
  rw [second]
  simp only [exec_inst,DPR.exec_conditional_select,flags]
  rw [mid]
  unfold read_pc at pos
  unfold read_err at ok
  simp [state_simp_rules,minimal_theory,bitvec_rules,BitVec.ofNat_add,ne,ok,pos,BitVec.add_assoc]
  intro i di si
  rw [r_of_w_different (by simp [di]), r_of_w_different (by simp),
    r_of_w_different (by simp [si])]

/-- Both register widths and every comparison predicate, including
    aliases. The inputs may be scratch registers loaded from spills. -/
theorem clean (s : ArmState) (pc : Nat) (a b d : UInt8) (cc : CmpCond) (wide : Bool)
    (dst : d.toNat < 31) (ok : read_err s = .None) (pos : read_pc s = BitVec.ofNat 64 pc)
    (loaded : ArmBytesAt s pc
      (Encoding.word (Arm64.encCmpReg wide a b) ++ Arm64.encCset64 d cc).view) :
    let t := stepi (stepi (stepi s))
    read_err t = .None ∧ read_pc t = BitVec.ofNat 64 (pc+12) ∧
      t.program = s.program ∧ t.mem = s.mem := by
  rw [Encoding.view_append] at loaded
  obtain ⟨fetch,tail⟩ := loaded.head_wBytes
  have step := stepi_eq_of_fetch_inst_of_decode_raw_inst s _ _ _ ok pos fetch (decodeCmp wide a b)
  have state : read_err (stepi s) = .None ∧ read_pc (stepi s) = BitVec.ofNat 64 (pc+4) ∧
      (stepi s).program = s.program ∧ (stepi s).mem = s.mem := by
    rw [step]
    unfold read_pc at pos
    unfold read_err at ok
    cases wide <;> simp [exec_inst,state_simp_rules,minimal_theory,bitvec_rules,BitVec.ofNat_add,ok,pos]
  obtain ⟨err,q,pr,mem⟩ := state
  obtain ⟨done,pc',pr',mem',_⟩ := materialize _ _ d cc dst err q (tail.of_program_eq pr)
  exact ⟨done,pc',pr'.trans pr,mem'.trans mem⟩

/-- Recover the three words from actual register-resident slot emission.
    The native checker replays this same template at the witness offset. -/
theorem body {fn : SinterFunc} {p : AllocPlan} {fo : Array Nat} {pc : Nat}
    {dst x y : VReg} {a b d : UInt8} {cc : CmpCond} {is32 : Bool}
    {s : ArmState} {enc : Encoding}
    (dx : p.locOf x = .physGpr a) (dy : p.locOf y = .physGpr b)
    (dd : p.locOf dst = .physGpr d)
    (em : Arm64.emitBodySlot? fn p fo pc (.cmp cc is32 dst x y) = some enc)
    (ok : read_err s = .None) (pos : read_pc s = BitVec.ofNat 64 pc)
    (loaded : ArmBytesAt s pc enc.view) :
    let t := stepi (stepi (stepi s))
    enc.length = 12 ∧ read_err t = .None ∧ read_pc t = BitVec.ofNat 64 (pc+enc.length) ∧
      t.program = s.program ∧ t.mem = s.mem := by
  simp only [Arm64.emitBodySlot?,Arm64.emitBodySlotWith?,Arm64.gprInput,Arm64.gprOutput,
    dx,dy,dd] at em
  cases em
  refine ⟨rfl,?_⟩
  apply clean s pc (Arm64.physGprOf a) (Arm64.physGprOf b) _ cc (!is32)
    (arm_physGprOf_lt_31 d) ok pos
  simpa only [Encoding.view_append,Encoding.view_nil,List.nil_append,List.append_nil] using loaded

end Sinter.Assurance.Compare
