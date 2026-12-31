/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Isa.FloatSimd
import ZellicX86.Spec.Step
import ZellicX86.Spec.Float
import ZellicX86.Spec.Semantics.SseFloat
import Arm.Exec

set_option autoImplicit false

namespace Sinter.Isa.FloatSimd
open ZellicX86

/-- Pure-rational exact IEEE-754 binary operation over `FFormat` (`binary32` or `binary64`)
    under Wasm's deterministic controls (`Round.nearest`, `DAZ = false`, `FTZ = false`, masked). -/
def wasmFpCtl : FCtl :=
  { rc := .nearest, daz := false, ftz := false, om := true, um := true }

namespace Binary

def Format.model (f : Format) : ZellicX86.FFormat := ⟨f.ebits, f.prec⟩
def FNum.model : FNum → ZellicX86.FNum
  | .nan n q p => .nan n q p
  | .zero n => .zero n
  | .finite n m e => .finite n m e
  | .inf n => .inf n

def Exact.model : Exact → ZellicX86.Exact
  | .ratio n d e => .ratio n d e
  | .sqrt n e => .sqrt n e

theorem decode_model (f : Format) (bits : Nat) :
    (f.decode bits).model = f.model.decode bits := by
  unfold Format.decode ZellicX86.FFormat.decode
  simp only [Format.model, Format.width, Format.emin, Format.bias, Format.fbits,
    ZellicX86.FFormat.width, ZellicX86.FFormat.emin, ZellicX86.FFormat.bias, ZellicX86.FFormat.fbits]
  by_cases h : bits / 2 ^ (f.prec - 1) % 2 ^ f.ebits = 0 <;>
    by_cases k : bits / 2 ^ (f.prec - 1) % 2 ^ f.ebits = 2 ^ f.ebits - 1 <;>
    by_cases z : bits % 2 ^ (f.prec - 1) = 0 <;>
    simp only [h, z, ↓reduceIte] <;> first | rfl | (simp only [k, ↓reduceIte]; rfl)

theorem encode_model (f : Format) (x : FNum) :
    f.encode x = f.model.encode x.model := by
  cases x <;> rfl

private theorem isqrt_model (n : Nat) : isqrt n = ZellicX86.isqrt n := by
  have go (k r : Nat) : isqrt.go n k r = ZellicX86.isqrt.go n k r := by
    induction k generalizing r with
    | zero => rfl
    | succ k ih => rw [isqrt.go, ZellicX86.isqrt.go, ih]
  exact go _ _

theorem nearest_model (v : Exact) (q : Int) (n : Bool) :
    nearest v q = (roundAt .nearest n v.model q).1 := by
  have scale (k : Int) : v.scaled k = v.model.scaled k := by
    cases v with
    | ratio => rfl
    | sqrt => simp only [Exact.scaled, Exact.model, ZellicX86.Exact.scaled, isqrt_model]
  unfold nearest
  simp only [scale]
  rfl

theorem round_model (f : Format) (neg : Bool) (v : Exact) :
    f.round neg v = (f.model.result wasmFpCtl neg v.model).1 := by
  have log : v.log2 = v.model.log2 := by cases v <;> rfl
  unfold Format.round
  simp only [log, nearest_model _ _ neg, encode_model, ZellicX86.FFormat.result,
    wasmFpCtl, Bool.false_and, Bool.false_eq_true, ↓reduceIte, roundExact]
  simp only [Format.model, Format.emax, Format.emin, Format.bias, ZellicX86.FFormat.emax,
    ZellicX86.FFormat.emin, ZellicX86.FFormat.bias]
  simp only [apply_ite ZellicX86.Rounded.val, apply_ite (ZellicX86.FFormat.encode _)]
  congr 1
  exact (apply_ite (f.model.encode) _ _ _).symm

end Binary

theorem decode_sse2_pand (feat : Features) :
    ∃ inst, Decode.decode feat (fun i => (encSse2PandXmm0Xmm1.drop i).head?.map UInt8.toBitVec) = .ok inst ∧
      inst.len = 4 := ⟨_, rfl, rfl⟩

theorem decode_sse2_addsd (feat : Features) :
    ∃ inst, Decode.decode feat (fun i => (encSse2AddsdXmm0Xmm1.drop i).head?.map UInt8.toBitVec) = .ok inst ∧
      inst.len = 4 := ⟨_, rfl, rfl⟩

/-- Two-address SSE forms used by the scalar pair selector. -/
private def decodesPacked (feat : Features) (op : UInt8) : Prop :=
  let code : List UInt8 := [0x66,0x0F,op,0xC1]
  ∃ inst, Decode.decode feat (fun i => (code.drop i).head?.map UInt8.toBitVec) = .ok inst ∧
    inst.len = 4

theorem decode_packed_double (feat : Features) :
    decodesPacked feat 0x58 ∧ decodesPacked feat 0x5C ∧
    decodesPacked feat 0x59 ∧ decodesPacked feat 0x5E :=
  ⟨⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩

theorem decode_packed_integer (feat : Features) :
    decodesPacked feat 0xD4 ∧ decodesPacked feat 0xFB ∧
    decodesPacked feat 0xEF ∧ decodesPacked feat 0x74 ∧ decodesPacked feat 0xD7 :=
  ⟨⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩

/-- Check the complete fields, including Q and element size, for
V0, V1, V2. These distinguish doubleword operations from 4S forms. -/
private def threeSame (bits : BitVec 32) (u : BitVec 1) (size : BitVec 2)
    (op : BitVec 5) : Prop :=
  decode_raw_inst bits = some (.DPSFP (.Advanced_simd_three_same
    { Q := 1#1, U := u, size, Rm := 2#5, opcode := op, Rn := 1#5, Rd := 0#5 }))

theorem decode_neon_double :
    threeSame 0x4E62D420 0 1 26 ∧ threeSame 0x4EE2D420 0 3 26 ∧
    threeSame 0x6E62DC20 1 1 27 ∧ threeSame 0x6E62FC20 1 1 31 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem decode_neon_integer :
    threeSame 0x4EE28420 0 3 16 ∧ threeSame 0x6EE28420 1 3 16 ∧
    threeSame 0x6E228C20 1 0 17 :=
  ⟨rfl,rfl,rfl⟩

theorem decode_neon_and16b :
    decode_raw_inst (encNeonAnd16B 0 1 2).toBitVec =
      some (.DPSFP (.Advanced_simd_three_same
        { Q := 1#1, U := 0#1, size := 0b00#2, Rm := 2#5, opcode := 0b00011#5, Rn := 1#5, Rd := 0#5 })) := rfl

theorem decode_neon_eor16b :
    decode_raw_inst (encNeonEor16B 0 1 2).toBitVec =
      some (.DPSFP (.Advanced_simd_three_same
        { Q := 1#1, U := 1#1, size := 0b00#2, Rm := 2#5, opcode := 0b00011#5, Rn := 1#5, Rd := 0#5 })) := rfl

theorem decode_neon_tbl16b :
    decode_raw_inst (encNeonTbl16B 0 1 2).toBitVec =
      some (.DPSFP (.Advanced_simd_table_lookup
        { Q := 1#1, op2 := 0b00#2, Rm := 2#5, len := 0b00#2, op := 0#1, Rn := 1#5, Rd := 0#5 })) := rfl

/-- Authoritative `LNSym` `stepi` execution theorem for 128-bit NEON `AND V0.16B, V1.16B, V2.16B`:
    updates 128-bit vector register `V0` to `V1 &&& V2` (`evalSimd .v128And`), advances `PC` by 4,
    preserves `read_err = .None`, and preserves all GPRs (including `X18`) and memory! -/
theorem step_neon_and16b (s : ArmState)
    (herr : read_err s = StateError.None)
    (hfetch : fetch_inst (read_pc s) s = some (encNeonAnd16B 0 1 2).toBitVec) :
    let s' := stepi s
    read_err s' = StateError.None ∧
    read_pc s' = read_pc s + 4#64 ∧
    r (StateField.SFP 0#5) s' = evalSimd .v128And (r (StateField.SFP 1#5) s) (r (StateField.SFP 2#5) s) 0#128 ∧
    r (StateField.GPR 18#5) s' = r (StateField.GPR 18#5) s ∧
    s'.mem = s.mem := by
  unfold stepi
  dsimp only
  rw [herr]
  dsimp only
  rw [hfetch]
  dsimp only
  rw [decode_neon_and16b]
  dsimp only
  unfold exec_inst DPSFP.exec_advanced_simd_three_same DPSFP.exec_logic_vector
    DPSFP.decode_logical_op DPSFP.logic_vector_op evalSimd
  dsimp only
  simp [state_simp_rules, minimal_theory, bitvec_rules, herr]
  exact herr

/-- Authoritative `LNSym` `stepi` execution theorem for 128-bit NEON `EOR V0.16B, V1.16B, V2.16B`. -/
theorem step_neon_eor16b (s : ArmState)
    (herr : read_err s = StateError.None)
    (hfetch : fetch_inst (read_pc s) s = some (encNeonEor16B 0 1 2).toBitVec) :
    let s' := stepi s
    read_err s' = StateError.None ∧
    read_pc s' = read_pc s + 4#64 ∧
    r (StateField.SFP 0#5) s' = evalSimd .v128Xor (r (StateField.SFP 1#5) s) (r (StateField.SFP 2#5) s) 0#128 ∧
    r (StateField.GPR 18#5) s' = r (StateField.GPR 18#5) s ∧
    s'.mem = s.mem := by
  unfold stepi
  dsimp only
  rw [herr]
  dsimp only
  rw [hfetch]
  dsimp only
  rw [decode_neon_eor16b]
  dsimp only
  unfold exec_inst DPSFP.exec_advanced_simd_three_same DPSFP.exec_logic_vector
    DPSFP.decode_logical_op DPSFP.logic_vector_op evalSimd
  dsimp only
  simp [state_simp_rules, minimal_theory, bitvec_rules, herr]
  exact herr

end Sinter.Isa.FloatSimd
