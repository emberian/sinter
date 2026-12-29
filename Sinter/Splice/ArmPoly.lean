-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Splice.VectorOps
import Trjitt.Tactics.LnsymSim

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1600000
namespace Sinter.Splice.A64
open Trjitt.Tactics.LnsymSim

theorem lsb_one (x : Limb) (i : Nat) : (BitVec.lsb x i = 1) ↔ x.getLsbD i := by
  rw [BitVec.eq_of_getLsbD_eq_iff]
  constructor
  · intro h; simpa [BitVec.lsb] using h 0 (by decide)
  · intro h j hj
    have : j = 0 := by omega
    simp [this, BitVec.lsb, h]

theorem poly_loop (x y : Limb) (i : Nat) (h : i ≤ 64) :
    DPSFP.polynomial_mult_aux (n := 64) i (raw x y i) x (widen y) = clmul64 x y := by
  rw [DPSFP.polynomial_mult_aux]
  split
  · have : i = 64 := by omega
    subst i; rfl
  · simp only [lsb_one]
    exact poly_loop x y (i+1) (by omega)
termination_by 64 - i

theorem poly_mul (x y : Limb) : DPSFP.polynomial_mult x y = clmul64 x y :=
  poly_loop x y 0 (by decide)

theorem pmull_op (x y : Limb) :
    DPSFP.pmull_op 0 64 1 x y 0 = clmul64 x y := by
  rw [DPSFP.pmull_op, ite_eq_right (by decide), DPSFP.pmull_op, ite_eq_left (by decide)]
  change BitVec.partInstall 0 128 (DPSFP.polynomial_mult
    (x.extractLsb' 0 64) (y.extractLsb' 0 64)) 0 = _
  rw [BitVec.partInstall_eq, BitVec.extractLsb'_eq_self, BitVec.extractLsb'_eq_self, poly_mul]

abbrev V := BitVec 5
abbrev Word := BitVec 32
def rr (base : Word) (d n m : V) : Word :=
  base ||| (m.setWidth 32 <<< 16) ||| (n.setWidth 32 <<< 5) ||| d.setWidth 32

def encode (op : Op) (d s : V) : Word :=
  match op with
  | .pmul => rr 0x0ee0e000 d d s
  | .copy => rr 0x4ea01c00 d s s
  | .swap => rr 0x6e004000 d s s
  | .xor => rr 0x6e201c00 d d s

def decoded (op : Op) (d s : V) : ArmInst :=
  match op with
  | .pmul => .DPSFP (.Advanced_simd_three_different
      { Q := 0, U := 0, size := 3, Rm := s, opcode := 14, Rn := d, Rd := d })
  | .copy => .DPSFP (.Advanced_simd_three_same
      { Q := 1, U := 0, size := 2, Rm := s, opcode := 3, Rn := s, Rd := d })
  | .swap => .DPSFP (.Advanced_simd_extract
      { Q := 1, op2 := 0, Rm := s, imm4 := 8, Rn := s, Rd := d })
  | .xor => .DPSFP (.Advanced_simd_three_same
      { Q := 1, U := 1, size := 0, Rm := s, opcode := 3, Rn := d, Rd := d })



theorem decode (op : Op) (d s : V) :
    decode_raw_inst (encode op d s) = some (decoded op d s) := by
  cases op <;> simp only [encode, rr, decoded, decode_raw_inst, decode_data_proc_sfp,
      Trjitt.Tactics.bv_zeroExtend_eq_setWidth, Trjitt.Tactics.bv_extractLsb'_or,
      trjittLnsymExtractSimproc, BitVec.reduceOr, BitVec.zero_or, BitVec.or_zero,
      BitVec.reduceEq, BitVec.reduceNe, trjittBvBeqConstSimproc,
      Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, ite_true, ite_false] <;> try rfl

theorem swap_ext (x : F) : (x ++ x).extractLsb' 64 128 = swap64 x := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i h
  unfold swap64
  rw [BitVec.getLsbD_extractLsb', bits_append x x, bits_append (lo x) (hi x)]
  by_cases e : i < 64
  · simp [bits_append, ← BitVec.getLsbD_eq_getElem, swap64, hi, h, e, show 64+i < 128 by omega]
  · simp [bits_append, ← BitVec.getLsbD_eq_getElem, swap64, lo, h, e, show ¬64+i < 128 by omega, show 64+i-128 = i-64 by omega,
      show i - 64 < 64 by omega]

def put (s : ArmState) (d : V) (v : F) :=
  let t := write_sfp 128 d v s
  write_pc (read_pc t + 4) t

theorem exec (op : Op) (d m : V) (s : ArmState) :
    exec_inst (decoded op d m) s =
      put s d (op.eval (read_sfp 128 d s) (read_sfp 128 m s)) := by
  cases op with
  | xor => rfl
  | copy =>
    change put s d (read_sfp 128 m s ||| read_sfp 128 m s) = _
    rw [BitVec.or_self]; rfl
  | swap =>
    change put s d ((read_sfp 128 m s ++ read_sfp 128 m s).extractLsb' 64 128) = _
    rw [swap_ext]; rfl
  | pmul =>
    with_unfolding_all change put s d (DPSFP.pmull_op 0 64 1 (lo (read_sfp 128 d s)) (lo (read_sfp 128 m s)) 0) = _
    rw [pmull_op]; rfl

theorem step (op : Op) (d m : V) (s : ArmState)
    (ok : read_err s = .None) (h : fetch_inst (read_pc s) s = some (encode op d m)) :
    stepi s = put s d (op.eval (read_sfp 128 d s) (read_sfp 128 m s)) := by
  simp only [stepi, ok, h, decode, exec]

#trjitt_verify_axioms lsb_one
#trjitt_verify_axioms poly_loop
#trjitt_verify_axioms poly_mul
#trjitt_verify_axioms pmull_op
#trjitt_verify_axioms decode
#trjitt_verify_axioms swap_ext
#trjitt_verify_axioms exec
#trjitt_verify_axioms step
end Sinter.Splice.A64
