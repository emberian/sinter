/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64Control

/-! The direct, ordinary conditional branch template. Either successor
    can be the fallthrough. Both parameter lists are empty. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace Sinter.Assurance.Control
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional

private theorem empty (p : AllocPlan) (fs : List VReg) :
    Arm64.emitParallelMoves p p [] fs = Encoding.nil := by
  have no (bank : Bool) : scheduleParallelMoves p p [] fs bank = [] := by
    unfold scheduleParallelMoves
    rw [← MoveQueue.schedule_eq]
    simp [scheduleParallelMovesSpec,scheduleParallelMovesSpec.loop]
  unfold Arm64.emitParallelMoves
  rw [no,no]
  rfl

/-- The target in the offset table is absolute, including in non-entry
    procedures. A taken CBNZ leads to the true edge, a taken CBZ to the
    false edge. All SSA locations are untouched. -/
theorem brCond {p : AllocPlan} {fn : SinterFunc} {fo bo : Array Nat}
    {pc dest bi : Nat} {nxt dst c tok toff foff : UInt16} {info : BranchInfo}
    {i : UInt8} {nz : Bool} {enc : Encoding} {rs : Array UInt64} {s : ArmState}
    (ordinary : info.atReg c = .ordinary)
    (testLoc : p.locOf c = .physGpr i)
    (argsT : fn.getArgs toff 0 = some []) (argsF : fn.getArgs foff 0 = some [])
    (straight : info.redirect nxt = nxt) (direct : info.redirect dst = dst)
    (fall : info.falls bi nxt = true) (branch : info.falls bi dst = false)
    (label : bo[dst.toNat]? = some dest) (next : bo[nxt.toNat]? = some (pc+4))
    (ops : fn.numOps.toNat < 4096) (slab : fn.argsSlab.size < 16384)
    (emitted : Arm64.emitTermSlot? fn p fo bo pc
      (.brCond c (if nz then dst else nxt) toff 0 (if nz then nxt else dst) foff 0 tok)
      bi info = some enc)
    (ok : read_err s = .None) (pos : read_pc s = BitVec.ofNat 64 pc)
    (input : locValArm64 p s c = some (rdReg rs c).toBitVec)
    (bytes : ArmBytesAt s pc enc.view)
    (align : pc % 4 = dest % 4) (lo : pc ≤ dest + 1048576) (hi : dest < pc + 1048576) :
    let tgt := if (rdReg rs c != 0) = nz then dst else nxt
    ∃ off, bo[tgt.toNat]? = some off ∧ stepi s = write_pc (BitVec.ofNat 64 off) s ∧
      ∀ v, locValArm64 p (stepi s) v = locValArm64 p s v := by
  have lt := (Array.getElem?_eq_some_iff.mp label).choose
  have len : Encoding.nil.length = 0 := rfl
  have view : enc.view = (Encoding.word (testWord (Arm64.physGprOf i) nz ((dest : Int) - pc))).view := by
    have lower : ¬ ((dest : Int) - pc < -1048576) := by omega
    have upper : ¬ ((dest : Int) - pc ≥ 1048576) := by omega
    cases nz <;>
      simp only [Arm64.emitTermSlot?,argsT,argsF,Option.getD_some,empty,straight,direct,
        ordinary,Arm64.gprInput,testLoc,fall,branch,Encoding.isEmpty,len,Nat.add_zero,
        beq_self_eq_true,Bool.not_true,Bool.false_and,Bool.false_or,Bool.true_or,
        Bool.false_eq_true,↓reduceIte,decide_eq_true ops,decide_eq_true slab,
        Bool.true_and,Bool.and_false,lt,decide_eq_true lt,label,decide_eq_false lower,decide_eq_false upper,
        Option.some.injEq] at emitted <;>
      rw [← emitted] <;> simp only [Encoding.view_append, Encoding.view_nil,
        List.nil_append,List.append_nil] <;> rfl
  rw [view] at bytes
  have eq : (Arm64.physGprOf i).toBitVec.setWidth 5 = BitVec.ofNat 5 (Arm64.physGprOf i).toNat := by
    apply BitVec.eq_of_toNat_eq
    simp
  simp only [locValArm64,testLoc] at input
  split at input <;> try contradiction
  have reg := Option.some.inj input
  have st := test s _ nz pc dest (arm_physGprOf_lt_31 i) ok pos bytes.single_wBytes align lo hi
  rw [eq,reg] at st
  change stepi s = write_pc (BitVec.ofNat 64 (if (rdReg rs c != 0) = nz then dest else pc+4)) s at st
  refine ⟨_,?_,st,?_⟩
  · split <;> assumption
  · intro v
    rw [st]
    unfold locValArm64
    cases p.locOf v <;> simp [state_simp_rules,minimal_theory]

end Sinter.Assurance.Control
