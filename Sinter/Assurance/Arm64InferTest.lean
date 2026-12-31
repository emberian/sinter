/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64PlacedLoop
import Sinter.Assurance.Arm64Alu

/-! Exercise an automatically certified cyclic parallel copy. The order
of the two operands is observable because the loop exits by subtraction.
Also certify the entire two-register ALU family through emission. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
namespace Sinter.Assurance.Native.ArmLoader
open Sinter.Ir Sinter.Backend Sinter.Cert

def rotate : SinterModule :=
  { funcs := #[Example.spin, SinterFunc.ofSlots "rotate" 3 .i64
      #[.i64,.i64,.i64,.tok,.i64,.i64,.i64,.tok,.tok,.i64,.tok,.i64]
      #[⟨0,1,0,3,3⟩,⟨1,3,3,3,7⟩,⟨3,5,0,0,8⟩,⟨5,7,0,0,10⟩]
      #[.br 1 0 3 3,.observePt 1 7,.brCond 6 2 0 0 3 0 0 7,
        .aluImm .sub64 9 6 1,.br 1 6 3 8,.alu .sub64 11 4 5,.ret .i64 11 10]
      #[0,1,2,4,5,6,5,4,9]],entryFunc := 1 }

theorem rotate_checked : Checked rotate 4 :=
  checked_emission _ _ (by decide +kernel) (by decide +kernel)

/-- Change the last copy in the swap to read the overwritten source. -/
theorem rotate_mutation : rejected rotate 34 2 = true := by decide +kernel

private def header (a b k x y n prev : UInt64) (vs : Arenas) (snaps : List ObserveSnap) : ExecState :=
  {funcId := 1,blkId := 1,pc := 1,regs := #[a,b,k,0,x,y,n,0,0,prev,0,0],
   regsHi := Array.replicate 12 0,frames := [],arenas := vs,snaps}

private theorem lap (a b k x y n prev : UInt64) (nz : n ≠ 0) (vs : Arenas)
    (snaps : List ObserveSnap) (fuel : Nat) :
    let cur := header a b k x y n prev vs snaps
    runSteps (fuel+4) rotate cur =
      runSteps fuel rotate (header a b k y x (n-1) (n-1) vs (snaps ++ [Examples.observe cur])) := by
  let cur := header a b k x y n prev vs snaps
  let st := {cur with pc := 2,snaps := snaps ++ [Examples.observe cur]}
  have hf : st.funcId.toNat < rotate.funcs.size := by change 1 < 2; decide
  have hb : st.blkId.toNat < rotate.funcs[st.funcId.toNat].blocks.size := by change 1 < 4; decide
  have sl : rotate.funcs[st.funcId.toNat].getSlot? st.pc.toNat =
      some (.brCond 6 2 0 0 3 0 0 7) := by witness_refl
  have test : (rdReg st.regs 6 != 0) = true := bne_iff_ne.mpr nz
  have one : stepState rotate st = some (.next {st with blkId := 2,pc := 3}) := by
    unfold stepState stepWith
    rw [dite_eq_left hf,dite_eq_left hb,sl]
    simp only [test,↓reduceIte]
    witness_refl
  refine Eq.trans (b := runSteps (fuel+3) rotate st) ?_ ?_
  · witness_refl
  rw [runSteps,one]
  witness_refl

def difference (x y n : UInt64) := if n.toNat % 2 = 0 then x-y else y-x

private theorem laps (a b k x y n prev : UInt64) (vs : Arenas) (snaps : List ObserveSnap) :
    ∃ sn, runSteps (4*n.toNat+4) rotate (header a b k x y n prev vs snaps) =
      some (.returned (difference x y n) vs sn) := by
  by_cases zero : n = 0
  · subst n
    exact ⟨snaps ++ [Examples.observe (header a b k x y 0 prev vs snaps)],by witness_refl⟩
  have nz : n.toNat ≠ 0 := fun h => zero (UInt64.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
  have dec : (n-1).toNat = n.toNat-1 := by
    rw [UInt64.toNat_sub]
    have := n.toNat_lt
    simp only [show (1 : UInt64).toNat = 1 from rfl]
    omega
  have parity : difference x y n = difference y x (n-1) := by
    unfold difference
    rw [dec]
    split <;> split <;> first | rfl | omega
  rw [show 4*n.toNat+4 = (4*(n-1).toNat+4)+4 by omega,lap _ _ _ _ _ _ _ zero,parity]
  exact laps _ _ _ _ _ _ _ _ _
termination_by n.toNat
decreasing_by omega

theorem rotate_source (x y n : UInt64) (vs : Arenas) :
    ∃ sn, evalModule (4*n.toNat+5) rotate [x,y,n] vs = some (.returned (difference x y n) vs sn) := by
  obtain ⟨sn,ev⟩ := laps x y n x y n 0 vs []
  refine ⟨sn,Eq.trans ?_ ev⟩
  witness_refl

/-- All operands and trip counts, all legal raw and file placements.
The physical swap is checked once, independent of how often it runs. -/
theorem rotate_execution (x y n : UInt64) {code w origin img vs reserve}
    (em : Arm64.emitModuleArm64 rotate = some (code,w))
    (map : AMapping code w.funcs[rotate.entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (place : ∃ table sp, Placement.arm64 origin img code [x,y,n] vs reserve table sp) :
    ∃ sn, evalModule (4*n.toNat+5) rotate [x,y,n] vs = some (.returned (difference x y n) vs sn) ∧
      ∃ s : ArmState,
        Placement.arm64 origin img code [x,y,n] vs reserve (read_gpr 64 0 s) (read_gpr 64 31 s) ∧
        AExecutionFrom origin img code w.funcs[rotate.entryFunc.toNat]!.entryOff
          [x,y,n] vs (.returned (difference x y n) vs sn) s := by
  obtain ⟨sn,ev⟩ := rotate_source x y n vs
  exact ⟨sn,ev,validate_sound em (rotate_checked.validated em) map iso place ev⟩

def arithmetic (op : Cfg.A.Bin) : SinterModule :=
  { funcs := #[SinterFunc.ofSlots "binary" 2 .i64 #[.i64,.i64,.tok,.i64]
      #[⟨0,2,0,2,2⟩] #[.alu op.op 3 0 1,.ret .i64 3 2] #[0,1]],entryFunc := 0 }

/-- Isolate each emitted module's reduction so the kernel releases its
allocation and decoder caches before starting the next operation. -/
theorem arithmetic_checked (op : Cfg.A.Bin) : Checked (arithmetic op) 0 := by
  cases op <;> as_aux_lemma => exact checked_emission _ _ (by witness_refl) (by witness_refl)

/-- All eighteen scalar register operations with both inputs arbitrary,
including the low-word and shift-count conventions of the 32-bit forms. -/
theorem arithmetic_execution (op : Cfg.A.Bin) (x y : UInt64) {code w origin img vs reserve}
    (em : Arm64.emitModuleArm64 (arithmetic op) = some (code,w))
    (map : AMapping code w.funcs[(arithmetic op).entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (place : ∃ table sp, Placement.arm64 origin img code [x,y] vs reserve table sp) :
    ∃ s : ArmState,
      Placement.arm64 origin img code [x,y] vs reserve (read_gpr 64 0 s) (read_gpr 64 31 s) ∧
      AExecutionFrom origin img code w.funcs[(arithmetic op).entryFunc.toNat]!.entryOff
        [x,y] vs (.returned (Alu.value op x y) vs []) s := by
  apply validate_sound (k := 2) em ((arithmetic_checked op).validated em) map iso place
  cases op <;> witness_refl
end Sinter.Assurance.Native.ArmLoader
