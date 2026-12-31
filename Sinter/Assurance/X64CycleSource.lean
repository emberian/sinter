/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.BodyControl
import Sinter.Assurance.X64Paths
import Sinter.Assurance.X64Source
import Sinter.Assurance.X64Branch

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

namespace Cycle

def count := SinterFunc.ofSlots "count" 1 .i64
  #[.i64,.tok,.i64,.i64,.i64,.tok,.tok,.i64,.i64,.tok]
  #[⟨0,2,0,1,1⟩,⟨2,4,3,2,5⟩,⟨4,7,0,0,6⟩,⟨7,8,0,0,9⟩]
  #[.const64 .i64 2 0, .br 1 1 2 1, .observePt 0 5, .brCond 3 2 0 0 3 0 0 5,
    .aluImm .add64 7 3 0xffffffff, .aluImm .add64 8 4 3, .br 1 5 2 6,
    .tailCall 1 7 1 9] #[0,0,2,3,4,7,8,4]

def program : SinterModule := {funcs := #[count,sampleFinalizeFunc],entryFunc := 0}

def image : ByteArray := ⟨#[
  65,87,73,137,255,49,255,72,133,246,15,132,10,0,0,0,72,141,118,255,
  72,141,127,3,235,237,72,137,254,76,137,255,65,95,233,0,0,0,0,
  72,141,182,232,3,0,0,72,137,240,195]⟩

theorem emitted : ∃ w, X64.emitModuleX64 program = some (image,w) ∧
    w.funcs[program.entryFunc.toNat]!.entryOff = 0 :=
  emittedAtZero _ _ (by decide +kernel)

def header (init x y a b : UInt64) (ar : Array ArenaView) (sn : List ObserveSnap) : ExecState :=
  { funcId := 0,blkId := 1,pc := 2,regs := #[init,0,0,x,y,0,0,a,b,0]
    regsHi := #[0,0,0,0,0,0,0,0,0,0],arenas := ar,frames := [],snaps := sn }

def record (st : ExecState) : List ObserveSnap :=
  st.snaps ++ [{obsId := 0, funcId := 0, blkId := 1, pc := 2, regs := st.regs}]

private def choose (st : ExecState) (nz : Bool) : Option StepOutcome :=
  let (tgt, aOff, aCnt) : UInt16 × UInt16 × UInt8 := if nz then (2,0,0) else (3,0,0)
  if ht : tgt.toNat < count.blocks.size then
    let blk := count.blocks[tgt.toNat]
    match count.getArgs aOff aCnt, count.getArgs blk.paramsOff blk.paramsCnt with
    | some xs, some ys =>
      some (.next {st with
        blkId := tgt, pc := blk.startOp
        regs := bindParams st.regs ys (xs.map (rdReg st.regs))
        regsHi := bindParamsHi st.regs.size st.regsHi ys (xs.map (rdReg st.regsHi))})
    | _, _ => none
  else none

theorem iteration (init x y a b : UInt64) (ar : Array ArenaView) (sn : List ObserveSnap)
    (nz : x ≠ 0) {P : Point → Prop}
    (obsSite : P ⟨1,2⟩) (condSite : P ⟨1,3⟩) (decSite : P ⟨2,4⟩) (addSite : P ⟨2,5⟩)
    (backSite : P ⟨2,6⟩) :
    Body.Path program P 5 (header init x y a b ar sn)
      (header init (x-1) (y+3) (x-1) (y+3) ar (record (header init x y a b ar sn))) := by
  let st := header init x y a b ar sn
  let u := {st with pc := 3,snaps := record st}
  have obs : stepState program st = some (.next u) := by rw [← indexedStep_eq]; rfl
  have br : stepState program u = some (.next {u with blkId := 2,pc := 4}) := by
    rw [← indexedStep_eq]
    change choose u (x != 0) = _
    rw [show (x != 0) = true by simp [nz]]
    rfl
  let u1 := {u with blkId := 2,pc := 5,regs := #[init,0,0,x,y,0,0,x-1,b,0]}
  let u2 := {u with blkId := 2,pc := 6,regs := #[init,0,0,x,y,0,0,x-1,y+3,0]}
  have dec : stepState program {u with blkId := 2,pc := 4} = some (.next u1) := by
    rw [← indexedStep_eq]
    unfold u1
    simp only [UInt64.sub_eq_add_neg]
    rfl
  have add : stepState program u1 = some (.next u2) := by rw [← indexedStep_eq]; rfl
  have jump : stepState program u2 =
      some (.next (header init (x-1) (y+3) (x-1) (y+3) ar (record st))) := by
    rw [Branch.source (fn := count) (block := ⟨2,4,3,2,5⟩)
      (target := 1) (off := 5) (cnt := 2) (tok := 6) (xs := [7,8]) (ys := [3,4])
      rfl (by change 2 < 4; decide) (by
        rw [← SinterFunc.slotReader_eq,← SinterFunc.indexedReader_eq]; rfl) rfl rfl rfl]
    rfl
  exact .next obsSite obs (.next condSite br (.next decSite dec
    (.next addSite add (.next backSite jump (.stop _)))))

theorem tick (init x y a b : UInt64) (ar : Array ArenaView) (sn : List ObserveSnap)
    (nz : x ≠ 0) (fuel : Nat) :
    runSteps (fuel+5) program (header init x y a b ar sn) =
      runSteps fuel program (header init (x-1) (y+3) (x-1) (y+3) ar
        (record (header init x y a b ar sn))) := by
  exact (iteration init x y a b ar sn nz (P := fun _ => True) trivial trivial trivial trivial trivial).resume fuel

end Cycle
end Sinter.Assurance
