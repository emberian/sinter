/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64Placed
import Sinter.Assurance.Arm64Source
import Sinter.Assurance.NativePlacement

/-! Select the second procedure of the two-function countdown. Its
finite graph includes an observation point and a loop-carried parameter.
A separate function consumes both high argument registers. Neither
certificate depends on input values, arenas or a launch address. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
namespace Sinter.Assurance.Native.ArmLoader
open Sinter.Ir Sinter.Cert Sinter.Backend Cfg

def cycleGraph : Graph Cfg.A.Ins where
  prologue := []
  nodes := [
    ⟨⟨0,0⟩,28,[(1,0)],[],[]⟩,
    ⟨⟨1,1⟩,28,[(1,2)],[],[]⟩,
    ⟨⟨1,2⟩,28,[(1,2)],[.branchZero 1 false true 3],[.branchZero 1 false false 3]⟩,
    {pos := ⟨2,3⟩,addr := 32,live := [(1,2)],no := [.set 1 (.imm true 1 1)]},
    {pos := ⟨2,4⟩,addr := 36,live := [(1,5)],no := [.go (-2)]},
    {pos := ⟨3,5⟩,addr := 40,live := [(1,2)],no := [.set 0 (.mov 1)]}]

def sevenGraph : Graph Cfg.A.Ins where
  prologue := [.set 2 (.mov 6),.set 1 (.mov 7)]
  nodes := [
    {pos := ⟨0,0⟩,addr := 8, live := [(2,5),(1,6)], no :=
      [.set 13 (.mov 2),.set 14 (.mov 1),.set 0 (.bin .add 13 14),.set 1 (.mov 0)]},
    {pos := ⟨0,1⟩,addr := 24, live := [(1,8)], no := [.set 0 (.mov 1)]}]

private theorem checked_emission (m : SinterModule) (g : Graph Cfg.A.Ins) (entry : Nat)
    (ok : ((Arm64.emitModuleArm64 m).any fun (code,w) =>
      w.funcs[m.entryFunc.toNat]!.entryOff == entry && accepts entry code g m) = true) :
    ∃ code w, Arm64.emitModuleArm64 m = some (code,w) ∧
      w.funcs[m.entryFunc.toNat]!.entryOff = entry ∧ accepts entry code g m = true := by
  cases e : Arm64.emitModuleArm64 m with
  | none => rw [e] at ok; contradiction
  | some pair =>
    obtain ⟨code,w⟩ := pair
    simp only [e,Option.any_some,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨_,_,rfl,ok⟩

theorem cycle_checked :
    checkModuleWf countdown = true ∧
    ∃ code w, Arm64.emitModuleArm64 countdown = some (code,w) ∧
      w.funcs[countdown.entryFunc.toNat]!.entryOff = 28 ∧
      accepts 28 code cycleGraph countdown = true :=
  ⟨by decide +kernel,checked_emission _ _ _ (by decide +kernel)⟩

theorem seven_checked :
    checkModuleWf seven = true ∧
    ∃ code w, Arm64.emitModuleArm64 seven = some (code,w) ∧
      w.funcs[seven.entryFunc.toNat]!.entryOff = 0 ∧ accepts 0 code sevenGraph seven = true :=
  ⟨by decide +kernel,checked_emission _ _ _ (by decide +kernel)⟩

/-- Entering the relay, redirecting the backward jump to the subtract or
using the sixth argument in both positions all invalidate the proofs. -/
theorem mutations :
    accepts 0 (Examples.code countdown) cycleGraph countdown = false ∧
    accepts 28 ((Examples.code countdown).set! 36 0xff) cycleGraph countdown = false ∧
    accepts 0 ((Examples.code seven).set! 6 6) sevenGraph seven = false := by
  decide +kernel

theorem loop_execution (x : UInt64) {code w origin img vs reserve}
    (em : Arm64.emitModuleArm64 countdown = some (code,w))
    (map : AMapping code w.funcs[countdown.entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (place : ∃ table sp, Placement.arm64 origin img code [x] vs reserve table sp) :
    ∃ sn, evalModule (4*x.toNat+4) countdown [x] vs = some (.returned 0 vs sn) ∧
      ∃ s : ArmState,
        Placement.arm64 origin img code [x] vs reserve (read_gpr 64 0 s) (read_gpr 64 31 s) ∧
        AExecutionFrom origin img code w.funcs[countdown.entryFunc.toNat]!.entryOff
          [x] vs (.returned 0 vs sn) s := by
  obtain ⟨_,_,emit,pos,check⟩ := cycle_checked.2
  rw [em] at emit
  cases emit
  obtain ⟨sn,ev⟩ := cycle_source x vs
  exact ⟨sn,ev,simulate (graph := cycleGraph) em (by rw [pos]; exact check) map iso place ev⟩

theorem seven_execution (a b c d e x y : UInt64) {code w origin img vs reserve}
    (em : Arm64.emitModuleArm64 seven = some (code,w))
    (map : AMapping code w.funcs[seven.entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (place : ∃ table sp, Placement.arm64 origin img code [a,b,c,d,e,x,y] vs reserve table sp) :
    ∃ s : ArmState,
      Placement.arm64 origin img code [a,b,c,d,e,x,y] vs reserve (read_gpr 64 0 s) (read_gpr 64 31 s) ∧
      AExecutionFrom origin img code w.funcs[seven.entryFunc.toNat]!.entryOff
        [a,b,c,d,e,x,y] vs (.returned (x+y) vs []) s := by
  obtain ⟨_,_,emit,pos,check⟩ := seven_checked.2
  rw [em] at emit
  cases emit
  exact simulate (graph := sevenGraph) em (by rw [pos]; exact check) map iso place
    (seven_source a b c d e x y vs)

/-- An inhabited raw call at every trip count, with a live arena, an
unaligned descriptor table and no reserved stack. -/
theorem raw_loop (x : UInt64) :
    let vs := #[Placement.overlay 4096]
    ∃ code w sn s, Arm64.emitModuleArm64 countdown = some (code,w) ∧
      evalModule (4*x.toNat+4) countdown [x] vs = some (.returned 0 vs sn) ∧
      Placement.arm64 aBase code code [x] vs 0 (read_gpr 64 0 s) (read_gpr 64 31 s) ∧
      AExecutionFrom aBase code code w.funcs[countdown.entryFunc.toNat]!.entryOff
        [x] vs (.returned 0 vs sn) s := by
  let vs := #[Placement.overlay 4096]
  obtain ⟨code,w,em,_,_⟩ := cycle_checked.2
  have size : code.size = 48 := by
    have size : (Examples.code countdown).size = 48 := by decide +kernel
    rw [Examples.code,em] at size
    exact size
  have clear {span : Placement.Span} (room : span.start + span.bytes ≤ 2^64)
      (sep : span.apart ⟨4096,32⟩) : span.clear vs := by
    refine ⟨room,fun i v h => ?_⟩
    obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp h
    obtain rfl : i = 0 := by simpa [vs] using lt
    exact sep
  have place : Placement.arm64 aBase code code [x] vs 0 4129 0x20000 := by
    unfold Placement.arm64 Placement.layout
    rw [size,show [x].length = 1 from rfl]
    refine ⟨by decide,by decide,⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
    all_goals first | apply clear | skip
    all_goals first | unfold Placement.Span.apart; decide +kernel | decide +kernel
  obtain ⟨sn,ev,s,p,run⟩ := loop_execution x em .raw
    (Placement.isolated (base := 4096) (by decide)) ⟨_,_,place⟩
  exact ⟨code,w,sn,s,em,ev,p,run⟩

end Sinter.Assurance.Native.ArmLoader
