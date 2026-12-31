/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64Infer
import Sinter.Assurance.X64Examples
import Sinter.Assurance.Arm64Source
import Sinter.Assurance.NativePlacement

/-! Select the second procedure of the two-function countdown. Its
finite graph includes an observation point and a loop-carried parameter.
Other functions consume both high argument registers, load an incoming
stack word and build a four-part literal. The generated certificates are
independent of input values, arenas and launch addresses. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 2400000
namespace Sinter.Assurance.Native.ArmLoader
open Sinter.Ir Sinter.Cert Sinter.Backend Cfg

def Checked (m : SinterModule) (entry : Nat) :=
  checkModuleWf m = true ∧ ∃ code w, Arm64.emitModuleArm64 m = some (code,w) ∧
    w.funcs[m.entryFunc.toNat]!.entryOff = entry ∧ validate m code w = true

theorem checked_emission (m : SinterModule) (entry : Nat) (wf : checkModuleWf m = true)
    (ok : ((Arm64.emitModuleArm64 m).any fun (code,w) =>
      w.funcs[m.entryFunc.toNat]!.entryOff == entry && validate m code w) = true) :
    Checked m entry := by
  refine ⟨wf,?_⟩
  cases e : Arm64.emitModuleArm64 m with
  | none => rw [e] at ok; contradiction
  | some pair =>
    obtain ⟨code,w⟩ := pair
    simp only [e,Option.any_some,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨_,_,rfl,ok⟩

theorem cycle_checked : Checked countdown 28 :=
  checked_emission _ _ (by decide +kernel) (by decide +kernel)

theorem seven_checked : Checked seven 0 :=
  checked_emission _ _ (by decide +kernel) (by decide +kernel)

theorem eight_checked : Checked Example.eightM 4 :=
  checked_emission _ _ (by decide +kernel) (by decide +kernel)

def wide : SinterModule :=
  {funcs := #[SinterFunc.ofSlots "wide" 0 .i64 #[.tok,.i64] #[⟨0,2,0,0,0⟩]
    #[.const64 .i64 1 0x123456789abcdef0,.ret .i64 1 0] #[]],entryFunc := 0}

theorem wide_checked : Checked wide 0 :=
  checked_emission _ _ (by decide +kernel) (by decide +kernel)

def rejected (m : SinterModule) (i : Nat) (v : UInt8) :=
  (Arm64.emitModuleArm64 m).any fun (c,w) => !validate m (c.set! i v) w

/-- Regeneration must still reject a different entry, a backward jump
that skips the test, a duplicated X6, a read past the last argument and
a changed high halfword. -/
theorem mutations :
    ((Arm64.emitModuleArm64 countdown).any fun (c,w) =>
      !validate countdown c {w with funcs := w.funcs.modify 1 fun f => {f with entryOff := 0}}) = true ∧
    rejected countdown 36 0xff = true ∧ rejected seven 6 6 = true ∧
    rejected Example.eightM 13 7 = true ∧ rejected wide 13 0x47 = true := by
  decide +kernel

theorem Checked.validated {m : SinterModule} {entry code w} (h : Checked m entry)
    (em : Arm64.emitModuleArm64 m = some (code,w)) : validate m code w = true := by
  obtain ⟨_,_,emit,_,check⟩ := h.2
  rw [em] at emit
  cases emit
  exact check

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
  obtain ⟨sn,ev⟩ := cycle_source x vs
  exact ⟨sn,ev,validate_sound em (cycle_checked.validated em) map iso place ev⟩

theorem seven_execution (a b c d e x y : UInt64) {code w origin img vs reserve}
    (em : Arm64.emitModuleArm64 seven = some (code,w))
    (map : AMapping code w.funcs[seven.entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (place : ∃ table sp, Placement.arm64 origin img code [a,b,c,d,e,x,y] vs reserve table sp) :
    ∃ s : ArmState,
      Placement.arm64 origin img code [a,b,c,d,e,x,y] vs reserve (read_gpr 64 0 s) (read_gpr 64 31 s) ∧
      AExecutionFrom origin img code w.funcs[seven.entryFunc.toNat]!.entryOff
        [a,b,c,d,e,x,y] vs (.returned (x+y) vs []) s := by
  exact validate_sound em (seven_checked.validated em) map iso place
    (seven_source a b c d e x y vs)

/-- All three operands vary. The eighth is read by LDR from the
incoming stack at SP and contributes to the observed sum. -/
theorem eight_execution (a b c d e x y z : UInt64) {code w origin img vs reserve}
    (em : Arm64.emitModuleArm64 Example.eightM = some (code,w))
    (map : AMapping code w.funcs[Example.eightM.entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (place : ∃ table sp, Placement.arm64 origin img code [a,b,c,d,e,x,y,z] vs reserve table sp) :
    ∃ s : ArmState,
      Placement.arm64 origin img code [a,b,c,d,e,x,y,z] vs reserve (read_gpr 64 0 s) (read_gpr 64 31 s) ∧
      AExecutionFrom origin img code w.funcs[Example.eightM.entryFunc.toNat]!.entryOff
        [a,b,c,d,e,x,y,z] vs (.returned (x+y+z) vs []) s := by
  apply validate_sound (k := 3) em (eight_checked.validated em) map iso place
  witness_refl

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
