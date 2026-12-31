/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64Transfers
import Sinter.Assurance.Arm64Examples
import Sinter.Assurance.X64Examples

/-! Closed whole-image checks. Each proof uses the public entry, actual
    emission witness, Arm.Exec.run (iterated stepi) and IR evaluator. -/
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace Sinter.Assurance.Examples
open Sinter.Ir Sinter.Backend Sinter.Cert

def ArmResult (m : SinterModule) (args : List UInt64) (ar : Array ArenaView)
    (fuel n : Nat) (v : UInt64) : Prop :=
  checkModuleWf m = true ∧ evalModule fuel m args ar = some (.returned v ar []) ∧
  ∃ c w, Arm64.emitModuleArm64 m = some (c,w) ∧ checkNativeModuleArm64 m c w = true ∧
    CallImage.fits c ar = true ∧
    let start := armModuleCallEntry m c w args ar
    let t := run n start
    read_pc start = BitVec.ofNat 64 w.funcs[m.entryFunc.toNat]!.entryOff ∧
    read_err t = .None ∧ read_pc t = 0x100 ∧ read_gpr 64 0 t = v.toBitVec ∧
    read_gpr 64 31 t = armStackTop ∧ read_gpr 64 18 t = read_gpr 64 18 start

private theorem result {m : SinterModule} {args : List UInt64} {ar : Array ArenaView}
    {fuel n : Nat} {v : UInt64} (wf : checkModuleWf m = true)
    (ev : evalModule fuel m args ar = some (.returned v ar []))
    (ok : ((Arm64.emitModuleArm64 m).any fun (c,w) =>
      let s := armModuleCallEntry m c w args ar
      let t := run n s
      CallImage.fits c ar && decide (read_err t = .None ∧ read_pc t = 0x100 ∧
        read_gpr 64 0 t = v.toBitVec ∧ read_gpr 64 31 t = armStackTop ∧
        read_gpr 64 18 t = read_gpr 64 18 s)) = true) :
    ArmResult m args ar fuel n v := by
  cases e : Arm64.emitModuleArm64 m with
  | none => simp [e] at ok
  | some pair =>
    obtain ⟨c,w⟩ := pair
    simp only [e,Option.any_some,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact ⟨wf,ev,c,w,e,Arm64.emitModuleArm64_sound e,ok.1,
      (armModuleCallEntry_registers m c w args ar).1,ok.2⟩

theorem compare_returns : ArmResult compareSelf [9] #[] 4 12 1 :=
  result compare_source.1 compare_source.2 (by decide +kernel)

theorem byte_returns : ArmResult readByte [0] #[arena] 4 20 42 :=
  result byte_source.2.1 byte_source.2.2 (by decide +kernel)

theorem word_returns : ArmResult readWord [0] #[arena] 4 20 42 :=
  result (by decide +kernel) rfl (by decide +kernel)

theorem selected_returns : Example.wrongEntry.entryFunc = 1 ∧
    ArmResult Example.wrongEntry [] #[] 2 3 42 :=
  ⟨rfl,result Example.wrongEntry_ok.1 Example.wrongEntry_eval (by decide +kernel)⟩

theorem sixth_returns : ArmResult Example.sixM [0,0,0,0,0,0] #[] 3 13 42 :=
  result (by decide +kernel) rfl (by decide +kernel)

theorem eight_returns : Example.eightM.entryFunc = 1 ∧
    ArmResult Example.eightM Example.eightArgs #[arena] 3 22 42 :=
  ⟨rfl,result (by decide +kernel) rfl (by decide +kernel)⟩

theorem second_view_returns :
    ArmResult (Example.readSecond 8) Example.eightArgs #[arena,Example.secondView] 2 25 0x0807060504030201 :=
  result (by decide +kernel) rfl (by decide +kernel)

end Sinter.Assurance.Examples
