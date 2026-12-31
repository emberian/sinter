/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64Examples
import Sinter.Assurance.Arm64Examples
import Sinter.Cert.ModuleEntry
import Sinter.Cert.CfgX86Memory

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace Sinter.Assurance.Example
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg.X ZellicX86

-- Leave the large, oracle-parametric reduction to the kernel. The proof
-- term is just Eq.refl true, checked against the actual run below.
open Lean Meta Elab Tactic in
local elab "run_refl" : tactic => do
  let g ← getMainGoal
  g.assign (← mkEqRefl (mkConst `Bool.true))
  replaceMainGoal []

def X64Result (o : Oracle) (m : SinterModule) (args : List UInt64)
    (ar : Array ArenaView) (fuel n : Nat) (v : UInt64) : Prop :=
  checkModuleWf m = true ∧ evalModule fuel m args ar = some (.returned v ar []) ∧
  ∃ c w, X64.emitModuleX64 m = some (c,w) ∧ checkNativeModuleX64 m c w = true ∧
    CallImage.fits c ar = true ∧
    let start := x64ModuleCallEntry m c w args ar
    start.cpu.rip = BitVec.ofNat 64 (0x20000 + w.funcs[m.entryFunc.toNat]!.entryOff) ∧
    ∃ s k, runX64Steps prof o n start 0 = some (s,k) ∧
      s.cpu.rip = 0x100 ∧ s.cpu.gpr.rsp = 0x12000 ∧ s.cpu.gpr.rax = v.toBitVec

private theorem result {o : Oracle} {m : SinterModule} {args : List UInt64} {ar : Array ArenaView}
    {fuel n : Nat} {v : UInt64} (wf : checkModuleWf m = true)
    (ev : evalModule fuel m args ar = some (.returned v ar []))
    (ok : ((X64.emitModuleX64 m).any fun (c,w) => CallImage.fits c ar &&
      (runX64Steps prof o n (x64ModuleCallEntry m c w args ar) 0).any fun (t,_) =>
        decide (t.cpu.rip = 0x100 ∧ t.cpu.gpr.rsp = 0x12000 ∧ t.cpu.gpr.rax = v.toBitVec)) = true) :
    X64Result o m args ar fuel n v := by
  cases e : X64.emitModuleX64 m with
  | none => simp [e] at ok
  | some pair =>
    obtain ⟨c,w⟩ := pair
    simp only [e,Option.any_some,Bool.and_eq_true] at ok
    refine ⟨wf,ev,c,w,e,X64.emitModuleX64_sound e,ok.1,rfl,?_⟩
    cases h : runX64Steps prof o n (x64ModuleCallEntry m c w args ar) 0 with
    | none => simp [h] at ok
    | some pair =>
      obtain ⟨s,k⟩ := pair
      rw [h] at ok
      exact ⟨s,k,rfl,of_decide_eq_true ok.2⟩

/-- Function zero still spins. The public entry selects function one. -/
theorem selected_returns (o : Oracle) :
    wrongEntry.entryFunc = 1 ∧ X64Result o wrongEntry [] #[] 2 3 42 :=
  ⟨rfl,result wrongEntry_ok.1 wrongEntry_eval (by run_refl)⟩

/-- The original sixth-argument branch must take the zero arm. TEST
    requests an undefined AF bit, but the branch only inspects ZF. -/
theorem sixth_returns (o : Oracle) :
    X64Result o sixM [0,0,0,0,0,0] #[] 3 10 42 :=
  result (by decide +kernel) rfl (by run_refl)

theorem eight_returns (o : Oracle) :
    eightM.entryFunc = 1 ∧ X64Result o eightM eightArgs #[Examples.arena] 3 15 42 :=
  ⟨rfl,result (by decide +kernel) rfl (by run_refl)⟩

theorem compare_returns (o : Oracle) :
    X64Result o Examples.compareSelf [9] #[] 4 10 1 :=
  result Examples.compare_source.1 Examples.compare_source.2 (by run_refl)

/-- The table, payload and frame coexist across the wrapper tail call. -/
theorem word_returns (o : Oracle) :
    X64Result o Examples.readWord [0] #[Examples.arena] 4 14 42 :=
  result (by decide +kernel) rfl (by run_refl)

theorem byte_returns (o : Oracle) :
    X64Result o Examples.readByte [0] #[Examples.arena] 4 14 42 :=
  result Examples.byte_source.2.1 Examples.byte_source.2.2 (by run_refl)

/-- In the same state, check all three argument words, both header
    records, the arena-zero pin and the unaligned, cross-page payload. -/
theorem second_view_entry :
    (X64.emitModuleX64 (readSecond 8)).any (fun (c,w) =>
      let ar := #[Examples.arena,secondView]
      let s := x64ModuleCallEntry (readSecond 8) c w eightArgs ar
      let g := s.cpu.gpr
      let mem := s.proc.mm.mem
      CallImage.fits c ar && checkNativeModuleX64 (readSecond 8) c w &&
        decide (word mem (g.rsp + 8) = 6 ∧ word mem (g.rsp + 16) = 12 ∧
          word mem (g.rsp + 24) = 24 ∧ g.rdi = g.r15 ∧ g.r11 = 0x8000 ∧
          word mem g.r15 = g.r11 ∧ word mem (g.r15 + 8) = 15 ∧
          word mem (g.r15 + 16) = 16 ∧ word mem (g.r15 + 24) = 0 ∧
          word mem (g.r15 + 32) = 0x8ff5 ∧ word mem (g.r15 + 40) = 15 ∧
          word mem (g.r15 + 48) = 16 ∧ word mem (g.r15 + 56) = 0 ∧
          mem.check prof.feat s.cpu.pkru .read 0x8ffd = none ∧
          mem.check prof.feat s.cpu.pkru .read 0x9004 = none ∧
          word mem 0x8ffd = 0x0807060504030201)) = true := by decide +kernel

end Sinter.Assurance.Example
