/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Infer
import Sinter.Assurance.X64Examples

/-! Both arms and the back edge of a real emitted procedure at a nonzero
entry. Replacing the backward jump by a fallthrough invalidates the graph. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance.Native.RegGraph.Loop
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Cfg Sinter.Cert.Cfg.X ZellicX86

def worker := SinterFunc.ofSlots "count" 1 .i64
  #[.i64,.tok,.i64,.i64,.i64,.tok,.tok,.i64,.i64,.tok]
  #[⟨0,2,0,1,1⟩,⟨2,4,3,2,5⟩,⟨4,7,0,0,6⟩,⟨7,8,0,0,9⟩]
  #[.const64 .i64 2 0, .br 1 1 2 1, .observePt 0 5, .brCond 3 2 0 0 3 0 0 5,
    .aluImm .add64 7 3 0xffffffff, .aluImm .add64 8 4 3, .br 1 5 2 6,
    .ret .i64 4 9] #[0,0,2,3,4,7,8]

def program : SinterModule := {funcs := #[Example.answer,worker],entryFunc := 1}

theorem certified :
    checkModuleWf program = true ∧
    (X64.emitModuleX64 program).any (fun (code,w) =>
      let entry := w.funcs[program.entryFunc.toNat]!.entryOff
      entry == 9 && validate program code w &&
      !validate program (code.set! 29 0) w) = true := by
  decide +kernel

theorem simulation {code w origin img args vs k out reserve table sp}
    (em : X64.emitModuleX64 program = some (code,w))
    (mapped : XMapping code w.funcs[program.entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (placed : Placement.x64 origin img code args vs reserve table sp)
    (slot : ReturnSlot sp) (ev : evalModule k program args vs = some out) :
    ∃ s : State, Placement.x64 origin img code args vs reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
      XExecutionFrom origin img code w.funcs[program.entryFunc.toNat]!.entryOff args vs out s := by
  have ok := certified.2
  simp only [em,Option.any_some,Bool.and_eq_true] at ok
  exact validate_sound ok.1.2 mapped iso placed ((returnSlot_iff placed.1).mp slot) ev

/-- An incoming stack word is present even though only the first argument
is live. Selecting that stack word instead requires an actual memory load. -/
private def six (r : VReg) : SinterModule :=
  { funcs := #[SinterFunc.ofSlots "six" 6 .i64 #[.i64,.i64,.i64,.i64,.i64,.i64,.tok]
      #[⟨0,1,0,6,6⟩] #[.ret .i64 r 6] #[0,1,2,3,4,5]], entryFunc := 0 }

theorem stack_arguments :
    (X64.emitModuleX64 (six 0)).any (fun (c,w) => validate (six 0) c w) = true ∧
    (X64.emitModuleX64 (six 5)).any (fun (c,w) => !validate (six 5) c w) = true := by
  decide +kernel

end Sinter.Assurance.Native.RegGraph.Loop
