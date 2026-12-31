/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Resume

/-! Both displacement signs. The tail caller records its own observation
and jumps backward. The ordinary caller resumes after a forward CALL. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2800000
namespace Sinter.Assurance.Native.LinkCall.Example
open Sinter.Ir Sinter.Backend Sinter.Cert ZellicX86

private def caller := SinterFunc.ofSlots "relay" 1 .i64 #[.i64,.tok] #[⟨0,2,0,1,1⟩]
  #[.observePt 100 1,.tailCall 0 1 1 1] #[0,0]
private def callee := SinterFunc.ofSlots "echo" 1 .i64 #[.i64,.tok] #[⟨0,2,0,1,1⟩]
  #[.observePt 100 1,.ret .i64 0 1] #[0]

def backward : SinterModule := {funcs := #[callee,caller],entryFunc := 1}
def ordinary : SinterModule := {funcs := #[CheckedCall.caller,sampleFinalizeFunc],entryFunc := 0}

theorem certified :
    (X64.emitModuleX64 backward).any (fun (c,w) =>
      validate backward c w && !validate backward (c.set! 15 0) w) = true ∧
    (X64.emitModuleX64 ordinary).any (fun (c,w) =>
      validateDirect ordinary c w && !validateDirect ordinary (c.set! 9 8) w &&
        !validateDirect ordinary (c.set! 13 0x90) w) = true := by
  decide +kernel

theorem ordinary_execution {code w origin img x vs reserve table sp}
    (em : X64.emitModuleX64 ordinary = some (code,w))
    (mapped : XMapping code w.funcs[ordinary.entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (placed : Placement.x64 origin img code [x] vs reserve table sp)
    (space : 16 ≤ reserve)
    (can : ∀ a : Addr, sp.toNat - 16 ≤ a.toNat → a.toNat < sp.toNat + 8 →
      a.canonical profile.feat.la57 = true) :
    ∃ s : State, Placement.x64 origin img code [x] vs reserve s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
      XExecutionFrom origin img code w.funcs[ordinary.entryFunc.toNat]!.entryOff [x] vs
        (.returned (x+1000) vs []) s := by
  have ok := certified.2
  simp only [em,Option.any_some,Bool.and_eq_true] at ok
  exact validateDirect_sound (k := 4) ok.1.1 mapped iso placed space can (by witness_refl)

end Sinter.Assurance.Native.LinkCall.Example
