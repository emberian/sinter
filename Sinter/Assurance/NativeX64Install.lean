/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Infer
import Sinter.Assurance.WholeSystemSpec

set_option autoImplicit false
namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Object ZellicX86

/-- Run the extra scalar graph check once for a whole installation.
Every subsequent invocation gets a monitored process execution inside
the final ELF mapping. This specialization needs no universal ISA proof. -/
theorem Built.scalarExecution {m : SinterModule} {b : Images} {fmt : ElfFormat}
    (built : Built m b fmt) (ok : Native.RegGraph.validate m b.xCode b.xWitness = true) :
    Installation m b fmt ∧
    ∀ {args vs k out reserve table sp}, LogicalRelation.Isolated vs →
      Placement.x64 Elf64Exe.base b.elf b.xCode args vs reserve table sp →
      Addr.canonical profile.feat.la57 sp = true →
      evalModule k m args vs = some out →
      ∃ s : State, Placement.x64 Elf64Exe.base b.elf b.xCode args vs reserve
        s.cpu.gpr.rdi s.cpu.gpr.rsp ∧
        XExecutionFrom Elf64Exe.base b.elf b.xCode b.xCfg.entry args vs out s := by
  have checked := X64.emitModuleX64_sound built.x
  simp only [checkNativeModuleX64,Bool.and_eq_true] at checked
  refine ⟨built.install checked.1.1.1,?_⟩
  intro args vs k out reserve table sp iso placed can ev
  rw [built.xEntry]
  exact Native.RegGraph.validate_sound ok built.mapping iso placed can ev

end Sinter.Assurance
