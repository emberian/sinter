/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.WholeSystemSpec

/-! Package the same checked module both ways. Stand-in runtime slots
are used only to build the launch stub, never to execute it. -/
set_option autoImplicit false
open Sinter.Assurance Sinter.Ir Sinter.Object Elf64Exe DebugSym

private def cfg : Launch := ⟨1,.scalar,0,0,0,0,0,none,false⟩

example {b : Images} (built : Built sampleTailLoopModule b (.debug false {} 0)) :
    ElfDebugText b.elf b.xCode ∧ ElfSymbols b.elf (b.xNames.size+1) 10 := by
  have installed := built.install sampleTailLoopModule_wf
  have layout : ElfDebugLayout b.elf b.xCode b.xCfg b.xNames sampleTailLoopModule
      b.xWitness false {} 0 := installed.xLayout
  exact ⟨layout.textSection,installed.names⟩

def main : IO Unit := do
  let some ⟨debug,_⟩ := buildDebugImages sampleTailLoopModule cfg cfg #[] false
    | throw (IO.userError "failed to package debug executable")
  let some ⟨plain,_⟩ := buildImages sampleTailLoopModule cfg cfg debug.xNames #[]
    | throw (IO.userError "failed to package symbol executable")
  unless debug.xNames.size == sampleTailLoopModule.funcs.size &&
      debug.elf.size > plain.elf.size && u32 debug.elf 56 % 65536 == 4 &&
      u32 plain.elf 56 % 65536 == 2 do
    throw (IO.userError "wrong procedure or program header count")
  unless debug.mach == plain.mach &&
      debug.elf.extract startOff (codeOff+debug.xCode.size) ==
        plain.elf.extract startOff (codeOff+plain.xCode.size) do
    throw (IO.userError "packaging changed the stub, code or Darwin image")
  if (buildDebugImages sampleTailLoopModule cfg cfg #[] true).isSome then
    throw (IO.userError "accepted the wrong heap convention")
