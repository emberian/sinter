/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.TmcAndLayout
import Sinter.Perceus.RecordUpdate
import Sinter.Runtime.Allocator
import Sinter.Cert.CheckNative
import Sinter.Object.Elf64Host

open Sinter.Perceus Sinter.Runtime Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Object.Elf64Host

-- This fixture has both a direct self call and a separate self-tail edge.
-- Ordinary lowering keeps the direct call visible to the reset-miss path.
-- Removing the tail edge exercises the eligibility guard.
private def transform (hasTail : Bool) : AnfFunDecl :=
  { name := "rewriteOne", params := [(0,.owned)]
    body := .cases 0 [.mk 5 false [1] (
      .letVal 2 (.directCall 0 [.var 1]) (
      .letVal 3 (.ctorBox 6 [.var 2]) (.ret (.var 3)))),
      .mk 4 false [4] (.ret (.var 0)),
      .mk 7 false [5] (if hasTail then .tailCall 0 [.var 5] else .ret (.var 5))] none }

def main (args : List String) : IO Unit := do
  let control := perceusCompileModule ⟨[transform false],0⟩ true
  let rejected := lowerAnfToSinterModule control runtimeFuncs
  let some cold := rejected.funcs[runtimeFuncs.size]!.decodeAllSlots | throw (IO.userError "control decode")
  if cold.any (fun | .alu .blsr64 .. => true | _ => false) then
    throw (IO.userError "unexpected lease without a tail-loop header")
  unless cold.any (fun | .call .i64 _ _ g .. => g == runtimeAllocIdx | _ => false) do
    throw (IO.userError "missing ordinary allocator fallback")
  IO.println "PASS non-tail control retains allocator fallback"
  let rc := perceusCompileModule ⟨[transform true],0⟩ true
  let m := lowerAnfToSinterModule rc runtimeFuncs
  for f in m.funcs do
    unless checkFuncWf m.funcs f do throw (IO.userError s!"invalid SSA {f.name}")
  let some ops := m.funcs[runtimeFuncs.size]!.decodeAllSlots | throw (IO.userError "decode")
  unless ops.any (fun | .alu .blsr64 .. => true | _ => false) do
    throw (IO.userError "missing free-bit pop")
  unless ops.any (fun | .call .i64 _ _ g .. => g == runtimeAllocIdx | _ => false) do
    throw (IO.userError "missing lease miss fallback")
  unless ops.any (fun | .sliceStore .w64 _ 0 _ _ _ d => d == offLease | _ => false) do
    throw (IO.userError "missing inline lease store")
  let some (code,w) := X64.emitModuleX64 m | throw (IO.userError "x86 emission")
  unless checkNativeModuleX64 m code w do throw (IO.userError "x86 certificate")
  let some (arm,aw) := Arm64.emitModuleArm64 m | throw (IO.userError "ARM emission")
  unless checkNativeModuleArm64 m arm aw do throw (IO.userError "ARM certificate")
  let exports : List ElfExport := (List.range m.funcs.size).map fun i =>
    let off := w.funcs[i]!.entryOff
    let stop := if i+1 < m.funcs.size then w.funcs[i+1]!.entryOff else code.size
    { name := m.funcs[i]!.name, codeOff := off, size := stop-off }
  let elf := writeHostElf64So exports code
  unless checkStandaloneHostElf64 elf do throw (IO.userError "ELF certificate")
  let [path] := args | throw (IO.userError "expected output library path")
  IO.FS.writeBinFile path elf
  IO.println "PASS Perceus SSA, x86-64 and ARM64 certificates"
