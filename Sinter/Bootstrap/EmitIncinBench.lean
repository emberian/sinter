/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Bootstrap.IncineratorBench

open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Object.Elf64Host Sinter.Bootstrap.IncineratorBench

def main (args : List String) : IO UInt32 := do
  let m := benchModule
  for f in m.funcs do
    unless checkFuncWf m.funcs f do throw (IO.userError s!"invalid SSA in {f.name}")
  let some (code,w) := X64.emitModuleX64 m | throw (IO.userError "x86 emission")
  unless checkNativeModuleX64 m code w do
    let mut layout : NativeLayout := {}
    for i in [:m.funcs.size] do
      let f := m.funcs[i]!
      unless checkAllocNonAliasing f w.funcs[i]!.alloc 10 12 do
        throw (IO.userError s!"invalid register assignment in {f.name}")
      let some next := layoutX64Step m w layout i
        | throw (IO.userError s!"invalid code layout in {f.name}")
      layout := next
    throw (IO.userError "native certificate mismatch")
  let exports : List ElfExport := (List.range m.funcs.size).map fun i =>
    let off := w.funcs[i]!.entryOff
    let stop := if i+1 < m.funcs.size then w.funcs[i+1]!.entryOff else code.size
    { name := m.funcs[i]!.name, codeOff := off, size := stop-off }
  let elf := writeHostElf64So exports code
  unless checkStandaloneHostElf64 elf do throw (IO.userError "invalid standalone ELF")
  IO.FS.writeBinFile (args.headD "libincinbench.so") elf
  IO.println s!"x86-64 verified {m.funcs.size} functions, {code.size} bytes"
  return 0
