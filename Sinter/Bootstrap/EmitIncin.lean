/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.IncineratorRuntime

open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Runtime.IncineratorRuntime
open Sinter.Object.Elf64Host Sinter.Object.MachO64Host

/-- Emit both images, refusing a stale witness, malformed module or dependent image. -/
def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  IO.FS.createDirAll dir
  unless checkModuleWf runtime do throw (IO.userError "invalid SSA")
  let some (x, xw) := X64.emitModuleX64 runtime | throw (IO.userError "x86 emission")
  let some (a, aw) := Arm64.emitModuleArm64 runtime | throw (IO.userError "ARM emission")
  unless checkNativeModuleX64 runtime x xw && checkNativeModuleArm64 runtime a aw do
    throw (IO.userError "native certificate")
  let ids := List.range runtime.funcs.size
  let elf := writeHostElf64So (ids.map fun i =>
    let off := xw.funcs[i]!.entryOff
    let stop := if i+1 < runtime.funcs.size then xw.funcs[i+1]!.entryOff else x.size
    { name := runtime.funcs[i]!.name, codeOff := off, size := stop-off }) x
  let dylib := writeHostMachO64Dylib "@rpath/libsinter_incinerator.dylib" (ids.map fun i =>
    { name := runtime.funcs[i]!.name, codeOff := aw.funcs[i]!.entryOff }) a
  unless checkStandaloneHostElf64 elf && checkStandaloneMachO64 dylib do
    throw (IO.userError "dependent or invalid library")
  for i in ids do
    IO.println s!"{runtime.funcs[i]!.name} x86={xw.funcs[i]!.entryOff} arm={aw.funcs[i]!.entryOff}"
  IO.println s!"certified x86={x.size} arm={a.size} bytes"
  IO.FS.writeBinFile s!"{dir}/libsinter_incinerator.so" elf
  IO.FS.writeBinFile s!"{dir}/libsinter_incinerator.dylib" dylib
  return 0
