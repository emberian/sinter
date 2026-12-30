-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.IncineratorFastInline

open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Runtime.IncineratorFastInline
open Sinter.Object.Elf64Host Sinter.Object.MachO64Host

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  IO.FS.createDirAll dir
  unless checkModuleWf runtime do throw (IO.userError "invalid SSA")
  let some (x, xw) := X64.emitModuleX64 runtime | throw (IO.userError "x86 emission")
  let some (a, aw) := Arm64.emitModuleArm64 runtime | throw (IO.userError "ARM emission")
  unless checkNativeModuleX64 runtime x xw && checkNativeModuleArm64 runtime a aw do
    throw (IO.userError "native certificate")
  let name := sinter_incin_sweep_v128.name
  let off := xw.funcs[0]!.entryOff
  let elf := writeHostElf64So [{ name, codeOff := off, size := x.size - off }] x
  let dylib := writeHostMachO64Dylib "@rpath/libsinter_incinerator_fast.dylib"
    [{ name, codeOff := aw.funcs[0]!.entryOff }] a
  unless checkStandaloneHostElf64 elf && checkStandaloneMachO64 dylib do
    throw (IO.userError "invalid standalone image")
  IO.FS.writeBinFile s!"{dir}/libsinter_incinerator_fast.so" elf
  IO.FS.writeBinFile s!"{dir}/libsinter_incinerator_fast.dylib" dylib
  IO.println s!"{name} certified x86={x.size} arm={a.size} bytes"
  return 0
