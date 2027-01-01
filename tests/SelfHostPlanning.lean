/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Bootstrap.SelfHostCompiler

/-! Run with `lake env lean --run tests/SelfHostPlanning.lean`.
    The reference follows the pre-sharing bootstrap down to the exported ELF. -/
set_option autoImplicit false
open Sinter.Ir Sinter.Cert Sinter.Backend Sinter.Bootstrap Sinter.Runtime
open Sinter.Object.Elf64Host

#print axioms Planning.emit_eq
#print axioms Planning.certified
#print axioms checkedElf?_eq
#print axioms compileResident_eq

private def reference (m : SinterModule) (exports : List (String × Nat)) : Option ByteArray := do
  let names := exports.map Prod.fst
  guard (!names.any String.isEmpty && names.eraseDups.length == names.length)
  guard (exports.all (fun e => e.2 < m.funcs.size))
  let (code,w) ← X64.emitModuleX64 m
  let xs := Sinter.Object.DebugSym.procedures m (w.funcs.map (·.entryOff)) code.size
  let syms : List ElfExport := exports.map fun (name,i) =>
    { name, codeOff := w.funcs[i]!.entryOff, size := xs[i]!.2.2.toNat }
  let elf ← Sinter.Object.DebugSym.hostElf syms code xs
  guard (checkStandaloneHostElf64 elf)
  return elf

example (m : SinterModule) (exports : List (String × Nat)) :
    checkedElf? m exports = reference m exports := by
  rw [checkedElf?_eq]
  rfl

private def compare (m : SinterModule) (exports : List (String × Nat)) : IO Unit := do
  let some prior := reference m exports | throw (IO.userError "reference rejected fixture")
  let some actual := checkedElf? m exports | throw (IO.userError "planned ELF rejected")
  unless actual == prior do throw (IO.userError "ELF bytes changed")
  let some (code,w) := Planning.emit m | throw (IO.userError "missing witness")
  unless checkNativeModuleX64 m code w do throw (IO.userError "native replay failed")
  if checkNativeModuleX64 m (code.set! 0 (code[0]! ^^^ 1)) w then
    throw (IO.userError "changed code accepted by replay")
  IO.println s!"{m.funcs.size} procedures, {w.observeTable.size} observations, {actual.size} ELF bytes"

private def bad (m : SinterModule) (exports : List (String × Nat)) : IO Unit := do
  unless (reference m exports).isNone && (checkedElf? m exports).isNone do
    throw (IO.userError "invalid input accepted")

open Sinter.Frontend Sinter.Frontend.OleanPlugin

-- Independently take the same two-function olean through the old ELF path.
private def byteABI : IO Unit := do
  let obj := OleanTestBuilder.samplePluginOleanV4
  let entry := "bump=Mach.bump"
  let spec := entry.toUTF8
  let .ok m := decodeOleanModuleData obj | throw (IO.userError "sample decode failed")
  let env := mergeKEnvs [m.kenv]
  let .ok (view,ops,rules) := compilerInputs env true true m.operational
    | throw (IO.userError "sample input validation failed")
  let .ok (anf,names,used) := eraseEntriesWith view [Sinter.Cli.parseEntrySpec entry]
      compilerFuel true true ops rules | throw (IO.userError "sample erasure failed")
  let (opt,exports) := Specialize.optimizeEntries anf names
  let a := lowerEntries opt exports used runtimeFuncs compilerFuel
  let ir := checkedMiddleEndFrom runtimeFuncs.size a.ssa
  let some expected := reference ir (runtimeExports ++ a.exports)
    | throw (IO.userError "sample reference failed")
  let hdr := ByteArray.mk <| #[0,8,16,24].map fun i => (obj.size >>> i).toUInt8
  let slab := encodeKEnvBin (OleanLower.prepare env)
  unless sinterCompileOleanToElf64 obj spec == expected &&
      sinterCompileBundleToElf64 (hdr ++ obj) spec == expected &&
      sinterCompileKEnvBinToElf64 slab spec == expected do
    throw (IO.userError "compiler byte ABI changed")
  unless (sinterCompileOleanToElf64 obj "missing".toUTF8).isEmpty &&
      (sinterCompileBundleToElf64 hdr spec).isEmpty do
    throw (IO.userError "malformed request accepted")
  IO.println s!"olean, bundle, KEnv agree on {expected.size} ELF bytes"

def main : IO Unit := do
  let f := SinterFunc.ofSlots "tick" 0 .i64 #[.tok,.i64]
    #[⟨0,3,0,0,0⟩] #[.observePt 5 0, .const64 .i64 1 7, .ret .i64 1 0] #[]
  let m : SinterModule := { funcs := #[f], entryFunc := 0 }
  compare m [("tick",0)]
  compare allocatorModule runtimeExports
  bad m [("",0)]
  bad m [("tick",0),("tick",0)]
  bad m [("past",1)]
  bad {m with entryFunc := 1} [("tick",0)]
  bad {m with funcs := #[{f with blocks := #[]}]} [("tick",0)]
  bad {m with funcs := #[]} []
  byteABI
