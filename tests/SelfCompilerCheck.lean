/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Bootstrap.SelfHostCompiler

/-! Exercise the pure entry points in Stage 0 independently of native
    self-compilation. The generated KEnv comes from an actual olean. -/
open Sinter.Bootstrap Sinter.Frontend Sinter.Frontend.OleanPlugin

open Sinter.Perceus Sinter.Runtime

/-- Calls both sides of a dispatcher split using the unchanged PAP ABI.
    Keep the functions separate so optimization cannot remove the calls. -/
private def dispatcherTest : Sinter.Ir.SinterModule :=
  let targets : List AnfFunDecl := (List.range 65).map fun i =>
    { name := s!"add_{i}", params := [(0,.owned)]
      body := .letVal 1 (.prim .add (.var 0) (.scalar i.toUInt64)) (.ret (.var 1)) }
  -- Name each target in a real PAP site so sparse dispatch builds three
  -- unary leaves. The high index also tests the bitmap above bit 63.
  let refs : List AnfFunDecl := (List.range 65).map fun i =>
    { name := s!"ref_{i}", params := []
      body := .letVal 0 (.mkPap i 1 []) (.ret (.var 0)) }
  -- Saturation supplies the sixth argument via the direct stack ABI.
  let addLast : AnfFunDecl := {
    name := "add_last", params := (List.range 6).map (·,.owned)
    body := .letVal 6 (.prim .add (.var 4) (.var 5)) (.ret (.var 6)) }
  let run : AnfFunDecl := {
    name := "dispatch", params := [(0,.owned)]
    body := .letVal 1 (.mkPap 31 1 []) <|
      .letVal 2 (.applyN (.var 1) [.var 0]) <|
      .letVal 3 (.mkPap 32 1 []) <|
      .letVal 4 (.applyN (.var 3) [.var 2]) <|
      .letVal 5 (.mkPap 65 6 [.scalar 0,.scalar 1,.scalar 2,.scalar 3,.scalar 0]) <|
      .letVal 6 (.applyN (.var 5) [.var 4]) (.ret (.var 6)) }
  lowerAnfToSinterModule (perceusCompileModule ⟨targets ++ [addLast,run] ++ refs, 66⟩) runtimeFuncs

def main (args : List String) : IO Unit := do
  let [dir, preludeFile] := args | throw (IO.userError "expected fixture directory and Prelude.olean")
  let d := dispatcherTest
  -- Exercise the ordinary interpreter and still reject undecodable dead procedures.
  unless d.funcs.all (·.decodeAllSlots.isSome) do
    throw (IO.userError "invalid dispatcher procedure")
  let some (.returned r _ _) := Sinter.Ir.evalModule 8000 d [tagScalar 7] (mkFreshHeapArenas 4096 128)
    | throw (IO.userError "dispatch evaluation failed")
  unless r == tagScalar 70 do throw (IO.userError "dispatch crossed the wrong leaf")
  let some so := checkedElf? d (runtimeExports ++ [("bench",d.entryFunc.toNat)])
    | throw (IO.userError "dispatcher failed native certification")
  IO.FS.writeBinFile s!"{dir}/libdispatch.so" so
  let pub ← IO.FS.readBinFile preludeFile
  let srv ← IO.FS.readBinFile (preludeFile ++ ".server")
  let priv ← IO.FS.readBinFile (preludeFile ++ ".private")
  let .ok m := decodeOleanParts pub srv priv
    | throw (IO.userError "module companion decode failed")
  unless !m.kenv.csimpRules.isEmpty && (verifyAllCsimps m.kenv).isOk do
    throw (IO.userError "missing or unverifiable Prelude compiler rewrites")
  if (decodeOleanParts pub priv srv).isOk ||
     (decodeOleanParts pub srv (priv.extract 0 (priv.size - 8))).isOk then
    throw (IO.userError "accepted invalid companion files")
  for seg in ["0", "01", "1_123", "_4", "5_", "6__7", "λ", "9998"] do
    let expected := match seg.toNat? with
      | some n => KName.num .anonymous n
      | none => KName.mkSimple seg
    unless Sinter.Cli.parseKName seg == expected do
      throw (IO.userError s!"changed name segment {seg}")
  let read := fun (file : String) => IO.FS.readBinFile s!"{dir}/{file}"
  let check := fun (file : String) (bytes : ByteArray) => do
    let expected ← read file
    unless bytes.size > 0 && bytes == expected do
      throw (IO.userError s!"pure compiler disagrees with Stage 0 on {file}")
    IO.println s!"pure compiler matches {file} ({bytes.size} bytes)"
  let obj ← read "rbmap_fbip.olean"
  let spec ← read "rb.spec"
  check "librb.so" (sinterCompileOleanToElf64 obj spec)
  check "libreal.so" (sinterCompileBundleToElf64 (← read "real.bundle") (← read "real.spec"))
  let .ok m := decodeOleanModuleData (← read "scalar.olean")
    | throw (IO.userError "scalar fixture decode failed")
  let bin := encodeKEnvBin (OleanLower.prepare m.kenv)
  IO.FS.writeBinFile s!"{dir}/scalar.sinterkv" bin
  let scalarSpec ← read "scalar.spec"
  check "libscalar.so" (sinterCompileKEnvBinToElf64 bin scalarSpec)
  let .ok env := decodeKEnvBin bin | throw (IO.userError "scalar KEnv decode failed")
  let some (bank,cold) := compileResident {} env scalarSpec false {}
    | throw (IO.userError "resident compiler rejected scalar input")
  unless bank.graph.isSome do throw (IO.userError "missing closed worker graph")
  let some (_,warm) := compileResident bank env scalarSpec false {}
    | throw (IO.userError "resident compiler rejected scalar replay")
  check "libscalar.so" cold
  check "libscalar.so" warm
  if (compileResident bank env "missingEntry".toUTF8 false {}).isSome then
    throw (IO.userError "resident compiler accepted a missing root")
  unless (sinterCompileKEnvBinToElf64 .empty spec).isEmpty &&
         (sinterCompileBundleToElf64 (obj.extract 0 3) spec).isEmpty &&
         (sinterCompileOleanToElf64 (obj.extract 0 104) spec).isEmpty do
    throw (IO.userError "accepted malformed compiler input")
