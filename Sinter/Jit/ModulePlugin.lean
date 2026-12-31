/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Compiler.IR.CompilerM
import Sinter.Jit.MetaAbiBridge
import Sinter.Object.Elf64Reloc

/-! Build a module plugin from Lean IR. The accompanying C file supplies a
    cross-check on the export set and the package-qualified import initializers.
    No C function body is compiled. -/

set_option autoImplicit false

namespace Sinter.Jit.ModulePlugin
open Lean Sinter.Backend Sinter.Object.Elf64Reloc

/-- Import initializers take the original builtin bit and return an owning
    IO result. Preserve the first error, releasing only successes. -/
private def initializer (t : Text) (name : String) (phase : Nat)
    (init? : Option String) (deps : Array String) : Text := Id.run do
  -- endbr64; push rbx; mov ebx,edi; mov edi,phase
  let mut t := {t with
    defs := t.defs.push (name, t.code.size)
    code := (t.code.push4 0xf3 0x0f 0x1e 0xfa |>.push4 0x53 0x89 0xfb 0xbf).pushU32LE phase.toUInt32}
  t := t.call "sinter_begin"
  -- test al,al; jz ok
  let skip := t.code.size + 4
  t := {t with code := (t.code.push4 0x84 0xc0 0x0f 0x84).pushU32LE 0}
  if let some fn := init? then t := t.call fn
  let mut errors := #[]
  for dep in deps do
    t := ({t with code := t.code.push2 0x89 0xdf} : Text).call dep
    -- cmp byte [rax+7],0; jne return
    errors := errors.push (t.code.size + 6)
    t := {t with code := t.code.push4 0x80 0x78 7 0 |>.push2 0x0f 0x85 |>.pushU32LE 0}
    t := {t with code := t.code.push4 0x48 0x89 0xc7 0xbe |>.pushU32LE 1}
    t := t.call "sinter_drop"
  t := {t with code := t.code.patchU32LE skip (t.code.size - skip - 4).toUInt32}
  t := t.call "sinter_ok"
  for off in errors do
    t := {t with code := t.code.patchU32LE off (t.code.size - off - 4).toUInt32}
  return {t with code := t.code.push2 0x5b 0xc3}

private def cType : IR.IRType → Option String
  | .float => some "double"
  | .float32 => some "float"
  | .uint8 => some "uint8_t"
  | .uint16 => some "uint16_t"
  | .uint32 => some "uint32_t"
  | .uint64 => some "uint64_t"
  | .usize => some "size_t"
  | .object | .tobject | .tagged | .erased => some "lean_object*"
  | _ => none

private def prototype (d : IR.Decl) (name : String) : Option String := do
  let args ← d.params.toList.mapM (fun p => cType p.ty)
  return s!"LEAN_EXPORT {← cType d.resultType} {name}({String.intercalate ", " args});"

private def isInit (s : String) :=
  ["initialize_", "runtime_initialize_", "meta_initialize_"].any (s.startsWith ·)

-- Accept the stock compiler's import-only initializer grammar. A user
-- initializer or an additional global requires the ordinary native build.
private def addInitializers (t : Text) (stem : String) (split : Bool)
    (lines : List String) : Option Text := do
  let names := if split then #["runtime_initialize_", "meta_initialize_", "initialize_"]
    else #["initialize_"]
  let mut t := t
  for h : i in [:names.size] do
    let name := names[i] ++ stem
    let _ :: body := lines.dropWhile (· != s!"LEAN_EXPORT lean_object* {name}(uint8_t builtin) \{")
      | failure
    let mut deps := #[]
    let mut init? := none
    for line in body.takeWhile (· != "}") do
      if line == "lean_initialize_runtime_module();" || line == "lean_initialize();" then
        init? := some (line.dropEnd 3).copy
      else if line.startsWith "res = " && line.endsWith "(builtin);" then
        let dep := ((line.drop 6).dropEnd 10).copy
        guard (isInit dep)
        deps := deps.push dep
      else
        guard (line == "lean_object * res;" || line.startsWith "if (_G_" ||
          line.startsWith "_G_" || line == "if (lean_io_result_is_error(res)) return res;" ||
          line == "lean_dec_ref(res);" || line == "return lean_io_result_mk_ok(lean_box(0));" ||
          line == s!"return {name}(builtin);")
    t := initializer t name i init? deps
  return t

private def emit (ds : Array IR.Decl) (stem pre abi : String) (split : Bool) : Option ByteArray := do
  let lines := abi.splitOn "\n"
  let prototypes := lines.filter (fun l => l.startsWith "LEAN_EXPORT " && l.endsWith ";")
  guard (prototypes.length == ds.size)
  let (code, offsets, calls) ← MetaAbiBridge.compilePlugin ds
  let mut t : Text := {code := {bytes := code}}
  for h : i in [:ds.size] do
    let d := ds[i]
    let name := d.name.mangle pre
    guard (prototypes.contains (← prototype d name))
    t := {t with defs := t.defs.push (name, ← offsets[i]?)}
  for (off, op) in calls do
    guard (["drop", "del", "inc", "alloc", "box64", "box32bits", "Nat.add", "Nat.sub",
      "Nat.mul", "Nat.decEq", "Nat.decLt", "Nat.decLe"].contains op)
    t := {t with calls := t.calls.push (off, "sinter_" ++ op.replace "." "_")}
  objectFile (← addInitializers t stem split lines)

/-- Let Lean's registered IR extension read its own entries. The plugin
    receives only module parts, without the package import search path.
    Import just the declaration table, without loading dependencies or
    executing any of the module's initializers. -/
private def readIR (dir : System.FilePath) (paths : Array System.FilePath) : IO (Option (Array IR.Decl)) := do
  let parts ← readModuleDataParts paths
  let some (data, _) := parts.back? | throw <| IO.userError "empty IR"
  let some entry := data.entries.find? (·.1 == IR.declMapExt.name)
    | return none
  let file := dir / "decls.olean"
  let mod := `SinterPluginDecls
  let table : ModuleData := { (default : ModuleData) with entries := #[entry] }
  saveModuleDataParts mod #[(file, table)]
  let arts : NameMap ImportArtifacts := ({} : NameMap ImportArtifacts).insert mod (.ofArrays #[#[file]])
  let env ← importModules #[{module := mod}] {} (arts := arts) (loadExts := false)
  let some idx := env.getModuleIdx? mod | throw <| IO.userError "missing IR declaration table"
  return some (IR.declMapExt.getModuleEntries env idx)

-- Lake can memoize these decisions for identical input artifacts. I/O errors,
-- linker failures and other exceptions must remain retryable.
private def unsupported (reason : String) : IO UInt32 := do
  IO.eprintln reason
  IO.println "SINTER_UNSUPPORTED_PLUGIN_V1"
  return 1

def run (args : List String) : IO UInt32 := do
  let "--plugin" :: stem :: pre :: "--sysroot" :: root :: "--abi" :: abi :: "-o" :: out :: paths := args
    | return 2
  unless System.Platform.isLinux && System.Platform.target.startsWith "x86_64" &&
      (paths.length == 1 || paths.length == 2) do return 2
  let root := System.FilePath.mk root
  IO.FS.withTempDir fun dir => do
    let some ds ← readIR dir (paths.toArray.map System.FilePath.mk)
      | return ← unsupported "missing Lean IR"
    let some obj := emit ds stem pre (← IO.FS.readFile abi) (paths.length == 2)
      | return ← unsupported "unsupported module IR or native ABI"
    let path := dir / "module.o"
    IO.FS.writeBinFile path obj
    let result ← IO.Process.output {
      cmd := (root / "bin" / "ld.lld").toString
      args := #["-shared", "--gc-sections", "-z", "noexecstack", "-o", out, path.toString,
        (root / "providers" / "sinter_plugin.o").toString] }
    unless result.exitCode == 0 do IO.eprint result.stderr
    return result.exitCode

end Sinter.Jit.ModulePlugin
