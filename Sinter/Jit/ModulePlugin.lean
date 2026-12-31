/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Compiler.IR.CompilerM
import Sinter.Jit.MetaAbiBridge
import Sinter.Object.Elf64Host

/-! Build a module plugin from Lean IR. The accompanying C file supplies a
    cross-check on the export set and the package-qualified import initializers.
    No C function body is compiled. -/

set_option autoImplicit false

namespace Sinter.Jit.ModulePlugin
open Lean Sinter.Backend Sinter.Object.Elf64Host

private structure Text where
  code : CodeBuf := .empty
  defs : Array (String × Nat) := #[]
  calls : Array (Nat × String) := #[]

private def Text.call (t : Text) (sym : String) : Text :=
  {t with code := (t.code.push8 0xe8).pushU32LE 0, calls := t.calls.push (t.code.size + 1, sym)}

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

private def sectionHeader (b : CodeBuf) (name kind flags off size link info align entsize : Nat) :=
  b.pushU32LE name.toUInt32 |>.pushU32LE kind.toUInt32 |>.pushU64LE flags.toUInt64
    |>.pushU64LE 0 |>.pushU64LE off.toUInt64 |>.pushU64LE size.toUInt64
    |>.pushU32LE link.toUInt32 |>.pushU32LE info.toUInt32
    |>.pushU64LE align.toUInt64 |>.pushU64LE entsize.toUInt64

/-- ELF64 relocatable text with PLT32 calls. The bundled ELF linker binds
    local helpers, leaving Lean runtime symbols to the loading process. -/
private def objectFile (t : Text) : Option ByteArray := do
  let mut strings := (CodeBuf.empty 512).put "\x00.text\x00.rela.text\x00.symtab\x00.strtab\x00".toUTF8
  let mut syms := (CodeBuf.empty 512).zeros 24
  let mut index : Std.HashMap String Nat := {}
  for (name, off) in t.defs do
    guard (!index.contains name && off < t.code.size)
    index := index.insert name (syms.size / 24)
    syms := syms.pushU32LE strings.size.toUInt32 |>.push2 0x12 0 |>.pushU16LE 1
      |>.pushU64LE off.toUInt64 |>.pushU64LE 0
    strings := (strings.put name.toUTF8).push8 0
  let mut rel := CodeBuf.empty (24 * t.calls.size)
  for (off, name) in t.calls do
    guard (off + 4 ≤ t.code.size)
    if !index.contains name then
      index := index.insert name (syms.size / 24)
      syms := syms.pushU32LE strings.size.toUInt32 |>.push2 0x10 0 |>.zeros 18
      strings := (strings.put name.toUTF8).push8 0
    rel := rel.pushU64LE off.toUInt64 |>.pushU32LE 4 |>.pushU32LE index[name]!.toUInt32
      |>.pushU64LE (0 - 4)
  let relOff := alignUp 8 (64 + t.code.size)
  let symOff := relOff + rel.size
  let strOff := symOff + syms.size
  let shOff := alignUp 8 (strOff + strings.size)
  let b := (CodeBuf.empty (shOff + 320)).push4 0x7f 69 76 70 |>.push3 2 1 1 |>.zeros 9
    |>.pushU16LE 1 |>.pushU16LE 62 |>.pushU32LE 1 |>.zeros 16 |>.pushU64LE shOff.toUInt64
    |>.zeros 4 |>.pushU16LE 64 |>.zeros 4 |>.pushU16LE 64 |>.pushU16LE 5 |>.pushU16LE 4
  let b := b.put t.code.bytes |>.padTo relOff |>.put rel.bytes |>.put syms.bytes
    |>.put strings.bytes |>.padTo shOff |>.zeros 64
  let b := sectionHeader b 1 1 6 64 t.code.size 0 0 16 0
  let b := sectionHeader b 7 4 0 relOff rel.size 3 1 8 24
  let b := sectionHeader b 18 2 0 symOff syms.size 4 1 8 24
  return (sectionHeader b 26 3 0 strOff strings.size 0 0 1 0).bytes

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
    guard (["tag", "drop", "del", "inc", "alloc", "isShared", "box64", "Nat.add", "Nat.sub",
      "Nat.mul", "Nat.decEq", "Nat.decLt", "Nat.decLe"].contains op)
    t := {t with calls := t.calls.push (off, "sinter_" ++ op.replace "." "_")}
  objectFile (← addInitializers t stem split lines)

private def readIR (paths : Array System.FilePath) : IO (Array IR.Decl) := do
  let parts ← readModuleDataParts paths
  let some (data, _) := parts.back? | throw <| IO.userError "empty IR"
  let some (_, ds) := data.entries.find? (·.1 == IR.declMapExt.name)
    | throw <| IO.userError "missing Lean IR"
  -- Lean serializes this particular extension as an array of IR.Decl.
  return unsafe unsafeCast ds

def run (args : List String) : IO UInt32 := do
  let "--plugin" :: stem :: pre :: "--sysroot" :: root :: "--abi" :: abi :: "-o" :: out :: paths := args
    | return 2
  unless System.Platform.isLinux && System.Platform.target.startsWith "x86_64" &&
      (paths.length == 1 || paths.length == 2) do return 2
  let root := System.FilePath.mk root
  let ds ← readIR (paths.toArray.map System.FilePath.mk)
  let some obj := emit ds stem pre (← IO.FS.readFile abi) (paths.length == 2)
    | IO.eprintln "unsupported module IR or native ABI"; return 1
  IO.FS.withTempDir fun dir => do
    let path := dir / "module.o"
    IO.FS.writeBinFile path obj
    let result ← IO.Process.output {
      cmd := (root / "bin" / "ld.lld").toString
      args := #["-shared", "--gc-sections", "-z", "noexecstack", "-o", out, path.toString,
        (root / "providers" / "sinter_plugin.o").toString] }
    unless result.exitCode == 0 do IO.eprint result.stderr
    return result.exitCode

end Sinter.Jit.ModulePlugin
