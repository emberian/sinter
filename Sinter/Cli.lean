/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.OleanPlugin
import Sinter.Frontend.Dictionary
import Sinter.Frontend.OleanLower
import Sinter.Frontend.Wasm
import Sinter.Backend.WasmEmit
import Sinter.Runtime.Allocator
import Sinter.Cert.CheckNative
import Sinter.Cert.UpfrontCompilerSound
import Sinter.Object.Elf64Host
import Sinter.Object.Elf64Exe
import Sinter.Object.MachO64Host
import Sinter.Splice.EulerNative
import Sinter.Bootstrap.SelfHostCompiler

/-!
# `sinterc` — Standalone Zero-C Native Compiler CLI (`Sinter.Cli`)

Compiles real Lean 4 `.olean` v4 modules (as well as `MACHKENV` binary slabs and WebAssembly 2.0
`.wasm` binaries) directly into certified standalone zero-C Linux x86-64 ELF64 `.so` (`0`
`DT_NEEDED`) and Apple Silicon ARM64 Mach-O64 `.dylib` (`0` `LC_LOAD_DYLIB`) shared libraries:

- **`sinterc compile-olean <in1.olean> [in2.olean ...] --entry <Decl> [--entry <Decl2> ...] --out-dir <dir>`**:
  Decodes `.olean` v4 compacted object graphs directly from disk via `decodeOleanCone`
  (zero `leanexport`, zero JSON, zero HOAS), merges their `KEnv`s, lowers through
  `LeanExpr → ANF-Perceus → SinterSSA` (linked with `Sinter.Runtime.runtimeFuncs` by default, or
  arena-free Lean `--load-dynlib` C-ABI mode with `--plugin`), gates emission with `checkModuleWf`,
  `checkNativeModuleX64`, `checkNativeModuleArm64`, `checkStandaloneHostElf64`, and
  `checkStandaloneMachO64`, and writes `<out-dir>/lib<name>.so` + `<out-dir>/lib<name>.dylib`.
- **`sinterc compile-olean <input.olean> --entry <Decl> --exe -o <path>`**
  packages the checked x86-64 text with a Linux process entry point. Arguments are
  the UTF-8 argument list for IO Unit or IO UInt32, or decimal naturals. Results can be a Nat, a pair of Nats or a
  stdout buffer (Array UInt8). IO entries use generated recursion companions. Other overrides require `--allow-partial`.
- **`sinterc compile-olean ... --verified`** uses the dual-ISA verified scalar compiler.
  Its supported forms include dynamic conditionals and counted successor loops.
  The fixed export is `sinter_entry` with a view-table argument followed by one
  to three tagged words. The fixed install name is `@rpath/libsinter_verified.dylib`.
  The compiler refuses unsupported residual forms before writing either file.
- **`sinterc compile-machkenv <in.sinterkv> --entry <Decl> ... --out-dir <dir>`** (or `--machkenv <file>`).
- **`sinterc compile-wasm <in.wasm> [--entry <exportName>] --out-dir <dir>`** (or `--wasm <file>`).
- **`sinterc compile-olean <in.olean> --entry <Decl> --wasm -o <out.wasm>`**
  emits freestanding wasm32 with tagged i64 exports and private linear memory.
- **`sinterc optimize-wasm <in.wasm> -o <out.wasm>`** preserves the source
  function signatures, exports, memory and data while optimizing through SSA.
- **`sinterc inspect-olean <in.olean>`**: decodes and reports `.olean` v4 header and declaration stats.
-/

set_option autoImplicit false

namespace Sinter.Cli

open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Frontend Sinter.Frontend.OleanPlugin
open Sinter.Frontend.Wasm Sinter.Runtime
open Sinter.Object.Elf64Host Sinter.Object.MachO64Host Sinter.Object.Elf64Exe

private def usageText : String :=
  "sinterc — Sinter zero-C certified native compiler\n\n" ++
  "Usage:\n" ++
  "  sinterc compile-olean <in1.olean> [in2.olean ...] [--entry <Decl> ...] --out-dir <dir> [--name <stem>]\n" ++
  "                        [--verified] [--plugin] [--allow-partial] [--profile] [--no-runtime] [--fuel <N>]\n" ++
  "    (Omitting --entry exports all computable definitions declared in the final .olean module.)\n" ++
  "  sinterc compile-olean <in1.olean> [in2.olean ...] [--entry <Decl>] --exe -o <path> [--allow-partial]\n" ++
  "    (Omitting --entry defaults to `main` for IO Unit or IO UInt32, optionally taking List String. Also accepts 0..5 decimal Nat args -> Nat, Nat × Nat, or Array UInt8.)\n" ++
  "  sinterc compile-machkenv <in.sinterkv> --entry <Decl> [--entry <Sym=Decl> ...]\n" ++
  "                           --out-dir <dir> [--name <stem>] [--plugin] [--no-runtime] [--fuel <N>]\n" ++
  "  sinterc compile-wasm <in.wasm> [--entry <exportName>] --out-dir <dir> [--name <stem>]\n" ++
  "  sinterc compile-olean <in.olean> ... --entry <Decl> --wasm -o <out.wasm> [--allow-partial]\n" ++
  "  sinterc optimize-wasm <in.wasm> -o <out.wasm>\n" ++
  "  sinterc emit-continuant <dir>\n" ++
  "    Write inline PCLMULQDQ and PMULL bodies and their physical vector indices.\n" ++
  "    Ports in order are a b c d symbol 0x86 scratch0 scratch1 scratch2 scratch3.\n" ++
  "    Matrix entries update in place. Both bodies fall through.\n" ++
  "  sinterc inspect-olean <in.olean>\n\n" ++
  "  --target host|x86_64|arm64|all selects native outputs (default all).\n" ++
  "  --full-runtime retains all runtime exports for Lean libraries and executables.\n" ++
  "  By default libraries retain allocation, dup, drop, drain and reachable helpers.\n" ++
  "  --fast skips independent native certificate replay for ordinary SSA.\n" ++
  "  --verified takes one scalar entry and exports sinter_entry(views, tagged_args...).\n" ++
  "  It emits standalone libraries without a runtime. Unsupported forms are refused.\n" ++
  "  --trusted-heap enables direct object words for trusted standalone Lean inputs.\n" ++
  "  Use a private slab with valid runtime objects and control words.\n" ++
  "  --private-olean <file.olean> includes its .server and .private companions in compile-olean.\n" ++
  "  --plugin takes one entry and uses its mangled Lean name as the symbol and library stem.\n"

private inductive NativeTarget where
  | x86_64 | arm64 | all
  deriving BEq

private def nativeTarget : String → Except String NativeTarget
  | "all" => .ok .all
  | "x86_64" => .ok .x86_64
  | "arm64" => .ok .arm64
  | "host" =>
    let t := System.Platform.target
    if System.Platform.isLinux && (t.isEmpty || t.startsWith "x86_64") then .ok .x86_64
    else if System.Platform.isOSX && (t.isEmpty || t.startsWith "arm64" || t.startsWith "aarch64") then .ok .arm64
    else .error s!"unsupported native host {t}"
  | _ => .error "expected --target host|x86_64|arm64|all"

private structure CliOpts where
  mode       : String := ""
  inputs     : List String := []
  privateInputs : List String := []
  entries    : List String := []
  outDir     : String := "."
  libStem    : String := "sinter_out"
  exe : Bool := false
  wasm : Bool := false
  output : Option String := none
  launch : Option (Nat × Output) := none
  verified : Bool := false
  explicitFuel : Bool := false
  profile : Bool := false
  target : Option NativeTarget := none
  fast : Bool := false
  allowPartial : Bool := false
  pluginMode : Bool := false
  noRuntime  : Bool := false
  fullRuntime : Bool := false
  trustedHeap : Bool := false
  autoEntries : Bool := false
  fuel       : Nat := 512

private def parseArgs : List String → CliOpts → Except String CliOpts
  | [], opts => .ok opts
  | "--help" :: _, _ | "-h" :: _, _ => .error "HELP"
  | "--private-olean" :: path :: rest, opts =>
    if opts.mode != "compile-olean" || path.startsWith "--" then
      .error "--private-olean requires compile-olean and a file path"
    else parseArgs rest { opts with inputs := opts.inputs ++ [path], privateInputs := path :: opts.privateInputs }
  | "--entry" :: e :: rest, opts =>
    parseArgs rest { opts with entries := opts.entries ++ [e] }
  | "--exe" :: rest, opts => parseArgs rest { opts with exe := true }
  | "-o" :: path :: rest, opts =>
    if path.isEmpty || path.startsWith "--" || opts.output.isSome then .error "expected a single nonempty output path"
    else parseArgs rest { opts with output := some path }
  | ["-o"], _ => .error "missing -o path"
  | "--out-dir" :: d :: rest, opts =>
    parseArgs rest { opts with outDir := d }
  | "--name" :: nm :: rest, opts =>
    parseArgs rest { opts with libStem := nm }
  | "--allow-partial" :: rest, opts => parseArgs rest { opts with allowPartial := true }
  | "--verified" :: rest, opts => parseArgs rest { opts with verified := true }
  | "--fast" :: rest, opts => parseArgs rest { opts with fast := true }
  | ["--target"], _ => .error "missing --target value"
  | "--target" :: t :: rest, opts => do
    if opts.target.isSome then throw "duplicate --target"
    parseArgs rest { opts with target := some (← nativeTarget t) }
  | "--profile" :: rest, opts => parseArgs rest { opts with profile := true }
  | "--plugin" :: rest, opts =>
    parseArgs rest { opts with pluginMode := true }
  | "--trusted-heap" :: rest, opts =>
    parseArgs rest { opts with trustedHeap := true }
  | "--full-runtime" :: rest, opts =>
    parseArgs rest { opts with fullRuntime := true }
  | "--no-runtime" :: rest, opts =>
    parseArgs rest { opts with noRuntime := true }
  | "--fuel" :: fStr :: rest, opts =>
    match fStr.toNat? with
    | some n => parseArgs rest { opts with fuel := n, explicitFuel := true }
    | none   => .error s!"invalid --fuel value: {fStr}"
  | "--machkenv" :: path :: rest, opts =>
    parseArgs rest { opts with mode := "compile-machkenv", inputs := opts.inputs ++ [path] }
  | "--wasm" :: rest, opts =>
    if opts.mode == "compile-olean" then parseArgs rest { opts with wasm := true }
    else if opts.mode.isEmpty then
      match rest with
      | path :: tail => parseArgs tail { opts with mode := "compile-wasm", inputs := opts.inputs ++ [path] }
      | _ => .error "missing Wasm input"
    else .error "--wasm output requires compile-olean"
  | arg :: rest, opts =>
    if arg.startsWith "--" then
      .error s!"unknown option: {arg}"
    else if opts.mode.isEmpty &&
        (arg == "compile-olean" || arg == "compile-machkenv" ||
         arg == "compile-wasm" || arg == "optimize-wasm" || arg == "inspect-olean") then
      parseArgs rest { opts with mode := arg }
    else
      parseArgs rest { opts with inputs := opts.inputs ++ [arg] }

private def phaseTime (opts : CliOpts) (phase : String) (start : Nat) : IO Nat := do
  let tick ← IO.monoNanosNow
  if opts.profile then IO.eprintln s!"PROFILE {phase} {tick - start} ns"
  return tick

/-- Reject pointers, words and packed argument tuples at the process
    boundary. Matching the function arity alone would allow a tagged
    decimal to be used as an object offset. -/
private def entryAbi (env : KEnv) (n : KName) : Option (Nat × Output) := do
  let ty ← match env.findDecl? n with
    | some (.defn _ _ t ..) | some (.opaqueDecl _ _ t ..) => some t
    | _ => none
  if let (.const io _, [out]) := (stripForalls ty).getAppFnArgs then
    if io == .mkSimple "IO" then
      let arity ← match ty with
        | .forallE _ arg (.app ..) => do
          let (.const list _, [.const elem _]) := arg.getAppFnArgs | none
          guard (list == .mkSimple "List" && elem == .mkSimple "String")
          pure 1
        | .app .. => some 0
        | _ => none
      let .const res _ := out | none
      guard (res == .mkSimple "Unit" || res == .mkSimple "UInt32")
      return (arity,.io (res == .mkSimple "Unit"))
  let nat := KExpr.const (.mkSimple "Nat") []
  let rec arity : KExpr → Option Nat
    | .forallE _ t b => if t == nat then (arity b).map (·+1) else none
    | _ => some 0
  let k ← arity ty
  guard (k ≤ 5)
  let result := stripForalls ty
  if result == nat then return (k, .scalar)
  match result.getAppFnArgs with
  | (.const name _, [a,b]) =>
    guard (name == .mkSimple "Prod" && a == nat && b == nat)
    return (k, .pair)
  | (.const name _, [a]) =>
    guard (name == .mkSimple "Array" && a == .const (.mkSimple "UInt8") [])
    return (k, .bytes)
  | _ => none

private def onChecked {α : Type}
    (ordinary : (m : SinterModule) → ModuleReplay m → checkModuleWf m = true → α)
    (direct : (p : Sinter.Perceus.HeapProgram) → ModuleReplay p.ir → checkModuleWf p.ir = true → α) :
    (src : SinterModule ⊕ Sinter.Perceus.HeapProgram) →
    ModuleReplay (src.elim id (·.ir)) → checkModuleWf (src.elim id (·.ir)) = true → α
  | .inl m => ordinary m
  | .inr p => direct p

/-- On a rejected large cone, identify the first bad procedures and
    distinguish malformed records, missing observations and SSA failures. -/
private def reportRejected (m : SinterModule) : IO Unit := do
  let mut count := 0
  for i in [:m.funcs.size] do
    let f := m.funcs[i]!
    if checkFuncWf m.funcs f then continue
    count := count + 1
    if count > 10 then break
    IO.eprintln s!"PROFILE rejected {i} {f.name} arity={f.arity} regs={f.numRegs} ops={f.numOps} blocks={f.blocks.size}"
    let some slices := f.blockSlices | do
      IO.eprintln "PROFILE invalid block table"
      continue
    if !checkObserveBoundedSlices f slices then IO.eprintln "PROFILE observation bound failed"
    let some dom := computeDomDefsFromSlices f slices | do
      IO.eprintln "PROFILE dominance analysis failed"
      continue
    for j in [:f.blocks.size] do
      if !checkBlockWfSlice m.funcs f j f.blocks[j]! slices[j]! dom[j]! then
        IO.eprintln s!"PROFILE rejected block {j} (starts at {f.blocks[j]!.startOp})"
        for op in slices[j]! do
          match op with
          | .call _ _ _ fid _ n _ | .tailCall fid _ n _ =>
            let ar := m.funcs[fid.toNat]?.map (·.arity)
            if ar != some n then IO.eprintln s!"PROFILE call {fid} args={n} declared={ar}"
          | _ => pure ()
        break

/-- The origin travels with the exact module, never with a binary witness. -/
private def emitNativeModule (src : SinterModule ⊕ Sinter.Perceus.HeapProgram) (exports : List (String × Nat))
    (outDir libStem : String) (opts : CliOpts) : IO UInt32 := do
  let mod := src.elim id (·.ir)
  let symbols := exports.map Prod.fst
  if symbols.any String.isEmpty || symbols.eraseDups.length != symbols.length then
    IO.eprintln "sinterc: export symbols must be nonempty and unique"
    return 2
  if exports.any (fun (_, fi) => fi >= mod.funcs.size) then
    IO.eprintln "sinterc: export index outside the lowered module"
    return 1
  let t0 ← IO.monoNanosNow
  let cache := prepareReplay mod
  let .isTrue hw := (inferInstance : Decidable (cache.wf = true)) | do
    IO.eprintln "sinterc: FAIL checkModuleWf rejected lowered SinterModule"
    if opts.profile then reportRejected mod
    return 1
  let t1 ← phaseTime opts "backend.checkModuleWf" t0
  have wf := cache.wf_eq.symm.trans hw
  let some raw := cache.native.attach
    | IO.eprintln "sinterc: invalid or unsupported native slot"; return 1
  let decoded : { d // mod.funcs.mapM decodeNative = some d } :=
    ⟨raw.val, cache.native_eq.symm.trans raw.property⟩
  let ready ← phaseTime opts "backend.prepare" t1
  let target := opts.target.getD .all
  let label := if opts.fast then "FAST" else "CERTIFIED"
  let mut pending : Array (String × ByteArray × String × Nat × Nat) := #[]
  let mut tick := ready
  if target != .arm64 then
    let some (x64Code, x64Wit) := X64.emitPrepared src wf decoded
      | IO.eprintln "sinterc: x86-64 emission failed"; return 1
    tick ← phaseTime opts "backend.emitX64" tick
    unless opts.fast do
      unless onChecked checkNativeModuleX64Prepared
          checkHeapX64Prepared src cache wf x64Code x64Wit do
        IO.eprintln "sinterc: FAIL checkNativeModuleX64 rejected emitted x86-64 machine code"
        return 1
      tick ← phaseTime opts "backend.checkX64" tick
    if opts.exe then
      let some path := opts.output | return 2
      let some (arity, output) := opts.launch | return 2
      let some (_, entry) := exports.getLast? | return 2
      let some fn := mod.funcs[entry]? | return 1
      let some drop := exports.lookup "mach_drop_lazy" | return 1
      let some drain := exports.lookup "mach_drain_drops" | return 1
      let some add := exports.lookup "nat_add_slow" | return 1
      let some mul := exports.lookup "nat_mul_slow" | return 1
      unless fn.arity.toNat == arity do
        IO.eprintln "sinterc: entry arity changed during lowering"
        return 1
      let cfg : Launch := { arity, output, entry := x64Wit.funcs[entry]!.entryOff
                            drop := x64Wit.funcs[drop]!.entryOff
                            drain := x64Wit.funcs[drain]!.entryOff
                            add := x64Wit.funcs[add]!.entryOff
                            mul := x64Wit.funcs[mul]!.entryOff }
      let some img := writeStandaloneElf64Exe cfg x64Code
        | IO.eprintln "sinterc: invalid standalone layout"; return 1
      unless checkLaunch cfg x64Code img do
        IO.eprintln "sinterc: failed standalone ELF64 validation"
        return 1
      IO.FS.writeBinFile path img
      IO.setAccessRights path { user := { read := true, write := true, execution := true }
                                group := { read := true, execution := true }
                                other := { read := true, execution := true } }
      IO.println s!"{label} {path} ({img.size} B, static x86-64, {arity} arguments)"
      return 0
    let elfExports : List ElfExport := exports.map fun (sym, fi) =>
      let off := x64Wit.funcs[fi]!.entryOff
      let last := (x64Wit.funcs[fi+1]?.map (·.entryOff)).getD x64Code.size
      { name := sym, codeOff := off, size := last - off }
    let so := writeHostElf64So elfExports x64Code
    unless checkStandaloneHostElf64 so do
      IO.eprintln "sinterc: FAIL checkStandaloneHostElf64 rejected ELF64 .so container"
      return 1
    if opts.profile then
      IO.FS.createDirAll outDir
      let rows := (List.range mod.funcs.size).map fun i =>
        s!"{x64Wit.funcs[i]!.entryOff} {i} {mod.funcs[i]!.arity} {mod.funcs[i]!.name}"
      IO.FS.writeFile s!"{outDir}/lib{libStem}.so.map" (String.intercalate "\n" rows ++ "\n")
    pending := pending.push (s!"lib{libStem}.so", so, "x86-64", x64Code.size, x64Wit.observeTable.size)
    tick ← phaseTime opts "backend.elf" tick
  if target != .x86_64 then
    let some (armCode, armWit) := Arm64.emitPrepared src wf decoded
      | IO.eprintln "sinterc: ARM64 emission failed"; return 1
    tick ← phaseTime opts "backend.emitArm64" tick
    unless opts.fast do
      unless onChecked checkNativeModuleArm64Prepared
          checkHeapArm64Prepared src cache wf armCode armWit do
        IO.eprintln "sinterc: FAIL checkNativeModuleArm64 rejected emitted ARM64 machine code"
        return 1
      tick ← phaseTime opts "backend.checkArm64" tick
    let machoExports : List MachOExport := exports.map fun (sym, fi) =>
      { name := sym, codeOff := armWit.funcs[fi]!.entryOff }
    let name := s!"lib{libStem}.dylib"
    let dylib := writeHostMachO64Dylib s!"@rpath/{name}" machoExports armCode
    unless checkStandaloneMachO64 dylib do
      IO.eprintln "sinterc: FAIL checkStandaloneMachO64 rejected Mach-O64 .dylib container"
      return 1
    pending := pending.push (name, dylib, "arm64", armCode.size, armWit.observeTable.size)
    let _ ← phaseTime opts "backend.macho" tick
  IO.FS.createDirAll outDir
  for (name, image, arch, size, pts) in pending do
    IO.FS.writeBinFile s!"{outDir}/{name}" image
    IO.println s!"{label} {outDir}/{name} ({image.size} B, {arch} code {size} B, {mod.funcs.size} procs, {pts} ObservePts)"
  IO.println s!"EXPORTS   [{String.intercalate ", " symbols}]"
  return 0

private def runVerified (env : KEnv) (opts : CliOpts) : IO UInt32 := do
  let [spec] := opts.entries
    | IO.eprintln "sinterc: --verified requires exactly one --entry"; return 2
  let (sym,entry) := parseEntrySpec spec
  if spec.contains '=' && sym != UpfrontObjects.symbol then
    IO.eprintln "sinterc: --verified exports sinter_entry"
    return 2
  let start ← IO.monoNanosNow
  match compileVerified env entry with
  | .error why =>
    IO.eprintln s!"sinterc: verified compilation refused: {why}"
    return 1
  | .ok b =>
    let _ ← phaseTime opts "verified.compile" start
    let stem := s!"{opts.outDir}/lib{opts.libStem}"
    IO.FS.createDirAll opts.outDir
    if opts.target != some .arm64 then
      IO.FS.writeBinFile (stem ++ ".so") b.elf64So
      IO.println s!"VERIFIED {stem}.so ({b.x64.size} B code)"
    if opts.target != some .x86_64 then
      IO.FS.writeBinFile (stem ++ ".dylib") b.machO64Dylib
      IO.println s!"VERIFIED {stem}.dylib ({b.arm64.size} B code)"
    IO.FS.writeFile (stem ++ ".metadata")
      s!"containsPartialDefs=false\nexport={UpfrontObjects.symbol}\narity={b.arity}\nabi=tagged63\n"
    IO.println s!"EXPORTS   [{UpfrontObjects.symbol}] arity={b.arity} abi=tagged63"
    return 0

private def writeWasm (opts : CliOpts) (wm : Option WasmModule) : IO UInt32 := do
  let some path := opts.output | return 2
  let some m := wm | do
    IO.eprintln "sinterc: Wasm output cannot represent this module or its export list"
    return 1
  let bytes := Sinter.Object.WasmBinary.encodeWasmBinary m
  IO.FS.writeBinFile path bytes
  IO.println s!"WASM {path} ({bytes.size} B, {m.funcs.length} functions, zero imports)"
  return 0

private def optimizeWasm (opts : CliOpts) (input : ByteArray) : IO UInt32 := do
  let some src := parseWasmBinary input | do
    IO.eprintln "sinterc: malformed or unsupported Wasm input"
    return 1
  unless WasmEmit.noStart input.size (input.data.toList.drop 8) &&
      src.funcs.all (fun fn => WasmEmit.directOnly 64 fn.body) &&
      src.funcs.length ≤ 65535 && src.types.all (fun t => t.params.length ≤ 255) do
    IO.eprintln "sinterc: optimizer requires direct calls, no start section and SSA-sized indices"
    return 1
  let some raw := compileWasmModule src | do
    IO.eprintln "sinterc: invalid Wasm input or unsupported SSA lowering"
    return 1
  writeWasm opts (WasmEmit.reemit src (checkedMiddleEnd raw))

private def kNameToDotted : KName → String
  | .anonymous => ""
  | .str .anonymous s => s
  | .str p s => kNameToDotted p ++ "." ++ s
  | .num .anonymous n => toString n
  | .num p n => kNameToDotted p ++ "." ++ toString n

private def isAutoExportableName : KName → Bool
  | .anonymous => false
  | .num p _ => isAutoExportableName p
  | .str p s =>
    let internalSeg :=
      s.startsWith "_" || s == "rec" || s == "recOn" || s == "casesOn" ||
      s == "brecOn" || s == "below" || s == "ibelow" || s == "noConfusion" ||
      s == "noConfusionType" || s == "ctorIdx" || s == "inj" || s == "injEq" ||
      s == "sizeOf_spec" || s.startsWith "match_" || s.startsWith "eq_" ||
      s.startsWith "proof_"
    !internalSeg && (p == .anonymous || isAutoExportableName p)

private def returnsSort (ty : KExpr) : Bool :=
  match stripForalls ty with
  | .sort _ => true
  | _ => false

private def discoverModuleEntries (m : DecodedOleanModule) (forExe : Bool) : List KName :=
  if forExe then
    let candidates : List KName :=
      -- Prefer the Lean program's own entry, including a namespaced
      -- main, before considering the historical numeric aliases.
      [.mkSimple "main"] ++
      (m.kenv.decls.filterMap fun
        | .defn nm@(.str _ "main") [] _ _ _ => some nm
        | _ => none) ++
      [.mkSimple "sinterMain", .mkSimple "entry"] ++
      (m.kenv.decls.filterMap fun
        | .defn nm@(.str _ "sinterMain") [] _ _ _ => some nm
        | _ => none)
    match candidates.find? fun nm => (entryAbi m.kenv nm).isSome with
    | some nm => [nm]
    | none => [.mkSimple "main"]
  else
    m.kenv.decls.filterMap fun
      | .defn nm [] ty _ _ =>
        if isAutoExportableName nm && !returnsSort ty then some nm else none
      | _ => none

/-- Calls made by the host or the handwritten launch stub have no SSA edges. -/
private def launchRoots : List UInt16 :=
  [procDropLazyIdx, procDrainDropsIdx, Sinter.Perceus.NumLayout.index .add,
    Sinter.Perceus.NumLayout.index .mul]

private def runtimeRoots (opts : CliOpts) : List Nat :=
  if opts.fullRuntime then List.range runtimeFuncs.size
  else if opts.exe then launchRoots.map UInt16.toNat
  else [procAllocIdx,procDupIdx,procDropLazyIdx,procDrainDropsIdx].map UInt16.toNat

/-- Keep the existing symbols for all retained runtime procedures. User
    exports must survive, in order, including aliases of the same function. -/
private def linkedExports (p : Sinter.Opt.RuntimeSlice) (users : List (String × Nat)) :
    Option (List (String × Nat)) := do
  let relocate := fun (sym,i) => (p.relocate? i).map (sym,·)
  let exports ← users.mapM relocate
  return runtimeExports.filterMap relocate ++ exports

/-- Compile the process entry with owned formals. In particular, argv
    transfers to main even if it only inspects the first element. Do not
    apply pure-only transforms or replay a native or ELF translation. -/
private def emitProcess (anf : Sinter.Perceus.AnfModule) (exports : List (String × Nat))
    (used : Bool) (opts : CliOpts) : IO UInt32 := do
  let some (arity,output) := opts.launch | return 2
  let some path := opts.output | return 2
  let [(_,idx)] := exports | return 2
  let rc := Sinter.Perceus.perceusCompileModule anf (eraseScalarRc := true)
  let raw := Sinter.Perceus.Tmc.lower rc processRuntime
  let extra := [Sinter.Perceus.runtimeProcessIdx, Sinter.Perceus.ArrayLayout.alloc,
    Sinter.Perceus.ArrayLayout.prepare, procAllocIdx]
  let roots := extra.map UInt16.toNat ++ runtimeRoots opts
  let some p := Sinter.Opt.pruneUnreachableRuntime processRuntime.size roots raw | do
    IO.eprintln "sinterc: failed to link process runtime"
    return 1
  let some [port,arrayAlloc,arrayPrepare,alloc,drop,drain,add,mul] :=
      (extra ++ launchRoots).mapM (fun i => p.relocate? i.toNat) | return 1
  let mod := p.ir
  let some entry := p.relocate? (idx + processRuntime.size) | return 1
  unless mod.funcs[entry]?.any (·.arity.toNat == arity) do
    IO.eprintln "sinterc: process entry arity changed during erasure"
    return 1
  let .isTrue wf := (inferInstance : Decidable (checkModuleWf mod = true)) | do
    IO.eprintln "sinterc: ill-formed process SSA"
    return 1
  let some (code,layout) := X64.emitProcessX64 mod wf Sinter.Object.LinuxPort.text port | do
    IO.eprintln "sinterc: failed to link process port"
    return 1
  let pc := fun (i : Nat) => layout.funcs[i]!.entryOff
  let process : ProcessLayout := {
    port := pc port, arrayAlloc := pc arrayAlloc, arrayPrepare := pc arrayPrepare, alloc := pc alloc }
  let cfg : Launch := {
    arity, output, process := some process, entry := pc entry
    drop := pc drop, drain := pc drain, add := pc add, mul := pc mul }
  let some img := writeStandaloneElf64Exe cfg code | do
    IO.eprintln "sinterc: invalid process layout"
    return 1
  IO.FS.writeBinFile path img
  IO.setAccessRights path { user := { read := true, write := true, execution := true }
                            group := { read := true, execution := true }
                            other := { read := true, execution := true } }
  IO.println s!"ELF {path} ({img.size} B, static x86-64, IO) containsPartialDefs={used}"
  return 0

private def runCompileKEnv (env : KEnv) (opts : CliOpts) (ops : OperationalBodies := {}) : IO UInt32 := do
  if opts.allowPartial && (opts.pluginMode || opts.mode != "compile-olean") then
    IO.eprintln "sinterc: --allow-partial requires standalone compile-olean"
    return 2
  if opts.entries.isEmpty && !opts.autoEntries then
    IO.eprintln "sinterc: missing --entry <Lean.DeclName>"
    return 2
  if opts.entries.isEmpty && opts.autoEntries && !opts.exe then
    let rtExports := if opts.noRuntime then [] else Sinter.Runtime.runtimeExports
    if opts.wasm then
      return ← writeWasm opts (WasmEmit.emitWasmModule Sinter.Runtime.allocatorModule rtExports)
    return ← emitNativeModule (.inl Sinter.Runtime.allocatorModule) rtExports opts.outDir opts.libStem opts
  if opts.pluginMode then
    let [entry] := opts.entries
      | IO.eprintln "sinterc: --plugin requires exactly one --entry"; return 2
    let (symbol, entryNm) := parseEntrySpec entry
    unless symbol == mangleLeanSymbol entryNm do
      IO.eprintln "sinterc: --plugin requires the mangled Lean symbol"
      return 2
    match buildLeanDynlibPlugin env entryNm opts.fuel with
    | .error err =>
      IO.eprintln s!"sinterc: plugin compilation failed: {reprStr err}"
      return 1
    | .ok plugin =>
      let so := plugin.so
      let dylib := plugin.dylib
      unless checkStandaloneHostElf64 so do
        IO.eprintln "sinterc: FAIL checkStandaloneHostElf64 rejected plugin .so"
        return 1
      unless checkStandaloneMachO64 dylib do
        IO.eprintln "sinterc: FAIL checkStandaloneMachO64 rejected plugin .dylib"
        return 1
      IO.FS.createDirAll opts.outDir
      let soPath    := s!"{opts.outDir}/lib{plugin.symbol}.so"
      let dylibPath := s!"{opts.outDir}/lib{plugin.symbol}.dylib"
      if opts.target != some .arm64 then
        IO.FS.writeBinFile soPath so
        IO.println s!"CERTIFIED PLUGIN {soPath} ({so.size} B, x86-64 code {plugin.xcode.size} B, symbol={plugin.symbol}, arity={plugin.arity})"
      if opts.target != some .x86_64 then
        IO.FS.writeBinFile dylibPath dylib
        IO.println s!"CERTIFIED PLUGIN {dylibPath} ({dylib.size} B, arm64 code {plugin.acode.size} B, symbol={plugin.symbol}, arity={plugin.arity})"
      return 0
  else
    let rawEntrySpecs := opts.entries.map parseEntrySpec
    let mut opts := opts
    if opts.exe then
      let [(_, name)] := rawEntrySpecs | return 2
      let some abi := entryAbi env name | do
        IO.eprintln "sinterc: --exe expects an IO entry with optional List String, or a supported Nat entry"
        return 2
      if let some rule := env.csimpRules.find? (·.srcConst == name) then
        unless entryAbi env rule.targetConst == some abi do
          IO.eprintln "sinterc: csimp target has a different process ABI"
          return 2
      opts := { opts with launch := some abi }
    let process := opts.launch.any (·.2.isIO)
    if process && opts.trustedHeap then
      IO.eprintln "sinterc: IO process entries use the standard heap ABI"
      return 2
    let rt := if opts.noRuntime then #[] else Sinter.Runtime.runtimeFuncs
    let entrySpecs ← do
      if opts.autoEntries && !opts.exe && !opts.trustedHeap then
        match verifyAllCsimps env with
        | .error _ => pure rawEntrySpecs
        | .ok csimps =>
          let execEnv := if opts.allowPartial then { env with decls := ops.bodies ++ env.decls } else env
          let index := CompileEnv.indexed execEnv
          let opIndex := if opts.allowPartial then OpLookup.indexed ops else {}
          let kernel := if opts.allowPartial then CompileEnv.indexed env else index
          let view := if opts.mode == "compile-olean" then
              { index with prepareBody := Dictionary.prepare kernel, reduceApp? := Dictionary.reduce? kernel }
            else index
          let hasTransfer := rt.size > Sinter.Perceus.runtimeTransferIdx.toNat
          pure <| rawEntrySpecs.filter fun spec =>
            match eraseEntriesWith view [spec] opts.fuel hasTransfer opts.allowPartial opIndex csimps with
            | .ok _ => true
            | .error _ => false
      else
        pure rawEntrySpecs
    if entrySpecs.isEmpty && opts.autoEntries && !opts.exe then
      let rtExports := if opts.noRuntime then [] else Sinter.Runtime.runtimeExports
      if opts.wasm then
        return ← writeWasm opts (WasmEmit.emitWasmModule Sinter.Runtime.allocatorModule rtExports)
      return ← emitNativeModule (.inl Sinter.Runtime.allocatorModule) rtExports opts.outDir opts.libStem opts
    if opts.trustedHeap then
      let .isTrue hr := (inferInstance : Decidable (opts.noRuntime = false)) | do
        IO.eprintln "sinterc: --trusted-heap requires the runtime"
        return 2
      match compiled : lowerExecutableEntries env entrySpecs rt opts.fuel opts.allowPartial ops with
      | .error err =>
        IO.eprintln s!"sinterc: compilation failed: {reprStr err}"
        return 1
      | .ok artifact =>
        let some linked := (Sinter.Opt.pruneUnreachableRuntime runtimeFuncs.size (runtimeRoots opts)
            artifact.ssa).attach | IO.eprintln "sinterc: failed to link trusted runtime"; return 1
        let p := linked.val
        let some exports := linkedExports p artifact.exports
            | IO.eprintln "sinterc: missing user export after linking"; return 1
        let mod := checkedMiddleEndFrom p.rtCount p.ir
        let origin : Sinter.Perceus.HeapProgram := ⟨mod, .executable
          (env := env) (specs := entrySpecs) (fuel := opts.fuel)
          (allowPartial := opts.allowPartial) (ops := ops) (a := artifact)
          (by simpa only [rt, hr, Bool.false_eq_true, ↓reduceIte] using compiled)
          linked.property⟩
        let rc ← emitNativeModule (.inr origin) exports opts.outDir opts.libStem opts
        if rc == 0 then
          let tagLine := s!"containsPartialDefs={artifact.containsPartialDefs}"
          unless opts.exe do IO.FS.writeFile s!"{opts.outDir}/lib{opts.libStem}.metadata" (tagLine ++ "\n")
          IO.println tagLine
        return rc

    let start ← IO.monoNanosNow
    -- Validate every reachable kernel rewrite first. Only the eraser
    -- sees operational definitions. Its worklist drives body preparation.
    let allowPartial := opts.allowPartial || process
    let ops := if opts.allowPartial then ops else
      { ops with implementedBy := [], bodies := ops.bodies.filter (fun
        | .defn (.str _ "_unsafe_rec") .. => true
        | _ => false) }
    let validation := Bootstrap.compilerInputs env allowPartial (opts.mode == "compile-olean") ops
    let .ok (view, opIndex, csimps) := validation | do
      if let .error err := validation then
        IO.eprintln s!"sinterc: compilation failed: {reprStr err}"
      return 1
    let ready ← phaseTime opts "index" start
    match eraseEntriesWith view entrySpecs opts.fuel (rt.size > Sinter.Perceus.runtimeTransferIdx.toNat) allowPartial opIndex csimps process with
    | .error err =>
      IO.eprintln s!"sinterc: compilation failed: {reprStr err}"
      return 1
    | .ok (anf, exports, used) =>
      let erased ← phaseTime opts "LeanExpr->ANF" ready
      if process then return ← emitProcess anf exports used opts
      let (opt, exports) := Specialize.optimizeEntries anf exports
      let optimized ← phaseTime opts "Specialize+Unbox" erased
      let artifact := lowerEntries opt exports used rt opts.fuel
      let lowered ← phaseTime opts "Perceus+Lower" optimized
      let (raw,rtCount,exports) ← if opts.noRuntime then
          pure (artifact.ssa,0,artifact.exports)
        else do
          let some p := Sinter.Opt.pruneUnreachableRuntime rt.size (runtimeRoots opts) artifact.ssa
            | IO.eprintln "sinterc: failed to link runtime"; return 1
          let some exports := linkedExports p artifact.exports
            | IO.eprintln "sinterc: missing user export after linking"; return 1
          pure (p.ir,p.rtCount,exports)
      let linked ← phaseTime opts "linkRuntime" lowered
      let mod := checkedMiddleEndFrom rtCount raw
      let checked ← phaseTime opts "AeGraph" linked
      if opts.wasm then
        unless checkModuleWf mod do
          IO.eprintln "sinterc: ill-formed SSA after lowering"
          return 1
        let rc ← writeWasm opts (WasmEmit.emitWasmModule mod exports)
        if rc == 0 then IO.println s!"containsPartialDefs={artifact.containsPartialDefs}"
        return rc
      let rc ← emitNativeModule (.inl mod) exports opts.outDir opts.libStem opts
      let _ ← phaseTime opts "RegAlloc+Emit" checked
      if rc == 0 then
        let tagLine := s!"containsPartialDefs={artifact.containsPartialDefs}" ++
          (if opts.fast then "\nnativeReplay=false" else "")
        unless opts.exe do IO.FS.writeFile s!"{opts.outDir}/lib{opts.libStem}.metadata" (tagLine ++ "\n")
        IO.println tagLine
      return rc

private def runInspectOlean (path : String) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile path
  match decodeOleanModuleData bytes with
  | .error err =>
    IO.eprintln s!"sinterc: decode failed for {path}: {reprStr err}"
    return 1
  | .ok m =>
    let tc := String.fromUTF8? (ByteArray.mk ⟨m.header.toolchain.takeWhile (· != 0)⟩) |>.getD "?"
    let mut nDef := 0
    let mut nThm := 0
    let mut nInd := 0
    let mut nAx  := 0
    let mut nOp  := 0
    let mut nQt  := 0
    let mut nRec := 0
    for d in m.kenv.decls do
      match d with
      | .defn ..       => nDef := nDef + 1
      | .thm ..        => nThm := nThm + 1
      | .indBlock ..   => nInd := nInd + 1
      | .auxRec ..     => nRec := nRec + 1
      | .axiomDecl ..  => nAx  := nAx + 1
      | .opaqueDecl .. => nOp  := nOp + 1
      | .quotDecl ..   => nQt  := nQt + 1
    IO.println s!"OLEAN v{m.header.formatVersion} toolchain={tc} isModule={m.isModule} payloadBytes={m.header.payloadBytes} baseAddr=0x{Nat.toDigits 16 m.header.baseAddr.toNat |> String.ofList}"
    IO.println s!"CONSTANTS={m.constCount} DECLS={m.kenv.decls.length} (defn={nDef} thm={nThm} indBlock={nInd} auxRec={nRec} axiom={nAx} opaque={nOp} quot={nQt}) externs={m.externCount} csimps={m.kenv.csimpRules.length}"
    return 0

def runCli (args : List String) : IO UInt32 := do
  if let ["emit-continuant", dir] := args then
    Sinter.Splice.Euler.writeKernel dir
    return 0
  match parseArgs args {} with
  | .error "HELP" =>
    IO.println usageText
    return 0
  | .error msg =>
    IO.eprintln s!"sinterc: {msg}\n\n{usageText}"
    return 2
  | .ok rawOpts =>
    let opts :=
      if rawOpts.mode == "compile-olean" && rawOpts.entries.isEmpty &&
          !rawOpts.pluginMode && !rawOpts.verified then
        { rawOpts with autoEntries := true }
      else
        rawOpts
    if (opts.fast || opts.target.isSome) && (opts.wasm || opts.mode == "inspect-olean" ||
        opts.mode == "optimize-wasm") then
      IO.eprintln "sinterc: --target and --fast require native output"
      return 2
    if opts.fast && (opts.verified || opts.pluginMode || opts.trustedHeap) then
      IO.eprintln "sinterc: --fast is incompatible with --verified, --plugin and --trusted-heap"
      return 2
    if opts.fullRuntime && (opts.noRuntime || opts.pluginMode || opts.verified ||
        (opts.mode != "compile-olean" && opts.mode != "compile-machkenv")) then
      IO.eprintln "sinterc: --full-runtime requires Lean compilation with the runtime"
      return 2
    if opts.exe && opts.target == some .arm64 then
      IO.eprintln "sinterc: --exe requires the x86_64 target"
      return 2
    if opts.mode == "optimize-wasm" then
      let [path] := opts.inputs | do
        IO.eprintln "sinterc: optimize-wasm expects one input"
        return 2
      if opts.output.isNone || opts.exe || opts.wasm || opts.pluginMode || opts.verified ||
          opts.allowPartial || opts.noRuntime || opts.trustedHeap || !opts.entries.isEmpty then
        IO.eprintln "sinterc: expected optimize-wasm <in.wasm> -o <out.wasm>"
        return 2
      return ← optimizeWasm opts (← IO.FS.readBinFile path)
    if opts.wasm && (opts.mode != "compile-olean" || opts.exe || opts.pluginMode ||
        opts.verified || opts.trustedHeap || opts.output.isNone) then
      IO.eprintln "sinterc: --wasm requires standalone compile-olean with -o <out.wasm>"
      return 2
    if (opts.exe || opts.wasm) != opts.output.isSome || (opts.exe && (opts.mode != "compile-olean" ||
        opts.verified || opts.pluginMode || opts.noRuntime ||
        (!opts.autoEntries && opts.entries.length != 1))) then
      IO.eprintln "sinterc: --exe -o <path> requires compile-olean with at most one --entry and the runtime"
      return 2
    if opts.verified && (opts.mode != "compile-olean" || opts.exe || opts.allowPartial || opts.pluginMode ||
        opts.trustedHeap || opts.explicitFuel) then
      IO.eprintln "sinterc: --verified requires standalone compile-olean without --exe, --allow-partial, --plugin, --trusted-heap or --fuel"
      return 2
    if opts.trustedHeap && (opts.pluginMode || opts.noRuntime ||
        (opts.mode != "compile-olean" && opts.mode != "compile-machkenv")) then
      IO.eprintln "sinterc: --trusted-heap requires standalone Lean compilation with the runtime"
      return 2
    match opts.mode with
    | "inspect-olean" =>
      match opts.inputs with
      | [path] => runInspectOlean path
      | _ =>
        IO.eprintln "sinterc inspect-olean requires exactly one <input.olean> path"
        return 2
    | "compile-olean" =>
      if opts.inputs.isEmpty then
        IO.eprintln "sinterc compile-olean requires at least one <input.olean> path"
        return 2
      let start ← IO.monoNanosNow
      if opts.verified || !opts.privateInputs.isEmpty then
        let mut ops : OperationalBodies := {}
        let mut opts := opts
        let mut envsRev : List KEnv := []
        let mut totalConsts := 0
        for path in opts.inputs do
          let bytes ← IO.FS.readBinFile path
          let decoded ← if opts.privateInputs.contains path then do
            let server ← IO.FS.readBinFile (path ++ ".server")
            let priv ← IO.FS.readBinFile (path ++ ".private")
            pure (decodeOleanParts bytes server priv)
          else pure (decodeOleanModuleData bytes)
          match decoded with
          | .error err =>
            IO.eprintln s!"sinterc: failed to decode {path}: {reprStr err}"
            return 1
          | .ok m =>
            if opts.autoEntries && opts.inputs.getLast? == some path then
              let discovered := discoverModuleEntries m opts.exe
              opts := { opts with entries := discovered.map fun nm => s!"{mangleLeanSymbol nm}={kNameToDotted nm}" }
            ops := { bodies := ops.bodies ++ m.operational.bodies
                     implementedBy := ops.implementedBy ++ m.operational.implementedBy }
            if opts.verified && m.csimpCount != m.kenv.csimpRules.length then
              IO.eprintln "sinterc: verified compilation refused: stripped @[csimp] witness"
              return 1
            totalConsts := totalConsts + m.constCount
            envsRev := m.kenv :: envsRev
        let _ ← phaseTime opts "decodeOlean" start
        let merged := mergeKEnvs envsRev.reverse
        IO.println s!"DECODED {opts.inputs.length} .olean file(s): {totalConsts} constants -> {merged.decls.length} KDecls, {merged.csimpRules.length} csimps"
        if opts.verified then return ← runVerified merged opts
        let prepared := if opts.pluginMode || opts.trustedHeap then OleanLower.prepare merged else merged
        return ← runCompileKEnv prepared opts ops
      let files ← opts.inputs.mapM fun (path : String) => IO.FS.readBinFile path
      let mut opts := opts
      let roots ← do
        if opts.autoEntries then
          let some lastBytes := files.getLast? | return 2
          match decodeOleanModuleData lastBytes with
          | .error err =>
            IO.eprintln s!"sinterc: failed to decode target .olean: {reprStr err}"
            return 1
          | .ok targetMod =>
            let discovered := discoverModuleEntries targetMod opts.exe
            opts := { opts with entries := discovered.map fun nm => s!"{mangleLeanSymbol nm}={kNameToDotted nm}" }
            pure discovered
        else
          pure (opts.entries.map fun e => (parseEntrySpec e).2)
      let result := decodeOleanCone files roots
      let .ok cone := result | do
        if let .error err := result then
          IO.eprintln s!"sinterc: failed to decode input cone: {reprStr err}"
        return 1
      let decoded ← phaseTime opts "decodeOlean" start
      let merged := cone.kenv
      let ops := cone.operational
      IO.println s!"DECODED {opts.inputs.length} .olean file(s): {cone.indexed} constants -> {merged.decls.length} KDecls, {merged.csimpRules.length} csimps ({cone.decoded} demanded)"
      let prepared := if opts.pluginMode || opts.trustedHeap then OleanLower.prepare merged else merged
      let _ ← phaseTime opts "conePrune+OleanLower" decoded
      runCompileKEnv prepared opts ops
    | "compile-machkenv" =>
      match opts.inputs with
      | [path] =>
        let bytes ← IO.FS.readBinFile path
        match decodeKEnvBin bytes with
        | .error msg =>
          IO.eprintln s!"sinterc: failed to decode MACHKENV {path}: {msg}"
          return 1
        | .ok env =>
          IO.println s!"DECODED MACHKENV {path}: {env.decls.length} KDecls, {env.csimpRules.length} csimps"
          runCompileKEnv env opts
      | _ =>
        IO.eprintln "sinterc compile-machkenv requires exactly one <input.sinterkv> path"
        return 2
    | "compile-wasm" =>
      match opts.inputs with
      | [path] =>
        let bytes ← IO.FS.readBinFile path
        let entryExport := opts.entries.headD "run"
        match compileWasmBinaryTier2 bytes entryExport with
        | none =>
          IO.eprintln s!"sinterc: malformed or unsupported Wasm module {path} (entry={entryExport})"
          return 1
        | some (mm, _) =>
          let exports := (List.range mm.funcs.size).map fun fi => (mm.funcs[fi]!.name, fi)
          emitNativeModule (.inl mm) exports opts.outDir opts.libStem opts
      | _ =>
        IO.eprintln "sinterc compile-wasm requires exactly one <input.wasm> path"
        return 2
    | _ =>
      IO.eprintln s!"sinterc: missing or unrecognized subcommand\n\n{usageText}"
      return 2

end Sinter.Cli

def main (args : List String) : IO UInt32 :=
  Sinter.Cli.runCli args
