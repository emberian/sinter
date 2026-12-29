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
  decimal naturals smaller than 2^63. Results can be a Nat, a pair of Nats or a
  stdout buffer (Array UInt8). Operational bodies still require `--allow-partial`.
- **`sinterc compile-olean ... --verified`** uses the single-entry scalar compiler.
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
  "    (Omitting --entry defaults to `main`; 0..5 decimal Nat args -> Nat, Nat × Nat, or Array UInt8.)\n" ++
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
  "  --verified takes one scalar entry and exports sinter_entry(views, tagged_args...).\n" ++
  "  It emits standalone libraries without a runtime. Unsupported forms are refused.\n" ++
  "  --trusted-heap enables direct object words for trusted standalone Lean inputs.\n" ++
  "  Use a private slab with valid runtime objects and control words.\n" ++
  "  --plugin takes one entry and uses its mangled Lean name as the symbol and library stem.\n"

/-- Parse a dotted Lean declaration name (`Foo.Bar.baz`) into a `KName`. -/
def parseKName (s : String) : KName :=
  let parts := s.splitOn "."
  parts.foldl (init := KName.anonymous) fun acc seg =>
    if seg.isEmpty then acc
    else match seg.toNat? with
      | some n => .num acc n
      | none   => .str acc seg

/-- Parse `--entry` accepting either `DeclName` (symbol defaults to `mangleLeanSymbol`)
    or `c_symbol=DeclName`. -/
def parseEntrySpec (s : String) : String × KName :=
  match s.splitOn "=" with
  | [sym, decl] => (sym, parseKName decl)
  | _ =>
    let nm := parseKName s
    (mangleLeanSymbol nm, nm)

private structure CliOpts where
  mode       : String := ""
  inputs     : List String := []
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
  allowPartial : Bool := false
  pluginMode : Bool := false
  noRuntime  : Bool := false
  trustedHeap : Bool := false
  autoEntries : Bool := false
  fuel       : Nat := 512

private def parseArgs : List String → CliOpts → Except String CliOpts
  | [], opts => .ok opts
  | "--help" :: _, _ | "-h" :: _, _ => .error "HELP"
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
  | "--profile" :: rest, opts => parseArgs rest { opts with profile := true }
  | "--plugin" :: rest, opts =>
    parseArgs rest { opts with pluginMode := true }
  | "--trusted-heap" :: rest, opts =>
    parseArgs rest { opts with trustedHeap := true }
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

/-- Share the module check for ordinary SSA. Direct access still
    requires the original HeapProgram and both heap-specific verifiers. -/
private def onChecked {α : Type}
    (ordinary : (m : SinterModule) → checkModuleWf m = true → α)
    (direct : Sinter.Perceus.HeapProgram → α) :
    (src : SinterModule ⊕ Sinter.Perceus.HeapProgram) →
    checkModuleWf (src.elim id (·.ir)) = true → α
  | .inl m, wf => ordinary m wf
  | .inr p, _ => direct p

/-- The origin travels with the exact module, never with a binary witness. -/
private def emitCertifiedModule (src : SinterModule ⊕ Sinter.Perceus.HeapProgram) (exports : List (String × Nat))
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
  let .isTrue wf := (inferInstance : Decidable (checkModuleWf mod = true)) | do
    IO.eprintln "sinterc: FAIL checkModuleWf rejected lowered SinterModule"
    return 1
  let t1 ← phaseTime opts "backend.checkModuleWf" t0
  let some (x64Code, x64Wit) := onChecked X64.emitModuleX64OfWf X64.emitHeapX64 src wf
    | IO.eprintln "sinterc: FAIL X64.emitModuleX64 returned none"; return 1
  let t2 ← phaseTime opts "backend.emitX64" t1
  unless onChecked (fun m h code w => checkNativeModuleX64OfWf m code w h)
      checkHeapX64 src wf x64Code x64Wit do
    IO.eprintln "sinterc: FAIL checkNativeModuleX64 rejected emitted x86-64 machine code"
    return 1
  let t3 ← phaseTime opts "backend.checkX64" t2
  if opts.exe then
    let some path := opts.output | return 2
    let some (arity, output) := opts.launch | return 2
    let some (_, entry) := exports.getLast? | return 2
    let some fn := mod.funcs[entry]? | return 1
    let some drop := exports.lookup "mach_drop_lazy" | return 1
    let some drain := exports.lookup "mach_drain_drops" | return 1
    unless fn.arity.toNat == arity do
      IO.eprintln "sinterc: entry arity changed during lowering"
      return 1
    let cfg : Launch := { arity, output, entry := x64Wit.funcs[entry]!.entryOff
                          drop := x64Wit.funcs[drop]!.entryOff
                          drain := x64Wit.funcs[drain]!.entryOff }
    let some img := writeStandaloneElf64Exe cfg x64Code
      | IO.eprintln "sinterc: invalid standalone layout"; return 1
    unless checkLaunch cfg x64Code img do
      IO.eprintln "sinterc: failed standalone ELF64 validation"
      return 1
    IO.FS.writeBinFile path img
    IO.setAccessRights path { user := { read := true, write := true, execution := true }
                              group := { read := true, execution := true }
                              other := { read := true, execution := true } }
    IO.println s!"CERTIFIED {path} ({img.size} B, static x86-64, {arity} arguments)"
    return 0
  let some (armCode, armWit) := onChecked Arm64.emitModuleArm64OfWf Arm64.emitHeapArm64 src wf
    | IO.eprintln "sinterc: FAIL Arm64.emitModuleArm64 returned none"; return 1
  let t4 ← phaseTime opts "backend.emitArm64" t3
  unless onChecked (fun m h code w => checkNativeModuleArm64OfWf m code w h)
      checkHeapArm64 src wf armCode armWit do
    IO.eprintln "sinterc: FAIL checkNativeModuleArm64 rejected emitted ARM64 machine code"
    return 1
  let _ ← phaseTime opts "backend.checkArm64" t4
  let nf := mod.funcs.size
  let elfExports : List ElfExport := exports.map fun (sym, fi) =>
    let off := x64Wit.funcs[fi]!.entryOff
    let nextOff := if fi + 1 < nf then x64Wit.funcs[fi + 1]!.entryOff else x64Code.size
    { name := sym, codeOff := off, size := nextOff - off }
  let machoExports : List MachOExport := exports.map fun (sym, fi) =>
    { name := sym, codeOff := armWit.funcs[fi]!.entryOff }
  let so := writeHostElf64So elfExports x64Code
  unless checkStandaloneHostElf64 so do
    IO.eprintln "sinterc: FAIL checkStandaloneHostElf64 rejected ELF64 .so container"
    return 1
  let dylibName := s!"lib{libStem}.dylib"
  let soName    := s!"lib{libStem}.so"
  let dylib := writeHostMachO64Dylib s!"@rpath/{dylibName}" machoExports armCode
  unless checkStandaloneMachO64 dylib do
    IO.eprintln "sinterc: FAIL checkStandaloneMachO64 rejected Mach-O64 .dylib container"
    return 1
  IO.FS.createDirAll outDir
  IO.FS.writeBinFile s!"{outDir}/{soName}" so
  IO.FS.writeBinFile s!"{outDir}/{dylibName}" dylib
  let syms := String.intercalate ", " symbols
  IO.println s!"CERTIFIED {outDir}/{soName} ({so.size} B, x86-64 code {x64Code.size} B, {mod.funcs.size} procs, {x64Wit.observeTable.size} ObservePts)"
  IO.println s!"CERTIFIED {outDir}/{dylibName} ({dylib.size} B, arm64 code {armCode.size} B, {mod.funcs.size} procs, {armWit.observeTable.size} ObservePts)"
  IO.println s!"EXPORTS   [{syms}]"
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
    IO.FS.writeBinFile (stem ++ ".so") b.elf64So
    IO.FS.writeBinFile (stem ++ ".dylib") b.machO64Dylib
    IO.FS.writeFile (stem ++ ".metadata")
      s!"containsPartialDefs=false\nexport={UpfrontObjects.symbol}\narity={b.arity}\nabi=tagged63\n"
    IO.println s!"VERIFIED {stem}.so ({b.x64.size} B code) {stem}.dylib ({b.arm64.size} B code)"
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
      [.mkSimple "main", .mkSimple "sinterMain", .mkSimple "entry"] ++
      m.kenv.decls.filterMap fun
        | .defn nm@(.str _ "main") [] _ _ _ => some nm
        | .defn nm@(.str _ "sinterMain") [] _ _ _ => some nm
        | _ => none
    match candidates.find? fun nm => (entryAbi m.kenv nm).isSome with
    | some nm => [nm]
    | none => [.mkSimple "main"]
  else
    m.kenv.decls.filterMap fun
      | .defn nm [] ty _ _ =>
        if isAutoExportableName nm && !returnsSort ty then some nm else none
      | _ => none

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
    return ← emitCertifiedModule (.inl Sinter.Runtime.allocatorModule) rtExports opts.outDir opts.libStem opts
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
      IO.FS.writeBinFile soPath so
      IO.FS.writeBinFile dylibPath dylib
      IO.println s!"CERTIFIED PLUGIN {soPath} ({so.size} B, x86-64 code {plugin.xcode.size} B, symbol={plugin.symbol}, arity={plugin.arity})"
      IO.println s!"CERTIFIED PLUGIN {dylibPath} ({dylib.size} B, arm64 code {plugin.acode.size} B, symbol={plugin.symbol}, arity={plugin.arity})"
      return 0
  else
    let rawEntrySpecs := opts.entries.map parseEntrySpec
    let mut opts := opts
    if opts.exe then
      let [(_, name)] := rawEntrySpecs | return 2
      let some abi := entryAbi env name | do
        IO.eprintln "sinterc: --exe requires 0..5 Nat arguments returning Nat, Nat × Nat or Array UInt8"
        return 2
      if let some rule := env.csimpRules.find? (·.srcConst == name) then
        unless entryAbi env rule.targetConst == some abi do
          IO.eprintln "sinterc: csimp target has a different process ABI"
          return 2
      opts := { opts with launch := some abi }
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
      return ← emitCertifiedModule (.inl Sinter.Runtime.allocatorModule) rtExports opts.outDir opts.libStem opts
    if opts.trustedHeap then
      let .isTrue hr := (inferInstance : Decidable (opts.noRuntime = false)) | do
        IO.eprintln "sinterc: --trusted-heap requires the runtime"
        return 2
      match compiled : lowerExecutableEntries env entrySpecs rt opts.fuel opts.allowPartial ops with
      | .error err =>
        IO.eprintln s!"sinterc: compilation failed: {reprStr err}"
        return 1
      | .ok artifact =>
        let mod := checkedMiddleEnd artifact.ssa
        let kernelExports := artifact.exports
        let rtExports : List (String × Nat) :=
          if opts.noRuntime then []
          else Sinter.Runtime.runtimeExports
        let origin : Sinter.Perceus.HeapProgram := ⟨mod, .executable
          (env := env) (specs := entrySpecs) (fuel := opts.fuel)
          (allowPartial := opts.allowPartial) (ops := ops) (a := artifact)
          (by simpa only [rt, hr, Bool.false_eq_true, ↓reduceIte] using compiled)⟩
        let rc ← emitCertifiedModule (.inr origin) (rtExports ++ kernelExports) opts.outDir opts.libStem opts
        if rc == 0 then
          let tagLine := s!"containsPartialDefs={artifact.containsPartialDefs}"
          unless opts.exe do IO.FS.writeFile s!"{opts.outDir}/lib{opts.libStem}.metadata" (tagLine ++ "\n")
          IO.println tagLine
        return rc

    let start ← IO.monoNanosNow
    -- Validate every reachable kernel rewrite first. Only the eraser
    -- sees operational definitions. Its worklist drives body preparation.
    let validation := verifyAllCsimps env
    let .ok csimps := validation | do
      if let .error err := validation then
        IO.eprintln s!"sinterc: compilation failed: {reprStr err}"
      return 1
    let execEnv := if opts.allowPartial then { env with decls := ops.bodies ++ env.decls } else env
    let index := CompileEnv.indexed execEnv
    let opIndex := if opts.allowPartial then OpLookup.indexed ops else {}
    let kernel := if opts.allowPartial then CompileEnv.indexed env else index
    let view := if opts.mode == "compile-olean" then
        { index with prepareBody := Dictionary.prepare kernel, reduceApp? := Dictionary.reduce? kernel }
      else index
    let ready ← phaseTime opts "index" start
    match eraseEntriesWith view entrySpecs opts.fuel (rt.size > Sinter.Perceus.runtimeTransferIdx.toNat) opts.allowPartial opIndex csimps with
    | .error err =>
      IO.eprintln s!"sinterc: compilation failed: {reprStr err}"
      return 1
    | .ok (anf, exports, used) =>
      let erased ← phaseTime opts "LeanExpr->ANF" ready
      let (opt, exports) := Specialize.optimizeEntries anf exports
      let optimized ← phaseTime opts "Specialize+Unbox" erased
      let artifact := lowerEntries opt exports used rt opts.fuel
      let lowered ← phaseTime opts "Perceus+Lower" optimized
      let mod := checkedMiddleEnd artifact.ssa
      let checked ← phaseTime opts "AeGraph" lowered
      let kernelExports := artifact.exports
      let rtExports : List (String × Nat) :=
        if opts.noRuntime then []
        else Sinter.Runtime.runtimeExports
      if opts.wasm then
        unless checkModuleWf mod do
          IO.eprintln "sinterc: ill-formed SSA after lowering"
          return 1
        let rc ← writeWasm opts (WasmEmit.emitWasmModule mod (rtExports ++ kernelExports))
        if rc == 0 then IO.println s!"containsPartialDefs={artifact.containsPartialDefs}"
        return rc
      let rc ← emitCertifiedModule (.inl mod) (rtExports ++ kernelExports) opts.outDir opts.libStem opts
      let _ ← phaseTime opts "RegAlloc+Emit" checked
      if rc == 0 then
        let tagLine := s!"containsPartialDefs={artifact.containsPartialDefs}"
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
      if opts.verified then
        let mut envsRev : List KEnv := []
        let mut totalConsts := 0
        for path in opts.inputs do
          let bytes ← IO.FS.readBinFile path
          match decodeOleanModuleData bytes with
          | .error err =>
            IO.eprintln s!"sinterc: failed to decode {path}: {reprStr err}"
            return 1
          | .ok m =>
            if m.csimpCount != m.kenv.csimpRules.length then
              IO.eprintln "sinterc: verified compilation refused: stripped @[csimp] witness"
              return 1
            totalConsts := totalConsts + m.constCount
            envsRev := m.kenv :: envsRev
        let _ ← phaseTime opts "decodeOlean" start
        let merged := mergeKEnvs envsRev.reverse
        IO.println s!"DECODED {opts.inputs.length} .olean file(s): {totalConsts} constants -> {merged.decls.length} KDecls, {merged.csimpRules.length} csimps"
        return ← runVerified merged opts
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
          emitCertifiedModule (.inl mm) exports opts.outDir opts.libStem opts
      | _ =>
        IO.eprintln "sinterc compile-wasm requires exactly one <input.wasm> path"
        return 2
    | _ =>
      IO.eprintln s!"sinterc: missing or unrecognized subcommand\n\n{usageText}"
      return 2

end Sinter.Cli

def main (args : List String) : IO UInt32 :=
  Sinter.Cli.runCli args
