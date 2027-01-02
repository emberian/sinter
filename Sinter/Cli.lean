/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.NativeJob
import Std.Sync.Mutex
import Sinter.BatchArgs
import Sinter.Foundry.ConeXray
import Sinter.Foundry.Doctor
import Sinter.Foundry.FlightRecorder
import Sinter.Daemon.LiveDeltaServer
import Sinter.Lift
import Sinter.Foundry.CrcCode
import Sinter.Foundry.Wasm
import Sinter.Frontend.OleanPlugin
import Sinter.Frontend.LeanAbi
import Sinter.Frontend.Dictionary
import Sinter.Frontend.OleanLower
import Sinter.Frontend.Wasm
import Sinter.Backend.WasmEmit
import Sinter.Backend.DeclCache
import Sinter.Runtime.Allocator
import Sinter.Cert.ParallelProcess
import Sinter.Cert.ReplayPlans
import Sinter.Cert.SinterDecide
import Sinter.Jit.Decision
import Sinter.Jit.OpenDecision
import Sinter.Object.Elf64Host
import Sinter.Object.Elf64Exe
import Sinter.Object.Elf64Dynamic
import Sinter.Object.ThinLink
import Sinter.Object.DarwinPort
import Sinter.Object.MachO64Host
import Sinter.Splice.EulerEmit
import Sinter.Bootstrap.SelfHostCompiler

/-!
# `sinterc` — Standalone Zero-C Native Compiler CLI (`Sinter.Cli`)

Compiles real Lean 4 `.olean` v4 modules (as well as `MACHKENV` binary slabs and WebAssembly 2.0
`.wasm` binaries) directly into certified standalone zero-C Linux x86-64 ELF64 `.so` (`0`
`DT_NEEDED`) and Apple Silicon ARM64 Mach-O64 `.dylib` (`0` `LC_LOAD_DYLIB`) shared libraries:

- **`sinterc compile-olean <in1.olean> [in2.olean ...] --entry <Decl> [--entry <Decl2> ...] --out-dir <dir>`**:
  Decodes `.olean` v4 compacted object graphs directly from disk via `compileCone`
  (zero `leanexport`, zero JSON, zero HOAS), merges their `KEnv`s, lowers through
  `LeanExpr → ANF-Perceus → SinterSSA` (linked with `Sinter.Runtime.runtimeFuncs` by default, or
  arena-free Lean `--load-dynlib` C-ABI mode with `--plugin`), gates emission with `checkModuleWf`,
  `checkNativeModuleX64`, `checkNativeModuleArm64`, `checkStandaloneHostElf64`, and
  `checkStandaloneMachO64`, and writes the host library. Pass `--target all` for both formats.
- **`sinterc compile-olean <input.olean> --entry <Decl> --exe -o <path>`**
  packages checked text as static Linux x86-64 ELF or ad-hoc signed Darwin ARM64 Mach-O. Arguments are
  the UTF-8 argument list for IO Unit or IO UInt32, or decimal naturals. Results can be a Nat, a pair of Nats or a
  stdout buffer (Array UInt8). IO entries use generated recursion companions. Other overrides require `--allow-partial`.
- The Linux host dispatches `compile-ir` to its sibling executable before Lean startup.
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
open Sinter.Frontend.Wasm Sinter.Runtime Sinter.Foundry
open Sinter.Object
open Sinter.Object.Elf64Host Sinter.Object.MachO64Host Sinter.Object.Elf64Exe

private def describeFailure : EraseError → String
  | .noncomputableChoice n => s!"noncomputableChoice {n}"
  | .customAxiom n => s!"customAxiom {n}"
  | .bodylessOpaque n => s!"bodylessOpaque {n}"
  | .unregisteredExtern n sym => s!"unregisteredExtern {n} ({sym})"
  | .invalidDirective n reason => s!"invalidDirective {n}, {reason}"
  | .unprovedCsimp src dst thm reason => s!"unprovedCsimp {src} → {dst} via {thm}, {reason}"
  | .unknownConstant n => s!"unknownConstant {n}"
  | .illFormedRecursor n => s!"illFormedRecursor {n}"
  | .fuelExhausted => "fuelExhausted"
  | .runtimeRequired => "runtimeRequired"
  | .processRequired => "processRequired"
  | .rawLayoutOverflow n => s!"rawLayoutOverflow {n} words"

private def describePlugin : PluginError → String
  | .frontend err => describeFailure err
  | .invalidBundle msg => "invalidBundle " ++ msg
  | .unsupportedABI => "unsupportedABI"
  | .emissionFailed => "emissionFailed"

private def usageText : String := include_str "CliUsage.txt"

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
  quiet : Bool := false
  library : Option (Array String) := none
  early : Option PublicPrefix := none
  workers : Option Nat := none
  catalog : CatalogOptions := {}
  units : Option (IO.Ref DeclCache.Store × LibraryUnits) := none
  stdlib : Option (IO.Ref DeclCache.Store × LibraryUnits) := none
  writeStdlib : Option String := none
  cache : Option DeclCache.Job := none
  replay : Option Replay.Session := none
  freshRuntime : Bool := false
  noCsimp : Bool := false
  incremental : Bool := false
  mode       : String := ""
  inputs     : List String := []
  sources    : DebugSym.Sources := {}
  privateInputs : List String := []
  entries    : List String := []
  outDir     : String := "."
  libStem    : String := "sinter_out"
  exe : Bool := false
  wasm : Bool := false
  wasmLargeMemory : Bool := false
  output : Option String := none
  launch : Option (Nat × Output) := none
  requireReplay : Bool := false
  profile : Bool := false
  profileHeap : Bool := false
  allowFfi : Bool := false
  linkLibs : List String := []
  foreignTable : List ForeignAbi.Import := []
  fipStats : Bool := false
  inspectCode : Bool := false
  doctorTop : Option Nat := none
  json : Bool := false
  requests : List (String × GlassBox.Contract) := []
  tags : List (String × GlassBox.Contract) := []
  inspected : Option ExecutableArtifact := none
  target : Option NativeTarget := none
  fast : Bool := false
  allowPartial : Bool := false
  pluginMode : Bool := false
  leanAbiSo : Bool := false
  leanSignature : Option LeanAbi.Signature := none
  noRuntime  : Bool := false
  fullRuntime : Bool := false
  trustedHeap : Bool := false
  sandboxHeap : Bool := false
  autoEntries : Bool := false
  fuelOverride : Option Nat := none

-- Use the installer budget for executable builds from a release manifest.
-- Deep application cones otherwise exhaust erasure and trigger Lake's C fallback.
private def CliOpts.fuel (opts : CliOpts) : Nat :=
  opts.fuelOverride.getD (if opts.mode == "compile-olean" && opts.exe &&
    (opts.catalog.libList.isSome || opts.library.isSome) then 2048 else 512)

/-- Preserve module-local ordinals across linking, pruning and function
folding. The small cursor keeps its input order, the lazy catalog carries
the resolved path even on a cached import. -/
private def sourceLocations (inputs : List String) (cone : DecodedCone) : DebugSym.Sources := Id.run do
  let paths := inputs.toArray
  let mut sources : DebugSym.Sources := {}
  for (path,decls) in cone.locations, i in [:cone.locations.size] do
    let path := if path.isEmpty then paths[i]?.getD "" else path
    if path.isEmpty then continue
    let path := path.replace ".lake/build/lib/lean/" ""
    let path := ((System.FilePath.mk path).withExtension "lean").toString
    for (name,ordinal) in decls do
      sources := sources.insert name.toString (path,ordinal)
  return sources

private def CliOpts.withSummaries (opts : CliOpts) (a : ExecutableArtifact) : CliOpts :=
  { opts with
    leanSignature := opts.leanSignature.map (·.withReads a runtimeFuncs.size)
    inspected := if opts.inspectCode then some a else none
    cache := (opts.stdlib <|> opts.units).map fun (store,units) =>
      ⟨store, units, a.summaries.toArray, opts.profile, opts.fast, opts.workers.getD 1⟩ }

private def CliOpts.rowJobs (opts : CliOpts) (count : Nat) :=
  min (opts.workers.getD 1) (max 1 (count / 32))

open Sinter.Core.ParallelScc in
private def lowerSchedule (jobs : Nat) : {s : UnitLower.Schedule // s = {}} :=
  ⟨⟨fun {_ _} => stripedMap jobs⟩,by
    congr 1
    funext α β f xs
    exact stripedMap_eq jobs f xs⟩

private def mapSuffix (jobs start : Nat) (pass : SinterFunc → SinterFunc) (m : SinterModule) :
    {n // n = Sinter.Opt.mapFrom start pass m} :=
  let fs := m.funcs.toList
  ⟨{m with funcs := (fs.take start ++
    Core.ParallelScc.stripedMap jobs pass (fs.drop start)).toArray}, by
      rw [Core.ParallelScc.stripedMap_eq]
      rfl⟩

private def optimizeLinked (opts : CliOpts) (rt : Nat) (m : SinterModule) :
    IO {n // n = checkedMiddleEndFrom rt m} := do
  let some (store,_) := opts.units | do
    let jobs := opts.rowJobs (m.funcs.size - rt)
    let mid := mapSuffix jobs rt Core.RegionLower.lower m
    let out := mapSuffix jobs rt Sinter.Opt.Dce.published mid.val
    return ⟨out.val,by rw [out.property,mid.property]; rfl⟩
  -- Exact per-function proofs also permit reuse across edits to a
  -- project sibling. Project proposals never enter the disk unit store.
  let (middle,out) ← ResidentMiddle.run (← store.get).middle rt m (fun _ => true) opts.profile
  store.modify fun s => {s with middle}
  return out

private def contractList (c : GlassBox.Contract) (text : String) :
    Except String (List (String × GlassBox.Contract)) := do
  let names := (text.splitOn ",").map (·.trimAscii.toString)
  if names.any (fun s => s.isEmpty || s.startsWith "-") then throw "expected comma-separated declarations"
  return names.map (·,c)

private def parseArgs : List String → CliOpts → Except String CliOpts
  | [], opts => .ok { opts with inputs := opts.inputs.reverse }
  | "doctor" :: rest, opts =>
    if !opts.mode.isEmpty then .error "unexpected doctor"
    else parseArgs rest {opts with mode := "compile-olean", inspectCode := true, doctorTop := some 20, quiet := true}
  | "--top" :: n :: rest, opts => do
    unless opts.doctorTop.isSome do throw "--top requires doctor"
    let some count := n.toNat? | throw "--top expects a natural number"
    parseArgs rest {opts with doctorTop := some count}
  | ["--top"], _ => .error "--top expects a natural number"
  | "inspect" :: rest, opts =>
    if !opts.mode.isEmpty then .error "unexpected inspect"
    else parseArgs rest {opts with mode := "compile-olean", inspectCode := true, quiet := true}
  | "--json" :: rest, opts => parseArgs rest {opts with json := true}
  | "--enforce-fip" :: xs :: rest, opts => do
    parseArgs rest {opts with requests := opts.requests ++ (← contractList .fip xs)}
  | "--enforce-zero-alloc" :: xs :: rest, opts => do
    parseArgs rest {opts with requests := opts.requests ++ (← contractList .zero_alloc xs)}
  | "--enforce-no-pap" :: xs :: rest, opts => do
    parseArgs rest {opts with requests := opts.requests ++ (← contractList .no_pap xs)}
  | "--write-stdlib-cache" :: path :: rest, opts =>
    parseArgs rest {opts with writeStdlib := some path}
  | "--catalog" :: path :: rest, opts =>
    parseArgs rest { opts with catalog := { opts.catalog with path := some path, enabled := some true } }
  | "--cache-catalog" :: rest, opts =>
    parseArgs rest { opts with catalog := { opts.catalog with enabled := some true } }
  | "--no-catalog" :: rest, opts =>
    parseArgs rest { opts with catalog := { opts.catalog with enabled := some false } }
  | "--lib-list" :: path :: rest, opts =>
    parseArgs rest { opts with catalog := { opts.catalog with libList := some path } }
  | "--incremental" :: rest, opts => parseArgs rest { opts with incremental := true }
  | "--no-csimp" :: rest, opts =>
    if opts.mode == "compile-olean" then parseArgs rest {opts with noCsimp := true}
    else .error "--no-csimp requires compile-olean"
  | "--fresh-runtime" :: rest, opts => parseArgs rest { opts with freshRuntime := true }
  | "--help" :: _, _ | "-h" :: _, _ => .error "HELP"
  | "--private-olean" :: path :: rest, opts =>
    if opts.mode != "compile-olean" || path.startsWith "--" then
      .error "--private-olean requires compile-olean and a file path"
    else parseArgs rest { opts with inputs := path :: opts.inputs, privateInputs := path :: opts.privateInputs }
  | "--entry" :: e :: rest, opts =>
    if opts.doctorTop.isSome && (e.isEmpty || e.startsWith "--") then .error "--entry expects a declaration"
    else parseArgs rest { opts with entries := opts.entries ++ [e] }
  | "--wasm-large-memory" :: rest, opts => parseArgs rest { opts with wasmLargeMemory := true }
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
  | "--verify" :: rest, opts => parseArgs rest { opts with requireReplay := true }
  | "--fast-panic" :: rest, opts =>
    parseArgs rest {opts with catalog := {opts.catalog with fastPanic := true}}
  | "--fast" :: rest, opts => parseArgs rest { opts with fast := true }
  | ["--target"], _ => .error "missing --target value"
  | "--target" :: t :: rest, opts => do
    if opts.target.isSome then throw "duplicate --target"
    parseArgs rest { opts with target := some (← nativeTarget t) }
  | "--fip-stats" :: rest, opts => parseArgs rest { opts with fipStats := true }
  | "--allow-ffi" :: rest, opts => parseArgs rest {opts with allowFfi := true}
  | "--link-lib" :: lib :: rest, opts =>
    if lib.isEmpty || lib.startsWith "-" || lib.contains '\x00' then .error "invalid shared library"
    else parseArgs rest {opts with linkLibs := opts.linkLibs ++ [lib]}
  | "--profile-heap" :: rest, opts => parseArgs rest { opts with profileHeap := true }
  | "--profile" :: rest, opts => parseArgs rest { opts with profile := true }
  | "--lean-abi-so" :: rest, opts =>
    parseArgs rest { opts with leanAbiSo := true }
  | "--plugin" :: rest, opts =>
    parseArgs rest { opts with pluginMode := true }
  | "--sandbox-heap" :: rest, opts =>
    parseArgs rest { opts with sandboxHeap := true }
  | "--trusted-heap" :: rest, opts =>
    parseArgs rest { opts with trustedHeap := true }
  | "--full-runtime" :: rest, opts =>
    parseArgs rest { opts with fullRuntime := true }
  | "--no-runtime" :: rest, opts =>
    parseArgs rest { opts with noRuntime := true }
  | ["--jobs"], _ => .error "missing --jobs count"
  | "--jobs" :: value :: rest, opts =>
    if opts.workers.isSome then .error "duplicate --jobs" else
    match value.toNat? with
    | some (n+1) => parseArgs rest {opts with workers := some (min 64 (n+1))}
    | _ => .error "--jobs requires a positive integer"
  | "--fuel" :: fStr :: rest, opts =>
    match fStr.toNat? with
    | some n => parseArgs rest { opts with fuelOverride := some n }
    | none   => .error s!"invalid --fuel value: {fStr}"
  | "--machkenv" :: path :: rest, opts =>
    parseArgs rest { opts with mode := "compile-machkenv", inputs := path :: opts.inputs }
  | "--wasm" :: rest, opts =>
    if opts.mode == "compile-olean" || opts.mode == "specialize-dsl" then parseArgs rest { opts with wasm := true }
    else if opts.mode.isEmpty then
      match rest with
      | path :: tail => parseArgs tail { opts with mode := "compile-wasm", inputs := path :: opts.inputs }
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
      parseArgs rest { opts with inputs := arg :: opts.inputs }

/-- Optional statistics on the optimized declarations with inferred borrowing.
The analyzer assumes unique supply of owned arguments. -/
private def fipStats (ds : List Sinter.Perceus.AnfFunDecl) : IO Unit := do
  let mut funded := 0
  let mut deficits := 0
  let mut captures := 0
  let mut unknown := 0
  let mut oversized := 0
  let mut overflow := 0
  for d in ds do
    let c := Sinter.Core.analyzeFip d
    match c.blame with
    | none => funded := funded + 1
    | some (.creditDeficit ..) => deficits := deficits + 1
    | some (.closureCapture ..) => captures := captures + 1
    | some (.unknownCost ..) => unknown := unknown + 1
    | some (.oversized ..) => oversized := oversized + 1
    | some (.overflow ..) => overflow := overflow + 1
  IO.println s!"FIP declarations={ds.length} funded={funded} deficits={deficits} captures={captures} unknown={unknown} oversized={oversized} overflow={overflow}"

private def phaseTime (opts : CliOpts) (phase : String) (start : Nat) : IO Nat := do
  let tick ← IO.monoNanosNow
  if opts.profile then IO.eprintln s!"PROFILE {phase} {tick - start} ns"
  return tick

/-- Reject pointers, words and packed argument tuples at the process
    boundary. Matching the function arity alone would allow a tagged
    decimal to be used as an object offset. -/
private def entryAbiOfType (ty : KExpr) : Option (Nat × Output) := do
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

private def entryAbi (env : KEnv) (n : KName) : Option (Nat × Output) := do
  let ty ← match env.findDecl? n with
    | some (.defn _ _ t ..) | some (.opaqueDecl _ _ t ..) => some t
    | _ => none
  entryAbiOfType ty

private abbrev NativeSource := SinterModule ⊕ Sinter.Perceus.HeapProgram

private structure Emission where
  x64 : NativeImage X64.X64FuncWitness → IO (Option (ByteArray × X64.X64ModWitness))
  arm : NativeImage Arm64.Arm64FuncWitness → IO (Option (ByteArray × Arm64.Arm64ModWitness))

private def acceptX64 (src : NativeSource) := match src with
  | .inl m => checkNativeModuleX64 m
  | .inr p => checkHeapX64 p

private def acceptArm (src : NativeSource) := match src with
  | .inl m => checkNativeModuleArm64 m
  | .inr p => checkHeapArm64 p

private structure CheckedEmission (src : NativeSource) extends Emission where
  replayX : ReplayCheck (acceptX64 src)
  replayA : ReplayCheck (acceptArm src)
  wf? : Option (PLift (checkModuleWf (src.elim id (·.ir)) = true))

private def withChecks (workers count : Nat) (session : Option Replay.Session) (profile : Bool)
    (src : NativeSource) (emit : Emission)
    (c : ModuleReplay (src.elim id (·.ir))) (wf : checkModuleWf (src.elim id (·.ir)) = true)
    (xp : Replay.Plans (if src.isRight then 9 else 10) 12 := #[])
    (ap : Replay.Plans 16 16 := #[]) :
    CheckedEmission src :=
  let x := Replay.targetX64.check workers count (session.map (·.x64)) profile
  let a := Replay.targetArm64.check workers count (session.map (·.arm)) profile
  match src with
  | .inl m => ⟨emit,
      fun b w => x m c false w (Replay.plannedX64 m c false w xp)
        (fun _ => checkNativeModuleX64 m b w)
        (checkNativeModuleX64Rows m c wf b w) (checkNativeModuleX64Rows_eq m c wf b w),
      fun b w => a m c false w (Replay.plannedArm64 m c false w ap)
        (fun _ => checkNativeModuleArm64 m b w)
        (checkNativeModuleArm64Rows m c wf b w) (checkNativeModuleArm64Rows_eq m c wf b w), some ⟨wf⟩⟩
  | .inr p => ⟨emit,
      fun b w => x p.ir c true w (Replay.plannedX64 p.ir c true w xp)
        (fun _ => checkHeapX64 p b w)
        (checkHeapX64Rows p c wf b w) (checkHeapX64Rows_eq p c wf b w),
      fun b w => a p.ir c true w (Replay.plannedArm64 p.ir c true w ap)
        (fun _ => checkHeapArm64 p b w)
        (checkHeapArm64Rows p c wf b w) (checkHeapArm64Rows_eq p c wf b w), some ⟨wf⟩⟩

private structure PreparedJob (src : NativeSource) where
  emit : CheckedEmission src
  checkX : (b : ByteArray) → X64.X64ModWitness → IO (Option {w // acceptX64 src b w = true})
  checkA : (b : ByteArray) → Arm64.Arm64ModWitness → IO (Option {w // acceptArm src b w = true})

private def prepareEmission (src : NativeSource) (slice : Option Sinter.Opt.RuntimeSlice)
    (fast : Bool) (cache : ModuleReplay (src.elim id (·.ir)))
    (policy : FoldPolicy) (workers : Nat) (decls : Option DeclCache.Job)
    (session : Option Replay.Session) (profile : Bool) : Option (CheckedEmission src) := do
  let mod := src.elim id (·.ir)
  let unchecked (emit : Emission) : CheckedEmission src :=
    ⟨emit,fun b w => pure ⟨acceptX64 src b w,rfl⟩,fun b w => pure ⟨acceptArm src b w,rfl⟩,none⟩
  let emit (ds : Array DecodedFunc) (x a : Nat → Option AllocPlan) : Emission :=
    ⟨fun seed => pure (DeclCache.emitX64Planned workers mod src.isRight seed policy ds none x),
     fun seed => pure (DeclCache.emitArm64Planned workers mod src.isRight seed policy ds none a)⟩
  if let some p := slice then
    if fast && decls.isNone then
      return unchecked (emit (← prepareSuffix mod p cache) (fun _ => none) (fun _ => none))
    guard (mod.entryFunc.toNat < mod.funcs.size && sameRuntime mod p)
    if let some job := decls then
      let cached (wf : Option (PLift (checkModuleWf mod = true))) : Emission :=
        ⟨(DeclCache.x64 job mod src.isRight · policy wf), (DeclCache.arm64 job mod src.isRight · policy wf)⟩
      if fast then return unchecked (cached none)
      let .isTrue hw := (inferInstance : Decidable (cache.wf = true)) | none
      have wf := cache.wf_eq.symm.trans hw
      return withChecks workers p.rtCount session profile src (cached (some ⟨wf⟩)) cache wf
  let .isTrue hw := (inferInstance : Decidable (cache.wf = true)) | none
  have wf := cache.wf_eq.symm.trans hw
  let start := (slice.map (·.rtCount)).getD 0
  let users ← (cache.rows.extract start cache.rows.size).mapM fun row => row.2.native
  if fast then return unchecked (emit users (fun _ => none) (fun _ => none))
  let xp := Replay.forX64 mod cache wf start src.isRight
  let ap := Replay.forArm64 mod cache wf start
  return withChecks workers start session profile src
    (emit users (Replay.supplied xp) (Replay.supplied ap)) cache wf xp ap

/-- On a rejected large cone, identify the first bad procedures and
    distinguish malformed records, missing observations and SSA failures. -/
private def reportRejected (m : SinterModule) : IO Unit := do
  let mut count := 0
  for i in [:m.funcs.size] do
    let f := m.funcs[i]!
    if WfFast.checkArray m.funcs f then continue
    count := count + 1
    if count > 10 then break
    IO.eprintln s!"PROFILE rejected {i} {f.name} arity={f.arity} regs={f.numRegs} ops={f.numOps} blocks={f.blocks.size}"
    if f.regTypes.size != f.numRegs.toNat then
      IO.eprintln s!"PROFILE register table has {f.regTypes.size} entries"
      continue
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

private def saveExecutable (path : String) (img : ByteArray) : IO Unit := do
  IO.FS.writeBinFile path img
  IO.setAccessRights path { user := { read := true, write := true, execution := true }
                            group := { read := true, execution := true }
                            other := { read := true, execution := true } }

private def saveDarwin (opts : CliOpts) (path : String) (cfg : Launch) (code : ByteArray)
    (xs : DebugSym.Symbols) : IO UInt32 := do
  let some img := NativePorts.Darwin.executable cfg code xs | do
    IO.eprintln "sinterc: invalid ARM64 process layout"
    return 1
  saveExecutable path img
  unless opts.quiet do IO.println s!"Mach-O {path} ({img.size} B, arm64, ad-hoc signed)"
  return 0

/-- The origin travels with the exact module, never with a binary witness. -/
private def emitNativeModule (src : SinterModule ⊕ Sinter.Perceus.HeapProgram) (exports : List (String × Nat))
    (outDir libStem : String) (opts : CliOpts)
    (linked : Option Sinter.Opt.RuntimeSlice := none) (prepared : Option (PreparedJob src) := none)
    (rows : Option (ModuleReplay (src.elim id (·.ir))) := none) :
    IO UInt32 := do
  let mod := src.elim id (·.ir)
  let symbols := exports.map Prod.fst
  if symbols.any String.isEmpty || symbols.eraseDups.length != symbols.length then
    IO.eprintln "sinterc: export symbols must be nonempty and unique"
    return 2
  if exports.any (fun (_, fi) => fi >= mod.funcs.size) then
    IO.eprintln "sinterc: export index outside the lowered module"
    return 1
  let t0 ← IO.monoNanosNow
  let slice := if opts.freshRuntime then none else linked
  let some emit := (prepared.map (·.emit) <|> prepareEmission src slice opts.fast
      (match rows with | some c => c | none => prepareReplay mod)
      ⟨(linked.map (·.rtCount)).getD 0,exports.map Prod.snd⟩ (opts.workers.getD 1) opts.cache opts.replay opts.profile) | do
    IO.eprintln "sinterc: FAIL invalid SSA or unsupported native slot"
    if opts.profile then reportRejected mod
    return 1
  let ready ← phaseTime opts "backend.prepare" t0
  if let some artifact := opts.inspected then
    let some xseed := (match slice with | some p => runtimeCache.x64 p src.isRight | none => some {})
      | IO.eprintln "sinterc: x86-64 runtime relocation failed"; return 1
    let some aseed := (match slice with | some p => runtimeCache.arm p src.isRight | none => some {})
      | IO.eprintln "sinterc: ARM64 runtime relocation failed"; return 1
    let some (x,xw) ← emit.x64 xseed | IO.eprintln "sinterc: x86-64 emission failed"; return 1
    let some (a,aw) ← emit.arm aseed | IO.eprintln "sinterc: ARM64 emission failed"; return 1
    unless (← emit.replayX x xw).val && (← emit.replayA a aw).val do
      IO.eprintln "sinterc: inspection failed native certificate replay"
      return 1
    let rt := (linked.map (·.rtCount)).getD 0
    if let some top := opts.doctorTop then
      IO.println (Doctor.report artifact mod rt xw aw top opts.json)
    else
      IO.println (GlassBox.report mod rt artifact.summaries artifact.managed x.size xw a.size aw artifact.origins)
    return 0
  let target := opts.target.getD .all
  let label := if opts.fast then "FAST" else "CERTIFIED"
  let mut pending : Array (String × ByteArray × String × Nat × Nat) := #[]
  let mut tick := ready
  if target != .arm64 then
    let some seed := (match slice with
      | some p => runtimeCache.x64 p src.isRight
      | none => some {}) | IO.eprintln "sinterc: runtime relocation failed"; return 1
    tick ← phaseTime opts "backend.spliceX64" tick
    let some (x64Code, x64Wit) ← emit.x64 seed
      | IO.eprintln "sinterc: x86-64 emission failed"; return 1
    tick ← phaseTime opts "backend.emitX64" tick
    if opts.fast && src.isRight && !x64Wit.funcs.all (fun fw => Core.preservesPin false fw.alloc) then
      IO.eprintln "sinterc: private heap base conflicts with allocation"
      return 1
    let mut x64Wit := x64Wit
    unless opts.fast do
      let accepted ← match prepared with
        | some job => do pure ((← job.checkX x64Code x64Wit).map Subtype.val)
        | none => do pure (if (← emit.replayX x64Code x64Wit).val then some x64Wit else none)
      let some checked := accepted | do
        IO.eprintln "sinterc: FAIL checkNativeModuleX64 rejected emitted x86-64 machine code"
        return 1
      x64Wit := checked
      tick ← phaseTime opts "backend.checkX64" tick
    let xs := DebugSym.procedures mod (x64Wit.funcs.map (·.entryOff)) x64Code.size
    if opts.exe then
      let some path := opts.output | return 2
      let some (arity, output) := opts.launch | return 2
      let some (_, entry) := exports.getLast? | return 2
      let some fn := mod.funcs[entry]? | return 1
      let some drop := exports.lookup "mach_drop_lazy" | return 1
      let some drain := exports.lookup "mach_drain_drops" | return 1
      let some add := (if arity == 0 then some 0 else exports.lookup "nat_add_slow") | return 1
      let some mul := (if arity == 0 then some 0 else exports.lookup "nat_mul_slow") | return 1
      unless fn.arity.toNat == arity do
        IO.eprintln "sinterc: entry arity changed during lowering"
        return 1
      let cfg : Launch := { arity, output, entry := x64Wit.funcs[entry]!.entryOff
                            drop := x64Wit.funcs[drop]!.entryOff
                            drain := x64Wit.funcs[drain]!.entryOff
                            add := x64Wit.funcs[add]!.entryOff
                            mul := x64Wit.funcs[mul]!.entryOff
                            profileHeap := opts.profileHeap }
      let some img := writeWithDebug cfg x64Code xs mod x64Wit src.isRight opts.sources
          (linked.map (·.rtCount) |>.getD 0) (opts.rowJobs mod.funcs.size)
        | IO.eprintln "sinterc: invalid standalone layout"; return 1
      saveExecutable path img
      unless opts.quiet do IO.println s!"{label} {path} ({img.size} B, static x86-64, {arity} arguments)"
      return 0
    if opts.leanAbiSo then
      let some sig := opts.leanSignature | return 1
      let some (name, entry) := exports.getLast? | return 1
      let some alloc := exports.lookup "mach_array_alloc" | return 1
      unless mod.funcs[entry]?.any (·.arity.toNat == sig.arity) do
        IO.eprintln "sinterc: Lean ABI entry arity changed during lowering"
        return 1
      let some obj := LeanAbi.pluginObject x64Code x64Wit.funcs[entry]!.entryOff
          x64Wit.funcs[alloc]!.entryOff name sig src.isRight
        | IO.eprintln "sinterc: invalid Lean ABI object"; return 1
      LeanAbi.link obj outDir libStem
      unless opts.quiet do
        IO.println s!"LEAN ABI {outDir}/lib{libStem}.so ({x64Code.size} B replayed x86-64, symbol={name}, arity={sig.arity})"
      return 0
    let elfExports : List ElfExport := exports.map fun (sym, fi) =>
      let off := x64Wit.funcs[fi]!.entryOff
      { name := sym, codeOff := off, size := xs[fi]!.2.2.toNat }
    let some so := DebugSym.hostElf elfExports x64Code xs
      | IO.eprintln "sinterc: invalid ELF symbol layout"; return 1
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
    let some seed := (match slice with
      | some p => runtimeCache.arm p src.isRight
      | none => some {}) | IO.eprintln "sinterc: runtime relocation failed"; return 1
    tick ← phaseTime opts "backend.spliceArm64" tick
    let some (armCode, armWit) ← emit.arm seed
      | IO.eprintln "sinterc: ARM64 emission failed"; return 1
    tick ← phaseTime opts "backend.emitArm64" tick
    if opts.fast && src.isRight && !armWit.funcs.all (fun fw => Core.preservesPin true fw.alloc) then
      IO.eprintln "sinterc: private heap base conflicts with allocation"
      return 1
    let mut armWit := armWit
    unless opts.fast do
      let accepted ← match prepared with
        | some job => do pure ((← job.checkA armCode armWit).map Subtype.val)
        | none => do pure (if (← emit.replayA armCode armWit).val then some armWit else none)
      let some checked := accepted | do
        IO.eprintln "sinterc: FAIL checkNativeModuleArm64 rejected emitted ARM64 machine code"
        return 1
      armWit := checked
      tick ← phaseTime opts "backend.checkArm64" tick
    let machoExports : List MachOExport := exports.map fun (sym, fi) =>
      { name := sym, codeOff := armWit.funcs[fi]!.entryOff }
    let name := s!"lib{libStem}.dylib"
    let xs := DebugSym.procedures mod (armWit.funcs.map (·.entryOff)) armCode.size (mach := true)
    if opts.exe then
      let some path := opts.output | return 2
      let some (arity,output) := opts.launch | return 2
      let some (_,entry) := exports.getLast? | return 2
      let some drop := exports.lookup "mach_drop_lazy" | return 1
      let some drain := exports.lookup "mach_drain_drops" | return 1
      let some add := exports.lookup "nat_add_slow" | return 1
      let some mul := exports.lookup "nat_mul_slow" | return 1
      unless mod.funcs[entry]?.any (·.arity.toNat == arity) do return 1
      let pc := fun (i : Nat) => armWit.funcs[i]!.entryOff
      return ← saveDarwin opts path ⟨arity,output,pc entry,pc drop,pc drain,pc add,pc mul,none,false⟩ armCode xs
    let some dylib := DebugSym.hostMach s!"@rpath/{name}" machoExports armCode xs
      | IO.eprintln "sinterc: invalid Mach-O symbol layout"; return 1
    unless checkStandaloneMachO64 dylib do
      IO.eprintln "sinterc: FAIL checkStandaloneMachO64 rejected Mach-O64 .dylib container"
      return 1
    pending := pending.push (name, dylib, "arm64", armCode.size, armWit.observeTable.size)
    let _ ← phaseTime opts "backend.macho" tick
  IO.FS.createDirAll outDir
  for (name, image, arch, size, pts) in pending do
    IO.FS.writeBinFile s!"{outDir}/{name}" image
    unless opts.quiet do IO.println s!"{label} {outDir}/{name} ({image.size} B, {arch} code {size} B, {mod.funcs.size} procs, {pts} ObservePts)"
  unless opts.quiet do IO.println s!"EXPORTS   [{String.intercalate ", " symbols}]"
  return 0

private def writeWasm (opts : CliOpts) (wm : Option WasmModule) : IO UInt32 := do
  let some path := opts.output | return 2
  let some m := wm | do
    IO.eprintln "sinterc: Wasm output cannot represent this module or its export list"
    return 1
  let bytes := Sinter.Object.WasmBinary.encodeWasmBinary m
  IO.FS.writeBinFile path bytes
  unless opts.quiet do IO.println s!"WASM {path} ({bytes.size} B, {m.funcs.length} functions, zero imports)"
  return 0

private def dslOptions : List String → Bool
  | [] => true
  | ["--wasm", "-o", _] | ["-o", _, "--wasm"] => true
  | key :: v :: rest =>
    ["--out-dir","--target","--name"].contains key && !v.isEmpty && !v.startsWith "--" &&
      !rest.contains key && !rest.contains "--wasm" && dslOptions rest
  | _ => false

/-- Closed foundry guests use the untagged scalar ABI. No runtime
slice or Wasm memory is needed by either one. -/
private def specializeDsl (guest : String) (args : List String) : IO UInt32 := do
  let some fn := (match guest with
    | "crc64" => some Foundry.Crc.fn
    | "horner4" => some Foundry.Tensor.fn
    | _ => none) | IO.eprintln s!"sinterc: unknown foundry guest {guest}"; return 2
  let .ok opts := parseArgs args {mode := "specialize-dsl",libStem := guest}
    | IO.eprintln "sinterc: invalid specialize-dsl arguments"; return 2
  unless dslOptions args do
    IO.eprintln "sinterc: expected specialize-dsl <crc64|horner4> [--out-dir DIR] [--target TARGET] or --wasm -o FILE"
    return 2
  let m := Foundry.single fn
  let exports := [(guest,0)]
  if opts.wasm then return ← writeWasm opts (Foundry.wasm fn)
  let target := opts.target.getD .all
  if guest == "crc64" && target != .arm64 then
    let code := Foundry.Crc.text
    let some image := DebugSym.hostElf [⟨guest,0,code.size⟩] code #[(guest,0,code.size.toUInt64)]
      | IO.eprintln "sinterc: invalid foundry text layout"; return 1
    unless checkStandaloneHostElf64 image do
      IO.eprintln "sinterc: invalid foundry ELF"; return 1
    IO.FS.createDirAll opts.outDir
    let path := s!"{opts.outDir}/lib{opts.libStem}.so"
    IO.FS.writeBinFile path image
    IO.println s!"CERTIFIED {path} (x86-64 code {code.size} B, Crc.native_refines)"
    if target == .x86_64 then return 0
    return ← emitNativeModule (.inl m) exports opts.outDir opts.libStem {opts with target := some .arm64}
  emitNativeModule (.inl m) exports opts.outDir opts.libStem opts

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
  writeWasm opts (WasmEmit.reemit src (Sinter.Opt.eliminateDeadPureSlots raw) opts.profile)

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

private def discoverModuleEntries (defs : List DecodedConstVal) (forExe : Bool) : List KName :=
  if forExe then
    let candidates : List KName :=
      -- Prefer the Lean program's own entry, including a namespaced
      -- main, before considering the historical numeric aliases.
      [.mkSimple "main"] ++
      (defs.filterMap fun
        | ⟨nm@(.str _ "main"),[],_⟩ => some nm
        | _ => none) ++
      [.mkSimple "sinterMain", .mkSimple "entry"] ++
      (defs.filterMap fun
        | ⟨nm@(.str _ "sinterMain"),[],_⟩ => some nm
        | _ => none)
    match candidates.find? fun nm => defs.any fun d => d.name == nm && (entryAbiOfType d.type).isSome with
    | some nm => [nm]
    | none => [.mkSimple "main"]
  else
    defs.filterMap fun
      | ⟨nm,[],ty⟩ =>
        if isAutoExportableName nm && !returnsSort ty then some nm else none
      | _ => none

/-- Calls made by the host or the handwritten launch stub have no SSA edges. -/
private def releaseRoots : List UInt16 := [procDropLazyIdx, procDrainDropsIdx]

-- Only decimal argument parsing calls the promoting arithmetic helpers.
private def launchRoots (opts : CliOpts) : List UInt16 :=
  if opts.launch.any (fun (arity,out) => out.isIO || (arity == 0 && opts.target != some .arm64))
  then releaseRoots
  else releaseRoots ++ [Sinter.Perceus.NumLayout.index .add, Sinter.Perceus.NumLayout.index .mul]

private def runtimeRoots (opts : CliOpts) : List Nat :=
  if opts.fullRuntime then List.range runtimeFuncs.size
  else if opts.leanAbiSo then [Sinter.Perceus.ArrayLayout.alloc.toNat]
  else if opts.exe || opts.launch.isSome then (launchRoots opts).map UInt16.toNat
  else [procAllocIdx,procStickyDupIdx,procDropLazyIdx,procDrainDropsIdx].map UInt16.toNat

/-- Both relocation and the inverse call-site check use the ordered
schedule. Expose the original linker equation to every heap proof. -/
private def linkRuntime (opts : CliOpts) (size : Nat) (roots : List Nat) (m : SinterModule) :
    Option {p // Sinter.Opt.pruneUnreachableRuntime size roots m = some p} := do
  let schedule := lowerSchedule (opts.rowJobs m.funcs.size)
  let p ← (Sinter.Opt.pruneWith schedule.val.map size roots m).attach
  return ⟨p.val,by
    have h : Sinter.Opt.pruneWith schedule.val.map size roots m =
        Sinter.Opt.pruneUnreachableRuntime size roots m := by
      rw [schedule.property]
      exact Sinter.Opt.pruneWith_eq size roots m
    exact h.symm.trans p.property⟩

/-- Keep the existing symbols for all retained runtime procedures. User
    exports must survive, in order, including aliases of the same function. -/
private def linkedExports (p : Sinter.Opt.RuntimeSlice) (users : List (String × Nat)) :
    Option (List (String × Nat)) := do
  let relocate := fun (sym,i) => (p.relocate? i).map (sym,·)
  let exports ← users.mapM relocate
  return runtimeExports.filterMap relocate ++ exports

/-- The launch stub transfers ownership of argv. Pin that ABI before
    inferring the modes of calls into the rest of the program. -/
private def emitProcess (artifact : ExecutableArtifact) (opts : CliOpts) (lowered : Nat)
    (origin : Option (PLift (Sinter.Perceus.ProcessInput artifact)) := none) : IO UInt32 := do
  let some (arity,output) := opts.launch | return 2
  let [(_,idx)] := artifact.exports | return 2
  let used := artifact.containsPartialDefs
  let raw := artifact.ssa
  let extra := [Sinter.Perceus.runtimeProcessIdx, Sinter.Perceus.ArrayLayout.alloc,
    Sinter.Perceus.ArrayLayout.prepare, procAllocIdx]
  let roots := extra.map UInt16.toNat ++ runtimeRoots opts
  let size := if opts.profileHeap then (flightRuntime true).size else processRuntime.size
  let some linked := linkRuntime opts size roots raw | do
    IO.eprintln "sinterc: failed to link process runtime"
    return 1
  let p := linked.val
  let some [port,arrayAlloc,arrayPrepare,alloc,drop,drain] :=
      (extra ++ releaseRoots).mapM (fun i => p.relocate? i.toNat) | return 1
  let linkTime ← phaseTime opts "linkRuntime" lowered
  let optimized ← optimizeLinked opts p.rtCount p.ir
  let mod := optimized.val
  let pin : Option (PLift (Sinter.Perceus.HeapOrigin mod)) :=
    if h : size = processRuntime.size then origin.map fun input =>
      ⟨by
        dsimp only [mod]
        rw [optimized.property]
        exact .process input.down (by rw [← h]; exact linked.property)⟩
    else none
  let middle ← phaseTime opts "Regions" linkTime
  let some entry := p.relocate? idx | return 1
  unless mod.funcs[entry]?.any (·.arity.toNat == arity) do
    IO.eprintln "sinterc: process entry arity changed during erasure"
    return 1
  let jobs := opts.rowJobs mod.funcs.size
  let inspected := ParallelProcess.inspect jobs mod
  let .isTrue checkedWf := (inferInstance : Decidable (inspected.ok = true)) | do
    IO.eprintln "sinterc: ill-formed process SSA"
    if opts.profile then reportRejected mod
    return 1
  have wf : checkModuleWf mod = true := inspected.exactCheck.symm.trans checkedWf
  let ready ← phaseTime opts "backend.prepare" middle
  let some imports := ForeignAbi.live opts.foreignTable artifact.managed | do
    IO.eprintln "sinterc: invalid foreign import index"
    return 1
  let add := p.relocate? (Sinter.Perceus.NumLayout.index .add).toNat
  let mul := p.relocate? (Sinter.Perceus.NumLayout.index .mul).toNat
  if !output.isIO && arity != 0 && (add.isNone || mul.isNone) then return 1
  let config := fun (pc : Nat → Nat) =>
    let process : ProcessLayout := ⟨pc port,pc arrayAlloc,pc arrayPrepare,pc alloc⟩
    Launch.mk arity output (pc entry) (pc drop) (pc drain)
      (if output.isIO then 0 else (add.map pc).getD 0)
      (if output.isIO then 0 else (mul.map pc).getD 0)
      (if output.isIO then some process else none) opts.profileHeap
  -- For a process entry, replay both actual ports without packaging or
  -- running an executable. Keep the same heap pin as normal emission.
  if let some top := opts.doctorTop then
    let some ds := inspected.replay.native | return 1
    let some linux := NativePorts.X64Asm.linuxPortFor mod port (arity != 0) | return 1
    let some darwin := NativePorts.Darwin.processPort | return 1
    let jobs := opts.workers.getD 1
    let some (x,xw) := DeclCache.emitX64 jobs mod pin.isSome {} ⟨p.rtCount,[entry]⟩ ds (some (port,linux))
      | IO.eprintln "sinterc: x86-64 process emission failed"; return 1
    let ok := match pin with
      | none => ParallelProcess.checkX64 jobs mod wf port linux x xw (some inspected.replay)
      | some h => EmitX64.check jobs ⟨mod,h.down⟩ wf #[] port linux x xw (some inspected.replay)
    let some (a,aw) := DeclCache.emitArm64 jobs mod false {} {} ds (some (port,darwin))
      | IO.eprintln "sinterc: ARM64 process emission failed"; return 1
    unless ok && ParallelProcess.checkArm64 jobs mod wf port darwin a aw (some inspected.replay) do
      IO.eprintln "sinterc: doctor failed process certificate replay"
      return 1
    IO.println (Doctor.report artifact mod p.rtCount xw aw top opts.json)
    return 0
  let some path := opts.output | return 2
  if opts.target == some .arm64 then
    let some bytes := NativePorts.Darwin.processPort | return 1
    let some (code,layout) := DeclCache.processArm64 jobs mod port bytes (some inspected.replay) | do
      IO.eprintln "sinterc: ARM64 process emission failed"
      return 1
    let emitted ← phaseTime opts "backend.emitArm64" ready
    unless opts.fast || ParallelProcess.checkArm64 jobs mod wf port bytes code layout (some inspected.replay) do
      IO.eprintln "sinterc: rejected ARM64 process machine code"
      return 1
    let checked ← phaseTime opts "backend.checkArm64" emitted
    let xs := DebugSym.procedures mod (layout.funcs.map (·.entryOff)) code.size (mach := true)
    let rc ← saveDarwin opts path (config fun i => layout.funcs[i]!.entryOff) code xs
    let _ ← phaseTime opts "backend.macho+write" checked
    if rc == 0 && !opts.quiet then IO.println s!"containsPartialDefs={used}"
    return rc
  let policy : FoldPolicy := ⟨p.rtCount,[entry]⟩
  let some linux := NativePorts.X64Asm.linuxPortFor mod port (output.isIO && arity != 0) | return 1
  let some text := ForeignAbi.port imports Elf64Dynamic.slotAddress linux | do
    IO.eprintln "sinterc: unsupported foreign call layout"
    return 1
  let image ← DeclCache.processX64WithPlans jobs mod policy port text pin
    (opts.withSummaries artifact).cache opts.profile (some ⟨wf⟩) (some inspected.replay)
  let some ((code,layout),known) := image | do
    IO.eprintln "sinterc: failed to link process port"
    return 1
  let emitted ← phaseTime opts "backend.emitX64" ready
  let ok := match pin with
    | none => opts.fast || ParallelProcess.checkX64 jobs mod wf port text code layout (some inspected.replay)
    | some h => if opts.fast then layout.funcs.all (fun fw => Core.preservesPin false fw.alloc)
      else EmitX64.check jobs ⟨mod,h.down⟩ wf known port text code layout (some inspected.replay)
  unless ok do
    IO.eprintln "sinterc: rejected process machine code"
    return 1
  let checked ← phaseTime opts "backend.checkX64" emitted
  let cfg := config fun i => layout.funcs[i]!.entryOff
  let xs := DebugSym.procedures mod (layout.funcs.map (·.entryOff)) code.size
  let image := if imports.isEmpty then writeWithDebug cfg code xs mod layout pin.isSome opts.sources p.rtCount jobs
    else Elf64Dynamic.writeDynamicElf64Exe cfg code (imports.map (·.2.symbol)) opts.linkLibs
  let some img := image | do
    IO.eprintln "sinterc: invalid process layout"
    return 1
  let packaged ← phaseTime opts "backend.elf" checked
  saveExecutable path img
  let _ ← phaseTime opts "write" packaged
  unless opts.quiet do
    let linkage := if imports.isEmpty then "static" else s!"dynamic, {imports.length} imports"
    let abi := if output.isIO then "IO" else s!"{arity} arguments"
    IO.println s!"ELF {path} ({img.size} B, {linkage} x86-64, {abi}) containsPartialDefs={used}"
  return 0

private abbrev SaveJob := IO UInt32 → IO Unit

private def emitLinked (src : NativeSource) (exports : List (String × Nat)) (opts : CliOpts)
    (slice : Option Sinter.Opt.RuntimeSlice) (used : Bool) (save : Option SaveJob)
    (rows : Option (ModuleReplay (src.elim id (·.ir))) := none) : IO UInt32 := do
  let prepared ← match save with
    | none => pure none
    | some _ => do
      let policy : FoldPolicy := ⟨(slice.map (·.rtCount)).getD 0,exports.map Prod.snd⟩
      let mod := src.elim id (·.ir)
      let some emit := prepareEmission src slice opts.fast
        (match rows with | some c => c | none => prepareReplay mod)
        policy (opts.workers.getD 1) opts.cache opts.replay opts.profile | return 1
      let emit ← match opts.cache, slice with
        | some job, some _ => do
          let x ← DeclCache.preparedX64 job mod src.isRight policy emit.wf?
          let a ← DeclCache.preparedArm64 job mod src.isRight policy emit.wf?
          pure {emit with toEmission := ⟨x,a⟩}
        | _, _ => pure emit
      pure (some (PreparedJob.mk (src := src) emit
        (← replayOnceUsing (acceptX64 src) emit.replayX)
        (← replayOnceUsing (acceptArm src) emit.replayA)))
  let run : IO UInt32 := do
    let rc ← emitNativeModule src exports opts.outDir opts.libStem opts slice prepared rows
    if rc == 0 && !opts.inspectCode then
      let tagLine := s!"containsPartialDefs={used}" ++
        (if opts.fast then "\nnativeReplay=false" else "")
      unless opts.exe do IO.FS.writeFile s!"{opts.outDir}/lib{opts.libStem}.metadata" (tagLine ++ "\n")
      unless opts.quiet do IO.println tagLine
    return rc
  let rc ← run
  if rc == 0 then
    if let some store := save then store run
  return rc

private def enforce (opts : CliOpts) (artifact : ExecutableArtifact) : IO Bool := do
  if opts.requests.isEmpty && opts.tags.isEmpty then return true
  let tags := opts.tags.filter fun (name,_) =>
    artifact.summaries.any (·.name == name) || opts.entries.any (fun e => (parseEntrySpec e).2.toString == name)
  match GlassBox.enforce (opts.requests ++ tags) artifact.summaries artifact.managed with
  | .ok () => return true
  | .error why => IO.eprintln s!"sinterc: {why}"; return false

private def emitEmpty (opts : CliOpts) : IO UInt32 := do
  unless ← enforce opts ⟨Sinter.Runtime.allocatorModule,[],false,[],[],#[]⟩ do return 1
  if let some top := opts.doctorTop then
    IO.println (Doctor.render [] 0 false top opts.json)
    return 0
  if opts.inspectCode then
    IO.println "{\"schema\":\"sinter.inspect.v1\",\"functions\":[],\"support\":[],\"x86_64Bytes\":0,\"arm64Bytes\":0}"
    return 0
  let rtExports := if opts.noRuntime then [] else Sinter.Runtime.runtimeExports
  if opts.wasm then
    return ← writeWasm opts (WasmEmit.emitWasmModule Sinter.Runtime.allocatorModule rtExports none opts.wasmLargeMemory)
  emitNativeModule (.inl Sinter.Runtime.allocatorModule) rtExports opts.outDir opts.libStem opts

private def emitLowered (opts : CliOpts) (artifact : ExecutableArtifact)
    (rt : Array SinterFunc) (lowered : Nat) (save : Option SaveJob) : IO UInt32 := do
  let (raw,rtCount,exports,slice) ← if opts.noRuntime then
      pure (artifact.ssa,0,artifact.exports,none)
    else do
      let link := if opts.fast && !opts.freshRuntime then linkFastRuntime
        else fun roots m => (linkRuntime opts rt.size roots m).map Subtype.val
      let some p := link (runtimeRoots opts) artifact.ssa
        | IO.eprintln "sinterc: failed to link runtime"; return 1
      let some exports := linkedExports p artifact.exports
        | IO.eprintln "sinterc: missing user export after linking"; return 1
      pure (p.ir,p.rtCount,exports,some p)
  let linked ← phaseTime opts "linkRuntime" lowered
  if opts.wasm then
    let mod := Sinter.Opt.eliminateDeadPureSlots raw
    unless checkModuleWfFast mod do
      IO.eprintln "sinterc: ill-formed SSA after lowering"
      return 1
    let rc ← writeWasm opts (WasmEmit.emitWasmModule mod exports (if opts.profile then some rtCount else none) opts.wasmLargeMemory)
    if rc == 0 then unless opts.quiet do IO.println s!"containsPartialDefs={artifact.containsPartialDefs}"
    return rc
  let mod := (← optimizeLinked opts rtCount raw).val
  let checked ← phaseTime opts "Regions" linked
  let rc ← emitLinked (.inl mod) exports (opts.withSummaries artifact) slice artifact.containsPartialDefs save
  let _ ← phaseTime opts "RegAlloc+Emit" checked
  return rc

private theorem indexedResult {env : KEnv} {ops : OperationalBodies} {partialOK discover process : Bool}
    {view : CompileEnv} {opIndex : OpLookup} {rules : List (KName × KName)}
    {entries : List (String × KName)} {fuel : Nat} {plan : Dictionary.UnitPlan}
    {anf : Sinter.Perceus.AnfModule} {names : Specialize.Exports} {used : Bool}
    {next : EraseUnits} {rt : Array SinterFunc}
    (hi : Dictionary.compilerInputs env partialOK true ops = .ok (view,opIndex,rules))
    (he : eraseRecording plan.begin view entries fuel (rt.size > Sinter.Perceus.runtimeTransferIdx.toNat)
      partialOK opIndex rules process discover = .ok (anf,names,used,next)) :
    Dictionary.Recorded plan.symbols next.produced ∧
      Dictionary.lowerIndexed env entries rt fuel partialOK ops discover plan process =
        .ok (lowerUnits plan.lower plan.keep (Specialize.optimizeEntries anf names).1
          (Specialize.optimizeEntries anf names).2 used rt fuel process).1 := by
  constructor
  · exact .commit (symbols := plan.symbols) (next := next) plan.origin hi he
  · simp only [Dictionary.lowerIndexed,hi,Bind.bind,Except.bind,he]
    rfl

/-- The indexed compiler shares erasure and lowering across calls. Obtain
    the prefix witness from the actual rows, independent of cache hits. -/
private def runtimeRows {src : SinterModule} {p : Sinter.Opt.RuntimeSlice} {roots : List Nat}
    (link : Sinter.Opt.pruneUnreachableRuntime runtimeFuncs.size roots src = some p)
    (out : PreparedMiddle p.rtCount p.ir) : Option (ModuleReplay out.ir) := do
  let starts := (List.range runtimeFuncs.size).all fun i =>
    Sinter.Opt.Dce.exactFuncEq src.funcs[i]! runtimeFuncs[i]!
  let .isTrue h := (inferInstance : Decidable (starts = true)) | none
  return ← certifyRuntime out.cache (by
    intro i hi hj
    have eq := Sinter.Opt.Dce.exactFuncEq_eq (List.all_eq_true.mp h _ (List.mem_range.mpr hi))
    simpa [getElem!_pos,hi,hj] using eq) link (prepared_prefix out)

section
open Sinter.Perceus Sinter.Core.ParallelScc

-- Each successful edit can affect later lookups. Only skip the
-- sequential fold if every probe against the initial table refused.
private def unchanged (ds : List AnfFunDecl) (i : Nat) :=
  (Uplift.append? ds i <|> Uplift.fuse? ds i <|> Uplift.scan? ds i).isNone

private theorem unchanged_fold (ds : List AnfFunDecl) (is : List Nat)
    (ok : is.all (unchanged ds)) : is.foldl Uplift.visit ds = ds := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨no,rest⟩ := Bool.and_eq_true_iff.mp ok
    have eq : Uplift.visit ds i = ds := by
      unfold unchanged at no
      rw [Uplift.visit,Option.isNone_iff_eq_none.mp no]
      rfl
    rw [List.foldl_cons,eq]
    exact ih rest

private def upliftParallel (jobs : Nat) (m : AnfModule) : {r // r = upliftLists m} :=
  let ids := List.range m.funcs.length
  if h : (stripedMap jobs (unchanged m.funcs) ids).all id then
    ⟨m, by
      rw [stripedMap_eq,List.all_map] at h
      rw [upliftLists, unchanged_fold m.funcs ids h]
    ⟩
  else ⟨upliftLists m,rfl⟩

private def cleanRows (jobs : Nat) (m : AnfModule) : AnfModule :=
  let width := m.funcs.foldl (fun n d => max n d.params.length) 0
  let raw := Specialize.guards m
  let arena := Specialize.guarded raw Sinter.Core.bidirPass
  let arity := Specialize.guarded raw ⟨CallArity.decl,CallArity.decl_ok⟩
  {m with funcs := stripedMap jobs (fun d =>
    let d := {d with body := arena.edit d}
    DecisionTree.decl {d with
      body := arity.edit d
      nextFreshId := if width > 5 then d.nextFreshId + width else d.nextFreshId}) m.funcs}

private theorem cleanRows_eq (jobs : Nat) (m : AnfModule) :
    cleanRows jobs m = optimizeDecisionTrees (Specialize.safeSweep m) := by
  simp only [cleanRows,stripedMap_eq,optimizeDecisionTrees,Specialize.safeSweep,
    Sinter.Core.VerifiedAnfPass.run,CallArity.edited,List.map_map,List.foldl_map,Function.comp_def]
  rfl

private def optimizeLarge (jobs : Nat) (anf : AnfModule) (names : Specialize.Exports) :
    Sinter.Core.ModularSpec.Optimized anf names :=
  let up := upliftParallel jobs anf
  let selected := Specialize.selectBundle (specConstr up.val) names {}
  let workers := inlineSmallFuncs (tailModMonoid (UnboxContify.unboxContify selected.1.out))
  let simple := {workers with
    funcs := stripedMap jobs (Sinter.Perceus.Specialize.simplifyDecl workers.funcs {}) workers.funcs}
  ⟨(cleanRows jobs (eliminateAbsentParams simple),selected.2), by
    simp only [cleanRows_eq,simple,stripedMap_eq,workers,selected,Specialize.optimizeEntries,
      Specialize.specializeEntries,Specialize.finish,Sinter.Perceus.Specialize.simplify]
    rw [up.property]
  ⟩
end

/-- Only completed closed builds publish traces. A rejected graph uses
    the ordinary optimizer and clears the current native routing hints. -/
private def optimizeNative (opts : CliOpts) (anf : Sinter.Perceus.AnfModule)
    (names : Specialize.Exports) : IO (Sinter.Core.ModularSpec.Optimized anf names) := do
  if opts.mode != "compile-olean" || opts.wasm || opts.noRuntime || opts.freshRuntime then
    return ⟨Specialize.optimizeEntries anf names,rfl⟩
  -- The closed builder rejects this size before consulting its graph.
  -- Keep the resident path responsible for clearing its routing hints.
  let workers := opts.rowJobs anf.funcs.length
  if workers > 1 && opts.units.isNone &&
      anf.funcs.length > ({} : Sinter.Perceus.Specialize.Limits).maxWorkers then
    if opts.profile then IO.eprintln s!"MODULAR parallel={workers}"
    return optimizeLarge workers anf names
  let old ← match opts.units with
    | some (ref,_) => do pure (← ref.get).direct
    | none => pure {}
  let (result,next,stats) := Sinter.Core.ModularSpec.optimize old anf names opts.profile
  if let some (ref,_) := opts.units then
    ref.modify fun s => {s with direct := next, routes := (stats.getD {}).routes}
  if opts.profile then
    match stats with
    | some st => IO.eprintln s!"MODULAR workers={st.workers} workerHits={st.hits}"
    | none => IO.eprintln "MODULAR fallback=optimizeEntries"
  return result

private def compileIndexed (env : KEnv) (entrySpecs : List (String × KName)) (rt : Array SinterFunc)
    (fuel : Nat) (partialOK : Bool) (ops : OperationalBodies) (discover : Bool)
    (plan : Dictionary.UnitPlan) (opts : CliOpts) (process := false) :
    IO (Except UInt32 ({a // Dictionary.lowerIndexed env entrySpecs rt fuel partialOK ops discover plan process = .ok a} × Nat)) := do
  let start ← IO.monoNanosNow
  match hi : Dictionary.compilerInputs env partialOK true ops with
  | .error err =>
    IO.eprintln s!"sinterc: compilation failed: {describeFailure err}"
    return .error 1
  | .ok (view, opIndex, rules) =>
    let ready ← phaseTime opts "index" start
    let erasure := lowerSchedule (opts.rowJobs env.decls.length)
    match he : eraseRecording plan.begin view entrySpecs fuel (rt.size > Sinter.Perceus.runtimeTransferIdx.toNat)
        partialOK opIndex rules process discover erasure.val with
    | .error err =>
      IO.eprintln s!"sinterc: compilation failed: {describeFailure err}"
      return .error 1
    | .ok (anf, names, used, record) =>
      if names.isEmpty then return .error (← emitEmpty opts)
      have he : eraseRecording plan.begin view entrySpecs fuel
          (rt.size > Sinter.Perceus.runtimeTransferIdx.toNat) partialOK opIndex rules process discover =
          .ok (anf,names,used,record) := by simpa only [erasure.property] using he
      if opts.profile then
        IO.eprintln s!"ERASURE workers={anf.funcs.length} exports={names.length}"
        IO.eprintln s!"SPECIALIZE workerBuilds={record.workerBuilds} workerReuses={record.workerReuses} workerImports={record.workerImports} workerDeferrals={record.workerDeferrals}"
      let erased ← phaseTime opts "LeanExpr->ANF" ready
      let result ← optimizeNative opts anf names
      let optimized := result.val
      let optAt ← phaseTime opts "Specialize+Unbox" erased
      let schedule := lowerSchedule (opts.rowJobs optimized.1.funcs.length)
      let loweredUnits := lowerUnits plan.lower plan.keep optimized.1 optimized.2 used rt fuel process
        (schedule := schedule.val)
      let artifact := loweredUnits.1
      unless ← enforce opts artifact do return .error 1
      if opts.fipStats then fipStats artifact.summaries
      if opts.profile then
        IO.eprintln s!"PROFILE ANF slots {optimized.1.funcs.length} -> {loweredUnits.2.prunedSize} reachable -> {artifact.summaries.length} lowered"
      have provenance := indexedResult (plan := plan) (rt := rt) hi he
      DeclCache.commit opts.units record loweredUnits.2 provenance.1 opts.profile
      let lowered ← phaseTime opts "Perceus+Lower" optAt
      have compiled : Dictionary.lowerIndexed env entrySpecs rt
          fuel partialOK ops discover plan process = .ok artifact := by
        simp only [artifact,loweredUnits,schedule.property,optimized,result.property]
        exact provenance.2
      return .ok (⟨artifact,compiled⟩,lowered)

private def runCompileKEnv (env : KEnv) (opts : CliOpts) (ops : OperationalBodies := {})
    (views : Option (Thunk ConeViews) := none) (save : Option SaveJob := none) : IO UInt32 := do
  if opts.allowPartial && (opts.pluginMode || opts.mode != "compile-olean") then
    IO.eprintln "sinterc: --allow-partial requires standalone compile-olean"
    return 2
  if opts.entries.isEmpty && !opts.autoEntries then
    IO.eprintln "sinterc: missing --entry <Lean.DeclName>"
    return 2
  if opts.entries.isEmpty && opts.autoEntries && !opts.exe then
    return ← emitEmpty opts
  if opts.pluginMode then
    let [entry] := opts.entries
      | IO.eprintln "sinterc: --plugin requires exactly one --entry"; return 2
    let (symbol, entryNm) := parseEntrySpec entry
    unless symbol == mangleLeanSymbol entryNm do
      IO.eprintln "sinterc: --plugin requires the mangled Lean symbol"
      return 2
    match buildLeanDynlibPlugin env entryNm opts.fuel with
    | .error err =>
      IO.eprintln s!"sinterc: plugin compilation failed: {describePlugin err}"
      return 1
    | .ok plugin =>
      let so := plugin.symbolSo
      let dylib := plugin.symbolDylib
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
        unless opts.quiet do IO.println s!"CERTIFIED PLUGIN {soPath} ({so.size} B, x86-64 code {plugin.xcode.size} B, symbol={plugin.symbol}, arity={plugin.arity})"
      if opts.target != some .x86_64 then
        IO.FS.writeBinFile dylibPath dylib
        unless opts.quiet do IO.println s!"CERTIFIED PLUGIN {dylibPath} ({dylib.size} B, arm64 code {plugin.acode.size} B, symbol={plugin.symbol}, arity={plugin.arity})"
      return 0
  else
    let rawEntrySpecs := opts.entries.map parseEntrySpec
    let mut opts := opts
    if opts.leanAbiSo then
      let [(name, entry)] := rawEntrySpecs | return 2
      let some sig := LeanAbi.check env name entry | do
        IO.eprintln "sinterc: unsupported Lean ABI symbol or signature"
        return 2
      opts := {opts with leanSignature := some sig}
    let doctorIO := opts.doctorTop.isSome && rawEntrySpecs.length == 1 &&
      rawEntrySpecs.any (fun (_,n) => (entryAbi env n).any (·.2.isIO))
    if opts.exe || doctorIO then
      let [(_, name)] := rawEntrySpecs | return 2
      let some abi := entryAbi env name | do
        IO.eprintln "sinterc: --exe expects an IO entry with optional List String, or a supported Nat entry"
        return 2
      if let some rule := env.csimpRules.find? (·.srcConst == name) then
        unless entryAbi env rule.targetConst == some abi do
          IO.eprintln "sinterc: csimp target has a different process ABI"
          return 2
      opts := { opts with launch := some abi }
    -- Import slots are local to this executable. Never reuse a cached
    -- erasure or port from a different binding of the same ordinal.
    let table := if opts.allowFfi then ForeignAbi.candidates (ops.bodies ++ env.decls) else []
    let ops := {ops with foreignSlots := ForeignAbi.bindings table}
    if !table.isEmpty then
      opts := {opts with foreignTable := table, units := none, stdlib := none}
    -- The standalone numeric ABI also admits the process launcher.
    -- Only look in the decoded entry cone, never all imports.
    let requestsTrace := fun (decls : List KDecl) => decls.any fun
      | .defn n _ _ _ (some "lean_dbg_trace_if_shared") => n == .mkSimple "dbgTraceIfShared"
      | _ => false
    let traces := opts.mode == "compile-olean" && opts.exe && opts.allowPartial &&
      opts.target == some .x86_64 && !opts.noRuntime &&
      (requestsTrace env.decls || requestsTrace ops.bodies)
    let process := opts.launch.any (·.2.isIO) || !table.isEmpty || traces
    let rt := if opts.noRuntime then #[] else Sinter.Runtime.runtimeFuncs
    let entrySpecs := rawEntrySpecs
    let discover := opts.autoEntries && !opts.exe
    -- Only closed Lean images with the fixed runtime opt in.
    -- IO proves its separate process runtime origin below.
    if opts.mode == "compile-olean" && !opts.sandboxHeap &&
        !opts.noRuntime && !process && !opts.wasm then
      let plan ← DeclCache.begin opts.units
      let result ← compileIndexed env entrySpecs runtimeFuncs opts.fuel opts.allowPartial ops discover plan opts
      let .ok (checked,lowered) := result | return (match result with | .error rc => rc | _ => 1)
      let artifact := checked.val
      have compiled := checked.property
      let some linked := linkRuntime opts runtimeFuncs.size (runtimeRoots opts) artifact.ssa | IO.eprintln "sinterc: failed to link runtime"; return 1
      let p := linked.val
      let some exports := linkedExports p artifact.exports
          | IO.eprintln "sinterc: missing user export after linking"; return 1
      let linkedAt ← phaseTime opts "linkRuntime" lowered
      let out ← optimizeLinked opts p.rtCount p.ir
      let result : PreparedMiddle p.rtCount p.ir := ⟨out.val,prepareReplay out.val,out.property⟩
      let cache := (runtimeRows linked.property result).getD result.cache
      let _ ← phaseTime opts "Regions" linkedAt
      let program : Sinter.Perceus.HeapProgram := ⟨result.ir, by
        rw [result.exact]
        exact Sinter.Perceus.HeapOrigin.indexed compiled linked.property⟩
      return ← emitLinked (.inr program) exports (opts.withSummaries artifact) (some p) artifact.containsPartialDefs save (some cache)
    if opts.trustedHeap && !process then
      let .isTrue hr := (inferInstance : Decidable (opts.noRuntime = false)) | do
        IO.eprintln "sinterc: --trusted-heap requires the runtime"
        return 2
      match compiled : lowerExecutableEntries env entrySpecs rt opts.fuel opts.allowPartial ops with
      | .error err =>
        IO.eprintln s!"sinterc: compilation failed: {describeFailure err}"
        return 1
      | .ok artifact =>
        unless ← enforce opts artifact do return 1
        let some linked := linkRuntime opts runtimeFuncs.size (runtimeRoots opts) artifact.ssa | IO.eprintln "sinterc: failed to link trusted runtime"; return 1
        let p := linked.val
        let some exports := linkedExports p artifact.exports
            | IO.eprintln "sinterc: missing user export after linking"; return 1
        let mod := checkedMiddleEndFrom p.rtCount p.ir
        let origin : Sinter.Perceus.HeapProgram := ⟨mod, .executable
          (env := env) (specs := entrySpecs) (fuel := opts.fuel)
          (allowPartial := opts.allowPartial) (ops := ops) (a := artifact)
          (by simpa only [rt, hr, Bool.false_eq_true, ↓reduceIte] using compiled)
          linked.property⟩
        let rc ← emitNativeModule (.inr origin) exports opts.outDir opts.libStem opts (some p)
        if rc == 0 then
          let tagLine := s!"containsPartialDefs={artifact.containsPartialDefs}"
          unless opts.exe do IO.FS.writeFile s!"{opts.outDir}/lib{opts.libStem}.metadata" (tagLine ++ "\n")
          unless opts.quiet do IO.println tagLine
        return rc

    let start ← IO.monoNanosNow
    -- Validate every reachable kernel rewrite first. Only the eraser
    -- sees operational definitions. Its worklist drives body preparation.
    let allowPartial := opts.allowPartial || process
    let ops := if opts.allowPartial then ops else
      { ops with implementedBy := [], bodies := ops.bodies.filter (fun
        | .defn (.str _ "_unsafe_rec") .. => true
        | _ => false) }
    if process && opts.mode == "compile-olean" && !opts.sandboxHeap then
      let plan ← DeclCache.begin opts.units
      let result ← compileIndexed env entrySpecs processRuntime opts.fuel allowPartial ops discover plan opts true
      let .ok (checked,lowered) := result | return (match result with | .error rc => rc | _ => 1)
      return ← emitProcess checked.val opts lowered (some ⟨.indexed checked.property⟩)
    if opts.units.isSome then
      let plan ← DeclCache.begin opts.units
      let activeRt := if process then processRuntime else rt
      let result ← compileIndexed env entrySpecs activeRt opts.fuel allowPartial ops discover plan opts process
      let .ok (checked,lowered) := result | return (match result with | .error rc => rc | _ => 1)
      if process then return ← emitProcess checked.val opts lowered
      return ← emitLowered opts checked.val rt lowered save
    let validation := match views with
      | some prepared =>
        if opts.fast && opts.allowPartial && !process && !opts.freshRuntime && ops.directives.isEmpty then
          let v := prepared.get
          (verifyAllCsimps env).map fun rules =>
            let methods := v.kernel.methodView v.operations (indexAliases rules)
            let view := { v.executable with
              prepareBody := Dictionary.prepare v.kernel, reduceApp? := Dictionary.reduce? methods }
            (view,v.operations,rules)
        else Bootstrap.compilerInputs env allowPartial true ops
      | none => Bootstrap.compilerInputs env allowPartial (opts.mode == "compile-olean") ops
    let .ok (view, opIndex, csimps) := validation | do
      if let .error err := validation then
        IO.eprintln s!"sinterc: compilation failed: {describeFailure err}"
      return 1
    let ready ← phaseTime opts "index" start
    match eraseEntriesWith view entrySpecs opts.fuel (rt.size > Sinter.Perceus.runtimeTransferIdx.toNat) allowPartial opIndex csimps process discover with
    | .error err =>
      IO.eprintln s!"sinterc: compilation failed: {describeFailure err}"
      return 1
    | .ok (anf, exports, used) =>
      if exports.isEmpty then return ← emitEmpty opts
      let erased ← phaseTime opts "LeanExpr->ANF" ready
      let (opt, exports) := (← optimizeNative opts anf exports).val
      let optimized ← phaseTime opts "Specialize+Unbox" erased
      let active := if opts.profileHeap then flightRuntime process else if process then processRuntime else rt
      let schedule := lowerSchedule (opts.rowJobs opt.funcs.length)
      let artifact := (lowerUnits {} (fun _ => false) opt exports used active opts.fuel process
        opts.wasm opts.profileHeap schedule.val).1
      unless ← enforce opts artifact do return 1
      if opts.fipStats then fipStats artifact.summaries
      let lowered ← phaseTime opts "Perceus+Lower" optimized
      if process then return ← emitProcess artifact opts lowered
      return ← emitLowered opts artifact active lowered save

private def runInspectOlean (path : String) : IO UInt32 := do
  let bytes ← IO.FS.readBinFile path
  match decodeOleanModuleData bytes with
  | .error err =>
    IO.eprintln s!"sinterc: decode failed for {path}: {err.describe}"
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

private structure ResidentJob where
  args : List String
  stamp : String
  inputs : Array ByteArray
  run : IO UInt32

private abbrev JobStore := IO.Ref (List ResidentJob)

private def runJob (catalog : IO.Ref ToolchainOleanCatalog) (args : List String)
    (jobs : Option JobStore := none) (store : Option (IO.Ref DeclCache.Store) := none)
    (quiet := false) (replay : Option Replay.Session := none) (planned : Option CliOpts := none) : IO UInt32 := do
  if let ["emit-continuant", dir] := args then
    Sinter.Splice.Euler.writeKernel dir
    return 0
  let config : Except String CliOpts := match planned with
    | some request => .ok request
    | none => parseArgs args {quiet := jobs.isSome || quiet, replay}
  match config with
  | .error "HELP" =>
    unless jobs.isSome do IO.println usageText
    return 0
  | .error msg =>
    IO.eprintln s!"sinterc: {msg}\n\n{usageText}"
    return 2
  | .ok rawOpts =>
    let opts :=
      if rawOpts.mode == "compile-olean" && rawOpts.entries.isEmpty &&
          !rawOpts.pluginMode then
        { rawOpts with autoEntries := true }
      else
        rawOpts
    if opts.writeStdlib.isSome && (opts.mode != "compile-olean" || !opts.exe || opts.fast ||
        opts.catalog.fastPanic || opts.wasm || opts.noRuntime || opts.freshRuntime ||
        opts.pluginMode || opts.profileHeap || opts.target == some .arm64 || jobs.isSome ||
        opts.catalog.libList.isNone || opts.catalog.enabled == some false) then
      IO.eprintln "sinterc: --write-stdlib-cache requires a verified x86-64 executable with --lib-list"
      return 2
    if opts.catalog.fastPanic && (opts.mode != "compile-olean" || opts.pluginMode || opts.wasm) then
      IO.eprintln "sinterc: --fast-panic requires standalone native compile-olean"
      return 2
    if opts.workers.isSome && (opts.mode != "compile-olean" || opts.wasm) then
      IO.eprintln "sinterc: --jobs requires native compile-olean"
      return 2
    if opts.profile && opts.mode == "compile-olean" && !opts.wasm then
      IO.eprintln s!"PROFILE backend.jobs {opts.workers.getD 1}"
    if (opts.doctorTop.isNone && opts.inspectCode != opts.json) || (opts.inspectCode && (opts.fast || opts.exe || opts.wasm ||
        opts.pluginMode || opts.fipStats || opts.incremental || opts.target.isSome || opts.trustedHeap || jobs.isSome)) then
      IO.eprintln "sinterc: expected standalone doctor or inspect --json with dual native replay"
      return 2
    if !opts.requests.isEmpty && (opts.mode != "compile-olean" || opts.pluginMode) then
      IO.eprintln "sinterc: contracts require standalone compile-olean or inspect"
      return 2
    if opts.wasmLargeMemory && !opts.wasm then
      IO.eprintln "sinterc: --wasm-large-memory requires --wasm output"
      return 2
    if opts.incremental && (jobs.isNone || opts.catalog.libList.isNone || opts.entries.isEmpty ||
        opts.exe || opts.wasm || opts.pluginMode || opts.noRuntime || opts.trustedHeap ||
        opts.freshRuntime || opts.catalog.enabled == some false || !opts.privateInputs.isEmpty) then
      IO.eprintln "sinterc: --incremental requires batch, --lib-list and explicit native library entries"
      return 2
    if opts.catalog.libList.isSome && (opts.mode != "compile-olean") then
      IO.eprintln "sinterc: --lib-list requires ordinary compile-olean"
      return 2
    if (opts.fast || opts.target.isSome) && (opts.wasm || opts.mode == "inspect-olean" ||
        opts.mode == "optimize-wasm") then
      IO.eprintln "sinterc: --target and --fast require native output"
      return 2
    if opts.requireReplay && (!opts.exe || opts.fast) then
      IO.eprintln "sinterc: --verify requires --exe without --fast"
      return 2
    if opts.trustedHeap && opts.sandboxHeap then
      IO.eprintln "sinterc: conflicting heap options"
      return 2
    if opts.fast && (opts.pluginMode || opts.trustedHeap) then
      IO.eprintln "sinterc: --fast is incompatible with --plugin and --trusted-heap"
      return 2
    if opts.fullRuntime && (opts.noRuntime || opts.pluginMode ||
        (opts.mode != "compile-olean" && opts.mode != "compile-machkenv")) then
      IO.eprintln "sinterc: --full-runtime requires Lean compilation with the runtime"
      return 2
    let opts ← if opts.mode == "compile-olean" && !opts.wasm && opts.target.isNone then do
        let .ok host := nativeTarget "host" | IO.eprintln "sinterc: specify --target on this host"; return 2
        pure {opts with target := some host}
      else pure opts
    if !opts.linkLibs.isEmpty && !opts.allowFfi then
      IO.eprintln "sinterc: --link-lib requires --allow-ffi"
      return 2
    if opts.allowFfi && (opts.mode != "compile-olean" || !opts.exe || opts.fast ||
        opts.target != some .x86_64 || opts.writeStdlib.isSome) then
      IO.eprintln "sinterc: --allow-ffi requires checked x86_64 compile-olean --exe"
      return 2
    if opts.leanAbiSo && (opts.mode != "compile-olean" || opts.target != some .x86_64 ||
        opts.entries.length != 1 || opts.exe || opts.wasm || opts.pluginMode || opts.inspectCode ||
        opts.allowPartial || opts.fast || opts.catalog.fastPanic || opts.noRuntime || opts.fullRuntime ||
        !System.Platform.isLinux || !System.Platform.target.startsWith "x86_64") then
      IO.eprintln "sinterc: --lean-abi-so requires checked Linux x86-64 compile-olean with one explicit --entry"
      return 2
    if opts.profileHeap && (opts.mode != "compile-olean" || !opts.exe || opts.target != some .x86_64 ||
        opts.fast || opts.trustedHeap || opts.noRuntime || opts.pluginMode || opts.wasm) then
      IO.eprintln "sinterc: --profile-heap requires checked x86_64 compile-olean --exe with the runtime"
      return 2
    -- The instrumented prefix is distinct from the fixed, pinned heap
    -- prefix. Check its entire SSA and native image without template reuse.
    let opts := if opts.profileHeap then {opts with freshRuntime := true, sandboxHeap := true} else opts
    if opts.exe && opts.target == some .all then
      IO.eprintln "sinterc: --exe requires a single target"
      return 2
    if opts.mode == "optimize-wasm" then
      let [path] := opts.inputs | do
        IO.eprintln "sinterc: optimize-wasm expects one input"
        return 2
      if opts.output.isNone || opts.exe || opts.wasm || opts.pluginMode ||
          opts.allowPartial || opts.noRuntime || opts.trustedHeap || !opts.entries.isEmpty then
        IO.eprintln "sinterc: expected optimize-wasm <in.wasm> -o <out.wasm>"
        return 2
      return ← optimizeWasm opts (← IO.FS.readBinFile path)
    if opts.wasm && (opts.mode != "compile-olean" || opts.exe || opts.pluginMode ||
        opts.trustedHeap || opts.output.isNone) then
      IO.eprintln "sinterc: --wasm requires standalone compile-olean with -o <out.wasm>"
      return 2
    if (opts.exe || opts.wasm) != opts.output.isSome || (opts.exe && (opts.mode != "compile-olean" ||
        opts.pluginMode || opts.noRuntime ||
        (!opts.autoEntries && opts.entries.length != 1))) then
      IO.eprintln "sinterc: --exe -o <path> requires compile-olean with at most one --entry and the runtime"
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
      let mut opts := opts
      let mut targetInput := none
      let roots ← do
        if opts.autoEntries then
          let some path := opts.inputs.getLast? | return 2
          let input ← cursorInput path (opts.privateInputs.contains path) (compileRules := !opts.noCsimp)
          targetInput := some (path,input)
          match Cursor.discover input with
          | .error err =>
            IO.eprintln s!"sinterc: failed to decode target .olean: {err.describe}"
            return 1
          | .ok targetMod =>
            let discovered := discoverModuleEntries targetMod opts.exe
            opts := { opts with entries := discovered.map fun nm => s!"{mangleLeanSymbol nm}={kNameToDotted nm}" }
            pure discovered
        else
          pure (opts.entries.map fun e => (parseEntrySpec e).2)
      let mut snapshots := #[]
      let mut save : Option SaveJob := none
      if opts.incremental then
        let some store := jobs | return 2
        let some manifest := opts.catalog.libList | return 2
        -- Sibling visibility is demand-dependent. Stay on the full
        -- pipeline for projects that use companion files.
        if !(← opts.inputs.anyM hasCompanions) then
          let stamp ← OleanCatalog.stamp manifest
          let bytes ← opts.inputs.toArray.mapM fun (p : String) => IO.FS.readBinFile p
          for job in ← store.get do
            if job.args == args && job.stamp == stamp && job.inputs == bytes then
              let _ ← phaseTime opts "incremental.inputs" start
              return ← job.run
          snapshots := bytes
          save := some fun run => store.modify fun previous =>
            ⟨args,stamp,bytes,run⟩ :: (previous.filter (·.args != args)).take 47
      let policy := { opts.catalog with profile := opts.profile, compileRules := !opts.noCsimp
                                        workers := opts.workers.getD 1 }
      let result ← (compileCone catalog policy
        opts.inputs opts.privateInputs roots snapshots targetInput opts.library opts.early).toBaseIO
      let .ok (cone,tags) := result | do
        if let .error err := result then IO.eprintln s!"sinterc: failed to decode input cone: {err}"
        return 1
      let decoded ← phaseTime opts "decodeOlean" start
      -- An installed bank is read-only. Keep the normal resident
      -- compiler for batch requests, which can also reuse erasure.
      let bankPath := opts.writeStdlib <|> opts.catalog.path.bind fun path => do
        let file := System.FilePath.mk path
        guard (file.fileName == some "sinter-catalog.bin")
        return ((file.parent.getD ".") / "sinter-stdlib.cache").toString
      let stdlib ← if opts.exe && !opts.fast && !opts.catalog.fastPanic && !opts.freshRuntime &&
          !opts.noRuntime && !opts.wasm && !opts.pluginMode && !opts.profileHeap && jobs.isNone &&
          opts.target != some .arm64 && opts.catalog.enabled != some false then do
        match bankPath, cone.units with
        | some path,some lib => do
          let ref ← DeclCache.openStdlib path opts.writeStdlib.isSome opts.profile
          pure (ref.map (·,lib))
        | _,_ => pure none
        else pure none
      let units ← if stdlib.isSome || opts.catalog.fastPanic || opts.noCsimp || opts.freshRuntime || opts.pluginMode || opts.wasm ||
          opts.noRuntime || opts.catalog.enabled == some false then pure none else
        cone.units.mapM fun u => do
          let ref ← match store with
            | some ref => pure ref
            | none => IO.mkRef {}
          pure (ref,u)
      -- Plain batch jobs can share checked project stencils even when
      -- there is no immutable library manifest. Never invent disk units.
      let units := match units,store with
        | none,some ref =>
          if !opts.catalog.fastPanic && !opts.noCsimp && !opts.freshRuntime && !opts.noRuntime && !opts.wasm && !opts.pluginMode &&
              opts.catalog.enabled != some false then some (ref,⟨"",{},none⟩)
          else none
        | _,_ => units
      let sources := if opts.exe && opts.target != some .arm64 then sourceLocations opts.inputs cone else {}
      opts := {opts with units, stdlib, sources}
      -- Compile original bodies. Never install a rule whose witness was
      -- not verified, and keep the ordinary CLI strict by default.
      let merged := if opts.noCsimp then {cone.kenv with csimpRules := []} else cone.kenv
      for (decl,kind) in tags do
        let some c := GlassBox.Contract.parse kind.toString
          | IO.eprintln s!"sinterc: unknown contract {kind}"; return 1
        let target := ((merged.csimpRules.find? (·.srcConst == decl)).map (·.targetConst)).getD decl
        opts := {opts with tags := (target.toString,c) :: opts.tags}
      if opts.pluginMode && !opts.tags.isEmpty then
        IO.eprintln "sinterc: cannot check attributes in the plugin adapter"
        return 1
      let ops := cone.operational
      unless opts.quiet do IO.println s!"DECODED {cone.inputCount} .olean file(s): {cone.indexed} constants -> {merged.decls.length} KDecls, {merged.csimpRules.length} csimps ({cone.decoded} demanded)"
      if opts.profile && !ops.directives.isEmpty then
        if let .ok c := Dictionary.certifiedRules merged ops.directives then
          for root in roots do
            if let some (.defn _ _ _ v _) := merged.findDecl? root then
              let body := (Sinter.Hints.VerifiedRules.peelBody v).2
              for ev in (Sinter.Hints.runPhasedRules c.prg body true).events do
                if ev.miss.isNone then IO.eprintln s!"RULE {ev.rule.name} fired phase={ev.phase.number} in {root}"
      let prepared := if opts.pluginMode then OleanLower.prepare merged else merged
      let _ ← phaseTime opts "conePrune+OleanLower" decoded
      let rc ← runCompileKEnv prepared opts ops (if opts.catalog.fastPanic then none else cone.views) save
      if rc == 0 then
        if let some path := opts.writeStdlib then
          let some (ref,_) := stdlib | IO.eprintln "sinterc: missing toolchain inputs"; return 1
          DeclCache.publishStdlib ref path
      return rc
    | "compile-machkenv" =>
      match opts.inputs with
      | [path] =>
        let bytes ← IO.FS.readBinFile path
        match decodeKEnvBin bytes with
        | .error msg =>
          IO.eprintln s!"sinterc: failed to decode MACHKENV {path}: {msg}"
          return 1
        | .ok env =>
          unless opts.quiet do IO.println s!"DECODED MACHKENV {path}: {env.decls.length} KDecls, {env.csimpRules.length} csimps"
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
        | some mm =>
          let exports := (List.range mm.funcs.size).map fun fi => (mm.funcs[fi]!.name, fi)
          emitNativeModule (.inl mm) exports opts.outDir opts.libStem opts
      | _ =>
        IO.eprintln "sinterc compile-wasm requires exactly one <input.wasm> path"
        return 2
    | _ =>
      IO.eprintln s!"sinterc: missing or unrecognized subcommand\n\n{usageText}"
      return 2

private def moduleJob (link : Bool) (args : List String) (quiet := false)
    (session : Option Sinter.Object.ThinLink.Session := none) :=
  Sinter.Object.ThinLink.cli link args (discoverModuleEntries · false)
    entryAbiOfType parseKName saveExecutable quiet session

private def runBatch (input : IO.FS.Stream) : IO UInt32 := do
  let catalog ← IO.mkRef {}
  let jobs ← IO.mkRef []
  let replay ← Replay.Session.create
  let linker ← Sinter.Object.ThinLink.Session.create
  let store ← IO.mkRef {}
  let stdout ← IO.getStdout
  let mut failed := false
  repeat
    let raw ← input.getLine
    if raw.isEmpty then break
    let start ← IO.monoNanosNow
    let line := raw.trimAscii.toString
    if line.isEmpty then continue
    let rc ← try
      match jobArgs line with
      | .ok ("compile-mod" :: rest) => moduleJob false rest true
      | .ok ("link-mods" :: rest) => moduleJob true rest true (some linker)
      | .ok args@("compile-olean" :: _) => runJob catalog args (some jobs) (some store) (replay := some replay)
      | .ok _ => do
        IO.eprintln "sinterc: batch expects compile-olean, compile-mod or link-mods jobs"
        pure 2
      | .error err => do
        IO.eprintln s!"sinterc: {err}"
        pure 2
    catch err =>
      IO.eprintln s!"sinterc: {err}"
      pure 1
    let elapsed := ((← IO.monoNanosNow) - start) / 1000
    if rc == 0 then stdout.putStrLn s!"OK {elapsed}"
    else
      failed := true
      stdout.putStrLn s!"ERR {rc}"
    stdout.flush
  return if failed then 1 else 0

private def hexLeaf (xs : List UInt8) : String :=
  let digit := fun n : Nat => Char.ofNat (if n < 10 then 48+n else 87+n)
  String.ofList (xs.flatMap fun x => [digit (x.toNat/16),digit (x.toNat%16)])

/-- Keep the host ABI out of the logical environment. The child has no
    authority to choose an answer different from the replayed bytes. -/
private def runDecision (env : KEnv) (goal : KName) : IO Bool := do
  let c ← match checkDecisionCone env goal with
    | .ok c => pure c
    | .error err => throw (IO.userError (describeFailure err))
  let some art := sinterCompileDecide c | throw (IO.userError "unsupported reduction or invalid leaf")
  let some tag := BoolLeaf.execute art.code [] | throw (IO.userError "leaf replay failed")
  unless System.Platform.isLinux do throw (IO.userError "requires Linux x86-64")
  let r ← IO.Process.output {
    cmd := (← IO.appPath).toString
    args := #["--sinter-bool-leaf",hexLeaf art.code]}
  unless r.exitCode == 0 && r.stdout == s!"{tag}\n" && (tag == 1 || tag == 3) do
    throw (IO.userError "isolated result disagrees with the certificate")
  return tag == 3

private def decideCli (args : List String) : IO UInt32 := do
  let inputs := args.takeWhile (!·.startsWith "--")
  let ("--entry" :: name :: tail) := args.drop inputs.length | return 2
  if inputs.isEmpty || name.isEmpty || name.startsWith "--" then return 2
  let expected ← match tail with
    | [] => pure none
    | ["--expected","true"] => pure (some true)
    | ["--expected","false"] => pure (some false)
    | _ => return 2
  try
    let goal := (parseEntrySpec name).2
    let nameOfInput := inputs.headD ""
    let env ← if inputs.length == 1 && nameOfInput.endsWith ".sinterkv" then
        IO.ofExcept (decodeKEnvBin (← IO.FS.readBinFile nameOfInput))
      else do
        -- Even a single file must retain the distinction between opaque
        -- externs and transparent definitions before KEnv assembly.
        pure (← decodeOleanConeLazy (← IO.mkRef {}) {} inputs [] [goal] (logical := true)).kenv
    -- Operational.implementedBy and partial implementations never enter this path.
    let b ← runDecision env goal
    IO.println s!"{name} = {b} (tag {tagBool b})"
    if expected.any (· != b) then
      IO.eprintln "sinterc decide: unexpected result"
      return 1
    return 0
  catch e =>
    IO.eprintln s!"sinterc decide: {e}"
    return 1

-- Only the first frame is independent of a connection's acknowledged
-- declarations. A later delta can reuse its decoded syntax, never the
-- name resolution or result of the same bytes on another connection.
private structure DecodedFrame where
  delta : KEnv
  image : Std.Mutex (Option (ByteArray × Nat × Nat))

private structure Frames where
  entries : Std.HashMap ByteArray DecodedFrame := {}
  size : Nat := 0

private structure DecisionCache where
  frames : Std.Mutex Frames
  store : IO.Ref DeclCache.Store

@[export sinter_new_decision_cache]
private def newDecisionCache : IO (Option DecisionCache) := do
  Jit.LazyStubJit.Native.enableSharing
  return some ⟨← Std.Mutex.new {}, ← IO.mkRef {}⟩

private def decodeFrame (bytes : ByteArray) : IO DecodedFrame := do
  let delta ← IO.ofExcept (decodeKEnvBin bytes)
  return ⟨delta, ← Std.Mutex.new none⟩

private def decisionFrame (bytes : ByteArray) (cache : Option DecisionCache) (trace : Bool) : IO DecodedFrame := do
  let some c := cache | return ← decodeFrame bytes
  if bytes.size > 4194304 then return ← decodeFrame bytes
  c.frames.atomically do
    if let some hit := (← get).entries[bytes]? then
      if trace then IO.eprintln "sinter: daemon decode hit"
      return hit
    let frame ← decodeFrame bytes
    modify fun st =>
      let st := if st.size + bytes.size > 33554432 || st.entries.size >= 256 then {} else st
      ⟨st.entries.insert bytes frame, st.size + bytes.size⟩
    return frame

/-- Only immutable, admitted dependencies persist. The synthetic entry is
    replaced on every request. The host never deserializes executable code. -/
private structure DecisionSession where
  decls : List KDecl
  store : IO.Ref DeclCache.Store
  plan : Dictionary.UnitPlan := {}
  unary : Option (KName × ByteArray × Nat) := none
  library : Option Jit.Decision.Library := none
  demand : Option (Jit.LazyStubJit.Native.DemandSession × Std.HashSet KName) := none
  conversion : Option Jit.OpenDecision.Session := none

private inductive DecisionImage where
  | ssa (bytes : ByteArray) (pc arg : Nat)
  | executed (bit : Nat)
  | equal
  | declined
  | different

/-- Compile an application of a monomorphic Nat predicate as a call to
    its actual entry. Only raw Nat literals fitting Sinter's tagged ABI
    qualify. No dictionary, type index or Decidable instance is discarded. -/
private def unaryDecision? (env : KEnv) (e : KExpr) : Option (KName × Nat) := do
  let .app (.const f []) (.lit (.natVal n)) := e | none
  let some (.defn _ [] (.forallE _ a b) (.lam ..) none) := env.findDecl? f | none
  guard (a == .const (.mkSimple "Nat") [] && b == ConePure.boolTy && n < 2^62)
  return (f,2*n+1)

/-- Use the same indexed LeanExpr pipeline as compile-olean. With no
    operational metadata and partial compilation disabled, the view
    contains only kernel bodies. Keep erasure and RC rows in memory. -/
private def lowerDecision (env : KEnv) (entry : KName) (plan : Dictionary.UnitPlan)
    (trace : Bool) : IO (ExecutableArtifact × Dictionary.UnitPlan) := do
  match hi : Dictionary.compilerInputs env false true {} with
  | .error e => throw (IO.userError (describeFailure e))
  | .ok (view,ops,rules) =>
    match he : eraseRecording plan.begin view [("decision",entry)] 4096
        (runtimeFuncs.size > Sinter.Perceus.runtimeTransferIdx.toNat) false ops rules false false with
    | .error e => throw (IO.userError (describeFailure e))
    | .ok (anf,names,used,record) =>
      if used then throw (IO.userError "partial worker")
      let optimized := Specialize.optimizeEntries anf names
      let (artifact,lower) := lowerUnits plan.lower plan.keep optimized.1 optimized.2 used runtimeFuncs 4096
      have origin := (indexedResult (plan := plan) (rt := runtimeFuncs) hi he).1
      if trace then IO.eprintln s!"sinter: erased_hits={record.hits} rc_hits={lower.rcHits} ssa_hits={lower.ssaHits}"
      return (artifact,{plan with rows := record.produced, origin, lower})

private def decisionImage (session : DecisionSession) (env : KEnv) (goal : KName)
    (body : KExpr) (trace : Bool) (start : Nat) : IO (DecisionSession × ByteArray × Nat × Nat) := do
  let (entryName,arg) := (unaryDecision? env body).getD (goal,0)
  if arg != 0 then
    if let some (f,code,pc) := session.unary then
      if f == entryName then
        if trace then IO.eprintln s!"sinter: cached entry={f}"
        return (session,code,pc,arg)
  let checked ← IO.monoNanosNow
  let (artifact,plan) ← lowerDecision env entryName session.plan trace
  let lowered ← IO.monoNanosNow
  let [(_,idx)] := artifact.exports | throw (IO.userError "missing decision")
  let some slice := linkFastRuntime [] artifact.ssa | throw (IO.userError "runtime link")
  let some entry := slice.relocate? idx | throw (IO.userError "missing entry")
  let (middle,result) ← ResidentMiddle.run (← session.store.get).middle slice.rtCount slice.ir plan.keep
  session.store.modify fun s => {s with middle}
  let mod := result.val
  unless mod.funcs[entry]?.any (·.arity == (if arg == 0 then 0 else 1)) && sameRuntime mod slice do
    throw (IO.userError "invalid decision ABI")
  -- Empty library manifest selects DeclCache's exact SSA lookup. No disk
  -- reads or writes. Every relocation is checked against this call table.
  let job : DeclCache.Job := ⟨session.store,⟨"",{},none⟩,artifact.summaries.toArray,trace,true,1⟩
  let some seed := runtimeCache.x64 slice false | throw (IO.userError "runtime templates")
  let some (code,w) ← DeclCache.x64 job mod false seed | do
    if trace then reportRejected mod
    throw (IO.userError "native emission")
  unless checkNativeModuleX64 mod code w do throw (IO.userError "native replay")
  let some fn := w.funcs[entry]? | throw (IO.userError "entry layout")
  let unary := if arg == 0 then session.unary else some (entryName,code,fn.entryOff)
  if trace then IO.eprintln s!"sinter: check_us={(checked-start)/1000} lower_us={(lowered-checked)/1000} emit_us={((← IO.monoNanosNow)-lowered)/1000} bytes={code.size}"
  return ({session with plan,unary},code,fn.entryOff,arg)

/-- A query can fail after its declarations have been admitted. Retain only
the admitted session, never an image or answer from the failed query. -/
private def tryDecision (admitted : DecisionSession) (trace : Bool)
    (run : IO (DecisionSession × DecisionImage)) : IO (Option (DecisionSession × DecisionImage)) := do
  try
    return some (← run)
  catch e =>
    if trace then IO.eprintln s!"sinter: declined {e}"
    return some (admitted,.declined)

/-- Only a successfully admitted delta can acknowledge a recoverable refusal.
A malformed frame or invalid declaration table invalidates the connection. -/
@[export sinter_compile_decision]
private def compileDecision (cache : Option DecisionCache) (old : Option DecisionSession)
    (bytes : ByteArray) (trace : Bool) :
    IO (Option (DecisionSession × DecisionImage)) := do
  try
    let frame ← decisionFrame bytes cache trace
    let delta := frame.delta
    let root@(.defn goal [] ty body none) :: more := delta.decls | return none
    unless delta.csimpRules.isEmpty do return none
    let pair := goal == .mkSimple "_sinterKernelOpen"
    if old.any (fun s => s.conversion.isSome != pair) then return none
    let compact := goal == .mkSimple "_sinterKernelGraph"
    unless pair || compact || goal == .mkSimple "_sinterKernelGoal" do return none
    let prev ← match old with
      | some s => pure s
      | none => do
        let store ← match cache with
          | some c => pure c.store
          | none => IO.mkRef {}
        pure ({decls := [], store} : DecisionSession)
    if pair then
      -- The envelope carries lhs and rhs in its two expression slots.
      let session ← IO.ofExcept (Jit.OpenDecision.extend (prev.conversion.getD {}) more ty body)
      let result := Jit.OpenDecision.compareValues session.env 1024 ty body
      if trace then IO.eprintln s!"sinter: open readback={result == some true} delta={more.length}"
      let image : DecisionImage := match result with
        | some true => .equal
        | some false => .different
        | none => .declined
      return some ({prev with conversion := some session}, image)
    unless (root matches .defn _ [] (.const (.str .anonymous "Bool") []) _ none) do return none
    let decls := more ++ prev.decls
    -- Only typed sessions have the field and binder layouts needed by
    -- SSA. Keep compact deltas on their original declaration table.
    -- Closed array expressions can have small declaration tables even
    -- when their audited source closures are large. Keep them on the
    -- same per-procedure path. Unary Nat entries use the argument cache.
    let arrays := decls.any fun
      | .indBlock ts _ _ => ts.any (·.name == .mkSimple "Array")
      | _ => false
    let lazySSA := decls.length > 384 || (arrays && (unaryDecision? ⟨decls,[]⟩ body).isNone)
    if compact || prev.library.isSome || DecisionGraph.useGraph more body then
      -- Keep the hot graph local. Sharing its terms forces atomic reference
      -- counting throughout reduction. Native stencils are shared downstream.
      let (library,entry) ← IO.ofExcept (Jit.Decision.extend (prev.library.getD {}) decls body)
      let admitted : DecisionSession := {decls := [], store := prev.store, library := some library}
      return ← tryDecision admitted trace do
        let bit ← Jit.Decision.run library entry trace
        return (admitted,.executed bit.toNat)
    let start ← IO.monoNanosNow
    let env : KEnv := ⟨root :: decls,[]⟩
    -- Only reuse a child on this connection with an unchanged declaration
    -- table. Every referenced name must already have passed the complete
    -- purity walk, including its type, recursor rules and transitive cone.
    -- The previous synthetic root is never an admitted dependency.
    if more.isEmpty then
      if let some (child,seen) := prev.demand then
        if CicErasureSim.wellScoped [] 0 body && (ConePure.refs body).all seen.contains then
          let admitted : DecisionSession := {decls, store := prev.store}
          return ← tryDecision admitted trace do
            let tag ← child.invoke trace (some (goal,body))
            return (prev,.executed (tag >>> 1).toNat)
    let cone ← IO.ofExcept ((checkConePure env goal).mapError describeFailure)
    -- Standalone scheduler and mutable-memory intrinsics are ineligible.
    if cone.visited.any DecisionGraph.forbidden then return none
    if lazySSA then
      let admitted : DecisionSession := {decls,store := prev.store}
      return ← tryDecision admitted trace do
        let checked ← IO.monoNanosNow
        let p ← IO.ofExcept (Jit.LazyStubJit.Program.ofKEnvLazy env goal 4096)
        if trace then
          IO.eprintln s!"sinter: demand decls={decls.length} initial={p.size} check_us={(checked-start)/1000} prepare_us={((← IO.monoNanosNow)-checked)/1000}"
        let child ← Jit.LazyStubJit.Native.startDemand p
        let tag ← child.invoke trace
        let seen := (Std.HashSet.ofList cone.visited).erase goal
        return ({admitted with demand := some (child,seen)},.executed (tag >>> 1).toNat)
    let mut session := prev
    unless more.isEmpty do
      -- New names may affect optional lookups. Invalidate source caches,
      -- retaining only stencils checked by full SSA equality.
      let symbols := (decls.flatMap CicErasureSim.declaredNames).foldl
        (fun (st : InternTable) n => (st.intern n).2) {}
      session := {decls, store := prev.store, plan := {symbols,keep := fun _ => true}}
    let emit := do
      let (next,code,pc,arg) ← decisionImage session env goal body trace start
      return (next, DecisionImage.ssa code pc arg)
    return ← tryDecision session trace do
      if old.isSome || cache.isNone then return ← emit
      -- Concurrent first requests share the checked text, never an
      -- execution result. Each invocation gets fresh arenas in the host.
      frame.image.atomically do
        if let some (code,pc,arg) ← get then
          if trace then IO.eprintln "sinter: daemon image hit"
          return (session,.ssa code pc arg)
        let result ← emit
        if let .ssa code pc arg := result.2 then
          if code.size <= 262144 then set (some (code,pc,arg))
        return result
  catch e =>
    if trace then IO.eprintln s!"sinter: declined {e}"
    return none

private def profileRun (args : List String) : IO UInt32 := do
  let flags := args.takeWhile (· != "--")
  let targetArgs := args.drop (flags.length + 1)
  if flags.contains "--help" || flags.contains "-h" then
    IO.println usageText
    return 0
  unless System.Platform.isLinux && (System.Platform.target.isEmpty || System.Platform.target.startsWith "x86_64") do
    IO.eprintln "sinterc: profile-run requires Linux x86-64"
    return 2
  if flags.any (["--profile","--fip-stats","-o","--machkenv","--wasm","--target"].contains ·) then
    IO.eprintln "sinterc: expected profile-run <inputs...> [--entry <Decl>] [--json] -- [args...]"
    return 2
  IO.FS.withTempDir fun dir => do
    let exe := dir / "program"
    let cmd := ["compile-olean","--exe","--profile-heap","-o",exe.toString] ++ flags.filter (· != "--json")
    let rc ← runJob (← IO.mkRef {}) cmd (quiet := true)
    if rc != 0 then return rc
    FlightRecorder.run exe targetArgs (flags.contains "--json")

def runCli (args : List String) : IO UInt32 := do
  match args with
  | ["cone-xray", "--help"] | ["cone-xray", "-h"] => IO.println usageText; return 0
  | "cone-xray" :: rest =>
    ConeXray.cli rest (discoverModuleEntries · false)
      (fun env n => (entryAbi env n).any (·.2.isIO))
  | "compile-mod" :: rest => moduleJob false rest
  | "link-mods" :: rest => moduleJob true rest
  | "profile-run" :: rest => profileRun rest
  | "decide" :: rest => decideCli rest
  -- Linux host entry points are in host/sinter_worker.c.
  | ["decide-worker"] | ["decide-pair-worker"] | "decide-daemon" :: _ => return 2
  | "lift" :: rest => Sinter.Lift.run rest
  | "decompile" :: rest => Sinter.Lift.run rest true
  | ["specialize-dsl", "--help"] => do IO.println usageText; return 0
  | "specialize-dsl" :: guest :: rest => specializeDsl guest rest
  | "daemon" :: rest => Sinter.Daemon.run rest
  | ["batch", "--stdin"] => runBatch (← IO.getStdin)
  | ["batch", path] =>
    IO.FS.withFile path .read fun h => runBatch (IO.FS.Stream.ofHandle h)
  | "batch" :: _ =>
    IO.eprintln "usage: sinterc batch <jobs-file>|--stdin"
    return 2
  | _ => runJob (← IO.mkRef {}) args

/-- Execute the verified fresh path. The streams are scoped to the calling
    thread and returned separately for the planner's ordinary diagnostics. -/
def runNativeJob (early : Option PublicPrefix) : NativeRunner := fun job => do
  if job.jobs == 0 then throw (IO.userError "expected positive job count")
  let opts : CliOpts := {
    mode := "compile-olean", inputs := job.files.toList
    catalog := {enabled := some false}, library := some job.library
    entries := [job.entry], exe := true, requireReplay := true
    output := some job.output.toString, workers := some (min 64 job.jobs)
    allowPartial := job.allowPartial, profile := job.profile, early
    allowFfi := job.allowFfi, linkLibs := job.linkLibs }
  let err ← IO.mkRef ({} : IO.FS.Stream.Buffer)
  let (stdout,exitCode) ← IO.withStderr (IO.FS.Stream.ofBuffer err) <|
    IO.FS.withIsolatedStreams (runJob (← IO.mkRef {}) [] (planned := some opts)) false
  return {stdout,exitCode,stderr := String.fromUTF8! (← err.get).data}

end Sinter.Cli
