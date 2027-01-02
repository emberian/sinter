/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lake
open System (FilePath)
open Lake DSL

/-- `lake -R -Klto build libleansvm_jit` (Linux) optimizes across the generated C and the byte
    primitives of `ffi/trjitt_ffi.c`, which every pass calls per slot. The library compiles
    programs faster and emits the same bytes. Off by default: it rebuilds every object.
    Lake reads `-K` only when it reconfigures, hence `-R`. A later `lake -R build` turns it off. -/
def ltoArgs : Array String :=
  if (get_config? lto).isSome then #["-flto=thin"] else #[]

package «sinter» where
  version := v!"0.1.0"
  -- `ffi/trjitt_inline.h` goes in front of every generated C file. The path is not part of the trace. The number is: raise it with the header.
  moreLeancArgs := #["-O3", "-DNDEBUG", "-DTRJITT_INLINE_H_VERSION=1"] ++ ltoArgs
  weakLeancArgs := #["-include", (__dir__ / "ffi" / "trjitt_inline.h").toString]
  leanOptions := #[
    ⟨`linter.unusedSimpArgs, false⟩,
    ⟨`linter.unusedVariables, false⟩
  ]

lean_lib «Tactics» where
lean_lib «Specs» where
lean_lib «Arm» where
lean_lib «ZellicX86» where
lean_lib «Sinter» where
lean_lib «SinterTools» where
  roots := #[`tools.SinterTerminal, `tools.ObservationImports, `tools.NativeHost]

/-- In-process Lean IR compiler. Resolve Lean symbols from the running executable
    so a statically relinked Lean does not load a second runtime. -/
target libsinter_meta_jit pkg : Dynlib := do
  unless System.Platform.isLinux && System.Platform.target.startsWith "x86_64" do
    error "libsinter_meta_jit requires Linux x86-64"
  let some mod := pkg.findModule? `Sinter.Jit.MetaAbiBridge
    | error "missing Sinter.Jit.MetaAbiBridge"
  let src ← inputTextFile (pkg.dir / "host" / "sinter_meta_jit.c")
  let exports := pkg.dir / "host" / "sinter_meta_jit.map"
  let symbols ← inputTextFile exports
  let host ← buildO (pkg.buildDir / "c" / "sinter_meta_jit.o") src
    #["-I", (← getLeanIncludeDir).toString]
    #["-std=c11", "-fPIC", "-O2", "-Wall", "-Wextra", "-DNDEBUG"] "cc" getLeanTrace
  let deps ← mod.transImports.fetch
  symbols.bindM fun _ =>
    deps.bindM fun trans => do
      let localMods := trans.filter (fun m => m.pkg.keyName == pkg.keyName) |>.push mod
      let objs ← localMods.mapM (fun m => m.oExport.fetch)
      buildSharedLib "sinter_meta_jit" (pkg.sharedLibDir / "libsinter_meta_jit.so")
        (objs.push host) #[] #["-Wl,--version-script=" ++ exports.toString] #[] "cc" (plugin := true)

/-- The Linux host driver can serve static usage before starting the Lean runtime.
    This object is linked only into the host compiler. -/
target sinter_usage.o pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "host" / "sinter_usage.c")
  let usage ← inputTextFile (pkg.dir / "Sinter" / "CliUsage.txt")
  let deps := src.zipWith (fun path _ => path) usage
  let sysroot ← getLeanSysroot
  buildO (pkg.buildDir / "c" / "sinter_usage.o") deps #["-isystem", (sysroot / "include" / "clang").toString]
    #["--sysroot=/", "-std=c23", "-O2", "-fPIC"] (sysroot / "bin" / "clang") getLeanTrace

target sinter_leaf.o pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "host" / "sinter_leaf.c")
  buildO (pkg.buildDir / "c" / "sinter_leaf.o") src #[] #["-O2", "-fPIC", "-Wall", "-Wextra"] "cc" getLeanTrace

target sinter_worker.o pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "host" / "sinter_worker.c")
  let inc := (← getLeanSysroot) / "include"
  buildO (pkg.buildDir / "c" / "sinter_worker.o") src #["-I", inc.toString] #["-O2", "-fPIC", "-Wall", "-Wextra"] "cc" getLeanTrace

target sinter_live.o pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "host" / "sinter_live.c")
  buildO (pkg.buildDir / "c" / "sinter_live.o") src #[] #["-O2", "-fPIC", "-Wall", "-Wextra"] "cc" getLeanTrace

/-- The ABI helper travels with the compiler. Only generated plugins link it. -/
target sinter_lean_abi.o pkg : FilePath := do
  let src ← inputTextFile (pkg.dir / "host" / "sinter_lean_abi.c")
  buildO (pkg.binDir / "sinter_lean_abi.o") src #["-I", (← getLeanIncludeDir).toString]
    #["-O3", "-DNDEBUG", "-fvisibility=hidden", "-fPIC", "-Wall", "-Wextra"] "cc" getLeanTrace

@[default_target]
lean_exe «sinterc» where
  needs := if System.Platform.isLinux then #[sinter_lean_abi.o] else #[]
  root := `Sinter.CliMain
  moreLinkObjs := if System.Platform.isLinux then #[sinter_usage.o, sinter_leaf.o, sinter_worker.o, sinter_live.o] else #[]
  moreLinkArgs := if System.Platform.isLinux then #["-Wl,--wrap=main"] else #[]

/-- Keep the Lean IR reader and its compiler dependencies out of sinterc. -/
lean_exe «sinter-ir-plugin» where
  root := `Sinter.IrPlugin
  -- The installed plugin uses the toolchain's Lean. Keep the build tree
  -- executable independently runnable against its original sysroot.
  moreLinkArgs := if System.Platform.isLinux then
    let libDir : String := run_io return ((← Lean.findSysroot) / "lib" / "lean").toString
    #["-Wl,-rpath,$ORIGIN/../../lib/lean:" ++ libDir, "-lleanshared"]
  else #[]

lean_exe «sinter-emit-tables» where
  root := `tests.decision_tree

-- The native planner hosts include the verified backend. Resolve Lean
-- itself from the matching toolchain, both in the checkout and installed.
private def hostLeanArgs : Array String :=
  if System.Platform.isLinux then
    let libDir : String := run_io return ((← Lean.findSysroot) / "lib" / "lean").toString
    #["-Wl,-rpath,$ORIGIN/../../lib:$ORIGIN/../../lib/lean:" ++ libDir,
      "-lInit_shared","-lleanshared_3","-lleanshared_2","-lleanshared_1","-lleanshared"]
  else #[]

target sinter_session pkg : FilePath := do
  let some mod := pkg.findModule? `Sinter.Elab.ObservationSession
    | error "missing observation session"
  mod.olean.fetch

lean_exe «sinter-optimize» where
  root := `tools.SinterOptimize
  moreLinkArgs := hostLeanArgs
  supportInterpreter := true

lean_exe «sinter-build» where
  root := `tools.SinterBuild
  moreLinkArgs := hostLeanArgs
  supportInterpreter := true

lean_exe «sinter-observe» where
  root := `tools.ObservationSession
  needs := #[sinter_session]
  supportInterpreter := true

lean_exe «sinter-self-check» where
  root := `tests.SelfCompilerCheck

/-- Share a single compiler across the package facet's incremental jobs.
    The mutex covers one request and reply, including the first spawn. -/
structure SinterWorker where
  input : IO.FS.Handle
  output : IO.FS.Handle
  wait : IO UInt32

abbrev SinterPool := Std.Mutex (Option SinterWorker)

def sinterRequest (worker : Option SinterPool) (bin : FilePath) (args : Array String) :
    JobM Unit := do
  let some pool := worker | proc { cmd := bin.toString, args }
  let run : IO Unit := pool.atomically do
    let child ← match ← get with
      | some child => pure child
      | none => do
        let proc ← IO.Process.spawn {
          cmd := bin.toString, args := #["batch", "--stdin"], stdin := .piped, stdout := .piped }
        let (input, proc) ← proc.takeStdin
        let child : SinterWorker := ⟨input,proc.stdout,proc.wait⟩
        set (some child)
        pure child
    child.input.putStrLn (Lean.toJson args).compress
    child.input.flush
    let reply ← child.output.getLine
    unless reply.startsWith "OK " do
      throw (IO.userError s!"sinterc batch failed for {args}: {reply}")
  run

def finishSinterWorker (pool : SinterPool) : IO Unit := do
  let wait ← pool.atomically do
    let worker ← get
    set (none : Option SinterWorker)
    return worker.map (·.wait)
  if let some done := wait then
    unless (← done) == 0 do throw (IO.userError "sinterc batch failed")

/-- Compile a Lean `Module` (and its transitive `.olean` cone) directly through `sinterc`
    into certified zero-C native code (either a standalone executable when `exePath?` is set,
    or `lib<Mod>.so` + `lib<Mod>.dylib` in the package's shared library directory). -/
def buildSinterModuleJob (mod : Module) (exePath? : Option FilePath := none)
    (worker : Option SinterPool := none) : FetchM (Job FilePath) := do
  let some sintercExe ← findLeanExe? `sinterc
    | error "sinter: missing `sinterc` executable target in workspace"
  let sintercJob ← sintercExe.exe.fetch
  let oleanJob ← mod.olean.fetch
  let transImports ← (← mod.transImports.fetch).await
  let impJobs ← transImports.mapM (·.olean.fetch)
  let impArrayJob := Job.collectArray impJobs "sinter import oleans"
  sintercJob.bindM fun sintercBin =>
  impArrayJob.bindM fun impOleans =>
  oleanJob.mapM fun modOlean => do
    addPlatformTrace
    let leanLibDir ← getLeanLibDir
    let prelude := leanLibDir / "Init" / "Prelude.olean"
    let mut oleans : Array String := #[]
    if ← prelude.pathExists then
      oleans := oleans.push prelude.toString
    for p in impOleans do
      let s := p.toString
      unless oleans.contains s do oleans := oleans.push s
    unless oleans.contains modOlean.toString do
      oleans := oleans.push modOlean.toString
    match exePath? with
    | some outExe =>
      -- Executable discovery is handled by sinterc in the final module.
      -- Propagate a failed compilation so Lake never reports a stale binary.
      buildFileUnlessUpToDate' outExe do
        if let some dir := outExe.parent then IO.FS.createDirAll dir
        sinterRequest worker sintercBin (#["compile-olean"] ++ oleans ++ #["--exe", "-o", outExe.toString])
      return outExe
    | none =>
      let stem := mod.name.toStringWithSep "_" (escape := false)
      let outDir := mod.pkg.sharedLibDir
      let outLib := outDir / nameToSharedLib stem
      buildFileUnlessUpToDate' outLib do
        IO.FS.createDirAll outDir
        sinterRequest worker sintercBin (#["compile-olean"] ++ oleans ++
          #["--allow-partial", "--out-dir", outDir.toString, "--name", stem])
      return outLib

/-- Drop-in module facet (`lake build MyMod:sinter`): compiles `MyMod.olean` directly to
    certified zero-C `.so` / `.dylib` libraries via `sinterc`. -/
module_facet sinter (mod : Module) : FilePath :=
  buildSinterModuleJob mod none

/-- Drop-in library facet (`defaultFacets = ["leanArts", "sinter"]` in `lakefile.toml` or
    `defaultFacets := #[LeanLib.leanArtsFacet, `sinter]` in `lakefile.lean`): makes plain
    `lake build` compile the library's modules through Sinter by default. -/
library_facet sinter (lib : LeanLib) : Array FilePath := do
  let mods ← (← lib.modules.fetch).await
  let jobs ← mods.mapM (fun m => fetch <| m.facet `sinter)
  return Job.collectArray jobs s!"{lib.name}:sinter"

/-- Drop-in package facet (`lake build :sinter`, or attach as a `@[default_target]`):
    compiles every `lean_lib` and `lean_exe` in the downstream package through Sinter. -/
package_facet sinter (pkg : Package) : Array FilePath := do
  let pool : SinterPool ← Std.Mutex.new none
  let mut jobs : Array (Job FilePath) := #[]
  for lib in pkg.leanLibs do
    let mods ← (← lib.modules.fetch).await
    for m in mods do
      jobs := jobs.push (← buildSinterModuleJob m none (some pool))
  for exe in pkg.leanExes do
    unless pkg.baseName == `sinter do
      if System.Platform.isLinux && System.Platform.target.startsWith "x86_64" then
        jobs := jobs.push (← buildSinterModuleJob exe.root (some exe.file) (some pool))
      else
        jobs := jobs.push (← buildSinterModuleJob exe.root none (some pool))
  (Job.collectArray jobs s!"{pkg.baseName}:sinter").mapM fun files => do
    finishSinterWorker pool
    return files

@[default_target]
lean_exe «sinter-check-env» where
  root := `Sinter.EnvAudit
  supportInterpreter := true

lean_lib «Inputs» where
  srcDir := "tests/upfront"

lean_exe «sinter-emit-sbpf» where
  root := `Sinter.Bootstrap.EmitSbpf

lean_exe «sinter-emit-wasm» where
  root := `Sinter.Bootstrap.EmitWasm

lean_exe «sinter-emit-vat» where
  root := `Sinter.Bootstrap.EmitVat

lean_exe «sinter-atomic-native» where
  root := `tests.AtomicNative

lean_exe «sinter-atomic-frontend» where
  root := `tests.AtomicFrontend

@[default_target]
lean_exe «trjitt» where
  root := `Trjitt.Cli

lean_exe «trjitt-decompile» where
  root := `Trjitt.Decompile.Trace

lean_exe «trjitt-compile» where
  root := `Trjitt.Compile.Emit

lean_exe «trjitt-check-env» where
  root := `Trjitt.EnvAudit
  supportInterpreter := true

lean_exe «trjitt-emit-direct-rdna2» where
  root := `Trjitt.Gpu.EmitDirectRdna2

lean_exe «trjitt-slot-spec» where
  root := `Trjitt.SlotSpecMain

/-- Writes and checks the C headers of the kernels. -/
lean_exe «trjitt-kernel-c» where
  root := `Trjitt.KernelCMain

lean_exe «trjitt-simd8-image» where
  root := `Trjitt.Simd8Image

lean_exe «trjitt-analyze» where
  root := `Trjitt.Analysis.Cli

/-- ARM64 check of v1/v2 stack accesses in the LNSym model. -/
lean_exe «trjitt-frame-escape» where
  srcDir := "tests"
  root := `FrameEscape

target trjitt_ffi.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "trjitt_ffi.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "trjitt_ffi.c"
  let leafJob ← inputTextFile <| pkg.dir / "ffi" / "fast_mem.h"
  let srcJob := srcJob.zipWith (fun s _ => s) leafJob
  let hdrJob ← inputTextFile <| pkg.dir / "include" / "lean_svm_jit.h"
  let hostHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_host.h"
  let wxHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_wx_internal.h"
  let depJob := ((srcJob.zipWith (fun s _ => s) hdrJob).zipWith (fun s _ => s) hostHdrJob).zipWith (fun s _ => s) wxHdrJob
  let weakArgs := #[
    "-I", (pkg.dir / "include").toString,
    "-I", (← getLeanIncludeDir).toString,
    "-O3", "-DNDEBUG", "-fomit-frame-pointer", "-Wall", "-Wextra"
  ]
  if ltoArgs.isEmpty then
    buildO oFile depJob weakArgs #["-fPIC"] "cc" getLeanTrace
  else
    -- The bitcode must come from the compiler whose linker reads it. The toolchain's clang
    -- ships its own freestanding headers but not the system's.
    let clang := (← getLeanSysroot) / "bin" / "clang"
    let sysArgs := #["--sysroot=/", "-isystem", ((← getLeanIncludeDir) / "clang").toString,
      "-isystem", "/usr/include", "-isystem", "/usr/include/x86_64-linux-gnu"]
    buildO oFile depJob (weakArgs ++ sysArgs) (#["-fPIC"] ++ ltoArgs) clang getLeanTrace

-- Trjitt.ElfReloc needs the native byte-array allocator. An extern_lib
-- attaches the archive to every executable in this package and its
-- dependents, ruling out the Sinter worker even for pure Lean modules.
-- Scope the object to the library whose imports actually require it.
lean_lib «Trjitt» where
  moreLinkObjs := #[trjitt_ffi.o]

target libtrjitt_ffi pkg : FilePath := do
  let ffiO ← trjitt_ffi.o.fetch
  let name := nameToStaticLib "trjitt_ffi"
  buildStaticLib (pkg.staticLibDir / name) #[ffiO]

target lean_svm_jit_cabi.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "lean_svm_jit_cabi.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "lean_svm_jit_cabi.c"
  let hdrJob ← inputTextFile <| pkg.dir / "include" / "lean_svm_jit.h"
  let hostHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_host.h"
  let wxHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_wx_internal.h"
  let depJob := ((srcJob.zipWith (fun s _ => s) hdrJob).zipWith (fun s _ => s) hostHdrJob).zipWith (fun s _ => s) wxHdrJob
  let cacheHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_cache_internal.h"
  let depJob := depJob.zipWith (fun s _ => s) cacheHdrJob
  let stackHdrJob ← inputTextFile <| pkg.dir / "ffi" / "own_stack.h"
  let depJob := depJob.zipWith (fun s _ => s) stackHdrJob
  let depJob := depJob.zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "ffi" / "region_mem.h")
  let depJob := depJob.zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "ffi" / "kind_run.h")
  let depJob := depJob.zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "ffi" / "kind_live.h")
  let depJob := depJob.zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "ffi" / "kind_behind.h")
  let depJob := depJob.zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "include" / "trjitt_kind_behind.h")
  let depJob := depJob.zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "include" / "trjitt_kind.h")
  let depJob := depJob.zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "include" / "trjitt_token.h")
  let weakArgs := #[
    "-I", (pkg.dir / "include").toString,
    "-I", (← getLeanIncludeDir).toString,
    "-O3", "-DNDEBUG", "-fomit-frame-pointer", "-Wall", "-Wextra"
  ]
  buildO oFile depJob weakArgs #["-fPIC"] "cc" getLeanTrace

/-- Which blocks of a program run, and the order to lay them out in. -/
target block_profile.o pkg : FilePath := do
  let depJob := (← inputTextFile <| pkg.dir / "ffi" / "block_profile.c").zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "include" / "trjitt_host.h")
  buildO (pkg.buildDir / "c" / "block_profile.o") depJob #["-O3", "-DNDEBUG", "-fomit-frame-pointer", "-Wall", "-Wextra"] #["-fPIC"] "cc" getLeanTrace

target trjitt_simd_batch.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "trjitt_simd_batch.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "trjitt_simd_batch.c"
  let intHdrJob ← inputTextFile <| pkg.dir / "ffi" / "trjitt_simd_batch.h"
  let pubHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_simd_batch.h"
  let hostHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_host.h"
  let depJob := ((srcJob.zipWith (fun s _ => s) intHdrJob).zipWith (fun s _ => s) pubHdrJob).zipWith (fun s _ => s) hostHdrJob
  let depJob := depJob.zipWith (fun s _ => s) (← inputTextFile <| pkg.dir / "ffi" / "trjitt_simd8.h")
  let weakArgs := #[
    "-I", (pkg.dir / "include").toString,
    "-O3", "-DNDEBUG", "-fomit-frame-pointer", "-Wall", "-Wextra"
  ]
  buildO oFile depJob weakArgs #["-fPIC"] "cc" getLeanTrace

target trjitt_simd8.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "trjitt_simd8.o"
  let srcJob ← inputTextFile <| pkg.dir / "ffi" / "trjitt_simd8.c"
  let intHdrJob ← inputTextFile <| pkg.dir / "ffi" / "trjitt_simd8.h"
  let batchHdrJob ← inputTextFile <| pkg.dir / "ffi" / "trjitt_simd_batch.h"
  let hostHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_host.h"
  let wxHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_wx_internal.h"
  let depJob := (((srcJob.zipWith (fun s _ => s) intHdrJob).zipWith (fun s _ => s) batchHdrJob).zipWith (fun s _ => s) hostHdrJob).zipWith (fun s _ => s) wxHdrJob
  let weakArgs := #[
    "-I", (pkg.dir / "include").toString,
    "-I", (← getLeanIncludeDir).toString,
    "-O3", "-DNDEBUG", "-fomit-frame-pointer", "-Wall", "-Wextra"
  ]
  buildO oFile depJob weakArgs #["-fPIC"] "cc" getLeanTrace

target trjitt_sim_engine.o pkg : FilePath := do
  let oFile := pkg.buildDir / "c" / "trjitt_sim_engine.o"
  let srcJob ← inputTextFile <| pkg.dir / "sim" / "trjitt_sim_engine.c"
  let cryHdrJob ← inputTextFile <| pkg.dir / "sim" / "trjitt_sim_crypto.h"
  let gpuHdrJob ← inputTextFile <| pkg.dir / "sim" / "trjitt_sim_gpu.h"
  let gpuApiJob ← inputTextFile <| pkg.dir / "gpu" / "aco_jit" / "trjitt_gpu_quote.h"
  let srcJob := (srcJob.zipWith (fun s _ => s) gpuHdrJob).zipWith (fun s _ => s) gpuApiJob
  let pubHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_sim_engine.h"
  let simdHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_simd_batch.h"
  let hostHdrJob ← inputTextFile <| pkg.dir / "include" / "trjitt_host.h"
  let depJob := (((srcJob.zipWith (fun s _ => s) cryHdrJob).zipWith (fun s _ => s) pubHdrJob).zipWith (fun s _ => s) simdHdrJob).zipWith (fun s _ => s) hostHdrJob
  let weakArgs := #[
    "-I", (pkg.dir / "include").toString,
    "-O3", "-DNDEBUG", "-fomit-frame-pointer", "-Wall", "-Wextra"
  ]
  buildO oFile depJob weakArgs #["-fPIC"] "cc" getLeanTrace

/-- Split execution of contended batches (`sim/pool_fission.h`), one object per source file. -/
def poolFissionO (pkg : Package) (stem : String) : FetchM (Job FilePath) := do
  let oFile := pkg.buildDir / "c" / (stem ++ ".o")
  let mut depJob ← inputTextFile <| pkg.dir / "sim" / (stem ++ ".c")
  for hdr in #[pkg.dir / "sim" / "pool_fission.h", pkg.dir / "sim" / "pool_fission_internal.h", pkg.dir / "sim" / "pool_fission_asm.h",
               pkg.dir / "sim" / "pool_fission_clmm.h", pkg.dir / "sim" / "pool_fission_clmm_batch.h",
               pkg.dir / "include" / "lean_svm_jit.h",
               pkg.dir / "include" / "trjitt_early.h",
               pkg.dir / "include" / "trjitt_sim_engine.h", pkg.dir / "include" / "trjitt_simd_batch.h",
               pkg.dir / "include" / "trjitt_host.h", pkg.dir / "ffi" / "trjitt_simd_batch.h"] do
    depJob := depJob.zipWith (fun s _ => s) (← inputTextFile hdr)
  let weakArgs := #[
    "-I", (pkg.dir / "include").toString, "-I", (pkg.dir / "sim").toString,
    "-std=gnu17", "-O3", "-DNDEBUG", "-fomit-frame-pointer", "-Wall", "-Wextra"
  ]
  buildO oFile depJob weakArgs #["-fPIC"] "cc" getLeanTrace

target pool_fission.o pkg : FilePath := poolFissionO pkg "pool_fission"
target pool_fission_slice.o pkg : FilePath := poolFissionO pkg "pool_fission_slice"
target pool_fission_jit.o pkg : FilePath := poolFissionO pkg "pool_fission_jit"
target pool_fission_exact.o pkg : FilePath := poolFissionO pkg "pool_fission_exact"
target pool_fission_pda.o pkg : FilePath := poolFissionO pkg "pool_fission_pda"
target pool_fission_cert.o pkg : FilePath := poolFissionO pkg "pool_fission_cert"
target pool_fission_memo.o pkg : FilePath := poolFissionO pkg "pool_fission_memo"
target pool_fission_proved.o pkg : FilePath := poolFissionO pkg "pool_fission_proved"
target pool_fission_take.o pkg : FilePath := poolFissionO pkg "pool_fission_take"
target pool_fission_slotspec_tree.o pkg : FilePath := poolFissionO pkg "pool_fission_slotspec_tree"
target pool_fission_clmm.o pkg : FilePath := poolFissionO pkg "pool_fission_clmm"
target pool_fission_clmm_batch.o pkg : FilePath := poolFissionO pkg "pool_fission_clmm_batch"

/-- Drop-in `include/lean_svm_jit.h` C ABI shared library (`libleansvm_jit.{dylib,so}`)
    exporting all 10 verified `lean_svm_jit_*` and `litesvm_*` entrypoints. -/
target libleansvm_jit pkg : Dynlib := do
  let some mod := pkg.findModule? `Trjitt.CAbiExports
    | error "missing module Trjitt.CAbiExports"
  let ffiO ← trjitt_ffi.o.fetch
  let cabiO ← lean_svm_jit_cabi.o.fetch
  let profileO ← block_profile.o.fetch
  let simdOs ←
    if ← (pkg.dir / "ffi" / "trjitt_simd_batch.c").pathExists then
      pure #[← trjitt_simd_batch.o.fetch, ← trjitt_simd8.o.fetch]
    else
      pure #[]
  let simEngineOs ←
    if ← (pkg.dir / "sim" / "trjitt_sim_engine.c").pathExists then
      pure #[← trjitt_sim_engine.o.fetch, ← pool_fission.o.fetch, ← pool_fission_slice.o.fetch,
             ← pool_fission_jit.o.fetch, ← pool_fission_pda.o.fetch, ← pool_fission_cert.o.fetch,
             ← pool_fission_clmm.o.fetch, ← pool_fission_clmm_batch.o.fetch, ← pool_fission_memo.o.fetch,
             ← pool_fission_proved.o.fetch, ← pool_fission_take.o.fetch, ← pool_fission_exact.o.fetch,
             ← pool_fission_slotspec_tree.o.fetch]
    else
      pure #[]
  let allowlistFile :=
    if System.Platform.isOSX then
      pkg.dir / "ffi" / "libleansvm_jit.exports"
    else
      pkg.dir / "ffi" / "libleansvm_jit.version"
  let allowlistJob ← inputTextFile allowlistFile
  let transJob ← mod.transImports.fetch
  let leanLibDir ← getLeanLibDir
  let libName := nameToSharedLib "leansvm_jit"
  let rpathArgs :=
    if System.Platform.isOSX then
      #["-Wl,-rpath,@loader_path",
        "-Wl,-rpath,@loader_path/runtime",
        "-Wl,-rpath," ++ leanLibDir.toString,
        "-Wl,-install_name,@rpath/" ++ libName]
    else
      #["-Wl,-rpath,$ORIGIN:$ORIGIN/runtime:" ++ leanLibDir.toString]
  -- Lake links `-lLake_shared` inside `--as-needed`. On Linux that library defines none of the
  -- symbols this one imports (they live in `libleanshared.so`, which it only depends on), so the
  -- linker drops it and the result has no DT_NEEDED on the Lean runtime: `dlopen` then fails with
  -- undefined `l_Lean_*` symbols. Name `libleanshared` directly, outside `--as-needed`, and enforce
  -- our strict C-ABI symbol export allowlist (`ffi/libleansvm_jit.{version,exports}`) so internal
  -- compiler symbols never leak into host processes (such as `tikv-jemallocator` validators).
  let runtimeArgs :=
    if System.Platform.isOSX then
      #["-Wl,-exported_symbols_list," ++ allowlistFile.toString]
    else if System.Platform.isWindows then
      #[]
    else
      #["-Wl,--version-script=" ++ allowlistFile.toString,
        "-Wl,--no-as-needed", "-lleanshared"]
  allowlistJob.bindM fun _ =>
    transJob.bindM fun trans => do
      let localMods := trans.filter (fun m => m.pkg.keyName == pkg.keyName) |>.push mod
      let oJobs ← localMods.mapM (fun m => m.oExport.fetch)
      buildLeanSharedLib "leansvm_jit" (pkg.sharedLibDir / libName)
        ((oJobs.push ffiO |>.push cabiO |>.push profileO) ++ simdOs ++ simEngineOs) #[] rpathArgs runtimeArgs (linkDeps := true)
