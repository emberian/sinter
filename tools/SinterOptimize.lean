-- SPDX-License-Identifier: AGPL-3.0-only
import tools.NativeHost
open Sinter.Elab.ObservationDriver
open Lean System

private def help := r#"Usage: lean --run tools/SinterOptimize.lean MODULE --entry NAME (-o FILE | --plan-only --report FILE)
  --laws MODULE       Load a trusted law module (repeatable)
  --explore           Compare more implementations within the attempt budget
  --skip TAG          Exclude an exact strategy (repeatable)
  --prefer TAG        Try a strategy first
  --attempts N        Limit attempts (0–4096, default 96)
  --wakeups N         Limit caller retries (0–4096, default 32)
  --block-width N     Set block width (2–64, 0 disables)
  --tune N            Run trusted standalone programs on N and select by CPU time
                      Repeat with up to 16 inputs. Requires cc and Linux.
  --tune-split        Minimize worst relative cost over distinct inputs.
                      Compile and retest one crossover if predicted useful.
  --alternatives N    Bound additional linked variants (0–8, default 4)
  --compare-native    Build the original too, report phases and compare .text
  --require-change    Require a replacement and, with comparison or tuning, different .text
  --report FILE       Write the full plan and measurement record
  --brief             Print a compact JSON result on success
  --jobs N            Native compiler jobs (default 2)
  --sinterc PATH      Override SINTERC
  --allow-partial     Accept partial definitions in native compilation
  --allow-ffi         Permit externs with --link-lib LIB (incompatible with tuning)
Modules must be prebuilt. Only load modules whose initializers you trust."#

private def plannerLibrary : IO FilePath := do
  let some bin := (← IO.appPath).parent | throw (IO.userError "missing planner directory")
  let some provider := bin.parent | throw (IO.userError "missing planner installation")
  return provider / "lib" / "lean"

/-- Overlap mapping the fixed planner prefix with a fresh Lake build.
    No extension initialization or access to application modules is
    needed here. Once the request arrives we load project data, audit
    the full input set, then enable extension initialization. -/
private def preload : IO ImportState := do
  let core := (← findSysroot) / "lib" / "lean"
  let library ← plannerLibrary
  let previous ← searchPathRef.get
  try
    searchPathRef.set [library,core]
    withImporting do
      let (_,base) ← (importModulesCore plannerPrefix).run
      return base
  finally searchPathRef.set previous

-- Check after the build, when previously absent project roots may
-- have appeared. The provider directory is first in both searches.
private def stableRoots (core : FilePath) : IO Bool := do
  let sp ← searchPathRef.get
  for n in [`Init,`Lean,`Std] do
    if (← sp.findRootWithExt "olean" n) != some core then return false
  return true

/- Lake gives us the exact project inputs used by its executable job. Check
   them before enabling extension loading. The root of an executable would
   normally never be imported and must not run its initializers here. -/
private unsafe def lakeEnv (initial : Option ImportState) (app : Name) (manifest : FilePath) : IO Environment := do
  let mut expected : Std.HashSet String := {}
  for file in ← IO.FS.lines manifest do
    expected := expected.insert (← IO.FS.realPath file).toString
  let core := (← findSysroot) / "lib" / "lean"
  let library ← plannerLibrary
  searchPathRef.modify (library :: ·)
  let imports := importsFor app #[]
  withImporting do
    let base ← match initial with
      | some s => if ← stableRoots core then pure s else pure default
      | none => pure default
    let (_,state) ← (importModulesCore imports).run base
    Sinter.Tools.checkInputs state imports options app expected core library
    enableInitializersExecution
    finalizeImport state imports options (leakEnv := false) (loadExts := true)

unsafe def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.println help
    return 0
  try
    let started ← IO.monoNanosNow
    Lean.initSearchPath (← Lean.findSysroot)
    let (args,initial,early,started) ← if args == ["--await-lake"] then do
        let base ← preload
        let early ← Sinter.Tools.startPublic (Sinter.Tools.moduleNames base)
        IO.println "SINTER_LAKE_READY 1"
        (← IO.getStdout).flush
        let waitStart ← IO.monoNanosNow
        let line ← (← IO.getStdin).getLine
        -- The job was abandoned, or the root did not build.
        if line.isEmpty then return 0
        unless line.endsWith "\n" do throw (IO.userError "incomplete Lake request")
        let request ← IO.ofExcept (Json.parse line >>= fromJson? (α := List String))
        unless request.head? == some "--lake-inputs" do throw (IO.userError "expected Lake inputs")
        -- Charge the preload, but exclude time waiting for the build.
        pure (request, some base, some early, started + ((← IO.monoNanosNow) - waitStart))
      else pure (args, none, none, started)
    let (manifest,args) := match args with
      | "--lake-inputs" :: path :: rest => (some (FilePath.mk path),rest)
      | _ => (none,args)
    let c ← IO.ofExcept (parse args)
    let env ← IO.withStdout (← IO.getStderr) do
      if let some path := manifest then
        unless c.entry == `main && c.laws.isEmpty && c.requireChange && c.tune.isEmpty do
          throw (IO.userError "expected a Lake executable job")
        lakeEnv initial c.app path
      else
        Lean.enableInitializersExecution
        Lean.importModules (importsFor c.app c.laws) options (loadExts := true)
    let linked ← Sinter.Tools.enable c manifest.isSome
    let early ← if linked && c.jobs > 1 && early.isNone then
        some <$> Sinter.Tools.startPublic env.header.moduleNames
      else pure early
    let c := if linked then Sinter.Tools.attach c early else c
    runLoaded env c started
    return 0
  catch e =>
    IO.eprintln s!"optimization failed · {e}"
    return 1
