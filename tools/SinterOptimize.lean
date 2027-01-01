-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationOptions
import Lean.Compiler.InitAttr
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

/- Lake gives us the exact project inputs used by its executable job. Check
   them before enabling extension loading. The root of an executable would
   normally never be imported and must not run its initializers here. -/
private unsafe def lakeEnv (app : Name) (manifest : FilePath) : IO Environment := do
  let mut expected : Std.HashSet String := {}
  for file in ← IO.FS.lines manifest do
    expected := expected.insert (← IO.FS.realPath file).toString
  let core := ((← findSysroot) / "lib" / "lean").toString ++ "/"
  let some bin := (← IO.appPath).parent | throw (IO.userError "missing planner directory")
  let some provider := bin.parent | throw (IO.userError "missing planner installation")
  let library := provider / "lib" / "lean"
  searchPathRef.modify (library :: ·)
  let imports := importsFor app #[]
  withImporting do
    let (_,state) ← (importModulesCore imports).run
    let preview ← finalizeImport state imports options (leakEnv := false) (loadExts := false)
    let some owner := preview.getModuleIdxFor? `main | throw (IO.userError "no main")
    unless preview.getModuleIdx? app == some owner do
      throw (IO.userError "main is not defined by the executable module")
    let initializers := getRegularInitAttrModIdxs preview
    let mut remaining := expected
    for mod in preview.header.moduleNames, i in [:preview.header.moduleNames.size] do
      let path ← findOLean mod
      if path.toString.startsWith core || path.toString.startsWith (library.toString ++ "/") then
        continue
      let key := (← IO.FS.realPath path).toString
      unless remaining.contains key do throw (IO.userError s!"untracked planner input {path}")
      remaining := remaining.erase key
      if initializers.contains i then throw (IO.userError s!"project initializer in {mod}")
    unless remaining.isEmpty do throw (IO.userError "planner input set differs from Lake")
    enableInitializersExecution
    finalizeImport state imports options (leakEnv := false) (loadExts := true)

unsafe def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.println help
    return 0
  try
    let started ← IO.monoNanosNow
    let (manifest,args) := match args with
      | "--lake-inputs" :: path :: rest => (some (FilePath.mk path),rest)
      | _ => (none,args)
    let c ← IO.ofExcept (parse args)
    Lean.initSearchPath (← Lean.findSysroot)
    let env ← IO.withStdout (← IO.getStderr) do
      if let some path := manifest then
        unless c.entry == `main && c.laws.isEmpty && c.requireChange && c.tune.isEmpty do
          throw (IO.userError "expected a Lake executable job")
        lakeEnv c.app path
      else
        Lean.enableInitializersExecution
        Lean.importModules (importsFor c.app c.laws) options (loadExts := true)
    let launch ← IO.ofExcept (env.evalConstCheck Host {}
      `Sinter.Elab.ObservationDriver.Host `Sinter.Elab.ObservationDriver.runLoaded).run
    launch env c started
    return 0
  catch e =>
    IO.eprintln s!"optimization failed · {e}"
    return 1
