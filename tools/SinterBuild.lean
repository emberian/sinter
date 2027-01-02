-- SPDX-License-Identifier: AGPL-3.0-only
import tools.NativeHost
import Lean.Elab.Frontend
import Lean.Compiler.Options
import tools.SinterTerminal

/-! One invocation builds a trusted source closure, then runs the observation
    planner. Only imported objects at the same visibility and in the same
    order are shared. Every file gets its own finalized environment. -/
open Lean System Sinter.Elab.ObservationDriver
set_option autoImplicit false
namespace Fresh

private structure Build where
  done : NameSet := {}
  paths : Std.HashMap (Bool × Nat × Import) Nat := {}
  states : Array ImportState := #[default]
  modules : Array Json := #[]
  hits : Nat := 0
  externalEdges : Nat := 0
  prefixNs : Nat := 0
  publicRows : Option Sinter.Tools.PublicTask := none

private abbrev BuildM := StateRefT Build IO

/-- Each edge extends one exact import prefix. The identity includes
    import all, meta, export and the visibility of the importing module.
    This state lasts for one fresh build only. -/
private def readPrefix (imports : Array Import) (isModule : Bool) : BuildM ImportState := do
  let level := if isModule then OLeanLevel.exported else OLeanLevel.private
  let mut node := 0
  for imp in imports do
    if imp.module.isAnonymous then throw (IO.userError "anonymous import")
    let edge := (isModule,node,imp)
    if let some found := (← get).paths[edge]? then
      modify fun s => {s with hits := s.hits + 1}
      node := found
    else
      let parent := (← get).states[node]!
      let (_,state) ← (importModulesCore #[imp] (globalLevel := level)).run parent
      node := (← get).states.size
      let id := node
      modify fun s => {s with paths := s.paths.insert edge id, states := s.states.push state}
  return (← get).states[node]!

private unsafe def load (imports : Array Import) (isModule : Bool) (opts : Options)
    (stagePublic := false) :
    BuildM Environment := do
  enableInitializersExecution
  let go : BuildM Environment := do
    let state ← readPrefix imports isModule
    if stagePublic then
      let pending ← Sinter.Tools.startPublic (Sinter.Tools.moduleNames state)
      modify fun s => {s with publicRows := some pending}
    let level := if isModule then OLeanLevel.exported else OLeanLevel.private
    finalizeImport state imports opts (level := level)
      (leakEnv := false) (loadExts := true)
  let (env, state) ← withImporting (go.run (← get))
  set state
  return env

private def checkMessages (log : MessageLog) : IO Unit := do
  for msg in log.toList do
    unless msg.isSilent do IO.eprint (← msg.toString)
  if log.hasErrors then throw (IO.userError "elaboration failed")

private def elapsed (t u : Nat) := toJson ((u - t).toFloat / 1000000)

open Sinter.Terminal (localPath)

private unsafe def compile (root out : FilePath) (visiting : NameSet) (name : Name)
    (required := false) (terminal := false) (deferImports := false) : BuildM Unit := do
  if (← get).done.contains name then return
  if visiting.contains name then throw (IO.userError s!"cyclic import of {name}")
  let src ← localPath root name "lean"
  if !(← src.pathExists) then
    if required then throw (IO.userError s!"missing source {src}")
    return
  let input := Parser.mkInputContext (← IO.FS.readFile src) src.toString
  let (header,parser,log) ← Parser.parseHeader input
  let header : Elab.HeaderSyntax := header
  let imports := header.imports
  checkMessages log
  for dep in imports do
    compile root out (visiting.insert name) dep.module (deferImports := deferImports)
  let t ← IO.monoNanosNow
  let opts := Elab.async.set (Lean.internal.cmdlineSnapshots.set {} true) true
  let opts := if deferImports && header.isModule then
      Compiler.compiler.postponeCompile.set opts true
    else opts
  let env := (← load imports header.isModule opts).setMainModule name
  let log := Elab.checkDeprecatedImports env imports opts input header.startPos {} (some header)
  let log := Elab.checkModuleNamePortability name input header.startPos log
  let start ← IO.monoNanosNow
  let dest ← localPath out name "olean"
  IO.FS.createDirAll (dest.parent.getD out)
  let elaborateFile := fun (opts : Options) => do
    let st ← Elab.IO.processCommands input parser (Elab.Command.mkState env log opts)
    checkMessages st.commandState.messages
    let endElab ← IO.monoNanosNow
    let finalOpts := st.commandState.scopes[0]!.opts
    writeModule st.commandState.env dest (writeIR := !Compiler.compiler.postponeCompile.get finalOpts)
    return (endElab, Sinter.Terminal.deferredCount st.commandState.env)
  let (endElab,deferred) ← if terminal && !header.isModule then
      Sinter.Terminal.withDeferred name opts elaborateFile
    else elaborateFile opts
  let stop ← IO.monoNanosNow
  let row := Json.mkObj [("module",toJson name),("file",toJson src.toString),("importsMs",elapsed t start),
    ("elaborationMs",elapsed start endElab),("writeMs",elapsed endElab stop),
    ("deferredDecls",toJson deferred)]
  modify fun s => {s with done := s.done.insert name, modules := s.modules.push row}

/-- A module-system file may only depend on other module-system files.
    Collect the roots of this subgraph, without initializing any imports. -/
private def exportedRoots (root : FilePath) (names : Array Name) : IO (Array Name) := do
  let mut seen : NameSet := {}
  let mut queue := names
  let mut roots := #[]
  let mut i := 0
  while i < queue.size do
    let name := queue[i]!
    i := i + 1
    if seen.contains name then continue
    seen := seen.insert name
    let path ← localPath root name "lean"
    unless ← path.pathExists do continue
    let (stx,_,errors) ← Parser.parseHeader (Parser.mkInputContext (← IO.FS.readFile path) path.toString)
    if errors.hasErrors then checkMessages errors
    let header : Elab.HeaderSyntax := stx
    if header.isModule then roots := roots.push name
    else queue := queue ++ header.imports.map (·.module)
  return roots

private def inventory (s : Build) :=
  Json.mkObj [("modules",.arr s.modules),("importEdges",toJson (s.externalEdges + s.paths.size)),
    ("sharedEdges",toJson s.hits),("prefixMs",elapsed 0 s.prefixNs)]

/-- Private imports and exported imports map different views of the same
    library. Give each view its own address space so that loading one does
    not force relocation of the other. Both start from fresh sources. -/
private unsafe def exported (root out : FilePath) (names : Array Name) (deferImports : Bool) : IO Unit := do
  IO.FS.createDir out
  searchPathRef.modify (out :: ·)
  let (_,s) ← IO.withStdout (← IO.getStderr) <| (do
    for n in names do compile root out {} n true (deferImports := deferImports) : BuildM Unit).run {}
  IO.println (inventory s).compress

-- Do not resolve a package ahead of time if project output could change
-- which file Lean selects. The prefix imports only Lean, Sinter and the
-- standard library. The worker builds fresh project modules in isolation.
private def stableRoots (root : FilePath) : IO Bool := do
  for pkg in ["Init","Std","Lean","Sinter"] do
    if (← (root / pkg).isDir) || (← (root / (pkg ++ ".lean")).pathExists) then return false
  return true

private def prepare (root out : FilePath) (names : Array Name) (parallel deferImports : Bool) : IO Build := do
  let roots ← exportedRoots root names
  -- Fall back to the in-process path if a module name cannot round-trip
  -- through the worker's command-line representation.
  if roots.isEmpty || roots.any (fun n => n.toString.toName != n) then return {}
  let self ← IO.appPath
  if self.fileName == some "lean" then return {}
  let args := #["--module-group",root.toString,out.toString,toString deferImports] ++ roots.map toString
  let child := IO.Process.output {cmd := self.toString, args}
  let (result,base) ← if parallel && (← stableRoots root) then do
      let pending ← IO.asTask child (prio := .dedicated)
      -- Map immutable objects here. Initializers still run serially
      -- when the requested environment is finalized. Join the worker
      -- even on read failure before releasing the temporary directory.
      let start ← IO.monoNanosNow
      let state ← (withImporting ((readPrefix plannerPrefix false).run {})).toBaseIO
      let stop ← IO.monoNanosNow
      let result ← IO.ofExcept pending.get
      let (_,s) ← IO.ofExcept state
      pure (result,{s with prefixNs := stop - start})
    else pure (← child, ({} : Build))
  IO.eprint result.stderr
  unless result.exitCode == 0 do throw (IO.userError "failed to compile module group")
  let data ← IO.ofExcept (Json.parse result.stdout)
  let modules ← IO.ofExcept (data.getObjValAs? (Array Json) "modules")
  let hits ← IO.ofExcept (data.getObjValAs? Nat "sharedEdges")
  let edges ← IO.ofExcept (data.getObjValAs? Nat "importEdges")
  return {base with done := roots.foldl (fun set n => set.insert n) {}, modules, hits, externalEdges := edges}

private unsafe def build (cfg : Config) (root tmp : FilePath) (started : Nat)
    (fullIR requestDeferral : Bool) : IO Unit := do
  let out := tmp / "lib"
  let deferImports ← if requestDeferral && cfg.laws.isEmpty then
      Sinter.Terminal.canDeferImports root cfg.app
    else pure false
  let state ← prepare root out (#[cfg.app] ++ cfg.laws) (cfg.jobs > 1) deferImports
  IO.FS.createDirAll out
  searchPathRef.modify (out :: ·)
  let linked ← Sinter.Tools.enable cfg
  let ((env,pass),st) ← IO.withStdout (← IO.getStderr) <| (do
    compile root out {} cfg.app true (!fullIR && cfg.laws.isEmpty)
    for n in cfg.laws do compile root out {} n
    let pass ← IO.monoNanosNow
    let env ← load (importsFor cfg.app cfg.laws) false options (linked && cfg.jobs > 1)
    return (env,pass) : BuildM (Environment × Nat)).run state
  let cfg := if linked then Sinter.Tools.attach cfg st.publicRows else cfg
  runSource env cfg started ((inventory st).setObjVal! "totalMs" (elapsed started pass)
    |>.setObjVal! "requestedDeferral" (toJson requestDeferral)
    |>.setObjVal! "plannerLoadMs" (elapsed pass (← IO.monoNanosNow)))

end Fresh

unsafe def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.println "Usage: sinter-build SRC_DIR MODULE [--full-ir | --defer-imports] --entry NAME (-o EXE | --plan-only --report FILE) [sinter-optimize options]\nBuild trusted local imports from source. External imports use LEAN_PATH. Pass --full-ir to disable terminal deferral. Only use --defer-imports when elaboration never executes imported runtime code."
    return 0
  try
    let t ← IO.monoNanosNow
    if let "--module-group" :: root :: out :: deferImports :: names := args then
      initSearchPath (← findSysroot)
      Fresh.exported root out (names.toArray.map String.toName) (deferImports == "true")
      return 0
    let root :: flags := args | throw (IO.userError "missing source directory")
    let (fullIR,deferImports,flags) := match flags with
      | app :: "--full-ir" :: rest => (true,false,app :: rest)
      | app :: "--defer-imports" :: rest => (false,true,app :: rest)
      | _ => (false,false,flags)
    let cfg ← IO.ofExcept (parse flags)
    initSearchPath (← findSysroot)
    IO.FS.withTempDir fun out => Fresh.build cfg root out t fullIR deferImports
    return 0
  catch e =>
    IO.eprintln s!"build failed · {e}"
    return 1
