-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Compiler.LCNF.Main
import Lean.Compiler.LCNF.ToDecl
import Lean.Compiler.LCNF.Visibility
import Lean.Compiler.InitAttr
import Lean.Compiler.Options
import Lean.Elab.Import
import Lean.Parser.Module

/-!
A private application image for Sinter. The kernel and the Lean frontend
still run on every declaration. Lean does not resume postponed declarations
across legacy imports, so the scoped hook is limited to the terminal file.
Eligible module-system dependencies can separately opt into the toolchain's
own postponement of runtime code.
-/
set_option autoImplicit false
namespace Sinter.Terminal
open Lean Compiler LCNF

def localPath (root : System.FilePath) (name : Name) (ext : String) : IO System.FilePath := do
  if name.isAnonymous then throw (IO.userError "anonymous module")
  for component in name.components do
    let .str _ s := component | throw (IO.userError s!"invalid module {name}")
    if s.isEmpty || s == "." || s == ".." || s.contains '/' || s.contains '\\' then
      throw (IO.userError s!"invalid module {name}")
  return modToFilePath root name ext

/-- Number of local declaration names still postponed at the end of
    this file. Imported groups do not enter this extension's state. -/
def deferredCount (env : Environment) : Nat :=
  (postponedCompileDeclsExt.getState env).size

/-- A private build may use Lean's separate compilation mode for a
    closed group of module-system imports. The consumer must be the
    legacy terminal under the scoped hook below. No other legacy module
    can consume the missing implementation IR.

    This check disqualifies known interpreter uses, including initializers
    that would run simply by importing the module. It cannot characterize
    user macros generating new commands. Require explicit opt-in from
    callers who know their sources do not execute imported runtime code.
    A text match in a comment can conservatively select full compilation. -/
def canDeferImports (root : System.FilePath) (app : Name) : IO Bool := do
  let lib := (← findSysroot) / "lib" / "lean"
  let mut work := #[app]
  let mut seen : NameSet := {}
  let mut cursor := 0
  let mut found := false
  while cursor < work.size do
    let name := work[cursor]!
    cursor := cursor+1
    if seen.contains name then continue
    seen := seen.insert name
    let path ← localPath root name "lean"
    if !(← path.pathExists) then
      -- Treat an extension imported from the user's search path as opaque.
      if name == app || ![`Init,`Std].contains name.getRoot then return false
      unless (← findOLean name) == modToFilePath lib name "olean" do return false
      continue
    if name == `Init then return false
    let src ← IO.FS.readFile path
    let (stx,_,log) ← Parser.parseHeader (Parser.mkInputContext src path.toString)
    let header : Elab.HeaderSyntax := stx
    if log.hasErrors || header.isModule != (name != app) then return false
    if ["#eval","#guard","#compile","native_decide","+native","run_cmd","run_tac",
        "initialize","[init","[builtin_init","compiler.","elab_rules"].any (src.contains ·) then
      return false
    found := found || header.isModule
    for imp in header.imports do
      -- Every ordinary header includes an implicit meta import of Init.
      if imp.importAll || (imp.isMeta && imp.module != `Init) then return false
      work := work.push imp.module
  return found

private abbrev Backend := Array Name → Options → CoreM Unit

private def eager (env : Environment) (n : Name) : Bool :=
  isMarkedMeta env n || hasInitAttr env n || isIOUnitInitFn env n ||
  (Compiler.getImplementedBy? env n).isSome || (env.find? n).any fun ci =>
    -- The initialization attribute can be attached after compilation.
    -- Its auxiliary action and its transitive dependencies need IR.
    let result := ci.type.getForallBody.getAppFn
    (ci matches .inductInfo ..) || (n != `main &&
      (result.isConstOf ``IO || result.isConstOf ``BaseIO || result.isConstOf ``EIO))

private def defer (backend : Backend) (terminal : Name) (names : Array Name) (base : Options) :
    CoreM Unit := do
  let env ← getEnv
  -- #eval, native_decide and resumeCompilation all unset this option.
  -- Keep full compilation for modules with elaborator extensions that
  -- can request interpreter code directly by name.
  if env.mainModule != terminal || env.header.isModule ||
      !(← compiler.postponeCompile.getM) || (env.getModuleIdx? `Lean.Elab.Command).isSome ||
      names.any (eager env) then
    return ← backend names base
  -- Preserve the input checks preceding the postponement point in
  -- Lean 4.37's Compiler.LCNF.PassManager.run, including noncomputability.
  let names ← names.filterM shouldGenerateCode
  if names.isEmpty then return
  if names.contains `main then
    if let some info ← LCNF.getDeclInfo? `main then
      unless isValidMainType info.type do
        throwError "`main` function must have type `(List String →)? IO (UInt32 | Unit | PUnit)`"
  let declNames ← CompilerM.run do
    let decls ← names.mapM toDecl
    for d in decls do checkMeta d
    return decls.map (·.name)
  modifyEnv (postponedCompileDeclsExt.addEntry · {declNames, options := ← getOptions})

/-- For the final legacy application only. Keep the resulting olean private
    to the Sinter build. No later Lean source may import it for execution.
    The compiler hook is process-wide. Use in the serial launcher and
    complete all frontend tasks within the action. -/
def withDeferred {α : Type} (terminal : Name) (opts : Options) (act : Options → IO α) : IO α := do
  let backend ← compileDeclsRef.get
  compileDeclsRef.set (defer backend terminal)
  try
    act (compiler.postponeCompile.set opts true)
  finally
    compileDeclsRef.set backend

end Sinter.Terminal
