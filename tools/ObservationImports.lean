-- SPDX-License-Identifier: AGPL-3.0-only
module
public import Lean.Environment
import all Lean.Environment
import Lean.Compiler.InitAttr

/-! Inspect the exact import snapshot that will be passed to finalizeImport.
    Only this helper needs to know Lean's representation of an import state.
    No project initializer may execute during the audit. -/

open Lean System
set_option autoImplicit false

namespace Sinter.Tools

public def moduleNames (state : ImportState) := state.moduleNames

private def hasInitializer (d : ModuleData) : Bool :=
  d.entries.any fun (n,entries) => n == regularInitAttr.ext.name && !entries.isEmpty

/-- Audit the data and IR views selected by the default private importer.
    Test the module-local tries for a unique owner of main. On ambiguous
    ownership ask Lean's normal conflict resolver with extensions disabled. -/
public def checkInputs (state : ImportState) (imports : Array Import) (opts : Options)
    (app : Name) (expected : Std.HashSet String) (core library : FilePath) : IO Unit := do
  let mut remaining := expected
  let mut owners := #[]
  let core := core.toString ++ "/"
  let library := library.toString ++ "/"
  for name in state.moduleNames do
    let some m := state.moduleNameMap[name]? | throw (IO.userError s!"missing import {name}")
    let some d := m.mainModule? | throw (IO.userError s!"missing data for {name}")
    let some ir := m.irData? | throw (IO.userError s!"missing IR data for {name}")
    if d.constTrie?.any (fun t => (t.find? `main).isSome) ||
        ir.extraConstTrie?.any (fun t => (t.find? `main).isSome) then
      owners := owners.push name
    let path ← findOLean name
    if path.toString.startsWith core || path.toString.startsWith library then continue
    let key := (← IO.FS.realPath path).toString
    unless remaining.contains key do throw (IO.userError s!"untracked planner input {path}")
    remaining := remaining.erase key
    if hasInitializer d || hasInitializer ir then
      throw (IO.userError s!"project initializer in {name}")
  unless remaining.isEmpty do throw (IO.userError "planner input set differs from Lake")
  unless owners == #[app] do
    let preview ← finalizeImport state imports opts (leakEnv := false) (loadExts := false)
    let some owner := preview.getModuleIdxFor? `main | throw (IO.userError "no main")
    unless preview.getModuleIdx? app == some owner do
      throw (IO.userError "main is not defined by the executable module")

end Sinter.Tools
