-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Environment
import Lean.Util.Path

/- Print the installed planner's module closure without running any initializers. -/
open Lean System

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected the provider library directory")
  let base ← IO.FS.realPath dir
  initSearchPath (← findSysroot) [base]
  let env ← importModules #[{module := `Sinter.Elab.ObservationDriver}] {}
  for mod in env.header.moduleNames do
    let path ← findOLean mod
    if path.toString.startsWith (base.toString ++ "/") then
      IO.println ((modToFilePath "." mod "olean").toString)
