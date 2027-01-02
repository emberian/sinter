-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Cli
import Sinter.Elab.ObservationDriver
import tools.ObservationImports

/-! The native launchers own a single checked compiler for one invocation.
    A custom compiler path stays on the external process protocol. -/
open Lean System Sinter.Elab.ObservationDriver
set_option autoImplicit false
namespace Sinter.Tools
open Sinter.Frontend.OleanPlugin

abbrev PublicTask := Task (Except IO.Error PublicPrefix)

def startPublic (names : Array Name) : IO PublicTask := do
  let root := (← findSysroot) / "lib" / "lean"
  IO.asTask (prio := .dedicated) do
    let mut paths := #[]
    for name in names do
      if name.getRoot != `Init then break
      paths := paths.push (root / System.mkFilePath (name.components.map Name.toString) |>.withExtension "olean").toString
    readPrefix paths

def enable (c : Config) (lake := false) : IO Bool := do
  if c.planOnly then return false
  let exe ← IO.appPath
  unless exe.fileName == some "sinter-optimize" || exe.fileName == some "sinter-build" do return false
  if lake then
    let some path := c.compiler | return false
    let some dir := exe.parent | return false
    let bundled := dir / "sinterc"
    return (← IO.FS.realPath path) == (← IO.FS.realPath bundled)
  return c.compiler.isNone && (← IO.getEnv "SINTERC").isNone

def attach (c : Config) (task : Option PublicTask) : Config :=
  let run := fun job => Sinter.Cli.runNativeJob (task.bind fun t => t.get.toOption) job
  {c with backend := some run}

end Sinter.Tools
