-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Environment
import Lean.Util.Path

-- Query Lean's serialized import tables once per distinct set of library
-- roots. Postorder puts Prelude first. Application modules are appended
-- by the driver in their build order.
open Lean

partial def visit (name : Name) (seen : NameSet) : IO NameSet := do
  if seen.contains name then return seen
  let path ← findOLean name
  let (data,_) ← readModuleData path
  let mut seen := seen.insert name
  for dep in data.imports do
    seen ← visit dep.module seen
  IO.println path
  return seen

def main (names : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mut seen : NameSet := {}
  for name in "Init.Prelude" :: "Init" :: names do
    seen ← visit name.toName seen
