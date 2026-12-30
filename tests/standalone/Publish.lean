/- SPDX-License-Identifier: AGPL-3.0-only -/
def main (args : List String) : IO UInt32 := do
  let [tmp, target] := args | return 2
  let pid ← IO.Process.getPID
  IO.FS.writeFile tmp (toString pid)
  IO.setAccessRights tmp {user := {read := true, write := true, execution := true}
                          group := {read := true}, other := {}}
  IO.FS.rename tmp target
  return 0
