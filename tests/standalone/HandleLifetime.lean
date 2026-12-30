-- SPDX-License-Identifier: AGPL-3.0-only
def throughAlias (name : String) : IO Unit := do
  let h ← IO.FS.Handle.mk name .read
  let alias ← IO.mkRef h
  let a ← h.read 1
  let b ← (← alias.get).read 1
  if a.size + b.size != 2 then throw (IO.userError "short read")

def main (args : List String) : IO Unit := do
  let path := args.head?.getD ""
  for _ in [:200] do
    throughAlias path
  IO.println "done"
