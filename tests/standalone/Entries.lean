-- SPDX-License-Identifier: AGPL-3.0-only
def listFiles (path : System.FilePath) : IO Unit := do
  let entries ← path.readDir
  IO.println entries.size
  for entry in entries do
    IO.println entry.root.toString
    IO.println entry.fileName
    IO.println entry.path.toString

def main (args : List String) : IO UInt32 := do
  try
    listFiles (args.head?.getD "")
    return 0
  catch _ =>
    IO.eprintln "directory error"
    return 9
