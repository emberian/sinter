-- SPDX-License-Identifier: AGPL-3.0-only
def classify : IO.FS.FileType → String
  | .dir => "directory"
  | .file => "file"
  | .symlink => "link"
  | .other => "other"

def inspect (link fifo : System.FilePath) : IO Unit := do
  let own ← link.symlinkMetadata
  let target ← link.metadata
  IO.println (own.type == .symlink)
  IO.println (classify own.type)
  IO.println own.byteSize
  IO.println (target.type == .file)
  IO.println target.byteSize
  IO.println target.numLinks
  IO.println target.modified.sec
  IO.println target.modified.nsec
  IO.println ((← fifo.metadata).type == .other)

def nested (dir file : System.FilePath) : IO Unit := do
  IO.println (← dir.pathExists)
  IO.FS.createDirAll dir
  IO.FS.createDirAll dir
  IO.println (← dir.isDir)
  IO.println ((← dir.metadata).type == .dir)
  try
    IO.FS.createDir dir
  catch _ =>
    IO.println "already exists"
  let h ← IO.FS.Handle.mk file .writeNew
  h.putStr "new"
  h.flush
  IO.println (← file.pathExists)
  IO.println (← (dir / "file").pathExists)
  IO.println (← file.isDir)
  try
    let _ ← IO.FS.Handle.mk file .writeNew
  catch _ =>
    IO.println "exclusive"
  try
    IO.FS.createDirAll file
  catch _ =>
    IO.println "not a directory"
  IO.FS.removeFile file
  IO.println (← file.pathExists)
  try
    IO.FS.removeFile file
  catch _ =>
    IO.println "already removed"

def main (args : List String) : IO UInt32 := do
  match args with
  | [root, dir, file, link, fifo] =>
    IO.FS.createDir root
    nested dir file
    inspect link fifo
    return 0
  | _ => return 3
