-- SPDX-License-Identifier: AGPL-3.0-only
def transfer (src dst : IO.FS.Handle) (count : USize) : IO Unit := do
  let part ← src.read count
  IO.println part.size
  dst.write part

def copyParts (src dst : IO.FS.Handle) : IO Unit := do
  dst.putStr (← src.getLine)
  transfer src dst 0
  transfer src dst 5
  transfer src dst 8193
  dst.putStr (← src.getLine)
  dst.putStrLn (← src.getLine)
  IO.println (← src.getLine).isEmpty
  transfer src dst 1
  dst.flush

def overwrite (path : System.FilePath) : IO Unit := do
  let h ← IO.FS.Handle.mk path .readWrite
  IO.print (← h.getLine)
  h.write "OK".toUTF8
  h.flush

def main (args : List String) : IO UInt32 := do
  match args with
  | [src, dst] =>
    try
      let input ← IO.FS.Handle.mk src .read
      let output ← IO.FS.Handle.mk dst .write
      copyParts input output
      overwrite dst
      let tail ← IO.FS.Handle.mk dst .append
      tail.putStrLn "λ"
      tail.flush
      return 0
    catch _ =>
      return 8
  | _ => return 3
