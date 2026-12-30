-- SPDX-License-Identifier: AGPL-3.0-only
def main (args : List String) : IO UInt32 := do
  match args with
  | [src, dst] =>
    try
      let bytes ← IO.FS.readBinFile src
      IO.println bytes.size
      IO.FS.writeBinFile dst bytes
      let copy ← IO.FS.readBinFile dst
      IO.println ((String.fromUTF8? copy).getD "invalid UTF-8")
      let out ← IO.getStdout
      out.write (copy.push 255)
      out.flush
      return 0
    catch _ =>
      IO.eprintln "binary error"
      return 7
  | _ => return 3
