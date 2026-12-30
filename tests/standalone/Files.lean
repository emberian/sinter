-- SPDX-License-Identifier: AGPL-3.0-only
def main (args : List String) : IO UInt32 := do
  match args with
  | [src, dst] =>
    try
      let text ← IO.FS.readFile src
      IO.FS.writeFile dst text
      IO.print text
      return 17
    catch _ =>
      IO.eprintln "file error"
      return 23
  | _ => return 3
