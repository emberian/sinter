-- SPDX-License-Identifier: AGPL-3.0-only
-- Compatibility declarations absent from the pinned Init. This fixture
-- checks the port directly against a known byte sequence.
opaque IO.Prim.Handle.mk (path : System.FilePath) (mode : IO.FS.Mode) : IO IO.FS.Handle
opaque IO.Prim.Handle.read (h : IO.FS.Handle) (bytes : USize) : IO ByteArray
opaque IO.FS.Handle.isEof (h : IO.FS.Handle) : IO Bool

def main (args : List String) : IO Unit := do
  let h ← IO.Prim.Handle.mk (args.head?.getD "") .read
  IO.println (← h.isEof)
  IO.println (← h.isEof)
  let out ← IO.getStdout
  out.write (← IO.Prim.Handle.read h 2)
  IO.println (← h.isEof)
  IO.print (← h.getLine)
  IO.println (← h.isEof)
