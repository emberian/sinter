-- SPDX-License-Identifier: AGPL-3.0-only
def main : IO Unit := do
  let input ← IO.getStdin
  let out ← IO.getStdout
  let err ← IO.getStderr
  err.putStr (← input.getLine)
  out.write (← input.read 3)
  out.putStrLn (← input.getLine)
  err.write (← input.read 7)
  out.flush
  err.flush
