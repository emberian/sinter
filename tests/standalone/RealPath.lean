-- SPDX-License-Identifier: AGPL-3.0-only
-- Exercise an IO dictionary through higher-order search path code.
private class Resolve (m : Type → Type) extends Monad m where
  resolve : System.FilePath → m System.FilePath

private instance : Resolve IO where
  resolve := IO.FS.realPath

private def directories {m : Type → Type} [Resolve m] (paths : List String) : m (List String) :=
  (paths.map System.FilePath.mk).mapM fun p => do
    let dir ← Resolve.resolve p
    return dir.toString

def main (paths : List String) : IO UInt32 := do
  for dir in (← directories [".", "/"]) do IO.println dir
  for path in paths do
    try IO.println (← IO.FS.realPath path)
    catch e =>
      IO.println e
      match e with
      | .noFileOrDirectory name code details =>
        IO.println name
        IO.println code
        IO.println details
      | _ => return 3
  return 0
