/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Elab.ObservationMeter

/-! `lake env lean --run tests/ObservationMeter.lean`.
    Append `--timeout` to also exercise the real 15-second deadline. -/
set_option autoImplicit false
open Sinter.Elab.ObservationMeter

private def fixture (dir : System.FilePath) (name body : String) : IO System.FilePath := do
  let path := dir / name
  IO.FS.writeFile path ("#!/bin/sh\nset -eu\n" ++ body ++ "\n")
  IO.setAccessRights path {user := {read := true,write := true,execution := true}}
  return path

private def rejects (paths : Array System.FilePath) (inputs : Array Nat) (message : String) :
    IO Unit := do
  try
    discard (measure paths inputs)
  catch err =>
    unless err.toString.contains message do throw err
    return
  throw (IO.userError s!"expected failure containing {message}")

def main (args : List String) : IO Unit := IO.FS.withTempDir fun dir => do
  -- The marker records invocation order. Binary data exercises both streams.
  let image := fun tag =>
    "printf '" ++ tag ++ "%s\\n' \"$1\" >> \"${0%/*}/order\"\n" ++
    "printf '\\377%s\\000' \"$1\"\nprintf '\\000\\376' >&2"
  let a ← fixture dir "A ; $" (image "A")
  let b ← fixture dir "B" (image "B")
  let observed ← measure #[a,b] #[2,51]
  unless observed.size == 2 && observed.all (fun row => row.size == 6 && row.any (· > 0)) do
    throw (IO.userError s!"bad CPU samples {observed}")
  let expected := "A2\nA51\nB2\nB51\nB2\nB51\nA2\nA51\n"
  unless (← IO.FS.readFile (dir / "order")) == expected ++ expected ++ expected do
    throw (IO.userError "expected reversed image order on alternate rounds")
  IO.println s!"user + system microseconds {observed}"
  let stdout ← fixture dir "changed-out" "printf '\\3772\\001'\nprintf '\\000\\376' >&2"
  let stderr ← fixture dir "changed-err" "printf '\\3772\\000'\nprintf '\\000\\375' >&2"
  let unstable ← fixture dir "unstable" "if [ -e \"$0.flag\" ]; then echo changed; fi\n: > \"$0.flag\""
  let fail ← fixture dir "fail" "exit 23"
  let signal ← fixture dir "terminate" "kill -TERM \"$$\""
  let fine ← measure #["/bin/true"] #[0]
  IO.println s!"one fresh process in microseconds {fine}"
  rejects #[a,stdout] #[2] "stdout disagreement"
  rejects #[a,stderr] #[2] "stderr disagreement"
  rejects #[unstable] #[3,3] "stdout disagreement"
  rejects #[fail] #[0] "exit status 23"
  rejects #[signal] #[0] "signal 15"
  rejects #[dir / "missing"] #[0] "exit status 127"
  rejects #[] #[0] "requires"
  rejects #[a] #[] "requires"
  rejects #[System.FilePath.mk ("/bin/true" ++ String.singleton (Char.ofNat 0) ++ "x")] #[0] "invalid executable path"
  if args == ["--timeout"] then
    -- Sleeping for one second must not add one second of CPU time.
    let sleeping ← measure #["/bin/sleep"] #[1]
    unless sleeping[0]!.all (· < 1000000) do
      throw (IO.userError s!"wall time counted as CPU time {sleeping}")
    IO.println s!"one-second sleep CPU microseconds {sleeping}"
    rejects #["/bin/sleep"] #[30] "timeout after 15 seconds"
  IO.println "observation meter checks passed"
