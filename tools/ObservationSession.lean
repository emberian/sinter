-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Environment

open Lean

private def usage := "Usage: lean --run tools/ObservationSession.lean MODULE [MODULE...]"

private def help := r#"
Import trusted, prebuilt modules into one read-only session. Their initializers
run at startup. Restart to pick up changes. Wait for {"ready":true,"version":1}
then send one UTF-8 JSON object per line (8192 bytes including LF). EOF exits.

{"op":"capabilities"}
{"id":1,"name":"Demo.bill","budget":128}
{"op":"batch","items":[{"name":"Demo.bill"},{"name":"Demo.bill","budget":1}]}
{"op":"rules","name":"Demo.fee","offset":0,"limit":16}
{"op":"rule","name":"Demo.below"}
{"op":"plan","name":"Demo.bill","attempts":12,"explore":true,"detail":true}
{"op":"plan","name":"Demo.bill","skip":["_wake"],"prefer":"_recurrence"}
{"op":"intervene","name":"Demo.run","attempts":48,"explore":true,"variants":[{"skip":["block"]},{"skip":["_flat"]},{"skip":["block","_flat"]}]}

Inspect takes a fully qualified name and budget 0–4096. It reuses completed
responses keyed on the entire request except id. Pass "cache":false to bypass.
Batch compares up to 32 inspections against the first. Rules pages list offers
then supplies sorted by theorem name. Rule returns a registered theorem's type.

Plan runs the checked optimizer in a disposable copy of the snapshot. Use
0–96 attempts, up to eight exact skip tags, and an optional preferred tag.
Skip wins over preference. An unavailable preference falls back to automatic
selection. Explore tries alternatives. Detail expands sampled diagnostics.
Plans bypass the cache. Static scores do not measure speed.

Intervene runs a baseline and 1–6 variants with up to 192 attempts in total.
Each variant may set skip, prefer and explore. The baseline's active and
each variant's lost and gained lists index contributions starting at zero.
Use explore on every plan to include cuts subsumed by loops. Partial history
excludes those cuts. Truncated controls or omitted rows prevent jointOnly
comparisons. See tests/observations/Search.md for worked examples."#

private def moduleName (s : String) : Bool :=
  (s.splitOn ".").all fun part =>
    match part.toList with
    | [] => false
    | c :: cs => (c.isAlpha || c == '_') &&
        cs.all fun x => x.isAlphanum || x == '_' || x == '\''

/-- Load the server and the user's trusted modules together. Importing the
    server statically would execute its initializers again on the second load.
    The interpreter entry point is fixed and independent of all requests. -/
unsafe def main (args : List String) : IO UInt32 := do
  if args == ["--help"] || args == ["-h"] then
    IO.println (usage ++ "\n" ++ help)
    return 0
  if args.isEmpty || !args.all moduleName then
    IO.eprintln usage
    return 2
  initSearchPath (← findSysroot)
  let names := (`Sinter.Elab.ObservationSession :: args.map String.toName).eraseDups
  let imports := names.toArray.map fun mod => ({module := mod} : Import)
  enableInitializersExecution
  let env ← IO.withStdout (← IO.getStderr) (importModules imports {} (loadExts := true))
  match (env.evalConstCheck (Environment → IO Unit) {}
      `Sinter.Elab.ObservationSession.Server `Sinter.Elab.ObservationSession.serve).run with
  | .ok run => run env
  | .error msg => throw <| IO.userError msg
  return 0
