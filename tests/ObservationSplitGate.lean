-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Data.Json
open Lean System

private def field (r : Json) (k : String) := IO.ofExcept (r.getObjVal? k)
private def value (r : Json) (k : String) := IO.ofExcept (r.getObjValAs? Nat k)
private def str (r : Json) (k : String) := IO.ofExcept (r.getObjValAs? String k)

def main (args : List String) : IO Unit := do
  let [root] := args | throw (IO.userError "expected a gate directory")
  let dir := FilePath.mk root
  let brief : Json ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "default.json")))
  let stages ← IO.ofExcept (brief.getObjValAs? (Array String) "strategies")
  unless stages.contains "_bank" do throw (IO.userError s!"missing bank {stages}")
  let report ← IO.ofExcept (Json.parse (← IO.FS.readFile (dir / "profile.json")))
  let tuning ← field report "tuning"
  unless (← str tuning "objective") == "worstRelative" do throw (IO.userError "wrong objective")
  let results ← IO.ofExcept (tuning.getObjValAs? (Array Json) "results")
  let mut best : Option (Nat × String) := none
  for row in results do
    unless (← IO.ofExcept (row.getObjValAs? (Array Json) "perInputMs")).size == 3 do
      throw (IO.userError "expected costs for each input")
    if (← field row "sameTextAs") != .null then continue
    let score ← value row "worstBasisPoints"
    if best.all (·.1 > score) then best := some (score,← str row "entry")
  unless best.map Prod.snd == some (← str report "compiledEntry") do
    throw (IO.userError "wrong winner")
  let mut inputs := #[0,1,10,16,42,87,88,89,260,4096,4157]
  if let .ok branch := tuning.getObjVal? "dispatch" then
    let boundary ← value branch "below"
    unless (← field branch "entry") != .null && (← field tuning "screen") != .null do
      throw (IO.userError "unmeasured dispatcher")
    inputs := inputs ++ #[boundary-1,boundary,boundary+1]
  for n in inputs do
    let mut reference := none
    for name in ["stock","default","direct","measured"] do
      let r ← IO.Process.binOutput {cmd := "timeout", args := #["10",(dir/name).toString,toString n]}
      if r.exitCode != 0 || reference.any (· != (r.stdout,r.stderr)) then
        throw (IO.userError s!"{name} failed at {n}")
      reference := some (r.stdout,r.stderr)
  IO.println "PASS automatic preparation, stream control, measured choice and stock equality"
