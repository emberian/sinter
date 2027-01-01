-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Data.Json

/-! Exercise the real Lean session over pipes. Each fresh optimizer runs in a
    separate process. Run through run_abduction.sh or run_observation_session.sh
    with the prebuilt modules on LEAN_PATH and GNU timeout on PATH. -/
open Lean

private def check (j : Json) (ok : Bool) : IO Unit := do
  unless ok do throw <| IO.userError s!"Unexpected response: {j.compress}"

private def Lean.Json.f (j : Json) (k : String) := (j.getObjVal? k).toOption.get!
private def Lean.Json.has (j : Json) (k : String) := (j.getObjVal? k).isOk
private def Lean.Json.a (j : Json) (k : String) := ((j.f k).getArr?).toOption.get!
private def Lean.Json.s (j : Json) (k : String) := ((j.f k).getStr?).toOption.get!
private def Lean.Json.n (j : Json) (k : String) := ((j.f k).getNat?).toOption.get!
private def Lean.Json.result (j : Json) := j.f "result"
private def Lean.Json.code (j : Json) := (j.f "error").s "code"

private structure Session where
  input : IO.FS.Handle
  output : IO.FS.Handle

private def readReply (h : IO.FS.Handle) : IO Json := do
  let line ← h.getLine
  if line.isEmpty then throw <| IO.userError "Worker exited without responding"
  IO.ofExcept (Json.parse line)

private def Session.raw (p : Session) (bytes : ByteArray) : IO Json := do
  p.input.write (bytes.push 10)
  p.input.flush
  readReply p.output

private def Session.send (p : Session) (j : Json) : IO Json := do
  let r ← p.raw j.compress.toUTF8
  check r (r.has "id" && r.f "id" == j.getObjValD "id")
  return r

private def Session.ok (p : Session) (j : Json) : IO Json := do
  let r ← p.send j
  check r (r.f "ok" == Json.bool true)
  return r.result

private def Session.reject (p : Session) (j : Json) (code : String) : IO Unit := do
  let r ← p.send j
  check r (r.f "ok" == Json.bool false && r.code == code)

private def launch (mods : Array String) (seconds := "90") : IO.Process.SpawnArgs :=
  {cmd := "timeout", args := #["--foreground",seconds,"lean","--run","tools/ObservationSession.lean"] ++ mods}

private def withSession {α : Type} (mods : Array String) (action : Session → IO α) : IO (α × Nat) := do
  let start ← IO.monoNanosNow
  let proc ← IO.Process.spawn { launch mods with stdin := .piped, stdout := .piped }
  let (input, child) ← proc.takeStdin
  let ready ← readReply child.stdout
  let elapsed := (← IO.monoNanosNow) - start
  check ready (ready == json% {"ready":true,"version":1})
  -- Moving the last reference to stdin into action closes the pipe on return.
  let result ← action ⟨input,child.stdout⟩
  unless (← child.wait) == 0 do throw <| IO.userError "Observation worker failed"
  return (result, elapsed)

private def median (samples : Array Nat) : Nat :=
  let sorted := samples.qsort (· < ·)
  (sorted[sorted.size / 2]! + sorted[(sorted.size - 1) / 2]!) / 2

private def ms (ns : Nat) : String :=
  s!"{ns / 1000000}.{((ns / 1000 % 1000) + 1000).repr.drop 1} ms"

private def dense (budget : Nat) := json% {"name":"Trial.dense","budget":$(budget)}

private def compareRules (p : Session) : IO Json := do
  let caps ← p.ok (json% {"op":"capabilities"})
  let ops := ((caps.f "operations").getObj?).toOption.get!.toList.map Prod.fst
  check caps (ops == ["batch","capabilities","inspect","intervene","plan","rule","rules"] &&
    caps.n "offers" ≥ 3 && caps.n "supplies" ≥ 4)
  let page ← p.ok (json% {"op":"rules","name":"Reuse.Valid","limit":1})
  check page (page.n "offers" == 0 && page.n "supplies" == 2 && page.n "next" == 1)
  let rest ← p.ok (json% {"op":"rules","name":"Reuse.Valid","offset":$(page.n "next")})
  check rest (rest.f "next" == .null && ((page.a "entries" ++ rest.a "entries").map (·.s "name")) ==
    #["Reuse.validNext","Reuse.validWrap"])
  let offer := ((← p.ok (json% {"op":"rules","name":"Trial.free"})).a "entries")[0]!
  check offer (offer.s "kind" == "offer" && offer.n "premises" == 1 && offer.n "inputs" == 4)
  let info ← p.ok (json% {"op":"rule","name":$(offer.s "name")})
  check info ((info.s "type").contains "Fits" && (info.s "type").contains "Trial.free" &&
    info.a "entries" == #[offer])
  p.reject (json% {"op":"rule","name":"Trial.free"}) "unregistered"
  return caps

private def batch (items : Array Json) := json% {"op":"batch","id":42,"items":$(items)}

private def compareBatch (p : Session) (caps : Json) : IO Unit := do
  let items := (json% {"items":[
    {"id":"a","name":"Trial.dense","budget":103},
    {"id":"b","name":"Trial.dense","budget":0},
    {"id":"c","name":"Trial.dense","budget":103},
    {"id":"d","name":"Trial.missing"},
    {"id":"e","name":"Trial.openLookup"},
    {"id":"f","op":"batch","items":[]}
  ]}).a "items"
  let r ← p.ok (batch items)
  let rows := r.a "items"
  check r (rows.map (·.s "id") == #["a","b","c","d","e","f"] &&
    (rows.take 3).map (·.s "cache") == #["miss","bypass","hit"] &&
    rows[0]!.result == rows[2]!.result && rows[1]!.result.s "status" == "exhausted" &&
    rows[3]!.code == "unknown" && rows[4]!.result.s "status" == "conditional" && rows[5]!.code == "request")
  let diffs := r.a "changedFields"
  check r (diffs[0]! == .arr #[] && diffs[2]! == .arr #[] && diffs[3]! == .null && diffs[5]! == .null)
  for (i,k) in [(1,"status"),(1,"budget"),(4,"missing")] do
    check r ((diffs[i]!.getArr?).toOption.get!.contains (.str k))
  let changed ← p.ok (batch ((items.take 3).set! 1 ((dense 104).setObjVal! "id" (.str "b"))))
  check changed ((changed.a "items").map (·.s "cache") == #["hit","miss","hit"] &&
    (changed.a "items")[1]!.result.s "status" == "solved" &&
    changed.f "changedFields" == json% [[],["budget"],[]])
  let errors ← p.ok (batch (items.extract 3 items.size))
  check errors (errors.f "changedFields" == json% [null,null,null])
  p.reject (batch #[]) "items"
  p.reject (batch (Array.replicate (caps.n "maxBatch" + 1) (dense 103))) "items"
  p.reject (json% {"op":"rules","name":"Reuse.Valid","limit":0}) "limit"
  p.reject (json% {"op":"rules","name":"Reuse.Valid","offset":-1}) "offset"
  p.reject (json% {"name":"Trial.dense","cache":1}) "cache"

  -- Budget exhaustion cannot stand in for a refuted route.
  let low := json% {"name":"Trial.impossible","budget":2}
  let full := json% {"name":"Trial.impossible"}
  let refutation ← p.ok (batch #[low,full,full,low])
  let rejected := refutation.a "items"
  check refutation (rejected.map (·.s "cache") == #["bypass","miss","hit","bypass"] &&
    rejected.map (·.result.s "status") == #["exhausted","refuted","refuted","exhausted"] &&
    rejected[1]!.result.n "refuted" == 1 &&
    ((refutation.a "changedFields")[1]!.getArr?).toOption.get!.contains (.str "refuted"))

  -- FIFO includes distinct budgets even when they all give no match.
  let expectSlot := fun (n : Nat) (state : String) => do
    let slot ← p.send (json% {"name":"Trial.untouched","budget":$(n)})
    check slot (slot.s "cache" == state)
  for n in [200:201 + caps.n "cacheEntries"] do expectSlot n "miss"
  expectSlot 201 "hit"
  expectSlot 200 "miss"
  expectSlot 201 "miss"

private def timed (p : Session) (cached : Bool) : IO String := do
  let mut samples := #[]
  for i in [:100] do
    let conditional := i % 2 == 1
    let name := if conditional then "Trial.openLookup" else "Trial.dense"
    let req := json% {"id":$(i),"name":$(name)}
    let t ← IO.monoNanosNow
    let row ← p.send (if cached then req else req.setObjVal! "cache" (.bool false))
    samples := samples.push ((← IO.monoNanosNow) - t)
    check row (row.s "cache" == (if cached then "hit" else "bypass") &&
      row.result.s "status" == (if conditional then "conditional" else "solved"))
  let sorted := samples.qsort (· < ·)
  let p95 := (sorted[94]! + 19 * sorted[95]!) / 20
  return s!"median {ms (median samples)}, p95 {ms p95}"

private def timedBatch (p : Session) : IO Nat := do
  let mut items := (Array.range 8).map (dense <| 400 + ·)
  discard <| p.ok (batch items)
  let mut times := #[]
  for i in [:40] do
    items := items.set! 0 (dense (500+i))
    let t ← IO.monoNanosNow
    let row ← p.ok (batch items)
    times := times.push ((← IO.monoNanosNow) - t)
    check row ((row.a "items").map (·.s "cache") == #["miss"] ++ Array.replicate 7 "hit")
  return median times

private def badLines (p : Session) : IO Unit := do
  let pad := fun n => String.ofList (List.replicate n ' ')
  for (bytes,code) in [
    ("{".toUTF8,"json"), (ByteArray.mk #[255],"utf8"), ((pad 40000).toUTF8,"size"),
    ((String.ofList (List.replicate 1000 '[' ++ List.replicate 1000 ']')).toUTF8,"json"),
    ((String.ofList (List.replicate 4301 '9')).toUTF8,"json"),
    (r#"{"id":1e-99999999999,"name":"Trial.dense"}"#.toUTF8,"json"),
    (r#"{"name":"Trial.dense","budget":1.0}"#.toUTF8,"json"),
    (r#"{"name":"Trial.dense","budget":4097}"#.toUTF8,"budget"),
    (r#"{"name":"Trial.dense","budget":-1}"#.toUTF8,"budget"),
    (r#"{"name":"Trial.missing"}"#.toUTF8,"unknown"),
    (r##"{"name":"Trial.dense","source":"#check 0"}"##.toUTF8,"request"),
    (r#"{"name":"Trial.dense\n#check 0"}"#.toUTF8,"unknown")] do
    let row ← p.raw bytes
    check row (row.f "ok" == Json.bool false && row.code == code)
  let req := r#"{"name":"Trial.dense"}"#
  let exact := req ++ pad (8191 - req.utf8ByteSize)
  let extra ← p.raw (exact ++ " ").toUTF8
  check extra (extra.code == "size")
  let good ← p.raw exact.toUTF8
  check good (good.f "ok" == Json.bool true)
  -- Numeric guards must leave exponent-like strings and escapes untouched.
  discard <| p.ok (json% {"id":"a\"1.2e-40","name":"Trial.dense"})

private def inspectSuite : IO Unit := do
  let malformed ← IO.Process.output (launch #["Test\n#check 0"] "10")
  unless malformed.exitCode == 2 && malformed.stdout.isEmpty do
    throw <| IO.userError "Expected malformed launch to fail silently on stdout"
  let mods := #["tests.ObservationAbduction"]
  let ((fresh,cached,group),startup) ← withSession mods fun p => do
    let initial ← p.send (json% {"id":"first","name":"Trial.dense"})
    let first := initial.result
    check initial (initial.s "cache" == "miss" && first.s "status" == "solved" &&
      first.n "budget" == 128 && (first.a "missing").isEmpty && !(first.a "supplies").isEmpty)
    let second ← p.send (json% {"id":"second","name":"Trial.dense"})
    check second (second.s "cache" == "hit")
    let explicit ← p.send (dense 128)
    check explicit (explicit.s "cache" == "miss")
    let uncached ← p.ok (json% {"name":"Trial.dense","cache":false})
    check uncached (uncached == first)
    for (query,status) in [
      (json% {"id":2,"name":"Trial.openLookup"}, "conditional"),
      (json% {"id":"none","name":"Trial.untouched"}, "no_match"),
      (json% {"id":"seed","name":"Trial.reached"}, "solved"),
      (json% {"id":3,"name":"Trial.dense","budget":0}, "exhausted"),
      (json% {"id":4,"name":"Trial.dense","budget":4096}, "solved")] do
      let row ← p.ok query
      check row (row.s "status" == status)
    let free ← p.ok (json% {"id":"open","name":"Trial.free"})
    check free (free.s "status" == "conditional" && (free.a "missing").size == 1 &&
      ((free.a "missing")[0]!.getStr?).toOption.get!.endsWith "Fits s")
    badLines p
    compareBatch p (← compareRules p)
    let again ← p.ok (json% {"id":"again","name":"Trial.dense"})
    check again (again == first)
    discard <| p.ok (json% {"id":"warm","name":"Trial.openLookup"})
    return (← timed p false, ← timed p true, ← timedBatch p)
  -- A new snapshot starts empty. Its last line also works without LF.
  let ctl ← IO.Process.output (launch mods "30") (some r#"{"name":"Trial.dense"}"#)
  unless ctl.exitCode == 0 do throw <| IO.userError ctl.stderr
  let cold ← IO.ofExcept <| Json.parse (ctl.stdout.splitOn "\n")[1]!
  check cold (cold.s "cache" == "miss")
  IO.println s!"PASS 100 live queries per mode, startup {ms startup}, fresh {fresh}, cached {cached}, 7/8 hits batch median {ms group}"

private def named (op name : String) (options : Json := json% {}) : Json :=
  ((options.setObjVal! "id" (toJson 77)).setObjVal! "op" (.str op)).setObjVal! "name" (.str name)

private def attempts (options : Json) : Nat :=
  ((options.getObjValD "attempts").getNat?).toOption.getD 12

private def plan (p : Session) (name : String := "priced") (opts : Json := json% {}) : IO Json := do
  let row ← p.send (named "plan" name opts)
  check row (row.f "ok" == Json.bool true && row.s "cache" == "bypass" &&
    row.result.s "entry" == name && row.result.n "attempts" ≤ attempts opts)
  return row.result

private def intervene (p : Session) (caps : Json) (name : String) (variants : Array Json)
    (opts : Json := json% {}) : IO (Array Json × Array Json) := do
  let row ← p.send (named "intervene" name (opts.setObjVal! "variants" (.arr variants)))
  check row (row.f "ok" == Json.bool true && row.s "cache" == "bypass")
  let q := row.result
  let plans := q.a "plans"
  check q (q.s "entry" == name && q.n "omitted" == 0 && plans.size == variants.size + 1 &&
    q.n "reserved" == plans.size * attempts opts && q.n "reserved" ≤ caps.n "maxTotalAttempts" &&
    q.n "attempts" == (plans.map (·.n "attempts")).sum && plans.all (·.n "attempts" ≤ attempts opts) &&
    q.compress.utf8ByteSize < 4096)
  return (plans, q.a "contributions")

private def idx (j : Json) : Nat := j.getNat?.toOption.get!

private def active (rows terms : Array Json) (i : Nat) (src kind strategy : String) : Bool := Id.run do
  let mut indices := rows[0]!.a "active"
  if i != 0 then
    indices := (indices.filter fun k => !(rows[i]!.a "lost").contains k) ++ rows[i]!.a "gained"
  return indices.any fun k =>
    let term := terms[idx k]!
    term.s "source" == src && term.s "kind" == kind && term.s "strategy" == strategy

private def full := json% {"explore":true}

-- A block absorbs a callee, whose alternative is selected only when both
-- the block and the callee's usual winner are skipped.
private def controls (p : Session) (caps alt : Json) : IO (Json × Json) := do
  let alone ← plan p "looped" (json% {"explore":true,"skip":["block"]})
  let tag := (alone.a "winners")[0]!.s "strategy"
  let variants := #[json% {"skip":["block"]}, json% {"skip":[$(tag)]}, json% {"skip":["block",$(tag)]}]
  let (rows,terms) ← intervene p caps "looped" variants (json% {"attempts":48,"explore":true})
  let has := active rows terms
  check (.arr rows) (has 0 "repeated" "retained" "block" && has 2 "repeated" "retained" "block" &&
    has 0 "byResidue" "subsumed" tag && has 1 "byResidue" "retained" tag &&
    rows[3]!.f "controls" == (json% [1,2]) && (rows[3]!.a "jointOnly").size == 1 &&
    rows.all (·.f "truncated" == Json.bool false))
  let joint := terms[idx (rows[3]!.a "jointOnly")[0]!]!
  check joint (joint.s "source" == "byResidue" && joint.s "kind" == "retained" && joint.s "strategy" != tag)
  let mixed ← p.ok (named "intervene" "looped" (json% {
    "attempts":48,"explore":true,"detail":true,"variants":[{"explore":false}]}))
  check mixed (mixed.f "partialHistory" == Json.bool true &&
    (mixed.a "contributions").all (·.s "kind" != "subsumed") &&
    (mixed.a "plans").all (fun r => r.has "elapsedUs" && r.has "visited"))
  check rows[1]! (rows[1]!.a "replayFlags" == (alone.a "replayFlags").take 3 ++
    #["48","--skip=block","--explore"].map Json.str)

  -- Truncated or absent singleton controls cannot establish joint effects.
  let (limits,_) ← intervene p caps "looped" variants (json% {"attempts":0,"explore":true})
  check (.arr limits) (limits.all (·.f "truncated" == Json.bool true) && !limits[3]!.has "jointOnly")
  let (absent,_) ← intervene p caps "looped" #[variants[2]!] full
  check absent[1]! (!absent[1]!.has "controls" && !absent[1]!.has "jointOnly")
  let (partialRows,_) ← intervene p caps "looped" variants (json% {"attempts":48})
  check partialRows[3]! (!partialRows[3]!.has "controls" && !partialRows[3]!.has "jointOnly")
  let (same,_) ← intervene p caps "priced" #[json% {},json% {"prefer":"_absent"}] full
  check (.arr same) ((same.extract 1 same.size).all fun r => (r.a "lost").isEmpty && (r.a "gained").isEmpty)
  let (other,choices) ← intervene p caps "priced" #[json% {"prefer":$(alt.s "strategy")}] full
  check (.arr choices) (choices[idx (other[1]!.a "gained")[0]!]!.s "strategy" == alt.s "strategy")

  -- Skipping the originating offer hides its missing premise.
  let (wake,evidence) ← intervene p caps "seeded" #[json% {"skip":["_wake"]},json% {"skip":["_abduced"]}]
  let need := evidence.findIdx (·.s "kind" == "missing")
  check (.arr evidence) (wake[1]!.s "status" == "refused" && need < evidence.size &&
    (evidence[need]!.a "hints")[0]!.getStr?.toOption.get!.contains "Fits" &&
    !(wake[1]!.a "lost").contains (toJson need) && (wake[2]!.a "lost").contains (toJson need))
  let (locked,blocked) ← intervene p caps "locked" #[json% {}]
  check (.arr blocked) (locked[0]!.s "status" == "refused" && blocked.any fun c =>
    c.s "kind" == "refused" && c.s "source" == "priced" &&
    (c.a "hints")[0]!.getStr?.toOption.get!.contains "transport")
  for (bad,code) in [
    (json% {"variants":[]},"variants"), (json% {"variants":$((Array.replicate 7 (json% {})))},"variants"),
    (json% {"variants":[{"attempts":4}]},"variants"),
    (json% {"variants":[{},{"name":"other"}]},"variants"),
    (json% {"variants":$(variants),"attempts":49},"attempts"),
    (json% {"variants":[{},{"skip":["x\n#check 0"]}]},"skip")] do
    p.reject (named "intervene" "priced" bad) code
  return (rows[3]!,joint)

private def modules := #["PlanFixture","tests.observations.WakeClient","tests.observations.Difference",
  "tests.ObservationResidual"]

-- Two cuts retain independent uses of one helper. A set keyed only by
-- helper name and strategy spuriously calls this a joint-only effect.
private def residualControls (p : Session) (caps : Json) : IO Json := do
  let short ← plan p "ResidualTest.charge" (json% {"attempts":2})
  check short (short.s "status" == "selected" && short.f "truncated" == Json.bool true)
  let pair ← plan p "ResidualTest.both"
  let owners := (pair.a "winners").filterMap fun t =>
    if t.s "source" == "ResidualTest.letter" then some (t.s "exposedBy") else none
  check pair (pair.n "cuts" == 2 && (pair.f "counts").n "winners" == 6 &&
    (pair.a "winners").size == 6 && owners.size == 2 &&
    owners.contains "ResidualTest.charge" && owners.contains "ResidualTest.otherCharge")
  let (rows,terms) ← intervene p caps "ResidualTest.both" #[
    json% {"skip":["law/ResidualTest.law"]}, json% {"skip":["law/ResidualTest.otherLaw"]},
    json% {"skip":["law/ResidualTest.law","law/ResidualTest.otherLaw"]}]
  check (.arr rows) ((rows[0]!.a "active").size == 6 &&
    rows[3]!.f "controls" == (json% [1,2]) && (rows[3]!.a "jointOnly").isEmpty)
  for (i,owner) in [(1,"ResidualTest.charge"),(2,"ResidualTest.otherCharge")] do
    let lost := (rows[i]!.a "lost").map fun k => terms[idx k]!
    let helpers := lost.filter (·.s "source" == "ResidualTest.letter")
    check (.arr lost) (helpers.size == 1 && helpers[0]!.s "exposedBy" == owner)
  return pair

private def budgetControls (p : Session) (caps : Json) : IO Json := do
  let off ← plan p "seeded" (json% {"wakeups":0})
  check off (off.s "status" == "refused" && (off.a "replayFlags").contains (.str "--wakeups=0"))
  let (rows,terms) ← intervene p caps "seeded" #[json% {},json% {"wakeups":1}] (json% {"wakeups":0})
  check (.arr rows) ((rows[1]!.a "gained").isEmpty && rows[1]!.s "status" == "refused" &&
    active rows terms 2 "seeded" "retained" "_wake")
  let width ← plan p "looped" (json% {"blockWidth":8,"wakeups":0,"detail":true,"attempts":48})
  check width ((width.s "loop").startsWith "block width 8," &&
    (width.a "replayFlags").contains (.str "--block-width=8"))
  -- Stop immediately before the final loop trial. Disabling blocks on
  -- purpose must leave the same local winner without claiming a cutoff.
  let budget := width.n "attempts" - 1
  let limited ← plan p "looped" (json% {"attempts":$(budget),"blockWidth":8,"wakeups":0})
  let disabled ← plan p "looped" (json% {"attempts":$(budget),"blockWidth":0,"wakeups":0})
  check limited (limited.f "truncated" == Json.bool true && limited.s "status" == "selected" &&
    disabled.f "truncated" == Json.bool false && limited.a "winners" == disabled.a "winners")
  -- Changing another parameter invalidates an otherwise matching singleton.
  for varied in [json% {"blockWidth":0}, json% {"wakeups":1}] do
    let (mixed,_) ← intervene p caps "looped" #[
      varied.setObjVal! "skip" (json% ["block"]), json% {"skip":["_guard"]},
      json% {"skip":["block","_guard"]}] (json% {"attempts":48,"explore":true})
    check mixed[3]! (!mixed[3]!.has "controls" && !mixed[3]!.has "jointOnly")
  for (opts,code) in [(json% {"wakeups":4097},"wakeups"), (json% {"wakeups":-1},"wakeups"),
      (json% {"blockWidth":1},"blockWidth"), (json% {"blockWidth":65},"blockWidth"),
      (json% {"blockWidth":false},"blockWidth")] do
    p.reject (named "plan" "looped" opts) code
    p.reject (named "intervene" "looped" (json% {"variants":[{},$(opts)]})) code
  return width

-- Repeat a non-default choice in a fresh process. Compare the implementations
-- linked into the reported entry, rather than every candidate generated.
private def replay (report : System.FilePath) (recipe : Json) (expected : Array Json) : IO Unit := do
  let flags := (recipe.a "replayFlags").map (·.getStr?.toOption.get!)
  let out ← IO.Process.output {
    cmd := "timeout"
    args := #["--foreground","60","lean","--run","tools/SinterOptimize.lean",modules[0]!] ++
      (modules.extract 1 modules.size).flatMap (fun m => #["--laws",m]) ++ flags ++
      #["--plan-only","--report",report.toString] }
  unless out.exitCode == 0 do throw <| IO.userError (out.stderr ++ out.stdout)
  let result ← IO.ofExcept (Json.parse (← IO.FS.readFile report))
  let fresh := result.f "plan"
  check fresh (fresh.f "truncated" == recipe.f "truncated")
  let search := result.f "search"
  for (key,flag) in [("wakeups","--wakeups="),("blockWidth","--block-width=")] do
    if flags.any (·.startsWith flag) then check search (flags.contains (flag ++ toString (search.n key)))
  if recipe.has "selected" then check fresh (fresh.f "selected" == recipe.f "selected")
  let targets := (fresh.a "cuts").map fun c =>
    ((c.getArrVal? 1).toOption.get!.getArrVal? 0).toOption.get!
  let direct := (fresh.a "trials").filter (fun t => targets.contains (t.f "candidate"))
  let parts := direct.flatMap (·.a "components")
  let linked := direct ++ (fresh.a "trials").filter (fun t => parts.contains (t.f "candidate"))
  let key := fun (t : Json) => (t.f "source", t.f "strategy", t.f "score", t.getObjValD "exposedBy")
  check fresh (linked.map key == expected.map key)

private def planSuite (root : System.FilePath) : IO Unit := do
  let ((preferred,jointPlan,joint,pair,width,times),startup) ← withSession modules fun p => do
    let caps ← p.ok (json% {"id":77,"op":"capabilities"})
    check caps ((caps.f "operations").has "plan" && (caps.f "operations").has "intervene" &&
      caps.n "defaultPlanAttempts" == 12 && caps.n "maxPlanAttempts" == 96)
    let before ← p.send (named "inspect" "priced")
    check before (before.s "cache" == "miss")
    let keep ← plan p "keep"
    check keep (keep.s "status" == "no_match")
    let zero ← plan p "priced" (json% {"attempts":0})
    check zero (zero.f "truncated" == Json.bool true && zero.s "status" == "truncated" && zero.n "cuts" == 0)
    let initial ← plan p "priced" (json% {"detail":true,"explore":true})
    check initial (initial.s "status" == "selected" && initial.s "selected" == "sinterOptimized" &&
      initial.s "link" == "sinterOptimized_link" && (initial.f "counts").n "failed" > 0 &&
      !((initial.a "failed")[0]!.s "reason").isEmpty)
    let winner := (initial.a "winners")[0]!
    let alt := (initial.a "alternatives")[0]!
    let tag := alt.s "strategy"
    check initial (winner.n "score" ≤ alt.n "score" && winner.s "strategy" != tag)
    let preferred ← plan p "priced" (json% {"explore":true,"prefer":$(tag)})
    check preferred ((preferred.a "winners")[0]! == alt)
    let excluded ← plan p "priced" (json% {"explore":true,"prefer":$(tag),"skip":[$(tag)]})
    check excluded ((excluded.a "winners")[0]! == winner && (excluded.a "alternatives").all (·.s "strategy" != tag))
    let absent ← plan p "priced" (json% {"explore":true,"prefer":"_absent"})
    check absent ((absent.a "winners")[0]! == winner)

    let blocked ← plan p "seeded" (json% {"skip":["_wake"]})
    check blocked (blocked.s "status" == "refused" && blocked.s "selected" == "seeded" &&
      (blocked.a "winners").all (·.s "strategy" != "_wake") && (blocked.a "missing").any fun m =>
        m.s "source" == "twoPushes" && (m.s "premise").contains "Fits")
    let live ← plan p "seeded"
    check live (live.compress.utf8ByteSize < 2048 && (live.a "winners").any fun t =>
      t.s "strategy" == "_wake" && t.s "suppliedBy" == "twoPushes")
    let (jointPlan,joint) ← controls p caps alt
    let pair ← residualControls p caps
    let width ← budgetControls p caps

    -- No temporary entry, link or trial escapes. Cached and fresh inspections agree.
    let after ← plan p "seeded"
    check after (after.a "winners" == live.a "winners")
    for name in ["sinterOptimized","sinterOptimized_link","sinterOptimized.cut0"] do
      p.reject (named "inspect" name) "unknown"
    let again ← p.send (named "inspect" "priced")
    check again (again.s "cache" == "hit" && again.result == before.result)
    let uncached ← p.ok (named "inspect" "priced" (json% {"cache":false}))
    check uncached (uncached == before.result)
    for (bad,code) in [
      (json% {"attempts":97},"attempts"), (json% {"attempts":-1},"attempts"),
      (json% {"skip":$(Array.replicate 9 "x")},"skip"), (json% {"skip":"x"},"skip"),
      (json% {"prefer":"x\n#eval 0"},"prefer"), (json% {"prefer":""},"prefer"),
      (json% {"explore":1},"explore"), (json% {"detail":"all"},"detail"),
      (json% {"source":"#eval 0"},"request"), (json% {"budget":128},"request")] do
      p.reject (named "plan" "priced" bad) code
    p.reject (named "plan" "not.an.entry") "unknown"
    let nested ← p.ok (batch #[named "plan" "priced"])
    check nested ((nested.a "items")[0]!.code == "request")

    let mut times := #[]
    for _ in [:10] do
      let t ← IO.monoNanosNow
      let sample ← plan p "priced" full
      times := times.push ((← IO.monoNanosNow) - t)
      check sample (sample.a "winners" == initial.a "winners" &&
        sample.a "alternatives" == (initial.a "alternatives").take 2)
    return (preferred,jointPlan,joint,pair,width,times)
  replay (root / "preferred.json") preferred (preferred.a "winners")
  replay (root / "joint.json") jointPlan #[joint]
  replay (root / "residual.json") pair (pair.a "winners")
  replay (root / "width.json") width (width.a "winners")
  IO.println s!"PASS snapshot optimizer, interventions, branch controls and fresh replay, startup {ms startup}, median of 10 full explore requests {ms (median times)}"

def main (args : List String) : IO Unit := do
  match args with
  | ["inspect"] => inspectSuite
  | ["plan", root] => planSuite root
  | _ => throw <| IO.userError "Expected inspect or plan OUTPUT_DIR"
