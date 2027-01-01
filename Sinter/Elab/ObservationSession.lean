-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAuto

/-!
Read-only queries over one Lean environment. Each fresh search gets its
own core state, metavariable context and heartbeat counter. A worker may
reuse completed JSON results only within this imported snapshot. There
are no saved proof objects, assignments or local hypotheses.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationSession
open Lean ObservationLibrary

private def maxEntries := 128
private def maxResultBytes := 32768
private def maxBatch := 32
private def maxRules := 64

private def failure (id : Json) (code message : String) : Json :=
  Json.mkObj [("id",id),("ok",false),("error",Json.mkObj [("code",code),("message",message)])]

private def ok (id result : Json) (cache : String := "bypass") : Json :=
  Json.mkObj [("id",id),("ok",true),("result",result),("cache",cache)]

private def field (j : Json) (key : String) := (j.getObjVal? key).toOption.getD .null

private structure Cache where
  slots : Std.HashMap String Json := {}
  fifo : Array String := #[]
  cursor : Nat := 0

private def Cache.insert (c : Cache) (key : String) (result : Json) : Cache :=
  if h : c.cursor < c.fifo.size then
    { slots := (c.slots.erase c.fifo[c.cursor]).insert key result
      fifo := c.fifo.set c.cursor key
      cursor := (c.cursor + 1) % maxEntries }
  else
    { slots := c.slots.insert key result
      fifo := c.fifo.push key
      cursor := (c.cursor + 1) % maxEntries }

private def metadata (e : Entry) : Json :=
  Json.mkObj [("name",e.decl.toString),("head",e.head.toString),
    ("kind",toJson (if e.kind == .offer then "offer" else "supply")),
    ("arity",toJson e.arity),("inputs",toJson e.inputs),("premises",toJson e.premises)]

private def libraryPage (env : Environment) (name : Name) (offset limit : Nat) : Json := Id.run do
  let a := offers env name
  let b := supplies env name
  let total := a.size + b.size
  let stop := min total (offset+limit)
  let mut entries := #[]
  for i in [offset:stop] do
    let r := if i < a.size then metadata? env a[i]! .offer
             else metadata? env b[i-a.size]! .supply
    if let some rule := r then entries := entries.push (metadata rule)
  return Json.mkObj [("head",name.toString),("offers",toJson a.size),("supplies",toJson b.size),
    ("offset",toJson offset),("next",if stop < total then toJson stop else .null),
    ("entries",.arr entries)]

private def describe (env : Environment) (name : Name) : MetaM Json := do
  let rows := [.offer,.supply].filterMap fun kind => (metadata? env name kind).map metadata
  let d ← getConstInfo name
  let ty ← withOptions (fun opts =>
    pp.explicit.set (pp.universes.set (pp.fullNames.set opts true) true) true) do
    return (← Meta.ppExpr d.type).pretty
  return Json.mkObj [("name",name.toString),("type",ty),("entries",toJson rows)]

private def maxPlanAttempts := 96
private def defaultPlanAttempts := 12

private def short (s : String) (size : Nat) : String :=
  if s.length ≤ size then s else (s.take (size-1)).toString ++ "…"

private def planRow (t : ObservationAuto.Trial) : Json :=
  Json.mkObj <| [("source",toJson (short t.source.toString 96)),
    ("strategy",toJson (short t.strategy 256)),("score",toJson t.score)] ++
    t.suppliedBy.toList.map (fun n => ("suppliedBy",toJson (short n.toString 96)))

/-- Keep plan replies bounded even when most attempts fail. The cuts
    retained after relinking decide which trials won. Failed trials and
    relink refusals are independent of the output's selected status. -/
private def sketch (r : ObservationAuto.Result) (l : ObservationAuto.Limits)
    (detail : Bool) : Json := Id.run do
  let rows := if detail then 8 else 2
  let selected := r.cuts.map fun (_,target,_) => target
  let winners := r.trials.filter fun t => t.candidate.any selected.contains
  let rejected := r.refused.map Prod.fst
  let other := r.trials.filter fun t =>
    t.candidate.isSome && !t.candidate.any selected.contains &&
    !rejected.contains t.source && t.reason.isNone
  let ranked := other.qsort (fun a b =>
    match a.score, b.score with
    | some x, some y => if x == y then a.strategy < b.strategy else x < y
    | some _, none => true
    | _, _ => false)
  let pending := r.trials.filter (!·.needs.isEmpty)
  let errors := r.trials.filter fun t => t.reason.isSome && t.needs.isEmpty
  let status := if r.link.isSome then "selected" else if r.truncated then "truncated"
    else if !r.refused.isEmpty || !pending.isEmpty then "refused"
    else if !errors.isEmpty then "failed" else "no_match"
  let needs := (pending.take rows).map fun t =>
    Json.mkObj [("source",toJson (short t.source.toString 96)),
      ("premise",toJson (short t.needs[0]! 144)),("count",toJson t.needs.size)]
  let refused := (r.refused.take rows).map fun (n,msg) =>
    Json.mkObj [("source",toJson (short n.toString 96)),("reason",toJson (short msg 144))]
  let failed := (errors.take (if detail then 4 else 1)).map fun t =>
    Json.mkObj [("source",toJson (short t.source.toString 96)),
      ("strategy",toJson (short t.strategy 256)),("reason",toJson (short (t.reason.getD "") 144))]
  let flags := ["--entry",r.entry.toString,"--attempts",toString l.attempts] ++
    l.skip.map (fun t => "--skip=" ++ t) ++
    l.prefer.toList.map (fun t => "--prefer=" ++ t) ++
    (if l.explore then ["--explore"] else [])
  let mut fields := [("status",toJson status),("entry",toJson r.entry),
    ("selected",toJson r.selected),("truncated",toJson r.truncated),
    ("visited",toJson r.visited),("attempts",toJson r.trials.size),
    ("cuts",toJson r.cuts.size),("elapsedUs",toJson r.elapsedUs),
    ("winners",.arr ((winners.take rows).map planRow)),
    ("alternatives",.arr ((ranked.take rows).map planRow)),
    ("missing",.arr needs),("refused",.arr refused),("failed",.arr failed),
    ("counts",Json.mkObj [("alternatives",toJson ranked.size),("missing",toJson pending.size),
      ("refused",toJson r.refused.size),("failed",toJson errors.size)]),
    ("replayFlags",toJson flags)]
  if detail then
    fields := fields ++ [("link",toJson r.link),("loop",toJson r.loop),
      ("axioms",toJson r.axioms),("scored",toJson (r.trials.filter (·.score.isSome)).size)]
  return Json.mkObj fields

private def validTag (tag : String) : Bool :=
  !tag.isEmpty && tag.utf8ByteSize ≤ 256 &&
  tag.toList.all (fun c => c.toNat ≥ 32)

/-- The optimizer may extend its environment with temporary declarations.
    Discard the entire CoreM/MetaM state, including those declarations,
    after extracting a JSON sketch. No native compilation or file writes. -/
private def plan (env : Environment) (j id : Json) (name : Name) : IO Json := do
  let some (.defnInfo _) := env.find? name
    | return failure id "entry" "Expected a definition"
  let get := fun (key : String) (d : Json) => (j.getObjVal? key).toOption.getD d
  let .ok attempts := (get "attempts" (toJson defaultPlanAttempts)).getNat?
    | return failure id "attempts" "Expected a natural attempt budget"
  if attempts > maxPlanAttempts then return failure id "attempts" s!"Maximum {maxPlanAttempts} attempts"
  let .ok explore := (get "explore" (.bool false)).getBool?
    | return failure id "explore" "Expected a boolean"
  let .ok detail := (get "detail" (.bool false)).getBool?
    | return failure id "detail" "Expected a boolean"
  let .ok skip := fromJson? (α := List String) (get "skip" (.arr #[]))
    | return failure id "skip" "Expected an array of strategy tags"
  if skip.length > 8 || !skip.all validTag then return failure id "skip" "Expected up to 8 strategy tags"
  let mut prefer := none
  if let .ok x := j.getObjVal? "prefer" then
    let .ok tag := x.getStr? | return failure id "prefer" "Expected a strategy tag"
    if !validTag tag then return failure id "prefer" "Invalid strategy tag"
    prefer := some tag
  let limits : ObservationAuto.Limits := {attempts,skip,explore,prefer}
  let ctx : Core.Context := {
    fileName := "<plan>", fileMap := default, maxRecDepth := 8192, maxHeartbeats := 1600000000}
  let run : MetaM Json := do
    let dst ← if env.contains `sinterOptimized || env.contains `sinterOptimized_link then
      mkFreshUserName `sinterOptimized else pure `sinterOptimized
    let r ← ObservationAuto.optimize name dst limits
    return sketch r limits detail
  try
    let (result,_,_) ← run.toIO ctx {env}
    return ok id result
  catch e => return failure id "plan" (short e.toString 240)

private def capabilities (env : Environment) : Json :=
  Json.mkObj [("operations",Json.mkObj [
    ("inspect","name, optional budget 0..4096 (default 128) and cache boolean"),
    ("plan","name, optional attempts, skip, prefer, explore and detail"),
    ("batch","items of inspect requests, changes relative to the first item"),
    ("rules","name of a head, optional offset and limit, offers then supplies"),
    ("rule","name of a registered theorem, includes declared type"),
    ("capabilities","session protocol and library totals")]),
    ("offers",toJson (count env .offer)),("supplies",toJson (count env .supply)),
    ("maxPlanAttempts",toJson maxPlanAttempts),("defaultPlanAttempts",toJson defaultPlanAttempts),
    ("maxBatch",toJson maxBatch),("maxRules",toJson maxRules),
    ("cacheEntries",toJson maxEntries),("maxResultBytes",toJson maxResultBytes)]

private def leaf (env : Environment) (memo : IO.Ref Cache) (j : Json)
    (batchItem := false) : IO Json := do
  let id := field j "id"
  let .ok fields := j.getObj? | return failure id "request" "Expected a JSON object"
  let .ok op := (fields.get? "op").getD (.str "inspect") |>.getStr?
    | return failure id "request" "Expected a string operation"
  if batchItem && op != "inspect" then return failure id "request" "Batch items must be inspect requests"
  let options ← match op with
    | "inspect" => pure ["name","budget","cache"]
    | "plan" => pure ["name","attempts","skip","prefer","explore","detail"]
    | "rules" => pure ["name","offset","limit"]
    | "rule" => pure ["name"]
    | "capabilities" => pure []
    | _ => return failure id "request" "Unsupported operation"
  unless fields.toList.all (fun p => ("id" :: "op" :: options).contains p.1) do
    return failure id "request" "Unexpected field for this operation"
  if op == "capabilities" then return ok id (capabilities env)
  let .ok name := j.getObjValAs? String "name" | return failure id "name" "Expected a declaration name"
  if name.isEmpty || name.utf8ByteSize > 1024 || (name.splitOn ".").any (·.isEmpty) then
    return failure id "name" "Expected a nonempty dotted name up to 1024 bytes"
  let decl := name.toName
  unless env.contains decl do return failure id "unknown" s!"Unknown declaration {name}"
  if op == "plan" then return ← plan env j id decl
  if op == "rules" then
    let .ok offset := (fields.get? "offset").getD (toJson 0) |>.getNat?
      | return failure id "offset" "Expected a natural offset"
    let .ok limit := (fields.get? "limit").getD (toJson maxRules) |>.getNat?
      | return failure id "limit" "Expected a natural limit"
    if limit == 0 || limit > maxRules then return failure id "limit" s!"Limit must be 1..{maxRules}"
    return ok id (libraryPage env decl offset limit)
  let ctx : Core.Context := {fileName := "<observation>", fileMap := default}
  try
    if op == "rule" then
      if (metadata? env decl .offer).isNone && (metadata? env decl .supply).isNone then
        return failure id "unregistered" s!"{name} has no registered rule"
      let (result,_,_) ← (describe env decl).toIO ctx {env}
      return ok id result
    let .ok budget := (fields.get? "budget").getD (toJson 128) |>.getNat?
      | return failure id "budget" "Expected a natural budget"
    if budget > 4096 then return failure id "budget" "Budget exceeds 4096"
    let .ok cache := (fields.get? "cache").getD (.bool true) |>.getBool?
      | return failure id "cache" "Expected a boolean"
    -- Include every validated request field except id. In particular,
    -- budgets, including explicit defaults, cannot alias one another.
    let key := (Json.obj (fields.erase "id")).compress
    if cache then
      if let some result := (← memo.get).slots[key]? then return ok id result "hit"
    let (result,_,_) ← (ObservationAbduction.inspect decl budget).toIO ctx {env}
    if !cache || field result "status" == .str "exhausted" ||
        result.compress.utf8ByteSize > maxResultBytes then return ok id result
    memo.modify (·.insert key result)
    return ok id result "miss"
  catch e =>
    return failure id "inspection" e.toString

private def request (env : Environment) (memo : IO.Ref Cache) (j : Json) : IO Json := do
  unless field j "op" == .str "batch" do return ← leaf env memo j
  let id := field j "id"
  let .ok fields := j.getObj? | return failure id "request" "Expected a JSON object"
  unless fields.toList.all (fun p => ["id","op","items"].contains p.1) do
    return failure id "request" "Unexpected field for batch"
  let .ok items := (field j "items").getArr? | return failure id "items" "Expected an array"
  if items.isEmpty || items.size > maxBatch then
    return failure id "items" s!"Expected 1..{maxBatch} inspect requests"
  let rows ← items.mapM (leaf env memo · true)
  let baseline := field rows[0]! "result"
  let changes := rows.map fun row =>
    match baseline.getObj?, (field row "result").getObj? with
    | .ok before, .ok after =>
      let columns := (before.toList ++ after.toList).map Prod.fst
      toJson (columns.eraseDups.filter fun k => before.get? k != after.get? k)
    | _, _ => Json.null
  return ok id (Json.mkObj [("items",.arr rows),("changedFields",.arr changes)])

/-- One self-contained query. Untrusted source terms are never elaborated. -/
def respond (env : Environment) (line : String) : IO Json := do
  match Json.parse line with
  | .error _ => return failure .null "json" "Invalid JSON"
  | .ok j => request env (← IO.mkRef {}) j

/-- The command elaborator redirects ordinary stdin and stdout. Open the
    launcher's two dedicated pipes explicitly. It bounds and decodes lines
    before they reach this process and closes the write end to finish. -/
def serve (env : Environment) : IO Unit := do
  let memo ← IO.mkRef ({} : Cache)
  IO.FS.withFile "/dev/stdin" .read fun input =>
    IO.FS.withFile "/dev/stdout" .append fun output => do
      output.putStrLn (Json.mkObj [("ready",true),("version",toJson 1)]).compress
      output.flush
      repeat
        let line ← input.getLine
        if line.isEmpty then break
        let reply ← match Json.parse line with
          | .ok j => request env memo j
          | .error _ => pure (failure .null "json" "Invalid JSON")
        output.putStrLn reply.compress
        output.flush

end Sinter.Elab.ObservationSession
