-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAbduction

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

private def capabilities (env : Environment) : Json :=
  Json.mkObj [("operations",Json.mkObj [
    ("inspect","name, optional budget 0..4096 (default 128) and cache boolean"),
    ("batch","items of inspect requests, changes relative to the first item"),
    ("rules","name of a head, optional offset and limit, offers then supplies"),
    ("rule","name of a registered theorem, includes declared type"),
    ("capabilities","session protocol and library totals")]),
    ("offers",toJson (count env .offer)),("supplies",toJson (count env .supply)),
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
