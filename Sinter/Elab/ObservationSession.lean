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
    t.suppliedBy.toList.map (fun n => ("suppliedBy",toJson (short n.toString 96))) ++
    t.exposedBy.toList.map (fun n => ("exposedBy",toJson (short n.toString 96)))

private def defaults : ObservationAuto.Limits := {attempts := defaultPlanAttempts}

private def planStatus (r : ObservationAuto.Result) : String :=
  if r.link.isSome then "selected" else if r.truncated then "truncated"
  else if !r.refused.isEmpty || r.trials.any (!·.needs.isEmpty) then "refused"
  else if r.trials.any (·.reason.isSome) then "failed" else "no_match"

private def flags (r : ObservationAuto.Result) (l : ObservationAuto.Limits) : List String :=
  ["--entry",r.entry.toString,"--attempts",toString l.attempts] ++
    (if l.blockWidth == defaults.blockWidth then [] else [s!"--block-width={l.blockWidth}"]) ++
    (if l.wakeups == defaults.wakeups then [] else [s!"--wakeups={l.wakeups}"]) ++
    l.skip.map (fun t => "--skip=" ++ t) ++
    l.prefer.toList.map (fun t => "--prefer=" ++ t) ++
    (if l.explore then ["--explore"] else [])

private def nextTrial (r : ObservationAuto.Result) : List (String × Json) :=
  r.nextTrial.toList.map fun t => ("nextTrial",toJson t)

/-- Keep plan replies bounded even when most attempts fail. The cuts
    retained after relinking decide which trials won. Failed trials and
    relink refusals are independent of the output's selected status. -/
private def sketch (r : ObservationAuto.Result) (l : ObservationAuto.Limits)
    (detail : Bool) : Json := Id.run do
  let rows := if detail then 8 else 2
  let selected := r.cuts.map fun (_,target,_) => target
  let direct := r.trials.filter fun t => t.candidate.any selected.contains
  let inside := direct.flatMap (·.components)
  let winners := direct ++ r.trials.filter (fun t => t.candidate.any inside.contains)
  -- One composed cut already needs three rows (composition, original
  -- strategy, residual helper). Detail shows every winner within the budget.
  let visible := if detail then winners else winners.take 6
  let rejected := r.refused.map Prod.fst
  let other := r.trials.filter fun t =>
    t.candidate.isSome && !t.candidate.any selected.contains && !t.candidate.any inside.contains &&
    !rejected.contains t.source && t.reason.isNone
  let ranked := other.qsort (fun a b =>
    match a.score, b.score with
    | some x, some y => if x == y then a.strategy < b.strategy else x < y
    | some _, none => true
    | _, _ => false)
  let pending := r.trials.filter (!·.needs.isEmpty)
  let errors := r.trials.filter fun t => t.reason.isSome && t.needs.isEmpty
  let status := planStatus r
  let needs := (pending.take rows).map fun t =>
    Json.mkObj [("source",toJson (short t.source.toString 96)),
      ("premise",toJson (short t.needs[0]! 144)),("count",toJson t.needs.size)]
  let refused := (r.refused.take rows).map fun (n,msg) =>
    Json.mkObj [("source",toJson (short n.toString 96)),("reason",toJson (short msg 144))]
  let failed := (errors.take (if detail then 4 else 1)).map fun t =>
    Json.mkObj [("source",toJson (short t.source.toString 96)),
      ("strategy",toJson (short t.strategy 256)),("reason",toJson (short (t.reason.getD "") 144))]
  let replay := flags r l
  let mut fields := [("status",toJson status),("entry",toJson r.entry),
    ("selected",toJson r.selected),("truncated",toJson r.truncated),
    ("visited",toJson r.visited),("attempts",toJson r.trials.size),
    ("cuts",toJson r.cuts.size),("elapsedUs",toJson r.elapsedUs),
    ("winners",.arr (visible.map planRow)),
    ("alternatives",.arr ((ranked.take rows).map planRow)),
    ("missing",.arr needs),("refused",.arr refused),("failed",.arr failed),
    ("counts",Json.mkObj [("winners",toJson winners.size),
      ("alternatives",toJson ranked.size),("missing",toJson pending.size),
      ("refused",toJson r.refused.size),("failed",toJson errors.size)]),
    ("replayFlags",toJson replay)]
  if detail then
    fields := fields ++ [("link",toJson r.link),("loop",toJson r.loop),
      ("axioms",toJson r.axioms),("scored",toJson (r.trials.filter (·.score.isSome)).size)]
  return Json.mkObj (nextTrial r ++ fields)

private def validTag (tag : String) : Bool :=
  !tag.isEmpty && tag.utf8ByteSize ≤ 256 &&
  tag.toList.all (fun c => c.toNat ≥ 32)

private def limitsFor (j : Json) (base := defaults) : Except (String × String) ObservationAuto.Limits := do
  let get := fun (key : String) (d : Json) => (j.getObjVal? key).toOption.getD d
  let .ok attempts := (get "attempts" (toJson base.attempts)).getNat?
    | throw ("attempts", "Expected a natural attempt budget")
  if attempts > maxPlanAttempts then throw ("attempts", s!"Maximum {maxPlanAttempts} attempts")
  let .ok wakeups := (get "wakeups" (toJson base.wakeups)).getNat?
    | throw ("wakeups", "Expected a natural wakeup budget")
  if wakeups > 4096 then throw ("wakeups", "Expected 0..4096 wakeups")
  let .ok blockWidth := (get "blockWidth" (toJson base.blockWidth)).getNat?
    | throw ("blockWidth", "Expected a natural block width")
  if blockWidth == 1 || blockWidth > 64 then throw ("blockWidth", "Expected 0 or 2..64")
  let .ok explore := (get "explore" (.bool base.explore)).getBool?
    | throw ("explore", "Expected a boolean")
  let .ok skip := fromJson? (α := List String) (get "skip" (.arr #[]))
    | throw ("skip", "Expected an array of strategy tags")
  if skip.length > 8 || !skip.all validTag then throw ("skip", "Expected up to 8 strategy tags")
  let mut prefer := none
  if let .ok x := j.getObjVal? "prefer" then
    let .ok tag := x.getStr? | throw ("prefer", "Expected a strategy tag")
    if !validTag tag then throw ("prefer", "Invalid strategy tag")
    prefer := some tag
  return {attempts,skip,explore,prefer,wakeups,blockWidth}

/-- The optimizer may extend its environment with temporary declarations.
    Discard the entire CoreM/MetaM state, including those declarations,
    after extracting a planning result. No native compilation or file writes. -/
private def runPlan (env : Environment) (name : Name) (limits : ObservationAuto.Limits) :
    IO ObservationAuto.Result := do
  let ctx : Core.Context := {
    fileName := "<plan>", fileMap := default, maxRecDepth := 8192, maxHeartbeats := 1600000000}
  let run : MetaM ObservationAuto.Result := do
    let dst ← if env.contains `sinterOptimized || env.contains `sinterOptimized_link then
      mkFreshUserName `sinterOptimized else pure `sinterOptimized
    ObservationAuto.optimize name dst limits
  let (result,_,_) ← run.toIO ctx {env}
  return result

private def plan (env : Environment) (j id : Json) (name : Name) : IO Json := do
  let some (.defnInfo _) := env.find? name
    | return failure id "entry" "Expected a definition"
  let .ok detail := ((j.getObjVal? "detail").toOption.getD (.bool false)).getBool?
    | return failure id "detail" "Expected a boolean"
  let limits ← match limitsFor j with
    | .ok l => pure l
    | .error (k,msg) => return failure id k msg
  try
    return ok id (sketch (← runPlan env name limits) limits detail)
  catch e => return failure id "plan" (short e.toString 240)

private def maxVariants := 6
private def maxTotalAttempts := 192

/-- Identity is independent of temporary declaration names and trial
    order. Compare the complete contribution before clipping any text.
    This describes planner decisions, not equality of emitted code. -/
private structure Contribution where
  source : Name
  kind : String
  strategy : String := ""
  score : Option Nat := none
  suppliedBy : Option Name := none
  /-- Two cuts can optimize the same helper independently. Removing one
      such occurrence must not look like an effect requiring both skips. -/
  exposedBy : Option Name := none
  facts : Array String := #[]
  deriving BEq, Inhabited

private def contributions (r : ObservationAuto.Result) : Array Contribution := Id.run do
  let mut out := #[]
  for (stage,cuts) in [("retained",r.cuts),("subsumed",r.beforeLoop)] do
    for (n,target,_) in cuts do
      if stage == "subsumed" && r.cuts.any (·.2.1 == target) then continue
      let trial := r.trials.find? (·.candidate == some target)
      for part in (trial.map (·.components)).getD #[] do
        if let some t := r.trials.find? (·.candidate == some part) then
          out := out.push {source := t.source,kind := stage,strategy := t.strategy,
                           score := t.score,suppliedBy := t.suppliedBy,exposedBy := t.exposedBy}
      let tag := (trial.map (·.strategy)).getD ""
      let loop := if tag == "block" || tag == "memo" then r.loop.toList.toArray else #[]
      out := out.push {
        source := n,kind := stage,strategy := tag,score := trial.bind (·.score),
        suppliedBy := trial.bind (·.suppliedBy),facts := loop}
  for (n,why) in r.refused do
    out := out.push {source := n,kind := "refused",facts := #[why]}
  for t in r.trials do
    unless t.needs.isEmpty do
      out := out.push {
        source := t.source,kind := "missing",strategy := t.strategy,
        suppliedBy := t.suppliedBy,facts := t.needs}
  return out

private def Contribution.json (c : Contribution) (detail : Bool) : Json := Id.run do
  let mut kv := [("source",toJson (short c.source.toString 128)),("kind",toJson c.kind)]
  if !c.strategy.isEmpty then kv := ("strategy",toJson (short c.strategy 256)) :: kv
  if let some n := c.suppliedBy then kv := ("suppliedBy",toJson (short n.toString 128)) :: kv
  if let some n := c.exposedBy then kv := ("exposedBy",toJson (short n.toString 128)) :: kv
  if let some n := c.score then kv := ("score",toJson n) :: kv
  unless c.facts.isEmpty do
    let size := if detail then 3 else 1
    kv := ("hints",toJson ((c.facts.take size).map (fun s => short s 144))) :: kv
    if c.facts.size > size then kv := ("omittedHints",toJson (c.facts.size-size)) :: kv
  return Json.mkObj kv

private structure Experiment where
  limits : ObservationAuto.Limits
  result : ObservationAuto.Result
  effects : Array Contribution
  deriving Inhabited

/-- Identify exact two-tag ablations whose singleton controls were also
    measured. A budget cutoff could itself explain a changed choice. -/
private def controls? (runs : Array Experiment) (r : Experiment) : Option (Nat × Nat) := do
  let [a,b] := r.limits.skip | none
  let base := runs[0]!.limits
  let controlled := fun (x : Experiment) =>
    x.limits.prefer.isNone && !x.result.truncated && x.limits.explore == base.explore &&
    x.limits.wakeups == base.wakeups && x.limits.blockWidth == base.blockWidth
  guard (a != b && controlled r && !runs[0]!.result.truncated)
  let single := fun (tag : String) => runs.findIdx? fun x =>
    x.limits.skip == [tag] && controlled x
  return (← single a, ← single b)

private def comparison (runs : Array Experiment) (detail : Bool) : Json := Id.run do
  let base := runs[0]!
  -- beforeLoop only survives an exploration. Suppress that dimension
  -- across the entire comparison if even one block lacks history.
  let partialHistory := runs.any fun r => !r.limits.explore &&
    r.effects.any (fun c => c.kind == "retained" && c.strategy == "block")
  let mut all := #[]
  for r in runs do
    for c in r.effects do
      if partialHistory && c.kind == "subsumed" then continue
      unless all.contains c do all := all.push c
  -- Show decisions before diagnostics if the response needs clipping.
  let important := fun (c : Contribution) => c.kind == "retained" || c.kind == "subsumed"
  let table := ((all.filter important) ++ all.filter (!important ·)).take (if detail then 64 else 24)
  let mut plans := #[]
  let mut total := 0
  for r in runs, i in [:runs.size] do
    let x := r.result
    total := total + x.trials.size
    let mut lost := #[]
    let mut gained := #[]
    let mut joint := #[]
    let controls := if partialHistory || table.size < all.size then none else controls? runs r
    for c in table, j in [:table.size] do
      let before := base.effects.contains c
      if before == r.effects.contains c then continue
      if before then lost := lost.push j else gained := gained.push j
      if let some (a,b) := controls then
        if runs[a]!.effects.contains c == before && runs[b]!.effects.contains c == before then
          joint := joint.push j
    let mut kv := [("status",toJson (planStatus x)),("attempts",toJson x.trials.size),
      ("cuts",toJson x.cuts.size),("truncated",toJson x.truncated),
      ("failures",toJson (x.trials.filter fun t => t.reason.isSome && t.needs.isEmpty).size),
      ("replayFlags",toJson (flags x r.limits))]
    if i == 0 then
      kv := ("active",toJson ((Array.range table.size).filter (fun j => base.effects.contains table[j]!))) :: kv
    else
      kv := ("lost",toJson lost) :: ("gained",toJson gained) :: kv
    if let some (a,b) := controls then
      kv := ("controls",toJson #[a,b]) :: ("jointOnly",toJson joint) :: kv
    if detail then kv := ("visited",toJson x.visited) :: ("elapsedUs",toJson x.elapsedUs) :: kv
    plans := plans.push (Json.mkObj (nextTrial x ++ kv))
  return Json.mkObj [("entry",toJson base.result.entry),("attempts",toJson total),
    ("reserved",toJson (runs.size * base.limits.attempts)),("plans",.arr plans),
    ("partialHistory",toJson partialHistory),
    ("contributions",.arr (table.map (·.json detail))),("omitted",toJson (all.size-table.size))]

private def intervene (env : Environment) (j id : Json) (name : Name) : IO Json := do
  let some (.defnInfo _) := env.find? name
    | return failure id "entry" "Expected a definition"
  let .ok variants := (field j "variants").getArr?
    | return failure id "variants" "Expected an array of interventions"
  if variants.isEmpty || variants.size > maxVariants then
    return failure id "variants" s!"Expected 1..{maxVariants} interventions"
  let .ok detail := ((j.getObjVal? "detail").toOption.getD (.bool false)).getBool?
    | return failure id "detail" "Expected a boolean"
  let base ← match limitsFor j with
    | .ok l => pure l
    | .error (k,msg) => return failure id k msg
  if (variants.size + 1) * base.attempts > maxTotalAttempts then
    return failure id "attempts" s!"Including baseline, at most {maxTotalAttempts} attempts"
  -- Validate every request before starting any search. Each intervention
  -- starts from the same baseline, never from the previous proposal.
  let mut limits := #[base]
  for v in variants do
    let .ok obj := v.getObj? | return failure id "variants" "Expected an intervention object"
    unless obj.toList.all (fun p => ["skip","prefer","explore","wakeups","blockWidth"].contains p.1) do
      return failure id "variants" "Only skip, prefer, explore, wakeups and blockWidth can vary"
    match limitsFor v base with
    | .ok l => limits := limits.push l
    | .error (k,msg) => return failure id k msg
  let mut runs := #[]
  for l in limits do
    try
      let r ← runPlan env name l
      runs := runs.push (⟨l,r,contributions r⟩ : Experiment)
    catch e => return failure id "plan" s!"Plan {runs.size} failed · {short e.toString 200}"
  return ok id (comparison runs detail)

private def capabilities (env : Environment) : Json :=
  Json.mkObj [("operations",Json.mkObj [
    ("inspect","name, optional budget 0..4096 (default 128) and cache boolean"),
    ("plan","name, optional attempts, skip, prefer, explore, wakeups (0..4096), blockWidth (0 or 2..64) and detail"),
    ("intervene","name, variants of skip/prefer/explore/wakeups/blockWidth, optional attempts, explore, wakeups, blockWidth and detail"),
    ("batch","items of inspect requests, changes relative to the first item"),
    ("rules","name of a head, optional offset and limit, offers then supplies"),
    ("rule","name of a registered theorem, includes declared type"),
    ("capabilities","session protocol and library totals")]),
    ("offers",toJson (count env .offer)),("supplies",toJson (count env .supply)),
    ("maxVariants",toJson maxVariants),("maxTotalAttempts",toJson maxTotalAttempts),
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
    | "plan" => pure ["name","attempts","skip","prefer","explore","detail","wakeups","blockWidth"]
    | "intervene" => pure ["name","variants","attempts","explore","detail","wakeups","blockWidth"]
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
  if op == "intervene" then return ← intervene env j id decl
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

private def maxLineBytes := 8192

/-- Guard the parser before it expands exponents, constructs large numbers
    or recurses over nested data. Strings (including escaped quotes) may
    contain any of these characters. Json.parse checks the actual grammar. -/
private def boundedIntegers (s : String) : Bool := Id.run do
  let mut quoted := false
  let mut escaped := false
  let mut depth := 0
  let mut digits := 0
  for c in s do
    if quoted then
      if escaped then escaped := false
      else if c == '\\' then escaped := true
      else if c == '"' then quoted := false
    else
      if c == '.' || (digits != 0 && (c == 'e' || c == 'E')) then return false
      digits := if c.isDigit then digits + 1 else 0
      if digits > 4300 then return false
      if c == '"' then quoted := true
      if c == '[' || c == '{' then depth := depth + 1
      if c == ']' || c == '}' then depth := depth - 1
      if depth > 512 then return false
  return true

private def dispatch (env : Environment) (memo : IO.Ref Cache) (line : String) : IO Json := do
  if boundedIntegers line then
    if let .ok j := Json.parse line then return ← request env memo j
  return failure .null "json" "Expected JSON with integer numbers"

/-- One self-contained query. Untrusted source terms are never elaborated. -/
def respond (env : Environment) (line : String) : IO Json := do
  dispatch env (← IO.mkRef {}) line

/-- Named entry type for the standalone launcher's checked lookup. -/
abbrev Server := Environment → IO Unit

/-- Bound each line while reading, draining oversized input up to LF or EOF.
    Read one byte at a time from buffered stdin so a short request on an
    open pipe never waits for the next one. Preserve a final unterminated line. -/
def serve : Server := fun env => do
  let input ← IO.getStdin
  let output ← IO.getStdout
  let memo ← IO.mkRef ({} : Cache)
  output.putStrLn (Json.mkObj [("ready",true),("version",toJson 1)]).compress
  output.flush
  let mut line := ByteArray.empty
  repeat
    let chunk ← input.read 1
    if chunk.isEmpty then
      if line.isEmpty then break
    else
      let b := chunk[0]!
      if line.size ≤ maxLineBytes then line := line.push b
      if b != 10 then continue
    let reply ←
      if line.size > maxLineBytes then
        pure <| failure .null "size" s!"Line exceeds {maxLineBytes} bytes including newline"
      else if let some s := String.fromUTF8? line then dispatch env memo s
      else pure <| failure .null "utf8" "Expected UTF-8"
    output.putStrLn reply.compress
    output.flush
    if chunk.isEmpty then break
    line := .empty

end Sinter.Elab.ObservationSession
