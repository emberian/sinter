-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationMappedRange
import Sinter.Elab.ObservationFinite
import Sinter.Elab.ObservationFactor
import Sinter.Elab.ObservationAbstract
import Sinter.Elab.ObservationRegion
import Sinter.Elab.ObservationRelink
import Sinter.Elab.ObservationGuard
import Sinter.Elab.ObservationConstructors
import Sinter.Elab.ObservationIterator
import Sinter.Elab.ObservationSpine
import Sinter.Elab.ObservationBounded
import Sinter.Elab.ObservationBlock
import Sinter.Elab.ObservationDigits
import Sinter.Elab.ObservationBytes
import Sinter.Elab.ObservationShape
import Sinter.Elab.ObservationReduce

/-!
# Entry-driven observation synthesis

Discover a cut of the reachable definition graph. Rebuild callers by
congruence, deriving a theorem about the user's entry. A miss leaves
the entry untouched. This does not use csimp to publish the local links.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationAuto
open Lean Meta Elab Command ObservationSynthesis

private structure Pack where
  head : Name
  laws : Array Name
  deriving Inhabited

private initialize packs : SimpleScopedEnvExtension Pack (Array Pack) ←
  registerSimpleScopedEnvExtension {initial := #[], addEntry := Array.push}

/-- The left head of the first theorem indexes a family of simplification
    laws. Later equations can concern an intermediate observation. -/
elab "register_observation_laws " "[" laws:ident,* "]" : command => do
  let mut names := #[]
  for id in laws.getElems do
    let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
    unless (← getConstInfo n).isTheorem do throwError "expected a theorem {n}"
    for ax in ← collectAxioms n do
      unless [``propext,``Quot.sound,``Classical.choice].contains ax do
        throwError "unsupported axiom {ax}"
    names := names.push n
  unless 0 < names.size && names.size ≤ 32 do throwError "expected 1–32 laws"
  let head ← liftTermElabM <| forallTelescope (← getConstInfo names[0]!).type fun _ ty => do
    let some (_,lhs,_) := ty.eq? | throwError "expected a transport equation"
    let some n := lhs.getAppFn.constName? | throwError "expected a named operation"
    return n
  packs.add ⟨head,names⟩ .global

structure Limits where
  definitions : Nat := 512
  attempts : Nat := 96
  cuts : Nat := 16
  blockWidth : Nat := 64
  /-- Calls awakened by a checked conditional residual. All wakeups
      are also charged to the ordinary attempt and cut budgets. -/
  wakeups : Nat := 32
  /-- Compare additional implementations even after an early success. -/
  explore : Bool := false
  /-- Exact strategy names from the trial log. Skipping takes precedence. -/
  skip : List String := []
  /-- Try a local strategy first and keep it if it succeeds. -/
  prefer : Option String := none
  deriving Inhabited

structure Trial where
  source : Name
  strategy : String
  elapsedUs : Nat
  reason : Option String
  candidate : Option Name := none
  score : Option Nat := none
  suppliedBy : Option Name := none
  needs : Array String := #[]
  deriving ToJson, Inhabited

structure Result where
  entry : Name
  selected : Name
  link : Option Name := none
  axioms : Array Name := #[]
  visited : Nat := 0
  truncated : Bool := false
  trials : Array Trial := #[]
  cuts : Array (Name × Name × Name) := #[]
  /-- A loop transformation can subsume a selected callee. Retain its
      competitors while comparing whole-entry implementations. -/
  beforeLoop : Array (Name × Name × Name) := #[]
  refused : Array (Name × String) := #[]
  loop : Option String := none
  elapsedUs : Nat := 0
  deriving ToJson, Inhabited

private def project (env : Environment) (n : Name) : Bool := Id.run do
  if let some i := env.getModuleIdxFor? n then
    let m := env.header.moduleNames[i.toNat]!
    if [`Init,`Lean,`Std].contains m.getRoot then return false
  return true

/-- Match a registered equation outside of a finite decision too.
    Its kernel-checked concrete link remains subject to the original
    entry's axiom budget. -/
private def simplify (d : DefinitionVal) (p : Pack) : MetaM (Expr × Expr) := do
  let mut thms : SimpTheorems := {}
  for law in p.laws do thms ← thms.addConst law
  let ctx ← Simp.mkContext (config := {maxSteps := 3000})
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r,stats) ← Meta.simp d.value ctx
  unless stats.usedTheorems.toArray.any (fun id => match id with | .decl n .. => n == p.laws[0]! | _ => false) do
    throwError "head equation did not match"
  if r.expr == d.value then throwError "unchanged"
  return (r.expr,← r.getProof)

private def publish (d : DefinitionVal) (dst : Name) (v h : Expr) : MetaM Unit := do
  if v == d.value then throwError "unchanged"
  let inherited := (← collectAxioms d.name).contains ``Classical.choice
  addDecl (.defnDecl {name := dst, type := d.type, value := v, levelParams := [], hints := .abbrev, safety := .safe})
  let link := dst.appendAfter "_link"
  let type ← mkEq (mkConst d.name) (mkConst dst)
  addDecl (.thmDecl {name := link, levelParams := [], type, value := h})
  for ax in ← collectAxioms link do
    unless ax == ``propext || ax == ``Quot.sound || (inherited && ax == ``Classical.choice) do
      throwError "rejected axiom {ax}"

private abbrev Action := Name → MetaM Unit

private def promote (d : DefinitionVal) (dst : Name) (v h : Expr) : MetaM Unit := do
  if (← collectAxioms d.name).contains ``Classical.choice then
    ObservationAbstract.replay d.name dst v h
  else publish d dst v h

private abbrev Inbox := IO.Ref (Option ObservationAbduction.LocalOffer)

/-- The conditional theorem lives only in this invocation. Attempt rolls
    back speculative environment changes. The inbox holds only closed
    expressions over the original declarations. -/
private def abduct (d : DefinitionVal) (inbox : Inbox)
    (via : Option ObservationAbduction.LocalOffer) (dst : Name) : MetaM Unit := do
  match ← ObservationAbduction.project d via with
  | .inr (v,h) => promote d dst v h
  | .inl o =>
    for ax in ← collectAxioms d.name do
      unless [``propext,``Quot.sound].contains ax do throwError "conditional source depends on {ax}"
    inbox.set (some o)
    throwError "missing premises {o.missing.toList}"

private def routes (env : Environment) (d : DefinitionVal) (inbox : Inbox)
    (limit : Limits) : Array (String × Action) := Id.run do
  let mut out := #[]
  let names := d.value.getUsedConstants
  let available := ((packs.getState env).filter fun p => names.contains p.head).take 8
  if ObservationAbduction.strategy.candidate env d then
    out := out.push ("_abduced",abduct d inbox none)
  let strategies := [ObservationSpine.strategy, ObservationRecurrence.strategy,
    ObservationFinite.strategy]
  for t in strategies do
    if t.candidate env d then
      out := out.push (t.suffix, fun dst => do
        let (v,h) ← t.plan d
        promote d dst v h)
  if ObservationSelector.candidate env d then
    out := out.push ("factor",fun dst => ObservationFactor.factor d.name dst)
    for p in available do
      out := out.push (s!"factor/{p.laws[0]!}",fun dst => ObservationFactor.factor d.name dst p.laws)
    for t in ObservationSelector.layouts do
      if limit.explore || limit.prefer == some t.suffix then
        out := out.push (t.suffix,fun dst => do
          let (v,h) ← t.plan d
          promote d dst v h)
  for p in available do
    out := out.push (s!"law/{p.laws[0]!}",fun dst => do
      let (v,h) ← simplify d p
      publish d dst v h)
  for g in [ObservationMappedRange.strategy,ObservationIterator.strategy, ObservationGuard.strategy, ObservationBounded.strategy,
      ObservationDigits.strategy, ObservationBytes.roundTripStrategy, ObservationBytes.strategy, ObservationShape.strategy, ObservationConstructors.strategy, ObservationRegion.strategy] do
    if g.candidate env d then
      out := out.push (g.suffix,fun dst => do
        let (v,h) ← g.plan d
        publish d dst v h)
  let kept := out.filter fun (tag,_) => !limit.skip.contains tag
  let some first := limit.prefer | return kept
  return kept.filter (·.1 == first) ++ kept.filter (·.1 != first)

/-- A syntactic ranking, independent of proof size. Penalize remaining
    project calls and count branch and traversal sites. This deliberately
    makes no claim about native costs, cache behavior or path frequency. -/
private def score (target : Name) : MetaM Nat := do
  let .defnInfo d ← getConstInfo target | throwError "missing alternative {target}"
  let env ← getEnv
  let cost ← IO.mkRef (0 : Nat)
  d.value.forEach fun e => do
    if e.isApp then cost.modify (· + 1)
    if e.isAppOfArity ``ite 5 then cost.modify (· + 4)
    if let .const n _ := e then
      if project env n && (env.find? n).any (fun info => info matches .defnInfo _) then
        cost.modify (· + 128)
      else if [``List.foldl,``List.foldr,``List.map,``List.filter,``List.length,
          ``List.reverse,``List.range,``Array.foldl,``Nat.testBit].contains n then
        cost.modify (· + 64)
  cost.get

private def attempt (d : DefinitionVal) (dst : Name) (strategy : String) (act : Action) :
    MetaM Trial := do
  let start ← IO.monoNanosNow
  let saved ← saveState
  let reason ← try
    ObservationSelector.bounded (act dst)
    pure none
  catch ex =>
    saved.restore
    if let .internal .. := ex then throw ex
    if ex.isRuntime then throw ex
    pure (some ((← ex.toMessageData.toString).take 240).toString)
  let rank ← if reason.isNone then some <$> score dst else pure none
  return {source := d.name, strategy, elapsedUs := ((← IO.monoNanosNow)-start)/1000,
          reason, candidate := rank.map (fun _ => dst), score := rank}

/-- A solved callee can expose a stronger optimization in an earlier
    caller. Keep the original plan available if acceleration fails.
    A first-use cache is tried only when no ordinary proposal succeeded. -/
private def loops (dst : Name) (limit : Limits) (candidates : Array DefinitionVal)
    (r : Result) : MetaM Result := do
  let mut r := r
  if limit.blockWidth > 0 && !r.truncated && !limit.skip.contains "block" then
    for d in candidates do
      if r.trials.size ≥ limit.attempts then break
      let target := dst ++ `block
      let note ← IO.mkRef ""
      let changes ← IO.mkRef #[]
      let t ← attempt d target "block" fun goal => do
        let (src,p) ← ObservationBlock.plan d r.cuts goal limit.blockWidth
        let keep := r.cuts.filter (fun change => change.1 != src)
        if keep.size ≥ limit.cuts then throwError "no remaining cuts"
        let cuts := keep.push (d.name,goal,goal.appendAfter "_link")
        ObservationRelink.relink r.entry dst cuts
        note.set s!"block width {limit.blockWidth}, period {p}"
        changes.set cuts
      r := {r with trials := r.trials.push t}
      if t.reason.isNone then
        return {r with
          loop := some (← note.get), cuts := ← changes.get,
          beforeLoop := if limit.explore then r.cuts else #[]}
  if !limit.skip.contains "memo" && !r.truncated && limit.cuts > 0 && r.cuts.isEmpty &&
      !candidates.isEmpty && r.trials.size < limit.attempts then
    let used ← IO.mkRef none
    let t ← attempt candidates[0]! dst "memo" fun goal => do
      used.set (some (← ObservationReduce.optimizeWithReceipt r.entry goal))
    if let some (n,width) ← used.get then
      let target := dst ++ `cached
      let t := {t with source := n, candidate := some target}
      return {r with
        trials := r.trials.push t, loop := some s!"memo width {width}",
        cuts := #[(n,target,target.appendAfter "_link")]}
    r := {r with trials := r.trials.push t}
  return r

private abbrev Parents := NameMap (Array Name)

/-- Mark every ancestor of an existing cut. Replacing one of these
    callers could strand an independently selected descendant. -/
private def protectCuts (parents : Parents) (blocked : NameSet) (roots : Array Name) : NameSet := Id.run do
  let mut todo := roots
  let mut blocked := blocked
  let mut cursor := 0
  while cursor < todo.size do
    let n := todo[cursor]!
    cursor := cursor + 1
    if blocked.contains n then continue
    blocked := blocked.insert n
    todo := todo ++ (parents.find? n).getD #[]
  return blocked

/-- Earlier wakeups can hide a pending site. Keep an independently
    reachable sibling, and never submit unreachable cuts to the relinker. -/
private def visible (parents : Parents) (r : Result) (n : Name) : Bool := Id.run do
  let mut seen := r.cuts.foldl (fun (s : NameSet) row => s.insert row.1) {}
  let mut todo := #[n]
  let mut cursor := 0
  while cursor < todo.size do
    let name := todo[cursor]!
    cursor := cursor + 1
    if seen.contains name then continue
    if name == r.entry then return true
    seen := seen.insert name
    todo := todo ++ (parents.find? name).getD #[]
  return false

/-- One conditional summary per source. Wake only its direct callers.
    A conditional result can itself travel one level further. No new
    declaration or environment entry is necessary until a caller solves
    the whole conjunction. -/
private def propagate (env : Environment) (dst : Name) (limit : Limits)
    (parents : Parents) (seeds : Array ObservationAbduction.LocalOffer) (r : Result) :
    MetaM Result := do
  if seeds.isEmpty || limit.wakeups == 0 then return r
  let mut blocked := protectCuts parents {} (r.cuts.map Prod.fst)
  let mut known := seeds.foldl (fun (s : NameSet) o => s.insert o.head) {}
  let mut todo := seeds
  let mut cursor := 0
  let mut count := 0
  let mut r := r
  while cursor < todo.size do
    let offer := todo[cursor]!
    cursor := cursor + 1
    for n in (parents.find? offer.head).getD #[] do
      if n == offer.head || blocked.contains n || !visible parents r n then continue
      if count ≥ limit.wakeups || r.trials.size ≥ limit.attempts || r.cuts.size ≥ limit.cuts then
        return {r with truncated := true}
      let some (.defnInfo d) := env.find? n | continue
      let inbox ← IO.mkRef none
      let target := (dst ++ `cut).appendAfter (toString r.trials.size)
      let trial ← attempt d target "_wake" (abduct d inbox (some offer))
      let produced ← inbox.get
      let trial := {trial with
        suppliedBy := some offer.head,
        needs := (produced.map (·.missing)).getD #[]}
      r := {r with trials := r.trials.push trial}
      count := count+1
      if trial.score.isSome then
        r := {r with cuts := r.cuts.push (n,target,target.appendAfter "_link")}
        blocked := protectCuts parents blocked #[n]
      else if let some next := produced then
        if !known.contains n then
          known := known.insert n
          todo := todo.push next
  return r

private def visit (root dst : Name) (limit : Limits) : MetaM Result := do
  let env ← getEnv
  let mut r : Result := {entry := root, selected := root}
  let mut todo := #[root]
  let mut seen : NameSet := {}
  let mut cursor := 0
  let mut pending : Array DefinitionVal := #[]
  let enabled := limit.wakeups > 0 && !limit.skip.contains "_wake" &&
    ObservationLibrary.count env .offer > 0
  let mut parents : Parents := {}
  let mut seeds := #[]
  let inbox ← IO.mkRef none
  while cursor < todo.size && r.visited < limit.definitions && r.trials.size < limit.attempts &&
      r.cuts.size < limit.cuts do
    let n := todo[cursor]!
    cursor := cursor+1
    if seen.contains n then continue
    seen := seen.insert n
    unless project env n do continue
    let some (.defnInfo d) := env.find? n | continue
    r := {r with visited := r.visited+1}
    unless d.safety == .safe && d.levelParams.isEmpty do continue
    if ((Compiler.CSimp.ext.getState env).map.find? n).isSome then continue
    if d.type.getForallArity == 2 && d.type.getForallBody.isConstOf ``Nat &&
        (d.value.find? (·.isConstOf ``Nat.brecOn)).isSome then
      pending := pending.push d
    let mut best : Option (Nat × Name) := none
    let mut preferred := false
    -- Retain the diagnostic even when caller propagation is disabled.
    inbox.set none
    for (tag,act) in routes env d inbox limit do
      if r.trials.size ≥ limit.attempts then
        r := {r with truncated := true}
        break
      if !limit.explore && best.isSome &&
          ["_roundTrip","_bytes","_bounded","_shape","_constructors","_region"].contains tag then continue
      let target := (dst ++ `cut).appendAfter (toString r.trials.size)
      let trial ← attempt d target tag act
      let trial ← if tag == "_abduced" then do
          let pendingOffer ← inbox.get
          pure {trial with needs := (pendingOffer.map (·.missing)).getD #[]}
        else pure trial
      r := {r with trials := r.trials.push trial}
      if let some cost := trial.score then
        if !preferred && best.all (fun (prev,_) => cost < prev) then best := some (cost,target)
        if limit.prefer == some tag then
          preferred := true
          best := some (cost,target)
        -- A complete finite observation has no producer left. Avoid
        -- rebuilding the same table through another law pack.
        if !limit.explore && (preferred || tag.startsWith "factor") then break
    if let some (_,target) := best then
      r := {r with cuts := r.cuts.push (n,target,target.appendAfter "_link")}
    else
      let deps := d.value.getUsedConstants
      todo := todo ++ deps
      if enabled then
        if let some o ← inbox.get then seeds := seeds.push o
        for dep in deps do
          parents := parents.insert dep (((parents.find? dep).getD #[]).push n)
  r := {r with truncated := r.truncated || cursor < todo.size}
  r ← propagate env dst limit parents seeds r
  r ← loops dst limit pending r
  if r.loop.isNone then
    if r.cuts.isEmpty then return r
    let (kept,refused) ← ObservationRelink.relinkSupported root dst r.cuts
    r := {r with cuts := kept, refused}
    if kept.isEmpty then return r
  let link := dst.appendAfter "_link"
  return {r with selected := dst, link := some link, axioms := ← collectAxioms link}

/-- All speculative state is scoped to the command. If the final
    congruence cannot be checked, leave no usable partial candidate. -/
def optimize (root dst : Name) (limit : Limits := {}) : MetaM Result := do
  let start ← IO.monoNanosNow
  let saved ← saveState
  try
    let r ← withOptions (fun opts => Elab.async.set opts false) do visit root dst limit
    return {r with elapsedUs := ((← IO.monoNanosNow)-start)/1000}
  catch ex =>
    saved.restore
    throw ex

elab "optimize_observations " src:ident " as " dst:ident : command => do
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
  let target := (← getCurrNamespace) ++ dst.getId
  let r ← liftTermElabM do optimize root target
  logInfo m!"{root} · {r.visited} definitions, {r.trials.size} attempts, {r.cuts.size} changes · {r.selected} · {r.elapsedUs} μs"

end Sinter.Elab.ObservationAuto

namespace Sinter.Elab.ObservationAuto
open Lean Meta

/-- Collect the original imports and any additional computational
    dependencies introduced by the replacement. Do not require the
    native compiler to decode the entire metaprogramming framework. -/
private def modules (env : Environment) (app selected : Name) : CoreM (Array String) := do
  let mut wanted : NameSet := ({} : NameSet).insert app
  let mut seen : NameSet := {}
  let mut todo := #[selected]
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i+1
    if seen.contains n then continue
    seen := seen.insert n
    if let some idx := env.getModuleIdxFor? n then
      wanted := wanted.insert env.header.moduleNames[idx.toNat]!
    else if let some (.defnInfo d) := env.find? n then
      todo := todo ++ d.value.getUsedConstants ++ d.type.getUsedConstants
  let names := env.header.moduleNames
  for j in [:names.size] do
    let idx := names.size - 1 - j
    if wanted.contains names[idx]! then
      for dep in env.header.moduleData[idx]!.imports do wanted := wanted.insert dep.module
  let mut files := #[]
  for name in names do
    if wanted.contains name then files := files.push (← findOLean name).toString
  return files

/-- Vary one selected cut at a time, preserving its siblings. Reuse local
    proofs from this traversal but require a new whole-entry theorem. -/
private def variants (app : Name) (r : Result) (budget : Nat) : MetaM (Array Json) := do
  if budget == 0 || r.link.isNone then return #[]
  let mut out := #[]
  let baseline := if r.beforeLoop.isEmpty then r.cuts else r.beforeLoop
  for t in r.trials do
    if out.size ≥ budget then break
    let some alt := t.candidate | continue
    let some i := baseline.findIdx? (·.1 == t.source) | continue
    if r.cuts.any (·.2.1 == alt) then continue
    let cuts := baseline.set! i (t.source,alt,alt.appendAfter "_link")
    let dst := r.selected.appendAfter s!"_alt{out.size}"
    let fields := [("source",toJson t.source),("strategy",toJson t.strategy),("score",toJson t.score)]
    let saved ← saveState
    try
      ObservationRelink.relink r.entry dst cuts
      let files ← modules (← getEnv) app dst
      out := out.push (Json.mkObj <| fields ++ [("entry",toJson dst),("inputs",toJson files),
        ("link",toJson (dst.appendAfter "_link"))])
    catch ex =>
      saved.restore
      if let .internal .. := ex then throw ex
      if ex.isRuntime then throw ex
      out := out.push (Json.mkObj <| fields ++
        [("refused",toJson ((← ex.toMessageData.toString).take 240).toString)])
  return out

/-- Used by tools/sinter_optimize.py. The manifest is emitted only
    after the proposed link passes the kernel. -/
def build (app root dst : Name) (report : System.FilePath) (limit : Limits := {})
    (alternatives : Nat := 0) : MetaM Unit := do
  let env ← getEnv
  unless (env.getModuleIdx? app).isSome do throwError "missing application module {app}"
  unless env.contains root do throwError "unknown entry {root}"
  let r ← optimize root dst limit
  let choices ← variants app r (min alternatives 8)
  let data := Json.mkObj [
    ("alternatives",toJson choices),
    ("plan",toJson r), ("inputs",toJson (← modules (← getEnv) app r.selected)),
    ("originalInputs",toJson (← modules env app root))]
  IO.FS.writeFile report data.compress

end Sinter.Elab.ObservationAuto
