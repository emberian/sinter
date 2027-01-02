-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Meta.Constructions.CtorIdx
import Lean.Compiler.LCNF.Util
import Sinter.Elab.ObservationOptions
import Sinter.Elab.ObservationLookup
import Sinter.Elab.ObservationConcat
import Sinter.Elab.ObservationContext
import Sinter.Elab.ObservationLowercase
import Sinter.Elab.ObservationRuns
import Sinter.Elab.ObservationBank
import Sinter.Elab.ObservationOwnership
import Sinter.Elab.ObservationIndex
import Sinter.Elab.ObservationUnique
import Sinter.Elab.ObservationSort
import Sinter.Elab.ObservationParse
import Sinter.Elab.ObservationReplace
import Sinter.Elab.ObservationSharing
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

private initialize packs : SimpleScopedEnvExtension Pack (NameMap (Array Pack)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun index p => index.insert p.head (((index.find? p.head).getD #[]).push p) }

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


structure Trial where
  source : Name
  strategy : String
  elapsedUs : Nat
  reason : Option String
  candidate : Option Name := none
  score : Option Nat := none
  sharing : Option ObservationSharing.Report := none
  suppliedBy : Option Name := none
  /-- Cut whose removal exposes this otherwise unvisited definition. -/
  exposedBy : Option Name := none
  components : Array Name := #[]
  needs : Array String := #[]
  deriving ToJson, Inhabited

structure NextTrial where
  source : Name
  strategy : String
  deriving ToJson, Inhabited, BEq

structure Result where
  entry : Name
  selected : Name
  link : Option Name := none
  axioms : Array Name := #[]
  visited : Nat := 0
  inner : Nat := 0
  truncated : Bool := false
  /-- First eligible local route stopped by the attempt budget, when
      known. Deliberate early success and explicit skips are not cutoffs. -/
  nextTrial : Option NextTrial := none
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

private def stripLams? : Nat → Expr → Option Expr
  | 0, body => some body
  | n+1, .lam _ _ body _ => stripLams? n body
  | _, _ => none

/-- Recognize Lean's generated tag reader only when both sides have the
    expected code. A protected name and matching signatures alone do not
    establish that the logical alternatives return constructor ordinals. -/
private def generatedTag (env : Environment) (n impl : Name) : Bool := Id.run do
  let some ind := isCtorIdxCore? env n | return false
  unless ind.numCtors > 1 && !ind.isUnsafe && !Compiler.LCNF.isRuntimeBuiltinType ind.name &&
      impl == n.str "_impl" && isProtected env n && isProtected env impl &&
      env.getModuleIdxFor? ind.name == env.getModuleIdxFor? n &&
      env.getModuleIdxFor? n == env.getModuleIdxFor? impl do return false
  let some (.defnInfo src) := env.find? n | return false
  let some (.defnInfo dst) := env.find? impl | return false
  unless src.safety == .safe && dst.safety == .unsafe && src.type == dst.type &&
      src.levelParams == ind.levelParams && dst.levelParams == ind.levelParams do return false
  let .sort level := ind.type.getForallBody | return false
  let levels := ind.levelParams.map mkLevelParam
  let arity := ind.numParams + ind.numIndices
  let vars := (Array.range arity).map fun i => mkBVar (arity-i)
  let ty := mkAppN (mkConst ind.name levels) vars
  let some fast := stripLams? (arity+1) dst.value | return false
  unless fast == mkApp2 (mkConst ``getObjTagNat [level]) ty (mkBVar 0) do return false
  let some body := stripLams? (arity+1) src.value | return false
  let cases := mkCasesOnName ind.name
  unless isCasesOnRecursor env cases && body.getAppFn == mkConst cases (.one::levels) do return false
  let args := body.getAppArgs
  unless args.size == arity+2+ind.numCtors &&
      args[:ind.numParams].toArray == vars[:ind.numParams].toArray &&
      args[ind.numParams+1:arity+1].toArray == vars[ind.numParams:].toArray &&
      args[arity+1]? == some (mkBVar 0) do return false
  let some motive := args[ind.numParams]? | return false
  unless stripLams? (ind.numIndices+1) motive == some (mkConst ``Nat) do return false
  for ctor in ind.ctors, i in [:ind.numCtors] do
    let some (.ctorInfo cv) := env.find? ctor | return false
    let some alt := args[arity+2+i]? | return false
    unless cv.induct == ind.name && cv.cidx == i &&
        stripLams? cv.numFields alt == some (mkRawNatLit i) do return false
  return true

/-- Kernel equality need not relate executable overrides. Check the whole
    project cone, including helpers a successful outer cut could hide.
    Toolchain modules remain the same trust boundary as discovery. -/
private def overrideBlocker? (env : Environment) (root : Name) : Option (Name × String) := Id.run do
  let mut todo := #[root]
  let mut seen : NameSet := {}
  let mut i := 0
  let cs := Compiler.CSimp.ext.getState env
  while i < todo.size do
    if todo.size > 65536 then return some (root, "implementation dependency budget exhausted")
    let n := todo[i]!
    i := i + 1
    if seen.contains n then continue
    seen := seen.insert n
    if !project env n then continue
    if let some impl := Compiler.getImplementedBy? env n then
      unless generatedTag env n impl do return some (n,s!"implemented_by {impl}")
      todo := todo.push impl
    if isExtern env n then return some (n,"extern implementation")
    if let some rule := cs.map.find? n then todo := todo.push rule.toDeclName
    let companion := Name.str n "_unsafe_rec"
    if env.contains companion then todo := todo.push companion
    match env.find? n with
    | some (.defnInfo d) => todo := todo ++ d.value.getUsedConstants
    | some (.opaqueInfo d) => todo := todo ++ d.value.getUsedConstants
    | none => return some (n,"unavailable implementation dependency")
    | _ => pure ()
  return none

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

/-- Optional necessary head occurrences. The empty list means no assumptions.
    A hit always goes through the complete strategy-specific candidate check.
    Names are collected once per definition, including partial applications. -/
private structure Route extends Strategy where
  heads : List Name := []

private def route (s : Strategy) (heads : List Name := []) : Route :=
  {toStrategy := s, heads}

private def Route.matches? (s : Route) (names : Array Name) (env : Environment)
    (d : DefinitionVal) : Bool :=
  (s.heads.isEmpty || s.heads.any names.contains) && s.candidate env d

/-- Context-independent local laws that can also fire in the remaining
    call graph of an already checked replacement. -/
private def residualStrategies := [
  route ObservationLookup.strategy [``String.Pos.Raw.get,``String.Pos.Raw.get!,``String.Pos.Raw.get?],
  route ObservationIndex.strategy [``ForIn.forIn,``List.foldl,``List.foldr,``Array.foldl,``Array.foldr,
                                  ``List.map,``List.filterMap],
  route ObservationUnique.strategy [``List.mergeSort],
  route ObservationSort.strategy [``List.mergeSort],
  route ObservationReplace.strategy [``String.replace],
  route ObservationOwnership.strategy,
  route ObservationConcat.loopStrategy [``Nat.brecOn],
  route ObservationConcat.strategy [``String.foldl,``String.foldr,``String.toList],
  route ObservationLowercase.strategy [``String.map,``String.toLower,``String.toUpper],
  route ObservationPrepared.strategy, route ObservationRuns.strategy]

private def localStrategies := residualStrategies ++ [
  route ObservationParse.strategy [``String.ofList],
  route ObservationMappedRange.strategy [``List.range],
  route ObservationIterator.strategy [``Std.Iter.fold,``Std.Iter.length,``Array.range],
  route ObservationGuard.strategy [``Nat.mod,``HMod.hMod],
  route ObservationContext.strategy,
  route ObservationBounded.strategy [``Nat.log2],
  route ObservationDigits.strategy, route ObservationBytes.roundTripStrategy,
  route ObservationBytes.strategy [``List.foldl,``ByteArray.foldl],
  route ObservationShape.strategy, route ObservationConstructors.strategy,
  route ObservationRegion.strategy]

/-- Give each referenced head one turn before trying its siblings. Skip
    and preference apply to exact tags, independently for factor and law.
    Keep one route beyond the budget so site can report the cutoff. -/
private def packRoutes (groups : Array (Array Pack)) (kind : String)
    (limit : Limits) : Array (String × Pack) := Id.run do
  let mut preferred := #[]
  let mut rounds : Array (Array (String × Pack)) := #[]
  let wanted := limit.prefer.filter (fun tag => tag.startsWith kind && !limit.skip.contains tag)
  for group in groups do
    let mut turn := 0
    for p in group do
      if turn > limit.attempts && wanted.isNone then break
      let tag := kind ++ p.laws[0]!.toString
      if limit.skip.contains tag then continue
      if wanted == some tag then
        preferred := preferred.push (tag,p)
        continue
      if turn > limit.attempts then continue
      if turn == rounds.size then rounds := rounds.push #[]
      rounds := rounds.modify turn (·.push (tag,p))
      turn := turn + 1
  return (preferred ++ rounds.flatten).take (limit.attempts + 1)

private def routes (env : Environment) (d : DefinitionVal) (inbox : Inbox)
    (limit : Limits) : Array (String × Action) := Id.run do
  let mut out := #[]
  let names := d.value.getUsedConstants
  let index := packs.getState env
  let available := if index.isEmpty then #[] else names.filterMap index.find?
  let bank := ObservationBank.strategy
  if bank.candidate env d then
    out := out.push (bank.suffix,fun dst => do
      let (v,h) ← bank.plan d
      publish d dst v h)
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
    for (tag,p) in packRoutes available "factor/" limit do
      out := out.push (tag,fun dst => ObservationFactor.factor d.name dst p.laws)
    for t in ObservationSelector.layouts do
      if limit.explore || limit.prefer == some t.suffix then
        out := out.push (t.suffix,fun dst => do
          let (v,h) ← t.plan d
          promote d dst v h)
  for (tag,p) in packRoutes available "law/" limit do
    out := out.push (tag,fun dst => do
      let (v,h) ← simplify d p
      publish d dst v h)
  for g in localStrategies do
    if g.matches? names env d then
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
          ``List.reverse,``List.range,``Array.foldl,``Array.map,``Array.range,``Nat.testBit].contains n then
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
  let sharing ← if reason.isNone then do
      let .defnInfo result ← getConstInfo dst | throwError "missing alternative {dst}"
      pure (ObservationSharing.analyze d.value result.value)
    else pure none
  let rank ← if reason.isNone then
      pure (some ((← score dst) + (sharing.map (·.penalty)).getD 0))
    else pure none
  return {source := d.name, strategy, elapsedUs := ((← IO.monoNanosNow)-start)/1000,
          reason, candidate := rank.map (fun _ => dst), score := rank, sharing}

/-- A solved callee can expose a stronger optimization in an earlier
    caller. Keep the original plan available if acceleration fails.
    A first-use cache is tried only when no ordinary proposal succeeded. -/
private def loops (dst : Name) (limit : Limits) (candidates : Array DefinitionVal)
    (r : Result) : MetaM Result := do
  let mut r := r
  if limit.blockWidth > 0 && !r.truncated && !limit.skip.contains "block" then
    for d in candidates do
      if r.trials.size ≥ limit.attempts then return {r with truncated := true}
      let target := dst ++ `block
      let note ← IO.mkRef ""
      let changes ← IO.mkRef #[]
      let t ← attempt d target "block" fun goal => do
        let (src,p) ← ObservationBlock.plan d r.cuts goal limit.blockWidth
        let keep := r.cuts.filter (fun change => change.1 != src)
        if keep.size + r.inner ≥ limit.cuts then throwError "no remaining cuts"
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
      !candidates.isEmpty then
    if r.trials.size ≥ limit.attempts then return {r with truncated := true}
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
      if count ≥ limit.wakeups || r.trials.size ≥ limit.attempts || r.cuts.size + r.inner ≥ limit.cuts then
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

private def site (env : Environment) (d : DefinitionVal) (dst : Name) (limit : Limits)
    (inbox : Inbox) (exposedBy : Option Name) (r : Result) :
    MetaM (Result × Option (Nat × Name)) := do
  let mut r := r
  let mut best : Option (Nat × Name) := none
  let mut preferred := false
  -- Retain the diagnostic even when caller propagation is disabled.
  inbox.set none
  for (tag,act) in routes env d inbox limit do
    -- A surviving helper may already have been checked while composing
    -- its caller. Reuse that exact local trial when opening the caller.
    if exposedBy.isSome && r.trials.any (fun t => t.source == d.name &&
        t.strategy == tag && t.exposedBy == exposedBy && t.candidate.isSome) then continue
    if !limit.explore && best.isSome &&
        ["_roundTrip","_bytes","_bounded","_shape","_constructors","_region"].contains tag then continue
    if r.trials.size ≥ limit.attempts then
      r := {r with truncated := true, nextTrial := some ⟨d.name,tag⟩}
      break
    let target := (dst ++ `cut).appendAfter (toString r.trials.size)
    let trial ← attempt d target tag act
    let trial ← if tag == "_abduced" then do
        let pendingOffer ← inbox.get
        pure {trial with needs := (pendingOffer.map (·.missing)).getD #[]}
      else pure trial
    r := {r with trials := r.trials.push {trial with exposedBy}}
    if let some cost := trial.score then
      if !preferred && best.all (fun (prev,_) => cost < prev) then best := some (cost,target)
      if limit.prefer == some tag then
        preferred := true
        best := some (cost,target)
      -- A complete finite observation has no producer left. Avoid
      -- rebuilding the same table through another law pack.
      if !limit.explore && (preferred || tag.startsWith "factor") then break
  return (r,best)

/-- Resume the same search below the first cut after the primary plan is
    settled. Spend only its leftover definition and trial budgets. Shared
    dependencies need one path proving how to expose them, not every path.
    Do not recursively restart propagation or the loop planner. -/
private def uncover (env : Environment) (dst : Name) (limit : Limits) (seen : NameSet)
    (frontier : Array (Name × Name)) (r : Result) : MetaM Result := do
  let mut r := r
  let mut todo := frontier
  let mut seen := seen
  let mut cursor := 0
  let inbox ← IO.mkRef none
  while cursor < todo.size do
    let (n,owner) := todo[cursor]!
    cursor := cursor+1
    if seen.contains n then continue
    seen := seen.insert n
    unless project env n do continue
    let some (.defnInfo d) := env.find? n | continue
    if r.visited ≥ limit.definitions || r.trials.size ≥ limit.attempts then
      return {r with truncated := true}
    r := {r with visited := r.visited+1}
    unless d.safety == .safe && d.levelParams.isEmpty do continue
    if ((Compiler.CSimp.ext.getState env).map.find? n).isSome then continue
    let (next,_) ← site env d dst limit inbox (some owner) r
    r := next
    for dep in d.value.getUsedConstants do todo := todo.push (dep,owner)
  return r

/-- Continue inside a *replacement*, which can retain expensive calls.
    Charge discovery and the enclosing proof to the same budgets. A
    residual trial remains usable on its own if the outer cut is undone.
    Refused composition keeps the already checked outer implementation. -/
private def refineCut (d : DefinitionVal) (target dst : Name) (limit : Limits)
    (r : Result) : MetaM (Result × Name × Bool) := do
  if limit.skip.contains "_compose" then return (r,target,false)
  let remaining := limit.cuts - (r.cuts.size + r.inner + 1)
  let env ← getEnv
  let .defnInfo outer ← getConstInfo target | return (r,target,false)
  let mut todo := outer.value.getUsedConstants
  let mut seen : NameSet := ({} : NameSet).insert d.name
  let mut r := r
  let mut cursor := 0
  let mut cuts := #[]
  let mut stopped := false
  -- Bound unsuccessful scans too. Never traverse the entire import graph.
  let stop := min limit.definitions (r.visited + 48)
  while cursor < todo.size && r.visited < stop &&
      r.trials.size + 2 ≤ limit.attempts && cuts.size < remaining do
    let n := todo[cursor]!
    cursor := cursor + 1
    if seen.contains n then continue
    seen := seen.insert n
    unless project env n do continue
    let some (.defnInfo body) := env.find? n | continue
    r := {r with visited := r.visited+1}
    unless body.safety == .safe && body.levelParams.isEmpty do continue
    if ((Compiler.CSimp.ext.getState env).map.find? n).isSome then continue
    let mut replaced := false
    let names := body.value.getUsedConstants
    for law in residualStrategies do
      if limit.skip.contains law.suffix || !law.matches? names env body then continue
      if r.trials.size + 2 > limit.attempts then
        stopped := true
        break
      let sub := (dst ++ `cut).appendAfter (toString r.trials.size)
      let t ← attempt body sub law.suffix fun x => do
        let (v,h) ← law.plan body
        publish body x v h
      r := {r with trials := r.trials.push {t with exposedBy := some d.name}}
      if t.candidate.isSome then
        cuts := cuts.push (n,sub,sub.appendAfter "_link")
        if let .defnInfo next ← getConstInfo sub then todo := todo ++ next.value.getUsedConstants
        replaced := true
        break
    unless replaced do todo := todo ++ names
  -- A checked cut can still leave project definitions unvisited. The last
  -- attempt must be reserved for composing the proofs. Ignore remaining
  -- builtins and repeats, which could never extend this search.
  for i in [cursor:todo.size] do
    let n := todo[i]!
    if !seen.contains n && project env n && (env.find? n).any (· matches .defnInfo _) then
      stopped := true
      break
  if cuts.isEmpty then return (r,target,stopped)
  let name := target.appendAfter "_refined"
  let child := name ++ `body
  let t ← attempt d name "_compose" fun x => do
    ObservationRelink.relinkInside target child cuts
    let proof ← mkEqTrans (mkConst (target.appendAfter "_link")) (mkConst (child.appendAfter "_link"))
    publish d x (mkConst child) proof
  let trial := {t with components := #[target] ++ cuts.map (·.2.1)}
  r := {r with trials := r.trials.push trial}
  if t.candidate.isNone then return (r,target,stopped)
  return ({r with inner := r.inner + cuts.size},name,stopped)


private def visit (root dst : Name) (limit : Limits) (deeper : Bool) : MetaM Result := do
  let mut frontier := #[]
  let env ← getEnv
  let mut r : Result := {entry := root, selected := root}
  let mut todo := #[root]
  let mut seen : NameSet := {}
  let mut cursor := 0
  let mut pending : Array DefinitionVal := #[]
  let mut residualStopped := false
  let enabled := limit.wakeups > 0 && !limit.skip.contains "_wake" &&
    ObservationLibrary.count env .offer > 0
  let mut parents : Parents := {}
  let mut seeds := #[]
  let inbox ← IO.mkRef none
  while cursor < todo.size && r.visited < limit.definitions && r.trials.size < limit.attempts &&
      r.cuts.size + r.inner < limit.cuts do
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
    let (next,best) ← site env d dst limit inbox none r
    r := next
    if let some (_,target) := best then
      if deeper then
        for dep in d.value.getUsedConstants do frontier := frontier.push (dep,n)
      let (more,final,stopped) ← refineCut d target dst limit r
      residualStopped := residualStopped || stopped
      r := {more with cuts := more.cuts.push (n,final,final.appendAfter "_link")}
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
  -- A local residual limit must not suppress a still-affordable loop trial.
  r := {r with truncated := r.truncated || residualStopped}
  if r.loop.isNone then
    if r.cuts.isEmpty then return r
    let (kept,refused) ← ObservationRelink.relinkSupported root dst r.cuts
    r := {r with cuts := kept, refused}
    if kept.isEmpty then return r
  if !frontier.isEmpty then r ← uncover env dst limit seen frontier r
  let link := dst.appendAfter "_link"
  return {r with selected := dst, link := some link, axioms := ← collectAxioms link}

/-- All speculative state is scoped to the command. If the final
    congruence cannot be checked, leave no usable partial candidate. -/
def optimize (root dst : Name) (limit : Limits := {}) (deeper : Bool := false) : MetaM Result := do
  let start ← IO.monoNanosNow
  if let some why := overrideBlocker? (← getEnv) root then
    return {entry := root, selected := root, refused := #[why], elapsedUs := ((← IO.monoNanosNow)-start)/1000}
  let saved ← saveState
  try
    let r ← withOptions (fun opts => Elab.async.set opts false) do visit root dst limit deeper
    if r.selected != root then
      if let some why := overrideBlocker? (← getEnv) r.selected then
        saved.restore
        return {entry := root, selected := root, refused := #[why], elapsedUs := ((← IO.monoNanosNow)-start)/1000}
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

/-- A module index is stable for this planning invocation. Keep paths local
    to this manifest because the next project can use a different search
    path, visibility level or version of the same module. -/
private abbrev Paths := IO.Ref (Array (Option String))

private def paths (env : Environment) : CoreM Paths :=
  IO.mkRef (Array.replicate env.header.moduleNames.size none)

/-- Select the original imports and additional computational dependencies.
    Imported modules are in topological order, so one reverse pass suffices.
    Resolve paths only on demand, sharing resolutions across candidates. -/
private def modules (cache : Paths) (env : Environment) (app selected : Name) :
    CoreM (Array String) := do
  let names := env.header.moduleNames
  let some top := env.getModuleIdx? app | throwError "missing application module {app}"
  let mut wanted := (Array.replicate names.size false).set! top.toNat true
  let mut seen : NameSet := {}
  let mut todo := #[selected]
  let mut i := 0
  while i < todo.size do
    let n := todo[i]!
    i := i+1
    if seen.contains n then continue
    seen := seen.insert n
    if let some idx := env.getModuleIdxFor? n then
      wanted := wanted.set! idx.toNat true
    else if let some (.defnInfo d) := env.find? n then
      todo := todo ++ d.value.getUsedConstants ++ d.type.getUsedConstants
  for j in [:names.size] do
    let idx := names.size - 1 - j
    if wanted[idx]! then
      for dep in env.header.moduleData[idx]!.imports do
        if let some k := env.getModuleIdx? dep.module then
          wanted := wanted.set! k.toNat true
  let mut files := #[]
  let mut resolved ← cache.get
  for j in [:names.size] do
    if wanted[j]! then
      if let some path := resolved[j]! then
        files := files.push path
      else
        let path := (← findOLean names[j]!).toString
        resolved := resolved.set! j (some path)
        files := files.push path
  cache.set resolved
  return files

/-- An edit is relative to the final selected cut, even when a block
    subsumes a local winner. A revert leaves the original source intact.
    Scores are the local trial's syntactic costs, never summed as an
    estimate of the complete entry's performance. -/
structure Edit where
  source : Name
  strategy : String
  candidate : Option Name := none
  score : Option Nat := none
  deriving ToJson, Inhabited, BEq

private abbrev Moves := Array (Array Edit)

private def undo (n : Name) : Edit := {source := n, strategy := "revert"}

/-- Head of each distinct source first. A replacement hidden behind
    another cut travels with the edit needed to expose it. -/
private def moves (r : Result) (bound : Nat) : Moves × Moves := Id.run do
  let active := r.cuts.map Prod.fst
  let blocked := r.beforeLoop.map Prod.fst
  let block := active.find? (!blocked.contains ·)
  let mut seen : NameSet := {}
  let mut heads : Moves := #[]
  let mut others : Moves := #[]
  for t in r.trials do
    let some alt := t.candidate | continue
    if r.cuts.any (·.2.1 == alt) then continue
    let mut move : Array Edit := #[{source := t.source, strategy := t.strategy,
                                     candidate := some alt, score := t.score}]
    let owner := t.exposedBy.getD t.source
    if t.exposedBy.isSome && active.contains owner then
      move := move.push (undo owner)
    else if blocked.contains owner && !active.contains owner then
      if let some loop := block then move := move.push (undo loop)
    if seen.contains t.source then
      if others.size < bound then others := others.push move
    else
      seen := seen.insert t.source
      heads := heads.push move
      if heads.size == bound then break
  return (heads,others)

private def combine (xs ys : Array Edit) : Option (Array Edit) := do
  let mut out := xs
  for e in ys do
    if let some old := out.find? (·.source == e.source) then
      guard (old == e)
    else
      out := out.push e
  return out

private def offer (r : Result) (bound maxCuts : Nat) (out : Moves) (edits : Array Edit) : Moves :=
  Id.run do
    if out.size ≥ bound || edits.isEmpty then return out
    let kept := r.cuts.filter fun c => !edits.any (·.source == c.1)
    let count := kept.size + (edits.filter (·.candidate.isSome)).size
    -- The unmodified program is already timed as a separate control.
    if count == 0 || count > maxCuts then return out
    if out.any (fun xs => xs.size == edits.size && xs.all edits.contains) then return out
    return out.push edits

/-- Bounded proposals, still requiring strict relinking. Interleave
    individual competitors, growing joint substitutions and omissions,
    neighboring choices of different ranks, and mixed substitutions with
    omissions. No product enumeration. For budget b we retain at most 2b
    local competitors and b omissions and try at most 4b proposals before
    checking ≤ b links. -/
def proposals (r : Result) (budget : Nat) (maxCuts : Nat := 16) : Array (Array Edit) := Id.run do
  let b := min budget 8
  if b == 0 || r.link.isNone then return #[]
  let (heads,others) := moves r b
  let singles := heads ++ others
  let drops := (r.cuts.take b).map fun c => #[undo c.1]
  let joint := if heads.size ≥ 2 then heads else drops
  let mut growing := joint[0]?.getD #[]
  let mut out := #[]
  for i in [:b] do
    if out.size ≥ b then break
    if let some move := singles[i]? then out := offer r b maxCuts out move
    if let some step := joint[i+1]? then
      if let some next := combine growing step then
        growing := next
        out := offer r b maxCuts out next
    else if let some pair := (do combine (← singles[i]?) (← singles[i+1]?)) then
      out := offer r b maxCuts out pair
    if let some drop := drops[i]? then out := offer r b maxCuts out drop
    if i > 0 && !singles.isEmpty && !drops.isEmpty then
      if let some mixed := combine singles[(i-1)%singles.size]! drops[i%drops.size]! then
        out := offer r b maxCuts out mixed
  return out

/-- Rebuild from the original graph in the environment of this result.
    Dropping unsupported changes would test a different proposal. -/
def relinkEdits (r : Result) (dst : Name) (edits : Array Edit) : MetaM Unit := do
  let mut cuts := r.cuts
  let mut seen : NameSet := {}
  if edits.isEmpty then throwError "no edits to relink"
  for e in edits do
    if seen.contains e.source then throwError "conflicting edits at {e.source}"
    seen := seen.insert e.source
    let kept := cuts.filter (·.1 != e.source)
    if let some alt := e.candidate then
      unless r.trials.any (fun t => t.source == e.source && t.strategy == e.strategy &&
          t.candidate == some alt && t.reason.isNone) do
        throwError "no such local trial for {e.source}"
      cuts := kept.push (e.source,alt,alt.appendAfter "_link")
    else
      unless e.strategy == "revert" && kept.size < cuts.size do
        throwError "nothing to revert at {e.source}"
      cuts := kept
  ObservationRelink.relink r.entry dst cuts
  if let some (n,why) := overrideBlocker? (← getEnv) dst then
    throwError "cannot relink through {n} · {why}"

structure Variant where
  edits : Array Edit
  linked : Except String (Name × Array String)

instance : ToJson Variant where
  toJson v :=
    let t := v.edits[0]!
    let fields := [("source",toJson t.source),("strategy",toJson t.strategy),
                   ("score",toJson t.score),("edits",toJson v.edits)]
    match v.linked with
    | .ok (dst,files) => Json.mkObj <| fields ++ [("entry",toJson dst),("inputs",toJson files),
        ("link",toJson (dst.appendAfter "_link"))]
    | .error msg => Json.mkObj <| fields ++ [("refused",toJson msg)]

structure Manifest where
  plan : Result
  inputs : Array String
  originalInputs : Array String
  alternatives : Array Variant
  deriving ToJson

/-- No cost prediction enters this theorem. Both branches must implement
    the same entry at every input, even outside the measured range. -/
theorem switch_eq (f left right : Nat → Nat) (threshold : Nat)
    (hl : f = left) (hr : f = right) :
    f = fun x => if x < threshold then left x else right x := by
  rw [← hl, ← hr]
  simp

/-- Reuse already checked entry links in the current module. An arbitrary
    name from the timing log cannot be used as an implementation. -/
def Manifest.switch (m : Manifest) (app left right : Name) (threshold : Nat) :
    MetaM (Name × Array String) := do
  let root := m.plan.entry
  for entry in [root,left,right] do
    if let some (n,why) := overrideBlocker? (← getEnv) entry then
      throwError "cannot switch through {n} · {why}"
  let .defnInfo d ← getConstInfo root | throwError "expected a definition"
  let witness := fun (n : Name) => do
    if n == root then return ← mkEqRefl (mkConst root)
    unless (m.plan.selected == n && m.plan.link.isSome) ||
        m.alternatives.any (fun v => v.linked.toOption.any (·.1 == n)) do
      throwError "unlinked implementation {n}"
    return mkConst (n.appendAfter "_link")
  let proof := mkAppN (mkConst ``switch_eq) #[mkConst root,mkConst left,mkConst right,
    mkNatLit threshold,← witness left,← witness right]
  let some (_,_,value) := (← inferType proof).eq? | throwError "expected a dispatcher equation"
  let target := m.plan.selected.appendAfter "_dispatch"
  publish d target value proof
  let env ← getEnv
  return (target,← modules (← paths env) env app target)

private def variants (cache : Paths) (app : Name) (r : Result) (budget maxCuts : Nat) : MetaM (Array Variant) := do
  let mut out := #[]
  for edits in proposals r budget maxCuts do
    let dst := r.selected.appendAfter s!"_alt{out.size}"
    let saved ← saveState
    try
      relinkEdits r dst edits
      let files ← modules cache (← getEnv) app dst
      out := out.push ⟨edits,.ok (dst,files)⟩
    catch ex =>
      saved.restore
      if let .internal .. := ex then throw ex
      if ex.isRuntime then throw ex
      out := out.push ⟨edits,.error ((← ex.toMessageData.toString).take 240).toString⟩
  return out

/-- Used by tools/SinterOptimize.lean. The manifest is emitted only
    after the proposed link passes the kernel. -/
def manifest (app root dst : Name) (limit : Limits := {})
    (alternatives : Nat := 0) : MetaM Manifest := do
  let env ← getEnv
  unless (env.getModuleIdx? app).isSome do throwError "missing application module {app}"
  unless env.contains root do throwError "unknown entry {root}"
  let r ← optimize root dst limit (alternatives > 0 && limit.explore)
  let cache ← paths env
  let choices ← variants cache app r alternatives limit.cuts
  let original ← modules cache env app root
  let selected ← if r.selected == root then pure original else modules cache (← getEnv) app r.selected
  return ⟨r,selected,original,choices⟩

def build (app root dst : Name) (report : System.FilePath) (limit : Limits := {})
    (alternatives : Nat := 0) : MetaM Unit := do
  IO.FS.writeFile report (toJson (← manifest app root dst limit alternatives)).compress

end Sinter.Elab.ObservationAuto
