-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationLibrary

/-! Backchain from a concrete source obligation. A supply that would
work under additional conditions is useful even if those conditions
cannot be proved here. Only a complete proof can discharge a goal. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationDischarge
open Lean Meta

structure Answer where
  proof : Option Expr := none
  remaining : Nat
  /-- Preorder of the successful derivation, or the tentative route
      leading to the reported premises. Excludes discarded branches. -/
  used : Array Name := #[]
  /-- A sufficient conjunction for one route, never assumed as facts.
      Every expression is scoped to the caller. -/
  missing : Array Expr := #[]
  exhausted : Bool := false
  reused : Nat := 0
  deriving Inhabited

private def miss (goal : Expr) (n : Nat) (exhausted := false) : Answer :=
  {remaining := n, missing := #[goal], exhausted}

/-- A candidate may instantiate its own fresh variables only. Any
    evidence escaping the sandbox must be fully instantiated. -/
private def isolated {α : Type} (act : MetaM (Option α)) : MetaM (Option α) :=
  withoutModifyingState <| withNewMCtxDepth do
    try act
    catch ex =>
      if ex.isRuntime then throw ex
      if let .internal .. := ex then throw ex
      return none

private def closedDecision (goal : Expr) : MetaM (Option Expr) := isolated do
  -- A named guard may wrap a decidable proposition without exporting
  -- its own instance. Use the same proposition up to definitional equality.
  let (p,decision) ← match ← observing? (mkDecide goal) with
    | some d => pure (goal,d)
    | none => do
      let some body ← unfoldDefinition? goal | return none
      pure (body,← mkDecide body)
  unless ← isDefEq decision (mkConst ``Bool.true) do return none
  let pf ← instantiateMVars (← mkDecideProof p)
  if pf.hasMVar || pf.hasFVar then return none
  check pf
  return some pf

private abbrev Recur := Expr → Nat → MetaM Answer

private def capHeartbeats {α : Type} (n : Nat) (x : MetaM α) : MetaM α :=
  controlAt CoreM fun run =>
    withReader (fun (ctx : Core.Context) => {ctx with maxHeartbeats := n}) (run x)

/-- Charge one unit per goal and one per attempted edge (including
    failures). Independent depth and heartbeat caps protect against
    growing terms, expensive definitional equality and closed decisions.
    The caller may share a budget across sites by threading remaining. -/
private def protect (goal : Expr) (budget : Nat) (act : Recur) : MetaM Answer := do
  let goal ← instantiateMVars goal
  if goal.hasMVar || goal.hasLooseBVars then return {remaining := budget}
  let used := (← IO.getNumHeartbeats) - (← getInitHeartbeats)
  let limit ← getMaxHeartbeats
  let cap := used + 2000000
  let cap := if limit == 0 then cap else min cap limit
  withoutModifyingState <| withNewMCtxDepth <| tryCatchRuntimeEx
    (capHeartbeats cap do
      if !(← isProp goal) then return {remaining := budget}
      let out ← act goal budget
      if let some pf := out.proof then
        if pf.hasMVar || pf.hasLooseBVars then return miss goal out.remaining
        check pf
        unless ← isDefEq (← inferType pf) goal do return miss goal out.remaining
      return out)
    fun ex => do
      if ex.isMaxHeartbeat || ex.isMaxRecDepth then return miss goal 0 true
      throw ex

/-! ## Tabled resolution of ground propositions

Demand drives expansion. A table cell is scheduled exactly once and holds
all rules waiting for it. Each successful cell fires once. Cycles without
a seed cannot fire. The table lives for one call, so local hypotheses,
universe assignments and temporary alternatives never cross that call.
There are no answer substitutions to enumerate in this fragment.
-/

namespace Tabled

/-- Public diagnostics count the whole search, including dead alternatives.
    The Answer.used trace counts only the chosen proof or conditional route. -/
structure Stats where
  goals : Nat := 0
  waits : Nat := 0
  wakes : Nat := 0
  lets : Nat := 0
  deriving Repr, Inhabited

/-- Left entries are ground arguments. Right entries request the proof
    for a ground premise. No fresh metavariable may enter the table. -/
private structure Rule where
  name : Name
  fn : Expr
  args : Array (Expr ⊕ Expr)
  needs : Array Expr
  deriving Inhabited

private def matchRule (goal : Expr) (name : Name) : MetaM (Option Rule) := isolated do
  let thm ← mkConstWithFreshMVarLevels name
  let (params,_,target) ← forallMetaTelescope (← inferType thm)
  unless ← withReducible (isDefEq target goal) do return none
  let fn ← instantiateMVars thm
  if fn.hasMVar then return none
  let mut args := #[]
  let mut needs := #[]
  for x in params do
    if ← x.mvarId!.isAssigned then
      let v ← instantiateMVars x
      if v.hasMVar then return none
      args := args.push (.inl v)
    else
      let p ← instantiateMVars (← inferType x)
      if p.hasMVar || !(← isProp p) then return none
      args := args.push (.inr p)
      needs := needs.push p
  return some ⟨name,fn,args,needs⟩

private inductive Evidence where
  | requested
  | fact (proof : Expr)
  | via (rule : Rule)
  deriving Inhabited

private structure Cell where
  answer : Option Evidence := none
  waits : Array Nat := #[]
  branched : Bool := false
  deriving Inhabited

private structure Wait where
  parent : Expr
  rule : Rule
  left : Nat
  deriving Inhabited

private structure Chart where
  left : Nat
  cells : Std.HashMap Expr Cell := {}
  /-- FIFO queues of demanded and answered subgoals respectively. -/
  demanded : Array (Expr × Nat) := #[]
  answers : Array Expr := #[]
  cursor : Nat := 0
  continuations : Array Wait := #[]
  cutoff : Bool := false
  reused : Nat := 0
  stats : Stats := {}
  deriving Inhabited

private abbrev M := StateT Chart MetaM

private def spend : M Bool := do
  if (← get).left == 0 then
    modify fun s => {s with cutoff := true}
    return false
  modify fun s => {s with left := s.left-1}
  return true

private def cell (p : Expr) : M Cell := do
  return (← get).cells.getD p {}

private def edit (p : Expr) (f : Cell → Cell) : M Unit :=
  modify fun s => {s with cells := s.cells.modify p f}

private def demand (p : Expr) (depth : Nat) : M Bool := do
  unless ← spend do return false
  if (← get).cells.contains p then
    modify fun s => {s with reused := s.reused+1}
  else
    modify fun s => {s with
      cells := s.cells.insert p {}
      demanded := s.demanded.push (p,depth)
      stats := {s.stats with goals := s.stats.goals+1}}
  return true

private def answer (p : Expr) (ev : Evidence) : M Unit := do
  if (← cell p).answer.isSome then return
  edit p fun c => {c with answer := some ev}
  modify fun s => {s with answers := s.answers.push p}

/-- Every edge prepaid one visit on insertion. A waiting conjunction
    decrements once per occurrence, including repeated premises. -/
private def propagate : M Unit := do
  while (← get).cursor < (← get).answers.size do
    let s ← get
    let p := s.answers[s.cursor]!
    modify fun t => {t with cursor := t.cursor+1}
    for i in (← cell p).waits do
      let w := (← get).continuations[i]!
      if (← cell w.parent).answer.isSome then continue
      modify fun t => {t with
        continuations := t.continuations.modify i (fun v => {v with left := v.left-1})
        stats := {t.stats with wakes := t.stats.wakes+1}}
      if w.left == 1 then answer w.parent (.via w.rule)

private def subscribe (p : Expr) (depth : Nat) (r : Rule) : M Unit := do
  let mut missing := #[]
  for sub in r.needs do
    unless ← demand sub (depth+1) do return
    if (← cell sub).answer.isNone then missing := missing.push sub
  if missing.isEmpty then
    answer p (.via r)
    return
  let i := (← get).continuations.size
  modify fun s => {s with
    continuations := s.continuations.push ⟨p,r,missing.size⟩
    stats := {s.stats with waits := s.stats.waits + missing.size}}
  edit p fun c => {c with branched := true}
  for sub in missing do edit sub fun c => {c with waits := c.waits.push i}

private def expand (p : Expr) (depth : Nat) : M Unit := do
  if depth ≥ 32 then
    modify fun s => {s with cutoff := true}
    return
  for h in ← getLCtx do
    if h.isImplementationDetail || h.type.hasMVar then continue
    unless ← isProp h.type do continue
    unless ← spend do return
    if h.type == p || (← isDefEq h.type p) then
      answer p (.fact h.toExpr)
      return
  if let some (_,x,y) ← matchEq? p then
    unless ← spend do return
    if ← isDefEq x y then
      answer p (.fact (← mkEqRefl x))
      return
  if let some key := ObservationLibrary.head? p then
    for name in ObservationLibrary.supplies (← getEnv) key do
      unless ← spend do return
      if let some rule ← matchRule p name then
        subscribe p depth rule
        if (← cell p).answer.isSome then return

private def saturate (root : Expr) : M Unit := do
  unless ← demand root 0 do return
  let mut i := 0
  while i < (← get).demanded.size do
    let (p,k) := (← get).demanded[i]!
    i := i+1
    expand p k
    propagate
    if (← cell root).answer.isSome then return
    if (← get).cutoff && (← get).left == 0 then return
  -- Delay expensive closed decisions until cheap positive inference
  -- quiesces. Start with leaves, letting their proofs wake parents.
  for (p,_) in (← get).demanded.reverse do
    if p.hasFVar || (← cell p).answer.isSome then continue
    unless ← spend do return
    if let some pf ← closedDecision p then
      answer p (.fact pf)
      propagate
      if (← cell root).answer.isSome then return


private structure Route where
  seen : ExprSet
  used : Array Name
  missing : Array Expr

/-- Record each chosen cell once. Never expand a shared proof tree
    to extract a trace, even when the route is conditional. -/
private def route (s : Chart) (root : Expr) : Option Route := do
  let mut missing := #[]
  let mut used := #[]
  let mut seen : ExprSet := {}
  let mut todo := [root]
  while !todo.isEmpty do
    let p::rest := todo | break
    todo := rest
    if seen.contains p then continue
    seen := seen.insert p
    let ev ← (← s.cells[p]?).answer
    match ev with
    | .requested => missing := missing.push p
    | .via r =>
      used := used.push r.name
      todo := r.needs.toList ++ todo
    | .fact _ => pure ()
  return ⟨seen,used,missing⟩

/-- Dependency order is the order of publication. Each non-root
    proof gets one let binding. Never install a hypothetical leaf. -/
private def certificate (s : Chart) (root : Expr) : Option (Expr × Array Name × Nat) := do
  let selected ← route s root
  let mut slots : Std.HashMap Expr Nat := {}
  let mut bindings : Array (Expr × Expr) := #[]
  for p in s.answers do
    unless selected.seen.contains p do continue
    let ev ← (← s.cells[p]?).answer
    let term ← match ev with
      | .requested => none
      | .fact pf => pure pf
      | .via r => do
        let args ← r.args.mapM fun a => do
          match a with
          | .inl x => pure x
          | .inr sub =>
            let j ← slots[sub]?
            pure (mkBVar (bindings.size - j - 1))
        pure (mkAppN r.fn args)
    if p == root then
      let pf := bindings.foldr (fun (ty,v) b => Expr.letE `evidence ty v b false) term
      return (pf,selected.used,bindings.size)
    slots := slots.insert p bindings.size
    bindings := bindings.push (p,term)
  none

/-- Propagate hypothetical leaves in a private copy of a quiescent
    chart. This reuses the waiting graph to recover even a condition
    behind a recursive component. Prefer open facts to closed blockers
    (including False). No circular route can fire without a leaf.
    A conditional answer is replayed under precisely these hypotheses
    by ObservationAbduction before it can become a theorem. -/
private def explain (root : Expr) : M Answer := do
  let s ← get
  if s.cutoff then return miss root s.left true
  for openFirst in [true,false] do
    for (p,_) in s.demanded do
      if p.hasFVar != openFirst then continue
      let c ← cell p
      unless c.branched || c.answer.isSome do answer p .requested
    propagate
    if let some r := route (← get) root then
      unless r.missing.isEmpty do
        return {remaining := s.left, used := r.used, missing := r.missing}
  return miss root s.left

private def result (root : Expr) (budget : Nat) (stats : IO.Ref Stats) : MetaM Answer := do
  let (_,s) ← (saturate root).run {left := budget}
  stats.set s.stats
  let some (proof,used,n) := certificate s root | return (← (explain root).run s).1
  stats.set {s.stats with lets := n}
  return {remaining := s.left, proof := some proof, used, reused := s.reused}

end Tabled

/-- One unit per demanded goal occurrence, including reused ones, plus
    one per attempted local, provider, equality or decision edge. A wait
    reserves its eventual wake when the premise is demanded. -/
def solveTabledWithStats (goal : Expr) (budget : Nat) : MetaM (Answer × Tabled.Stats) := do
  let stats ← IO.mkRef ({} : Tabled.Stats)
  let a ← protect goal budget fun g left => Tabled.result g left stats
  return (a,← stats.get)

def solveTabled (goal : Expr) (budget : Nat) : MetaM Answer := do
  return (← solveTabledWithStats goal budget).1

def solve (goal : Expr) (budget : Nat) : MetaM Answer := solveTabled goal budget

end Sinter.Elab.ObservationDischarge
