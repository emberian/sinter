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

private def success (proof : Expr) (remaining : Nat) : Answer :=
  {proof := some proof, remaining}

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

private def joinMissing (a b : Array Expr) :=
  b.foldl (fun xs x => if xs.contains x then xs else xs.push x) a

/-- Cycles block this particular derivation. An independent provider
    can still solve the same goal. Do not prefer circular explanations. -/
private def better (path : List Expr) (best : Option Answer) (trial : Answer) : Option Answer :=
  if trial.missing.isEmpty || trial.missing.any path.contains then best else
    match best with
    | none => some trial
    | some prev =>
      if trial.missing.size < prev.missing.size then some trial else best

private abbrev Recur := Expr → Nat → MetaM Answer

/-- Match the conclusion first. Recurse only on ground premises. A
    provider with an unconstrained variable is not a license to guess. -/
private def applyProvider (recur : Recur) (goal : Expr) (name : Name)
    (budget : Nat) : MetaM (Option Answer) := withoutModifyingState <| withNewMCtxDepth do
  let thm ← mkConstWithFreshMVarLevels name
  let (args,_,conclusion) ← forallMetaTelescope (← inferType thm)
  unless ← withReducible (isDefEq conclusion goal) do return none
  let mut pending := #[]
  for arg in args do
    if ← arg.mvarId!.isAssigned then continue
    let premise ← instantiateMVars (← inferType arg)
    if premise.hasMVar || !(← isProp premise) then return none
    pending := pending.push (arg,premise)
  let mut out : Answer := {remaining := budget, used := #[name]}
  for (arg,premise) in pending do
    let ans ← recur premise out.remaining
    out := {out with
      remaining := ans.remaining, used := out.used ++ ans.used, reused := out.reused + ans.reused
      missing := joinMissing out.missing ans.missing, exhausted := ans.exhausted}
    -- A prefix of a conjunction is not a sufficient condition.
    if ans.exhausted then return some (miss goal out.remaining true)
    if let some pf := ans.proof then arg.mvarId!.assign pf
  if !out.missing.isEmpty then return some out
  let pf ← instantiateMVars (mkAppN thm args)
  if pf.hasMVar then return some (miss goal out.remaining)
  unless ← isDefEq (← inferType pf) goal do return some (miss goal out.remaining)
  return some {out with proof := some pf}

private def search (goal : Expr) (budget : Nat) (path : List Expr) (recur : Recur) :
    MetaM Answer := do
  if budget == 0 then return miss goal 0 true
  let mut left := budget - 1
  if path.contains goal then return miss goal left
  let head := ObservationLibrary.head? goal
  for h in ← getLCtx do
    if h.isImplementationDetail || h.type.hasMVar then continue
    unless ← isProp h.type do continue
    if left == 0 then return miss goal 0 true
    left := left - 1
    if h.type == goal || (← isDefEq h.type goal) then
      return success h.toExpr left
  if let some (_,x,y) ← matchEq? goal then
    if left == 0 then return miss goal 0 true
    left := left - 1
    if ← isDefEq x y then return success (← mkEqRefl x) left
  let mut best := none
  if let some key := head then
    for name in ObservationLibrary.supplies (← getEnv) key do
      if left == 0 then return {best.getD (miss goal 0) with remaining := 0, exhausted := true}
      left := left - 1
      if let some ans ← applyProvider recur goal name left then
        left := ans.remaining
        if ans.proof.isSome then return ans
        if ans.exhausted then
          return {best.getD ans with remaining := left, exhausted := true}
        best := better (goal :: path) best ans
  if !goal.hasFVar then
    if left == 0 then return {best.getD (miss goal 0) with remaining := 0, exhausted := true}
    left := left - 1
    if let some pf ← closedDecision goal then return success pf left
  return {(best.getD (miss goal left)) with remaining := left}

/-- Only successful, fully instantiated subproofs are reusable within
    this one local context. Retain the proof DAG, without recursively
    copying the trace at each hit. A hit still costs one visit. -/
private def bounded (memo : IO.Ref (Std.HashMap Expr Expr)) : Nat → List Expr → Recur
  | 0, _, goal, budget => pure (miss goal budget true)
  | depth+1, path, goal, budget => do
    if budget == 0 then return miss goal 0 true
    if let some pf := (← memo.get)[goal]? then
      return {proof := some pf, remaining := budget-1, reused := 1}
    let out ← search goal budget path (bounded memo depth (goal :: path))
    if let some pf := out.proof then
      if !pf.hasMVar && !pf.hasLooseBVars then memo.modify (·.insert goal pf)
    return out

private def capHeartbeats {α : Type} (n : Nat) (x : MetaM α) : MetaM α :=
  controlAt CoreM fun run =>
    withReader (fun (ctx : Core.Context) => {ctx with maxHeartbeats := n}) (run x)

/-- Charge one unit per goal and one per attempted edge (including
    failures). Independent depth and heartbeat caps protect against
    growing terms, expensive definitional equality and closed decisions.
    The caller may share a budget across sites by threading remaining. -/
def solve (goal : Expr) (budget : Nat) : MetaM Answer := do
  let goal ← instantiateMVars goal
  if goal.hasMVar || goal.hasLooseBVars then return {remaining := budget}
  let used := (← IO.getNumHeartbeats) - (← getInitHeartbeats)
  let limit ← getMaxHeartbeats
  let cap := used + 2000000
  let cap := if limit == 0 then cap else min cap limit
  withoutModifyingState <| withNewMCtxDepth <| tryCatchRuntimeEx
    (capHeartbeats cap do
      if !(← isProp goal) then return {remaining := budget}
      let out ← bounded (← IO.mkRef {}) 32 [] goal budget
      if let some pf := out.proof then
        if pf.hasMVar || pf.hasLooseBVars then return miss goal out.remaining
        check pf
        unless ← isDefEq (← inferType pf) goal do return miss goal out.remaining
      return out)
    fun ex => do
      if ex.isMaxHeartbeat || ex.isMaxRecDepth then return miss goal 0 true
      throw ex

end Sinter.Elab.ObservationDischarge
