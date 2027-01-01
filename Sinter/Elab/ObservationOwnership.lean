-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationOwnership
import Sinter.Elab.ObservationSynthesis

/-!
# Expose the commit point of an optional state update

The failure continuation can return the original record, directly or
as an argument. Keeping that record over a call makes its buffer shared
when the callee writes. Expose the guard and optional read first. Only
their success continuation builds the updated record.

The rule is a pure equality. It neither proves uniqueness nor suppresses
a copy-on-write check. A real alias still has to keep its own snapshot.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationOwnership
open Lean Meta

private def writes (e : Expr) : Bool :=
  (e.find? fun t => t.isConst && [
    `Array.set!, `Array.set, `Array.setIfInBounds, `Array.swap, `Array.push, `Array.pop,
    `ByteArray.set!, `ByteArray.set, `ByteArray.push
  ].contains t.constName!).isSome

private def ordinary (env : Environment) (d : DefinitionVal) : Bool :=
  d.safety == .safe && ObservationSynthesis.ordinary env d.name

private def transition (env : Environment) (a : Expr) : Bool := Id.run do
  if !a.isApp then return false
  let some n := a.getAppFn.constName? | return false
  let some (.defnInfo d) := env.find? n | return false
  return d.value.approxDepth ≤ 64 && d.type.getForallArity == a.getAppNumArgs &&
    d.type.getForallBody.isAppOfArity ``Option 1 && ordinary env d && writes d.value

private def matchesSite (env : Environment) (e : Expr) : Bool := Id.run do
  let some m := isMatcherAppCore? env e | return false
  if m.numDiscrs != 1 || m.arity != e.getAppNumArgs then return false
  return transition env e.getAppArgs[m.numParams+1]!

private def hasSite (env : Environment) (e : Expr) : Bool :=
  (e.find? (matchesSite env)).isSome

/-- A source definition may store the real computation in the step of
    a bounded loop. Keep the recursor intact, including the original
    history argument. Expose just the supplied kernel step at this site. -/
private def step? (env : Environment) (e : Expr) : Option Expr := do
  guard (e.isAppOfArity ``Nat.brecOn 3)
  let .const n [] := e.appArg!.getAppFn | none
  let some (.defnInfo f) := env.find? n | none
  guard (f.value.approxDepth ≤ 96 && ordinary env f && hasSite env f.value)
  guard (e.appArg!.getAppArgs.all fun a => a.isBVar || a.isFVar)
  return (mkAppN f.value e.appArg!.getAppArgs).headBeta

def candidate (env : Environment) (d : DefinitionVal) : Bool :=
  d.levelParams.isEmpty && d.value.approxDepth ≤ 96 && ordinary env d &&
    (hasSite env d.value || (d.value.find? fun e => (step? env e).isSome).isSome)

/-- Reduce only the administrative matches whose constructor is now
    available. Leave strict bindings in the chosen branch in place. -/
private def reduce : Nat → Expr → MetaM Expr
  | 0, _ => throwError "owner match reduction limit"
  | n+1, e => do
    let e := e.consumeMData.headBeta
    let some m ← matchMatcherApp? e true | return e
    for x in m.discrs do
      let some name := x.getAppFn.constName? | return e
      let some (.ctorInfo _) := (← getEnv).find? name | return e
    if let some v ← reduceRecMatcher? e then return ← reduce n v
    return e

private def option (e : Expr) : MetaM Expr := do
  let t ← whnf (← inferType e)
  unless t.isAppOfArity ``Option 1 do throwError "expected option"
  return t.appArg!

private def known (x y : Expr) : MetaM Unit := do
  match Kernel.isDefEq (← getEnv) (← getLCtx) x y with
  | .ok true => pure ()
  | .error .interrupted => throwInterruptException
  | _ => throwError "the proposed ownership split failed conversion"

/-- Preserve shared calculations (e.g. a physical slot index) after
    the guard. Hoisting these could force an invalid read on failure. -/
private def underLets (k : Expr → MetaM (Expr × Expr)) :
    Nat → Expr → MetaM (Expr × Expr)
  | 0, _ => throwError "transition binding limit"
  | fuel+1, e => do
    let .letE n t v b nondep := e | return ← k e
    withLetDecl n t v (nondep := nondep) fun x => do
      let (value,h) ← underLets k fuel (b.instantiate1 x)
      return (.letE n t v (value.abstract #[x]) nondep, .letE n t v (h.abstract #[x]) nondep)


/-- An update must survive exactly once, including in the unshared
    syntax tree. Reject an observer duplicating the new state, and
    payload computations which the observer might otherwise discard. -/
private def oneUpdate (state item payload hit : Expr) : MetaM Unit := do
  let next ← if payload.getAppFn == state.getAppFn then pure payload
    else if payload.isAppOfArity ``Prod.mk 4 && payload.appFn!.appArg! == item then
      pure payload.appArg!
    else throwError "expected a state or a read item and its successor state"
  unless next.getAppFn == state.getAppFn && writes next do
    throwError "expected an updated record"
  let mut todo := [hit]
  let mut found := false
  for _ in [:512] do
    let e :: rest := todo | break
    if e == next then
      if found then throwError "the observer duplicates the update"
      found := true
      todo := rest
    else
      todo := match e with
        | .app f a => f :: a :: rest
        | .letE _ _ v b _ => v :: b :: rest
        | .lam _ _ b _ | .mdata _ b | .proj _ _ b => b :: rest
        | _ => rest
  unless found && todo.isEmpty do throwError "no bounded single use of the updated record"

private def laws (callback call state result : Expr) : MetaM (Expr × Expr) := do
  let .const op us := call.getAppFn | throwError "expected a named transition"
  let .defnInfo d ← getConstInfo op | throwError "missing transition body"
  let base := mkAppN (d.value.instantiateLevelParams d.levelParams us) call.getAppArgs
  let test ← reduce 8 base
  unless test.isAppOfArity ``ite 5 do throwError "expected an update guard"
  let args := test.getAppArgs
  unless args[3]!.isAppOfArity ``Option.none 1 do throwError "guard must return none"
  let β ← option call
  let fail ← reduce 8 (mkApp callback (mkApp (mkConst ``Option.none [0]) β))
  unless fail == state || (fail.isApp && fail.appArg! == state) do
    throwError "fallback does not preserve the state"
  let (dispatch,proof) ← underLets (fun branch => do
    let some inner ← matchMatcherApp? branch true | throwError "expected an optional read"
    let #[read] := inner.discrs | throwError "expected a single read"
    let α ← option read
    let apply := fun v => {inner with discrs := #[v]}.toExpr
    let missed ← reduce 8 (apply (mkApp (mkConst ``Option.none [0]) α))
    unless missed.isAppOfArity ``Option.none 1 do throwError "failed read must return none"
    let (make,hit) ← withLocalDeclD `item α fun a => do
      let success ← reduce 8 (apply (mkApp2 (mkConst ``Option.some [0]) α a))
      unless success.isAppOfArity ``Option.some 2 do throwError "successful read must return some"
      let hit ← reduce 8 (mkApp callback success)
      oneUpdate state a success.appArg! hit
      return (← mkLambdaFVars #[a] success.appArg!,← mkLambdaFVars #[a] hit)
    let dispatch := mkApp5 (mkConst ``Option.casesOn [1,0]) α
      (mkLambda `_ .default (mkApp (mkConst ``Option [0]) α) result) read fail hit
    let proof ← mkAppM ``Sinter.Core.Observation.Ownership.transport #[callback,args[1]!,args[2]!,read,make]
    return (dispatch,proof)) 9 args[4]!
  let value := mkApp5 (mkConst ``ite [1]) result args[1]! args[2]! fail dispatch
  let some (_,lhs,rhs) := (← whnf (← inferType proof)).eq? | throwError "wrong theorem"
  known lhs (mkApp callback call)
  known rhs value
  return (value,proof)

/-- Open the incoming record once. Its components are ordinary binders
    on both branches and the proof quantifies over all of them. -/
private def route (e : Expr) : MetaM (Expr × Expr) := do
  let some m ← matchMatcherApp? e | throwError "expected a match"
  let #[call] := m.discrs | throwError "expected one scrutinee"
  let q := call.appArg!
  unless q.isFVar do throwError "owner must be a local value"
  for arg in call.appFn!.getAppArgs do
    unless !arg.containsFVar q.fvarId! && (arg.isFVar || arg.isConst || arg.isLit || (← isType arg)) do
      throwError "transition inputs must already be available"
  let σ ← whnf (← inferType q)
  let result ← inferType e
  if result.containsFVar q.fvarId! then throwError "dependent observer"
  unless (m.alts.filter (·.containsFVar q.fvarId!)).size == 1 do
    throwError "expected a single predecessor use across alternatives"
  let .const typeName us := σ.getAppFn | throwError "expected a record"
  let .inductInfo info ← getConstInfo typeName | throwError "expected a record"
  let [ctor] := info.ctors | throwError "expected a single constructor"
  unless info.numIndices == 0 do throwError "indexed record"
  let fields := mkAppN (mkConst ctor us) σ.getAppArgs
  let body := fun x => e.replaceFVar q x
  let (step,lemma) ← forallTelescope (← inferType fields) fun xs _ => do
    unless 0 < xs.size && xs.size ≤ 12 do throwError "unsupported record width"
    let state := mkAppN fields xs
    let request := call.replaceFVar q state
    let callback ← withLocalDeclD `result (← inferType request) fun y =>
      mkLambdaFVars #[y] ((body state).replace fun t => if t == request then some y else none)
    let (answer,h) ← laws callback request state result
    return (← mkLambdaFVars xs answer,← mkLambdaFVars xs h)
  let cases := fun u => mkAppN (mkConst (mkCasesOnName typeName) (u::us)) σ.getAppArgs
  let apply := mkApp (cases 1) (mkLambda `_ .default σ result)
  let alt := fun x => mkApp2 apply x step
  let motive ← withLocalDeclD `state σ fun x => do
    mkLambdaFVars #[x] (← mkEq (body x) (alt x))
  let proof := mkApp3 (cases 0) motive q lemma
  known (← inferType proof) (← mkEq e (alt q))
  return (alt q,proof)

/-- Decisions around the update often map a field out of an optional
read and immediately ask for a fallback. Expose its two continuations
before worker selection. Only ordinary projections occur on this path. -/
private def observe? (env : Environment) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOfArity ``Option.getD 3 do return none
  let mapped := e.appFn!.appArg!
  unless mapped.isAppOfArity ``Option.map 4 do return none
  let f := mapped.appFn!.appArg!
  let some name := f.getAppFn.constName? | return none
  let some info := env.getProjectionFnInfo? name | return none
  unless f.getAppNumArgs == info.numParams && ObservationSynthesis.ordinary env name do return none
  if hasSite env e then return none
  let h ← mkAppM ``Sinter.Core.Observation.Ownership.decideMap #[f,mapped.appArg!,e.appArg!]
  let some (_,_,rhs) := (← inferType h).eq? | return none
  return some (rhs,h)

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  let env ← getEnv
  unless candidate env d do throwError "no consuming option update"
  let source := d.value.replace fun e => do
    let step ← step? env e
    return mkApp e.appFn! step
  -- Opening a recursive kernel step also exposes a shell that can be
  -- reused by its recursive edge. Keep the preceding optional observer
  -- separate there: a shared payload can otherwise take that reuse site.
  let direct := source == d.value
  let hits ← IO.mkRef 0
  let ctx ← Simp.mkContext (config := {maxSteps := 4000,zeta := false,zetaDelta := false,iota := false})
    (congrTheorems := ← getSimpCongrTheorems)
  let (r,_) ← Simp.main source ctx (methods := {pre := fun e => do
    if direct then
      if let some (v,h) ← observe? env e then return .done {expr := v, proof? := some h}
    unless matchesSite env e && (← hits.get) < 8 do return .continue
    let (v,h) ← withTransparency .all (route e)
    hits.modify (· + 1)
    return .done {expr := v,proof? := some h}})
  if (← hits.get) == 0 then throwError "no supported ownership transition"
  return (r.expr,← r.getProof)

def strategy : ObservationSynthesis.Strategy := ⟨"_ownership",candidate,plan⟩
end Sinter.Elab.ObservationOwnership
