-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Meta.Eqns
import Lean.Meta.Tactic.Cases
import Lean.Meta.Tactic.Generalize
import Sinter.Elab.ObservationSynthesis
import Sinter.Core.ObservationParse
import Sinter.Core.ObservationSpine

/-!
# Derive a terminal observation from the actual traversal

The search identifies a list action and a final observer by following
arguments through transparent definitions. The action must implement a
monadic traversal accumulating characters in an array. We generalize its
continuation and the cursor before solving the empty, exhausted, match
and mismatch cases. Alternatives have a further obligation to restart
at the original cursor after failure.

The generated proof is local to one client. Neither the equations of a
particular parser nor its step function's name are part of the strategy.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationParse
open Lean Meta Std
open Sinter.Core.Observation.Parse

private def project (env : Environment) (n : Name) : Bool := Id.run do
  if let some i := env.getModuleIdxFor? n then
    if [`Init,`Std,`Lean].contains env.header.moduleNames[i.toNat]!.getRoot then return false
  return true

/-- Check the original parser operands before reduction can erase a
    redirected wrapper, matcher or instance from the residual expression. -/
private def screen (roots : Array Expr) : MetaM Unit := do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := roots.flatMap (·.getUsedConstants)
  let mut i := 0
  while i < todo.size do
    if todo.size > 8192 || seen.size > 128 then throwError "parser dependency limit"
    let n := todo[i]!
    i := i + 1
    if seen.contains n || !project env n then continue
    seen := seen.insert n
    unless ObservationSynthesis.ordinary env n do throwError "redirected parser dependency {n}"
    if let some (.defnInfo d) := env.find? n then
      unless d.safety == .safe do throwError "unsafe parser dependency {n}"
      todo := todo ++ d.value.getUsedConstants

/-- Look up just the equations beneath the action and the observer.
    For productive iterators, expose the first step through the public
    equation of a possibly private well-founded function. Expanding its
    recursion machinery would obscure this boundary. -/
private def collect (roots : Array Expr) : MetaM SimpTheorems := do
  let env ← getEnv
  let mut laws : SimpTheorems := {}
  for n in [``next, ``bind, ``pure, ``Functor.map,``HOrElse.hOrElse,``OrElse.orElse,``Iter.toIterM,
        ``IterM.toIter,``Id.run,``IterM.Step.toPure,``IterStep.mapIterator] do
    laws := laws.addDeclToUnfoldCore n
  for n in [``Iter.step_eq,``Shrink.inflate_deflate,``eq_self,``dite_true,``dite_false,
        ``Bool.false_eq_true,``ite_true,``ite_false] do
    laws ← laws.addConst n
  let mut seen : NameSet := {}
  let mut todo := roots.flatMap (·.getUsedConstants)
  let mut i := 0
  while i < todo.size do
    if todo.size > 8192 || seen.size > 128 then throwError "parser dependency limit"
    let n := todo[i]!
    i := i+1
    if seen.contains n || !project env n || (← isMatcher n) then continue
    seen := seen.insert n
    let some (.defnInfo d) := env.find? n | continue
    if d.type.getForallBody.isSort then continue
    if isInstanceCore env n && !d.type.getForallBody.isAppOf ``Iterator then continue
    if d.safety != .safe then throwError "unsafe {n}"
    if let some eqs ← getEqnsFor? n then
      let mut found := false
      for eq in eqs do
        let e ← getConstInfo eq
        if e.type.getUsedConstants.contains ``Iter.step then
          laws ← laws.addConst eq
          found := true
      if found then continue
    laws := laws.addDeclToUnfoldCore n
    if d.type.getForallBody.isAppOf ``Iterator then continue
    todo := todo ++ d.value.getUsedConstants
  return laws

/-- A stuck call to an unknown continuation may produce either a success
    or a failure. Generalize the whole call before splitting on its result,
    so both sides of the equation see the same reply. -/
private def close (g : MVarId) (fuel : Nat) : MetaM Unit := g.withContext do
  if (← observing? g.refl).isSome then return
  let k+1 := fuel | throwError "parser reply case budget exhausted"
  let t ← g.getType
  let some e := t.find? (fun x => x.isApp && x.getAppFn.isFVar && !x.hasLooseBVars)
    | throwError "unresolved cursor equation"
  let (ids,h) ← g.generalize #[{expr := e}] .all
  for sub in ← h.cases ids[0]! do close sub.mvarId k

private def solve (ty : Expr) (rules : SimpTheorems) : MetaM Expr := do
  forallTelescope ty fun xs prop => do
    let mut laws := rules
    for x in xs do
      if ← isProp (← inferType x) then laws ← laws.add (.fvar x.fvarId!) #[] x
    let ctx ← Simp.mkContext (config := {maxSteps := 10000})
      (simpTheorems := #[laws]) (congrTheorems := ← getSimpCongrTheorems)
    let g ← mkFreshExprSyntheticOpaqueMVar prop
    let (some goal,_) ← simpTarget g.mvarId! ctx | mkLambdaFVars xs (← instantiateMVars g)
    close goal 3
    mkLambdaFVars xs (← instantiateMVars g)

/-- Expose the terminal observer at an arbitrary cursor. The concrete
    parser is an operand, and the cursor has to originate at the start
    of the supplied slice. Inline thin wrappers until both are exposed.
    The original expression and recovered observer are checked by conversion. -/
private def observer (run parser arrVar : Expr) : MetaM Expr := do
  let env ← getEnv
  withLocalDeclD `text (mkConst ``String) fun text =>
    withLocalDeclD `slice (mkConst ``String.Slice) fun s => do
      let posTy ← mkAppM ``String.Slice.Pos #[s]
      let start ← mkAppM ``String.Slice.startPos #[s]
      let whole ← mkAppM ``String.toSlice #[text]
      withLocalDeclD `pos posTy fun pos => do
        let mut e := mkApp2 run parser text
        for _ in [:8] do
          e := e.replace fun t => if t == whole then some s else none
          let cursor := e.replace fun t => if t == start then some pos else none
          if cursor.containsFVar pos.fvarId! && !cursor.containsFVar text.fvarId! then
            return ← mkLambdaFVars #[arrVar,s,pos] cursor
          let next ← transform e (pre := fun a => do
            if a.isApp && (a.appArg! == text || a.appArg! == s) &&
                a.getAppFn.constName?.any (project env) then
              if let some v ← unfoldDefinition? a then return .done v
            return .continue)
          if e == next then break
          e ← zetaReduce next
        throwError "unrecognized initial cursor"

/-- Recover a single traversal over an arbitrary token list. The loop
    is replaced by a variable even when enclosed by maps and binds. If
    the remainder still needs the pattern, this interface is insufficient. -/
private def derive (run pat : Expr) : MetaM Expr := do
  let env ← getEnv
  let list ← mkAppM ``List #[mkConst ``Char]
  withLocalDeclD `pattern list fun arg => do
    let mut op := mkApp pat arg
    for _ in [:5] do
      op ← transform op (pre := fun a => do
        if a.isApp && a.containsFVar arg.fvarId! && a.getAppFn.constName?.any (project env) then
          if let some v ← unfoldDefinition? a then return .done v
        return .continue)
      op ← zetaReduce op
      if (op.find? (·.isAppOf ``forIn)).isSome then break
    let some loop := op.find? (fun a => a.isAppOfArity ``forIn 8 && !a.hasLooseBVars)
      | throwError "no iteration"
    let action := loop.appArg!
    let m := loop.getAppArgs[0]!
    let arr ← mkAppM ``Array #[mkConst ``Char]
    withLocalDeclD `acc (mkApp m arr) fun arrVar => do
      let parser := op.replace fun e => if e == loop then some arrVar else none
      if parser.containsFVar arg.fvarId! then throwError "pattern escapes"
      let read ← observer run parser arrVar
      if read.hasLooseBVars || read.hasFVar || action.hasLooseBVars || action.hasFVar then
        throwError "unexpected capture"
      let rules ← collect #[action,read]
      let inst ← synthInstance (mkApp (mkConst ``Monad [0,0]) m)
      let mut proof := mkAppN (mkConst ``observe) #[m,inst,action,read]
      -- The four premises of Parse.observe precede pattern and input.
      for _ in [:4] do
        let .forallE _ ty .. ← whnf (← inferType proof) | throwError "missing premise"
        proof := mkApp proof (← solve ty rules)
      return proof

private def terminal (call : Expr) : MetaM Expr := do
  let run := call.appFn!.appFn!
  let parser := call.appFn!.appArg!
  let choice := parser.isAppOfArity ``HOrElse.hOrElse 6
  let lhs := if choice then parser.appFn!.appArg! else parser
  unless lhs.isApp && (← isDefEq (← inferType lhs.appArg!)
      (mkApp (mkConst ``List [0]) (mkConst ``Char))) do throwError "not a list action"
  let pat := lhs.appFn!
  if pat.hasFVar || run.hasFVar then throwError "open parser"
  screen #[run,parser]
  let each ← derive run pat
  if choice then
    let alt := parser.appFn!.appFn!
    let rhs := (mkApp parser.appArg! (mkConst ``Unit.unit)).headBeta
    unless rhs.isApp && lhs.appFn! == rhs.appFn! && !alt.hasFVar do throwError "different parsers"
    let pf ← mkAppM ``ordered #[pat,run,alt,each]
    let .forallE _ ty .. ← whnf (← inferType pf) | throwError "missing alternative premise"
    let rules ← collect #[run,alt]
    let reset ← solve ty rules
    return mkApp pf reset
  else mkAppM ``single #[pat,run,each]

private def possible (e : Expr) : Bool :=
  e.isApp && e.appFn!.isApp && e.appArg!.isAppOfArity ``String.ofList 1 &&
    e.appFn!.appArg!.isApp && !e.hasLooseBVars

def candidate (_ : Environment) (d : DefinitionVal) : Bool :=
  (d.value.find? (·.isAppOfArity ``String.ofList 1)).isSome

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  unless d.safety == .safe && d.levelParams.isEmpty do throwError "expected a safe monomorphic client"
  unless ObservationSynthesis.ordinary (← getEnv) d.name do throwError "redirected client"
  let (pf,distribution) ← withTransparency .all <| forallTelescope d.type fun xs _ => do
    let body ← zetaReduce (mkAppN d.value xs).headBeta
    let some call := body.find? possible | throwError "no terminal call"
    unless ← isDefEq (← inferType call) (mkConst ``Result) do
      throwError "expected a list result with a trivial error"
    let proof ← terminal call
    let some e := body.find? (fun t => t.isApp && t.appFn!.isApp && t.appFn!.appFn!.isApp &&
        t.appFn!.appFn!.appArg! == call) | return (proof,none)
    let k := e.appFn!.appFn!.appFn!
    if k.hasFVar || k.hasLooseBVars then return (proof,none)
    return (proof, ← observing? (mkAppM ``handle #[k]))
  if pf.hasFVar || pf.hasMVar || pf.hasLooseBVars then throwError "open certificate"
  -- This derivation is closed. Run the kernel checker directly before
  -- using it as a simplifier rule. Publication still checks the final link.
  match Kernel.check (← getEnv) {} pf with
  | .ok _ => pure ()
  | .error .interrupted => throwInterruptException
  | .error ex => throwError "invalid parser proof {ex.toMessageData (← getOptions)}"
  let mut rules : SimpTheorems := {}
  let id := Origin.other `derived
  rules ← rules.add id #[] pf
  if let some h := distribution then rules ← rules.add (.other `terminal) #[] h
  for n in [``cancel,``List.isPrefixOf_cons_cons,``List.isPrefixOf_nil_left,``Bool.and_true,``handle,
            ``List.foldl_append,``List.foldl_cons,``List.foldl_nil,``List.foldl_map,
            ``Sinter.Core.Observation.Spine.foldRange] do
    rules ← rules.addConst n
  let ctx ← Simp.mkContext (config := {maxSteps := 3000})
    (simpTheorems := #[rules]) (congrTheorems := ← getSimpCongrTheorems)
  let (r,stats) ← Meta.simp d.value ctx
  unless r.expr != d.value && stats.usedTheorems.toArray.contains id do
    throwError "no terminal observation transported"
  return (r.expr,← r.getProof)

def strategy : ObservationSynthesis.Strategy := ⟨"_parse",candidate,plan⟩
end Sinter.Elab.ObservationParse
