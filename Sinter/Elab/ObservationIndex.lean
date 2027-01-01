-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationIndex
import Sinter.Elab.ObservationSynthesis

/-! Recognize an immutable list captured by an indexing loop. Use a single
array outside the loop. The reader law proves each change of operation.
The kernel also checks that sharing the conversion and using the array's
size in place of the list's length preserve the resulting expression. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationIndex
open Lean Meta Sinter.Core.Observation

private def callback? (e : Expr) : Option Expr := do
  if !e.isApp || !e.appArg!.isLambda then none
  else if e.isAppOfArity ``ForIn.forIn 8 ||
      (e.getAppNumArgs == 3 && [``List.foldl,``List.foldr,``Array.foldl,``Array.foldr,
        ``List.map,``List.filterMap].contains (e.getAppFn.constName?.getD .anonymous)) then
    some e.appArg!
  else none

/-- Screen the recursor, its step and any generated matcher before
replaying the equations. A computational alias can change observable
behavior even if a kernel equation still reduces to reflexivity. -/
private def structural (env : Environment) (root : Name) : Nat → Name → Bool
  | 0, _ => false
  | depth+1, n => Id.run do
    let some (.defnInfo d) := env.find? n | return false
    unless d.safety == .safe && d.value.approxDepth ≤ 48 && ObservationSynthesis.ordinary env n do return false
    let deps := d.value.getUsedConstants
    if n == root && !deps.contains ``List.brecOn then return false
    if deps.size > 16 then return false
    for dep in deps do
      if [``List,``List.brecOn,``List.below,``List.nil,``List.cons,``List.casesOn,
          ``Nat,``Nat.succ,``Nat.casesOn,``Option,``Option.some,``Option.none,
          ``PProd,``OfNat.ofNat,``instOfNatNat].contains dep then continue
      unless root.isPrefixOf dep && structural env root depth dep do return false
    return true

private def lookup (env : Environment) (e : Expr) : Bool := Id.run do
  if e.isAppOfArity ``GetElem?.getElem! 8 || e.isAppOfArity ``GetElem?.getElem? 7 then
    return e.getAppArgs[4]!.isAppOfArity ``List.instGetElem?NatLtLength 1
  unless e.isApp && e.appFn!.isApp && (e.getAppNumArgs == 2 || e.getAppNumArgs == 3) do
    return false
  -- The captured list is a bound variable in the source and a fresh
  -- free variable during reconstruction. Avoid environment queries for
  -- unrelated applications in loop bodies.
  unless e.appFn!.appArg!.isBVar || e.appFn!.appArg!.isFVar do return false
  let some n := e.getAppFn.constName? | return false
  let some (.defnInfo d) := env.find? n | return false
  return d.type.getForallBody.isAppOfArity ``Option 1 && d.type.getForallArity == e.getAppNumArgs &&
    structural env n 3 n

private def candidate (env : Environment) (d : DefinitionVal) : Bool :=
  d.safety == .safe && d.levelParams.isEmpty && d.value.approxDepth ≤ 128 &&
    (d.value.find? fun e => (callback? e).isSome).isSome &&
    (d.value.find? (lookup env)).isSome && ObservationSynthesis.ordinary env d.name

private def readerLaw (reader elem : Expr) : MetaM (Expr × Expr) := do
  if reader.isAppOf ``GetElem?.getElem! then
    return (mkApp2 (mkConst ``Index.read_eq) elem reader.appArg!,
      mkApp2 (mkConst ``Index.read) elem reader.appArg!)
  let mut pf ← mkAppM ``Index.ofEquations #[reader]
  for _ in [:3] do
    let .forallE _ premise .. ← inferType pf | throwError "expected reader equation"
    let h ← forallTelescope premise fun args eq => do
      let some (_,lhs,rhs) := eq.eq? | throwError "expected equality"
      match Kernel.isDefEq (← getEnv) (← getLCtx) lhs rhs with
      | .ok true => mkLambdaFVars args (← mkEqRefl rhs)
      | .error .interrupted => throwInterruptException
      | _ => throwError "not a total list index"
    pf := mkApp pf h
  return (pf, mkApp (mkConst ``Index.read?) elem)

private def binding? (e : Expr) : Option (Expr × Expr) :=
  match e with
  | .letE _ ty _ body _ | .lam _ ty body _ =>
    if ty.isAppOfArity ``List 1 && ty.getAppFn.constLevels! == [.zero] &&
        !ty.hasLooseBVars then some (ty,body)
    else none
  | _ => none

private def repeated? (env : Environment) (body xs : Expr) : Option Expr := do
  let loop ← body.find? fun e => Id.run do
    let some f := callback? e | return false
    return f.containsFVar xs.fvarId! &&
      (f.find? fun t => lookup env t && t.appFn!.appArg! == xs).isSome
  let f ← callback? loop
  let first ← f.find? fun t => lookup env t && t.appFn!.appArg! == xs
  let reader := first.appFn!.appFn!
  guard (!reader.hasLooseBVars)
  -- Only locally bound positions can change across calls to the step.
  let step := f.instantiate (Array.replicate f.looseBVarRange (mkConst ``Unit.unit))
  let access := mkApp reader xs
  guard (step.find? fun e => e.isApp && e.appFn! == access && e.appArg!.hasLooseBVars).isSome
  return reader

private def propose (value binder ty body : Expr) : MetaM (Option (Expr × Expr)) :=
  withLocalDeclD `source ty fun xs => do
    -- Open only this binder. Keep the numbering of all surrounding
    -- binders unchanged while the fresh locals are in scope.
    let opened := (body.liftLooseBVars 1 1).instantiate1 xs
    let some reader := repeated? (← getEnv) opened xs | return none
    let elem := ty.appArg!
    let some (law,worker) ← observing? (readerLaw reader elem) | return none
    let access := mkApp reader xs
    let arrayTy := mkApp (mkConst ``Array [.zero]) elem
    let convert := mkApp (mkConst ``List.toArray [.zero]) elem
    let plug := fun (term : Expr) => value.replace fun e => if e == binder then some term else none
    let ctx ← withLocalDeclD `read (← inferType reader) fun r => do
      let inside := opened.replace fun e => if e == access then some (mkApp r xs) else none
      let b := inside.abstract #[xs]
      let source := match binder with
        | .letE n _ v _ nd => Expr.letE n ty v b nd
        | .lam n _ _ bi => Expr.lam n ty b bi
        | _ => unreachable!
      mkLambdaFVars #[r] (plug source)
    let h ← mkCongrArg ctx law
    withLocalDeclD `table arrayTy fun a => do
      let read := mkApp worker a
      let size := mkApp2 (mkConst ``Array.size [.zero]) elem a
      let inside := opened.replace fun e =>
        if e == access then some read
        else if e.isAppOfArity ``List.length 2 && e.appArg! == xs then some size
        else none
      -- Do not retain two representations when there are other users.
      if inside.containsFVar xs.fvarId! then return none
      let replacement := match binder with
        | .letE n _ v _ nd => Expr.letE n arrayTy (mkApp convert v) (inside.abstract #[a]) nd
        | .lam n _ _ bi => Expr.lam n ty (.letE `table arrayTy (mkApp convert (.bvar 0))
            ((inside.liftLooseBVars 1 1).abstract #[a]) true) bi
        | _ => unreachable!
      let out := plug replacement
      match Kernel.isDefEq (← getEnv) (← getLCtx) (← inferType h) (← mkEq value out) with
      | .ok true => return some (out,h)
      | .error .interrupted => throwInterruptException
      | _ => throwError "unverified indexed table"

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  unless candidate (← getEnv) d do throwError "expected an indexed loop"
  let binders ← IO.mkRef #[]
  d.value.forEach fun e => do
    if let some (ty,body) := binding? e then
      if (← binders.get).size < 16 then binders.modify (·.push (e,ty,body))
  for (e,ty,body) in ← binders.get do
    if let some result ← propose d.value e ty body then return result
  throwError "no stable list with a changing index"

def strategy : ObservationSynthesis.Strategy := ⟨"_index",candidate,plan⟩

end Sinter.Elab.ObservationIndex
