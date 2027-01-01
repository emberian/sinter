-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationIndex
import Sinter.Elab.ObservationSynthesis
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr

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

private def lookup (e : Expr) : Bool :=
  e.isAppOfArity ``GetElem?.getElem! 8 &&
    e.getAppArgs[4]!.isAppOfArity ``List.instGetElem?NatLtLength 1

private def candidate (env : Environment) (d : DefinitionVal) : Bool :=
  d.safety == .safe && d.levelParams.isEmpty && d.value.approxDepth ≤ 128 &&
    (d.value.find? lookup).isSome && (d.value.find? fun e => (callback? e).isSome).isSome &&
    !isExtern env d.name && (Compiler.getImplementedBy? env d.name).isNone &&
    ((Compiler.CSimp.ext.getState env).map.find? d.name).isNone

private def binding? (e : Expr) : Option (Expr × Expr) :=
  match e with
  | .letE _ ty _ body _ | .lam _ ty body _ =>
    if ty.isAppOfArity ``List 1 && ty.getAppFn.constLevels! == [.zero] &&
        !ty.hasLooseBVars then some (ty,body)
    else none
  | _ => none

private def repeated? (body xs : Expr) : Option Expr := do
  let loop ← body.find? fun e => Id.run do
    let some f := callback? e | return false
    return f.containsFVar xs.fvarId! &&
      (f.find? fun t => lookup t && t.appFn!.appArg! == xs).isSome
  let f ← callback? loop
  let first ← f.find? fun t => lookup t && t.appFn!.appArg! == xs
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
    let some reader := repeated? opened xs | return none
    let elem := ty.appArg!
    let inst := reader.appArg!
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
    let h ← mkCongrArg ctx (mkApp2 (mkConst ``Index.read_eq) elem inst)
    withLocalDeclD `table arrayTy fun a => do
      let read := mkApp3 (mkConst ``Index.read) elem inst a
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
