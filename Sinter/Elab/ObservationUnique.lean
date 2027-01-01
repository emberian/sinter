-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationUnique
import Sinter.Elab.ObservationSynthesis

/-! Eliminate repeated membership searches only when an ascending sort
supplies the proof of the input order. Keep shared lets intact. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationUnique
open Lean Meta Sinter.Core.Observation

private def site? (e : Expr) : Option (Expr × Expr) := do
  let (sort,erase) ← match e with
    | .letE _ _ sort body _ =>
      if body.isAppOfArity ``List.eraseDups 3 && body.appArg! == mkBVar 0 then
        some (sort,body.appFn!)
      else none
    | _ =>
      if e.isAppOfArity ``List.eraseDups 3 then some (e.appArg!,e.appFn!) else none
  guard (sort.isAppOfArity ``List.mergeSort 3 && sort.getAppArgs[0]!.isConstOf ``Nat)
  guard (!sort.appArg!.hasLooseBVars && !erase.hasLooseBVars)
  return (sort,erase)

private def candidate (env : Environment) (d : DefinitionVal) : Bool :=
  d.safety == .safe && d.levelParams.isEmpty && d.value.approxDepth ≤ 128 &&
    (d.value.find? fun e => (site? e).isSome).isSome &&
    ObservationSynthesis.ordinary env d.name

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  unless candidate (← getEnv) d do throwError "expected sort then deduplication"
  let some op := d.value.find? (fun e => (site? e).isSome) | unreachable!
  let some (sort,erase) := site? op | unreachable!
  let h := mkConst ``Unique.unique_eq
  let some (_,lhs,rhs) := (← inferType h).eq? | unreachable!
  let template := lhs.bindingBody!
  -- Demand the exact standard comparison and equality dictionaries.
  -- Definitional aliases can carry other runtime implementations.
  unless template.appFn! == erase && template.appArg!.appArg! == sort.appArg! do
    throwError "nonstandard equality or order"
  let input := sort.appFn!.appArg!
  let replace := fun f => d.value.replace fun e => if e == op then some (mkApp f input) else none
  let ctx ← withLocalDeclD `unique (← inferType rhs) fun f => mkLambdaFVars #[f] (replace f)
  return (replace rhs,← mkCongrArg ctx h)

def strategy : ObservationSynthesis.Strategy := ⟨"_unique",candidate,plan⟩

end Sinter.Elab.ObservationUnique
