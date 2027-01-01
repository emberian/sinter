-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationSort
import Sinter.Elab.ObservationSynthesis

/-! Recognize the standard ascending Nat order, directly or on a
projection. Reordered comparisons must not evaluate arbitrary user
functions. All proposals link to the original sort by congruence. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationSort
open Lean Meta Sinter.Core.Observation

private def key? (env : Environment) (op : Expr) : Option Expr := do
  guard (op.isAppOfArity ``List.mergeSort 3 && op.getAppFn.constLevels! == [.zero])
  let cmp := op.appArg!
  guard (!cmp.hasLooseBVars)
  let .lam n ty (.lam _ _ d _) _ := cmp | none
  guard (d.isAppOfArity ``Decidable.decide 2 && d.appArg!.isAppOfArity ``Nat.decLe 2)
  let left := d.appArg!.appFn!.appArg!
  let right := d.appArg!.appArg!
  if left == mkBVar 1 && right == mkBVar 0 then
    guard (ty.isConstOf ``Nat)
  else
    guard (left.isApp && left.appArg! == mkBVar 1 && !left.appFn!.hasLooseBVars)
    guard (right == mkApp left.appFn! (mkBVar 0))
    let some proj := left.getAppFn.constName? | none
    guard ((env.getProjectionFnInfo? proj).isSome && ObservationSynthesis.ordinary env proj)
  return mkLambda n .default ty right

private def candidate (env : Environment) (d : DefinitionVal) : Bool :=
  d.safety == .safe && d.levelParams.isEmpty && d.value.approxDepth ≤ 128 &&
    (d.value.find? fun e => (key? env e).isSome).isSome && ObservationSynthesis.ordinary env d.name

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  let env ← getEnv
  unless candidate env d do throwError "no pure Nat sort"
  let some op := d.value.find? (fun e => (key? env e).isSome) | unreachable!
  let some key := key? env op | unreachable!
  let ty := op.getAppArgs[0]!
  let input := op.getAppArgs[1]!
  let law := if ty.isConstOf ``Nat then mkConst ``Sort.numbers_eq
    else mkApp2 (mkConst ``Sort.byKey_eq) ty key
  let some (_,lhs,rhs) := (← inferType law).eq? | unreachable!
  let list := mkApp (mkConst ``List [.zero]) ty
  let actual := mkLambda `xs .default list
    (mkApp3 op.getAppFn ty (mkBVar 0) op.appArg!)
  match Kernel.isDefEq env {} actual lhs with
  | .ok true => pure ()
  | .error .interrupted => throwInterruptException
  | _ => throwError "nonstandard ordering"
  let replace := fun f => d.value.replace fun e => if e == op then some (mkApp f input) else none
  let ctx ← withLocalDeclD `sort (← mkArrow list list) fun f => mkLambdaFVars #[f] (replace f)
  return (replace rhs,← mkCongrArg ctx law)

def strategy : ObservationSynthesis.Strategy := ⟨"_sort",candidate,plan⟩

end Sinter.Elab.ObservationSort
