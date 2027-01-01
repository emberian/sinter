-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationReplace
import Sinter.Elab.ObservationSynthesis
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr

/-! Specialize singleton string patterns without interpreting the receiver.
Check the actual searcher against the law, then fuse adjacent operations
when each emits at most one character per input character. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationReplace
open Lean Meta Sinter.Core.Observation

private def site (e : Expr) : Bool := Id.run do
  unless e.isAppOfArity ``String.replace 10 do return false
  let args := e.getAppArgs
  let .lit (.strVal pat) := args[7]! | return false
  let .lit (.strVal _) := args[9]! | return false
  return pat.utf8ByteSize ≤ 4 && pat.length == 1 &&
    args[0]!.isConstOf ``String && args[4]!.isConstOf ``String

private def candidate (env : Environment) (d : DefinitionVal) : Bool :=
  d.safety == .safe && d.levelParams.isEmpty && d.value.approxDepth ≤ 128 &&
    (d.value.find? site).isSome && !isExtern env d.name &&
    (Compiler.getImplementedBy? env d.name).isNone &&
    ((Compiler.CSimp.ext.getState env).map.find? d.name).isNone

private def transport (value op input rule : Expr) : MetaM (Expr × Expr) := do
  let some (_,_,rhs) := (← inferType rule).eq? | unreachable!
  let replace := fun x => value.replace fun e =>
    if e == op then some (mkApp x input).headBeta else none
  let ctx ← withLocalDeclD `rewrite (← mkArrow (mkConst ``String) (mkConst ``String)) fun x =>
    mkLambdaFVars #[x] (replace x)
  return (replace rhs,← mkCongrArg ctx rule)

private def rewrite (value op : Expr) : MetaM (Expr × Expr) := do
  let args := op.getAppArgs
  let .lit (.strVal pat) := args[7]! | unreachable!
  let .lit (.strVal r) := args[9]! | unreachable!
  let [c] := pat.toList | unreachable!
  let law := if r.utf8ByteSize ≤ 4 && r.length ≤ 1 then
      mkApp2 (mkConst ``Replace.one_eq) (toExpr c) (toExpr r.toList.head?)
    else mkApp2 (mkConst ``Replace.replace_eq) (toExpr c) args[9]!
  if (args.set! 6 (mkStrLit "")).any (·.hasLooseBVars) then throwError "open searcher"
  let actual := mkLambda `s .default (mkConst ``String) (mkAppN op.getAppFn (args.set! 6 (.bvar 0)))
  let some (_,lhs,_) := (← inferType law).eq? | unreachable!
  -- A definitionally equal alias can carry its own runtime implementation.
  -- Match the iterator, ToSlice and searcher heads from the theorem itself.
  unless lhs.isLambda && lhs.bindingBody!.isAppOfArity ``String.replace 10 do
    throwError "unexpected replacement law"
  let standard := lhs.bindingBody!.getAppArgs
  for i in [1,2,3,5,8] do
    unless args[i]!.getAppFn == standard[i]!.getAppFn do throwError "custom searcher"
  match Kernel.isDefEq (← getEnv) {} lhs actual with
  | .ok true => transport value op args[6]! law
  | .error .interrupted => throwInterruptException
  | _ => throwError "nonstandard searcher"

private def pair (e : Expr) : Bool :=
  e.isAppOfArity ``Replace.filter 2 && e.appArg!.isAppOfArity ``Replace.filter 2 &&
    !e.appFn!.hasLooseBVars && !e.appArg!.appFn!.hasLooseBVars

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  unless candidate (← getEnv) d do throwError "no singleton pattern"
  let mut value := d.value
  let mut proof := none
  for _ in [:8] do
    let some op := value.find? site | break
    let (out,h) ← rewrite value op
    proof ← match proof with
      | none => pure (some h)
      | some p => some <$> mkEqTrans p h
    value := out
  let some h := proof | throwError "no singleton substitution"
  -- Only fuse the pure literal substitutions constructed above.
  if (d.value.find? (·.isConstOf ``Replace.filter)).isSome then return (value,h)
  let mut eq := h
  for _ in [:7] do
    let some op := value.find? pair | break
    let inner := op.appArg!
    let fuse := mkApp2 (mkConst ``Replace.fuse) inner.appFn!.appArg! op.appFn!.appArg!
    let (out,h') ← transport value op inner.appArg! fuse
    eq ← mkEqTrans eq h'
    value := out
  return (value,eq)

def strategy : ObservationSynthesis.Strategy := ⟨"_replace",candidate,plan⟩

end Sinter.Elab.ObservationReplace
