-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Meta.Reduce
import Sinter.Elab.ObservationSynthesis

/-! Evaluate a pure scalar observation of a constructor expression under
a binder. Keep the payload symbolic. Reject an expansion that retains
constructors from the source language or duplicates an unknown function. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationConstructors
open Lean Meta

private def project (env : Environment) (n : Name) : Bool :=
  !(env.getModuleIdxFor? n).any fun i =>
    [`Init,`Std,`Lean].contains env.header.moduleNames[i.toNat]!.getRoot

private def constructed (env : Environment) (e : Expr) : Bool := Id.run do
  let some n := e.getAppFn.constName? | return false
  let some (.ctorInfo c) := env.find? n | return false
  return project env n && c.numFields != 0 && e.getAppNumArgs == c.numParams + c.numFields

def candidate (env : Environment) (d : DefinitionVal) : Bool :=
  d.levelParams.isEmpty && d.value.approxDepth ≤ 96 &&
    (d.value.find? (constructed env)).isSome

private def scalar (e : Expr) : Bool :=
  e.isConstOf ``Nat || e.isConstOf ``Int || e.isConstOf ``Bool

private def numeric (n : Name) : Bool :=
  [`Int,`HAdd,`HMul,`HDiv,`HSub,`HMod,`Neg,`OfNat,`BEq,`LT,`LE].contains n.getRoot ||
    [``Nat.add,``Nat.sub,``Nat.mul,``Nat.mod,``Nat.div].contains n

private def specialize (env : Environment) (e : Expr) : MetaM (Option Expr) := do
  let some name := e.getAppFn.constName? | return none
  -- Replacing a projection on a shared record can extend the lifetime
  -- of its parent through a later destructive update. Leave field
  -- selection and ownership together in the native lowering.
  unless project env name && (env.getProjectionFnInfo? name).isNone do return none
  let some (.defnInfo f) := env.find? name | return none
  unless f.safety == .safe && e.getAppNumArgs == f.type.getForallArity do return none
  let mut args := e.getAppArgs
  let mut hit := false
  for i in [:args.size] do
    let mut v := args[i]!
    if v.isFVar then
      if let some val ← v.fvarId!.getValue? true then
        if constructed env val then v := val
    if constructed env v then
      args := args.set! i v
      hit := true
  unless hit && scalar (← whnf (← inferType e)) do return none
  let original := mkAppN e.getAppFn args
  -- Only data with inert scalar operands may be re-evaluated.
  if (original.find? fun x =>
      if let some n := x.getAppFn.constName? then
        (env.find? n).any fun info => info.isPartial || info.isUnsafe ||
          [`sorryAx,`panic,`panicWithPos,`dbgTrace,`dbgTraceIfShared].contains n
      else x.isApp && x.getAppFn.isFVar).isSome then return none
  let calls ← IO.mkRef 0
  let out ← withTransparency .all <| withOptions (fun o => o.setBool `smartUnfolding false) <|
    withCanUnfoldPred (fun _ info => do
      if numeric info.name || info.isPartial || info.isUnsafe then return false
      calls.modify (· + 1)
      if (← calls.get) > 512 then throwError "constructor reduction limit"
      return true) do Meta.reduce original
  if out == original || out.approxDepth > 24 then return none
  -- A dependent interpreter can leave its type family in implicit
  -- parameters such as the domain of HAdd. Resolve those parameters
  -- before handing the scalar expression to representation analysis.
  let out ← Meta.transform out (pre := fun a => do
    if let .const n _ := a.getAppFn then
      if a.isApp && project env n && (← isType a) then
        let t ← whnf a
        if scalar t then return .done t
    return .continue)
  let count ← IO.mkRef 0
  out.forEach fun x => do
    count.modify (·+1)
    if (← count.get) > 64 then throwError "scalar residual too large"
    if let .const n _ := x then
      if project env n || (env.find? n).any (fun k => k matches .recInfo _) then
        throwError "opaque residual"
  return some out

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  let env ← getEnv
  unless d.safety == .safe && candidate env d do throwError "no constructor client"
  let wins ← IO.mkRef 0
  let visited ← IO.mkRef 0
  let out ← Meta.transform d.value (usedLetOnly := true) (pre := fun e => do
    visited.modify (·+1)
    if (← visited.get) > 1024 then throwError "expression visit limit"
    if e.isApp then
      if let some v ← specialize env e then
        wins.modify (·+1)
        return .done v
    return .continue)
  if (← wins.get) == 0 then throwError "no scalar result"
  match Kernel.isDefEq env {} d.value out with
  | .ok true => return (out,← mkEqRefl out)
  | .error .interrupted => throwInterruptException
  | _ => throwError "scalar result failed conversion"

def strategy : ObservationSynthesis.Strategy := ⟨"_constructors",candidate,plan⟩

end Sinter.Elab.ObservationConstructors
