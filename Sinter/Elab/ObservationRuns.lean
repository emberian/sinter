-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationRuns
import Sinter.Elab.ObservationSynthesis

/-! Detect adjacent-run array builders from their implementation. Test
    the candidate on symbolic constructor cases, including an open tail.
    Replacing only the function head preserves strict lets at its caller.
    No library name, generated helper name or concrete key is required. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationRuns
open Lean Meta Sinter.Core.Observation.Runs

private def possible (env : Environment) (n : Name) : Bool := Id.run do
  let some (.defnInfo f) := env.find? n | return false
  if f.safety != .safe || f.value.approxDepth > 96 ||
      !f.type.getForallBody.isAppOfArity ``Array 1 then return false
  return (f.value.find? (·.isConstOf ``List.foldl)).isSome

def candidate (env : Environment) (d : DefinitionVal) : Bool :=
  d.safety == .safe && d.levelParams.isEmpty && d.value.getUsedConstants.any (possible env)

/-- Elaborate exactly the three premises of ofListFold. Kernel conversion
    may refuse an opaque body or a slightly different update function. -/
private def recover (source : Expr) : MetaM (Expr × Expr) := do
  let mut pf ← mkAppM ``ofListFold #[source]
  for _ in [:3] do
    let .forallE _ premise .. ← inferType pf | throwError "expected a run equation"
    let h ← forallTelescope premise fun args eq => do
      let some (_,l,r) := eq.eq? | throwError "expected equality"
      match Kernel.isDefEq (← getEnv) (← getLCtx) l r with
      | .ok true => mkLambdaFVars args (← mkEqRefl r)
      | .error .interrupted => throwInterruptException
      | _ => throwError "not an adjacent-run fold"
    pf := mkApp pf h
  let some (_,_,v) := (← inferType pf).eq? | throwError "expected a function equality"
  return (v,pf)

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  unless d.safety == .safe && d.levelParams.isEmpty do throwError "expected a safe monomorphic client"
  let env ← getEnv
  let names := d.value.getUsedConstants.filter (possible env)
  if names.isEmpty then throwError "no array producer"
  let found ← IO.mkRef (#[] : Array Expr)
  d.value.forEach fun e => do
    if !e.isApp || e.appFn!.hasLooseBVars then return
    let some f := e.getAppFn.constName? | return
    if !names.contains f || (← found.get).size ≥ 8 then return
    -- Count fully applied producers only. Their implicit type and
    -- equality arguments alone cannot supply a run observation.
    let some info := env.find? f | return
    if e.getAppNumArgs != info.type.getForallArity then return
    let fn := e.appFn!
    if !(← found.get).contains fn then found.modify (·.push fn)
  for fn in ← found.get do
    let some (v,pf) ← observing? (recover fn) | continue
    let replace := fun value => d.value.replace fun e => if e == fn then some value else none
    let ctx ← withLocalDeclD `producer (← inferType fn) fun p => mkLambdaFVars #[p] (replace p)
    return (replace v,← mkCongrArg ctx pf)
  throwError "no supported array run fold"

def strategy : ObservationSynthesis.Strategy := ⟨"_runs", candidate, plan⟩

end Sinter.Elab.ObservationRuns
