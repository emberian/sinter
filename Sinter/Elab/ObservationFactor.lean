-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationSelector

/-!
# Factoring a finite observation through an open producer

For a client using `x % 2`, derive a theorem of the form
`∀ x p, p 0 = a → p 1 = b → p (x % 2) = fast x`. A second theorem
instantiates p with the real computation. It may depend on the
source's classical axioms. Neither theorem is a csimp registration.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationFactor
open Lean Meta Elab Command ObservationSelector

private def checkAxioms (n : Name) (allowChoice := false) : MetaM Unit := do
  for ax in ← collectAxioms n do
    unless ax == ``propext || ax == ``Quot.sound || (allowChoice && ax == ``Classical.choice) do
      throwError "{n} depends on {ax}"

/-- Specialization can leave a closed conditional inside a call to
    an opaque function. Select a branch only by kernel reduction. -/
private def selectKnown (e : Expr) : MetaM Expr := do
  Meta.transform e (pre := fun a => do
    if a.isAppOfArity ``ite 5 && !a.hasLooseBVars then
      let args := a.getAppArgs
      let test := mkApp2 (mkConst ``Decidable.decide) args[1]! args[2]!
      match Kernel.whnf (← getEnv) (← getLCtx) test with
      | .ok dec =>
        if dec.isConstOf ``Bool.true then return .visit args[3]!
        if dec.isConstOf ``Bool.false then return .visit args[4]!
      | .error .interrupted => throwInterruptException
      | .error _ => pure ()
    return .continue)

/-- Use only the explicitly supplied equations in the concrete link.
    Their conclusions still have to justify the original expression. -/
private def observe (body : Expr) (laws : Array Name) : MetaM (Expr × Expr) := do
  if laws.isEmpty then return ← literal body
  let mut thms : SimpTheorems := {}
  for law in laws do thms ← thms.addConst law
  let ctx ← Simp.mkContext (config := {maxSteps := 3000})
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r,_) ← Meta.simp body ctx
  let (v,h) ← literal r.expr
  return (v,← mkEqTrans (← r.getProof) h)

private structure Row where
  args : Array Expr
  result : Expr
  proof : Expr

private def tuples : List Key → List (Array Expr)
  | [] => [#[]]
  | k::ks =>
    let rest := tuples ks
    (List.range k.width).flatMap fun i => rest.map (#[mkNatLit i] ++ ·)

/-- The source is abstracted before asking the producer anything. All
    local variables other than the finite selectors stay in its closure. -/
private def producer (body : Expr) (ks : Array Key) : MetaM Expr :=
  withLocalDeclsDND (ks.map fun _ => (`i,mkConst ``Nat)) fun ys => do
    let pairs := ks.zip ys
    let e := body.replace fun t => (pairs.find? fun (k,_) => t == k.term).map Prod.snd
    mkLambdaFVars ys e

/-- Try each selector first. Count the remaining decisions and bindings
    after equal branches have merged. This is a static ranking heuristic,
    bounded by the number of keys, with no re-evaluation of the producer. -/
private def choose (ks : Array Key) (call : Expr) (leaf : Expr → MetaM (Expr × Expr)) :
    MetaM (Expr × Expr) := do
  let mut best := none
  for k in ks do
    let order := k :: ks.toList.filter (fun x => x.term != k.term)
    let (v,h) ← splitBoolWith leaf call order
    let cost ← IO.mkRef 0
    v.forEach fun e => do
      if e.isAppOfArity ``ite 5 || e.isLet then cost.modify (· + 1)
    let score ← cost.get
    if let some (prev,_,_) := best then
      if prev ≤ score then continue
    best := some (score,v,h)
  let some (_,v,h) := best | throwError "no selector"
  -- Sharing an outer quotient cannot force a computation that would
  -- otherwise have been skipped. Avoid hoisting from a conditional arm.
  if let .letE _ _ first _ _ := v then
    if let some k := ks.find? (fun k => k.term == first && !k.input.isFVar) then
      if (ks.filter (fun other => k.input == other.input)).size > 1 then
        return ← withLocalDeclD `base (mkConst ``Nat) fun base => do
          let closed := v.replace fun e => if e == k.input then some base else none
          return (.letE `base (mkConst ``Nat) k.input (closed.abstract #[base]) false,h)
  return (v,h)

private structure Plan where
  value : Expr
  statement : Expr
  transport : Expr
  reduce : Expr
  applyTransport : Expr
  rows : Nat
  evaluated : Nat
  deriving Inhabited

private def propose (d : DefinitionVal) (dst : Name) (laws : Array Name) : MetaM Plan := do
  forallTelescope d.type fun xs _ => do
    let (body,ks,equal) ← prepare d xs
    let p ← producer body ks
    let mut rows := #[]
    let mut answers : Array (Expr × Expr × Expr) := #[]
    for args in tuples ks.toList do
      let request ← selectKnown (mkAppN p args).headBeta
      let (v,h) ← match answers.find? (fun (prev,_,_) => prev == request) with
        | some (_,v,h) => pure (v,h)
        | none => do
          let (v,h) ← observe request laws
          answers := answers.push (request,v,h)
          pure (v,h)
      rows := rows.push (Row.mk args v h)
    let ty ← mkArrowN (ks.map fun _ => mkConst ``Nat) (mkConst ``Nat)
    withLocalDeclD `producer ty fun abstractP => do
      let obligations ← rows.mapM fun row => do
        return (`row,← mkEq (mkAppN abstractP row.args) row.result)
      withLocalDeclsDND obligations fun evidence => do
        let leaf := fun (request : Expr) => do
          let some (row,h) := (rows.zip evidence).find? (fun (r,_) =>
              request == mkAppN abstractP r.args) | throwError "uncovered selector row"
          return (row.result,h)
        let call := mkAppN abstractP (ks.map Key.term)
        let (answer,dispatch) ← choose ks call leaf
        let value ← mkLambdaFVars xs answer
        let binders := (xs.push abstractP) ++ evidence
        let statement ← mkForallFVars binders (← mkEq call (mkAppN (mkConst dst) xs))
        let transport ← mkLambdaFVars binders dispatch
        let instanceArgs := (xs.push p) ++ rows.map Row.proof
        -- The declaration does not exist yet. Build the final application
        -- once the transport has passed the kernel, in the outer caller.
        let use := mkAppN (mkConst (dst.appendAfter "_transport")) instanceArgs
        return ⟨value,statement,transport,← mkLambdaFVars xs equal,← mkLambdaFVars xs use,rows.size,answers.size⟩

private def publish (source dst : Name) (laws : Array Name) : MetaM Unit := do
  let .defnInfo d ← getConstInfo source | throwError "expected a definition"
  unless d.safety == .safe && d.levelParams.isEmpty do
    throwError "expected a safe monomorphic source"
  checkAxioms source true
  let classical := (← collectAxioms source).contains ``Classical.choice
  for l in laws do
    unless (← getConstInfo l).isTheorem do throwError "expected a theorem {l}"
    checkAxioms l classical
  let plan ← bounded (propose d dst laws)
  addAndCompile (.defnDecl {name := dst,levelParams := [],type := d.type, value := plan.value,hints := .abbrev,safety := .safe})
  checkAxioms dst
  let transport := dst.appendAfter "_transport"
  addDecl (.thmDecl {name := transport,levelParams := [],type := plan.statement,value := plan.transport})
  checkAxioms transport
  let link := dst.appendAfter "_link"
  let proof ← forallTelescope d.type fun xs _ => do
    let mut h ← mkEqTrans (mkAppN plan.reduce xs).headBeta (mkAppN plan.applyTransport xs).headBeta
    for x in xs.reverse do h ← mkFunExt (← mkLambdaFVars #[x] h)
    return h
  let type ← mkEq (mkConst d.name) (mkConst dst)
  addDecl (.thmDecl {name := link,levelParams := [],type,value := proof})
  checkAxioms link classical
  logInfo m!"{source} · {plan.rows} rows, {plan.evaluated} distinct questions · {transport} {← collectAxioms transport} · {link} {← collectAxioms link} · no csimp"

/-- Keep a failed proposal from leaving half of an interface in the
    environment. Check both the statements and their proofs synchronously. -/
def factor (source dst : Name) (laws : Array Name := #[]) : MetaM Unit := do
  let saved ← saveState
  try
    withOptions (fun opts => Elab.async.set opts false) do publish source dst laws
  catch ex =>
    saved.restore
    throw ex

syntax (name := factorObservation) "factor_observation " ident " as " ident (" using " "[" ident,* "]")? : command

@[command_elab factorObservation] def elaborate : CommandElab := fun stx => do
  let `(factor_observation $src:ident as $dst:ident $[using [$laws:ident,*]]?) := stx | throwUnsupportedSyntax
  let source ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
  let mut rules := #[]
  if let some names := laws then
    for id in names.getElems do rules := rules.push (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id)
  let target := (← getCurrNamespace) ++ dst.getId
  liftTermElabM do factor source target rules

end Sinter.Elab.ObservationFactor
