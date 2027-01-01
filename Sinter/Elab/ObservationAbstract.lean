-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationSelector
import Sinter.Elab.ObservationRecurrence

/-!
# Abstract the proof inputs of a source observation

Rebuild the choice-dependent part of a source as a telescope of lets
and universally quantified proof parameters. A local theorem must hold
for every furnishing of those proofs. A separate link instantiates it
with exactly the original declarations. Only the link and concrete
programs can inherit choice. Neither theorem is installed as csimp.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationAbstract
open Lean Meta Elab Command

private structure Cell where
  key : Expr
  ty : Expr
  value : Option Expr

private structure Graph where
  seen : Std.HashSet Expr := {}
  cells : Array Cell := #[]
  visits : Nat := 0
  projections : Nat := 0

private abbrev Scan := StateRefT Graph MetaM

private def audit (n : Name) (allowChoice : Bool) : MetaM Bool := do
  let axioms ← collectAxioms n
  for ax in axioms do
    unless ax == ``propext || ax == ``Quot.sound || (allowChoice && ax == ``Classical.choice) do
      throwError "{n} depends on forbidden axiom {ax}"
  return axioms.contains ``Classical.choice

private def charge : Scan Unit := do
  if (← get).visits ≥ 100000 then throwError "abstract observation traversal limit"
  modify fun s => {s with visits := s.visits+1}

/-- Discard invisible class fields before walking their proof dependencies.
    This operates only on the source. The link checks every reduction by
    conversion, including those in types of abstracted proofs. -/
private def project (e : Expr) : Scan Expr := do
  let env ← getEnv
  let map ← IO.mkRef ({} : Std.HashMap Expr Expr)
  e.forEach fun t => do
    charge
    unless t.isApp && !t.hasLooseBVars && !t.hasFVar do return
    let .const n _ := t.getAppFn | return
    let some info := env.getProjectionFnInfo? n | return
    unless info.fromClass && t.getAppNumArgs == info.numParams+1 do return
    if (← get).projections ≥ 512 then throwError "abstract observation projection limit"
    modify fun s => {s with projections := s.projections+1}
    match Kernel.whnf env {} t with
    | .ok v => map.modify (·.insert t v)
    | .error .interrupted => throwInterruptException
    | .error _ => throwError "cannot reduce source projection {n}"
  let replacements ← map.get
  return e.replace fun t => if t.isApp then replacements[t]? else none

/-- Keys include universe instantiations. A theorem contributes its
    statement only. Transparent definitions must retain their bodies.
    In particular choice itself cannot be turned into a parameter. -/
private partial def visit (e : Expr) (depth : Nat) : Scan Unit := do
  if depth > 128 then throwError "abstract observation dependency depth limit"
  e.forEach fun c => do
    charge
    let .const n ls := c | return
    if (← get).seen.contains c then return
    if (← get).seen.size ≥ 4096 then throwError "abstract observation instance limit"
    modify fun s => {s with seen := s.seen.insert c}
    unless ← audit n true do return
    let k ← getConstInfo n
    let ty ← project (k.type.instantiateLevelParams k.levelParams ls)
    let value ← match k with
      | .thmInfo _ => pure none
      | .defnInfo i =>
        unless i.safety == .safe do throwError "unsafe source dependency {n}"
        some <$> project (i.value.instantiateLevelParams i.levelParams ls)
      | _ => throwError "cannot abstract choice-bearing declaration {n}"
    visit ty (depth+1)
    if let some v := value then visit v (depth+1)
    if (← get).cells.size ≥ 512 then throwError "abstract observation telescope limit"
    modify fun s => {s with cells := s.cells.push ⟨c,ty,value⟩}

private abbrev Subst := Std.HashMap Expr Expr

private def replace (sub : Subst) (e : Expr) : Expr :=
  e.replace fun t => if t.isConst then sub[t]? else none

private def build (f g pf : Expr) (sub : Subst) (xs : Array Expr) :
    List Cell → MetaM (Expr × Expr)
  | [] => do
    let ty ← mkEq (replace sub f) (replace sub g)
    return (← mkForallFVars xs ty, ← mkLambdaFVars xs (replace sub pf))
  | a :: rest => do
    let go := fun x => build f g pf (sub.insert a.key x) (xs.push x) rest
    let ty := replace sub a.ty
    if let some v := a.value then withLetDecl a.key.constName! ty (replace sub v) go
    else withLocalDeclD a.key.constName! ty go

private def source (n : Name) : MetaM DefinitionVal := do
  let .defnInfo d ← getConstInfo n | throwError "expected a definition"
  unless d.safety == .safe && d.levelParams.isEmpty do
    throwError "expected a safe monomorphic definition"
  return d

/-- Check an untrusted proposal. The source alone determines the allowed
    telescope. No new dependencies from the proposed terms can become
    assumptions. Restore the environment even on a late rejection. -/
def replay (src dst : Name) (value proof : Expr) : MetaM Unit := do
  let d ← source src
  let inherited ← audit src true
  let f := mkConst src
  let scan : Scan Unit := do
    visit f 0
    value.forEach fun _ => charge
    proof.forEach fun _ => charge
  let (_,graph) ← scan.run {}
  let args := (graph.cells.filter (·.value.isNone)).map (·.key)
  let (ty,pr) ← build f value proof {} #[] graph.cells.toList
  let localName := dst.appendAfter "_local"
  let link := dst.appendAfter "_link"
  let saved ← saveState
  try
    withOptions (fun opts => Elab.async.set opts false) do
      addDecl (.thmDecl {name := localName, levelParams := [], type := ty, value := pr})
      discard <| audit localName false
      addAndCompile (.defnDecl {name := dst, levelParams := [], type := d.type, value, hints := .abbrev, safety := .safe})
      let type ← mkEq f (mkConst dst)
      addDecl (.thmDecl {name := link, levelParams := [], type, value := mkAppN (mkConst localName) args})
      discard <| audit link inherited
      logInfo m!"{localName} · {args.size} abstract proofs, {graph.cells.size-args.size} definitions, {graph.projections} projections · {link} · no rule installed"
  catch ex =>
    saved.restore
    throw ex

elab "abstract_observation " src:ident " as " dst:ident : command => do
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
  let name := (← getCurrNamespace) ++ dst.getId
  liftTermElabM do
    let d ← source n
    let plan := if ObservationSelector.candidate (← getEnv) d then
      ObservationSelector.plan else ObservationRecurrence.plan
    let (value,proof) ← plan d
    replay n name value proof

end Sinter.Elab.ObservationAbstract
