-- SPDX-License-Identifier: AGPL-3.0-only
import Lean

/-!
# Rebuild the callers of checked replacements

The equation compiler has already represented structural recursion by
recursors, often through auxiliary definitions. Traverse that graph once.
At a changed edge, abstract the callee out of its caller's body and apply
congruence to the callee equality. Each rebuilt definition and its link
must pass the kernel. No declaration or rule in the original graph changes.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationRelink
open Lean Meta Elab Command

private def audit (n : Name) (allowChoice : Bool) : MetaM Bool := do
  let axioms ← collectAxioms n
  for ax in axioms do
    unless ax == ``propext || ax == ``Quot.sound || (allowChoice && ax == ``Classical.choice) do
      throwError "relink · forbidden axiom {ax} in {n}"
  return axioms.contains ``Classical.choice

private def definition (n : Name) : MetaM DefinitionVal := do
  let .defnInfo d ← getConstInfo n | throwError "relink · expected a definition {n}"
  unless d.safety == .safe && d.levelParams.isEmpty do
    throwError "relink · expected a safe monomorphic definition {n}"
  return d

private structure Edge where
  target : Name
  witness : Name

private abbrev Changes := NameMap Edge

private def validate (src dst pf : Name) : MetaM Unit := do
  if src == dst then throwError "relink · identical endpoints {src}"
  let d ← definition src
  let out ← definition dst
  unless ← isDefEq d.type out.type do throwError "relink · different types {src} and {dst}"
  let .thmInfo th ← getConstInfo pf | throwError "relink · expected a theorem {pf}"
  let some (_,a,b) := th.type.eq? | throwError "relink · expected equality {pf}"
  unless th.levelParams.isEmpty && a.isConstOf src && b.isConstOf dst do
    throwError "relink · expected {src} = {dst} in {pf}"
  let inherited ← audit src true
  discard <| audit dst inherited
  discard <| audit pf inherited

private def publish (src : DefinitionVal) (dst : Name) (body proof : Expr) : MetaM Edge := do
  -- A function alias without an exposed binder loses its entry arity
  -- when decoded by Sinter. Eta expansion is checked by the link.
  let value ← if body.isLambda then pure body else
    forallTelescope src.type fun xs _ => mkLambdaFVars xs (mkAppN body xs)
  -- Store kernel bodies directly. They may mention brecOn, which stock
  -- Lean does not feed to LCNF without its unsafe recursive companion.
  addDecl (.defnDecl {name := dst, levelParams := [], type := src.type, value, hints := .abbrev, safety := .safe})
  let witness := dst.appendAfter "_link"
  let type ← mkEq (mkConst src.name) (mkConst dst)
  addDecl (.thmDecl {name := witness,levelParams := [],type,value := proof})
  return ⟨dst,witness⟩

private structure State where
  seen : NameSet := {}
  used : NameSet := {}
  results : Changes := {}
  count : Nat := 0

private abbrev M := StateRefT State MetaM

private partial def visit (env : Environment) (root dst : Name) (changes : Changes)
    (n : Name) (depth : Nat) : M Unit := do
  if (← get).seen.contains n then return
  if depth > 128 || (← get).seen.size ≥ 4096 then
    throwError "relink · caller traversal limit"
  modify fun s => {s with seen := s.seen.insert n}
  if let some edge := changes.find? n then
    modify fun s => {s with used := s.used.insert n,results := s.results.insert n edge}
    return
  let some (.defnInfo d) := env.find? n | return
  unless d.safety == .safe && d.levelParams.isEmpty do return
  let mut body := d.value
  let mut proof? := none
  let mut prior : NameMap Expr := {}
  for dep in d.value.getUsedConstants do
    visit env root dst changes dep (depth+1)
    let some edge := (← get).results.find? dep | continue
    -- Simultaneous substitution, including when one change's destination
    -- happens to be another change's source. Never rewrite a replacement.
    let replace := fun v => d.value.replace fun e => do
      let .const name [] := e | none
      if name == dep then return v
      prior.find? name
    let ctx ← withLocalDeclD `callee (← getConstInfo dep).type fun x =>
      mkLambdaFVars #[x] (replace x)
    let h ← mkCongrArg ctx (mkConst edge.witness)
    proof? ← match proof? with
      | some prev => some <$> mkEqTrans prev h
      | none => pure (some h)
    body := replace (mkConst edge.target)
    prior := prior.insert dep (mkConst edge.target)
  let some proof := proof? | return
  -- Preserve the names of generated step functions and matchers under
  -- the new prefix so OleanLower can still recognize recursor bodies.
  let dest := if n == root then dst else dst ++ n
  let edge ← publish d dest body proof
  modify fun s => {s with results := s.results.insert n edge, count := s.count+1}

/-- Generate `dst` and `dst_link : root = dst` from an array of
    (source, replacement, source-to-replacement theorem). Replacements
    are cuts in the original graph. Every supplied cut must be reached.
    A rejected branch leaves no generated callers in the environment.
    This command never registers a csimp rule. -/
def relink (root dst : Name) (changes : Array (Name × Name × Name)) : MetaM Unit := do
  if changes.isEmpty then throwError "relink · empty replacement set"
  let d ← definition root
  let inherited ← audit root true
  let mut cuts : Changes := {}
  for (src,t,h) in changes do
    if cuts.contains src then throwError "relink · duplicate source {src}"
    validate src t h
    cuts := cuts.insert src ⟨t,h⟩
  let env ← getEnv
  let saved ← saveState
  try
    withOptions (fun opts => Elab.async.set opts false) do
      let (_,s) ← (visit env root dst cuts root 0).run {}
      for (src,_,_) in changes do
        unless s.used.contains src && s.results.contains root do
          throwError "relink · unreached change {src} from {root}"
      if let some e := cuts.find? root then
        discard <| publish d dst (mkConst e.target) (mkConst e.witness)
      discard <| audit dst inherited
      discard <| audit (dst.appendAfter "_link") inherited
      logInfo m!"{root} → {dst} · {changes.size} checked cuts, {s.count} callers rebuilt"
  catch ex =>
    saved.restore
    throw ex

end Sinter.Elab.ObservationRelink
