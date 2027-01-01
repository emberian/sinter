-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Compiler.CSimpAttr
import Lean.Elab.BuiltinEvalCommand
import Lean.Util.CollectAxioms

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
  sources : NameSet := {}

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
  return {target := dst,witness}

private structure State where
  seen : NameSet := {}
  used : NameSet := {}
  results : Changes := {}
  count : Nat := 0
  refused : Option (NameSet × String) := none

private abbrev M := StateRefT State MetaM

/-- Only substitution failures in a speculative context can block a
    candidate. Resource failures and actual declaration errors propagate. -/
private def fits (ctx expected : Expr) : MetaM Bool := do
  let env ← getEnv
  let lctx ← getLCtx
  match Kernel.check env lctx ctx with
  | .ok ty =>
    match Kernel.isDefEq env lctx ty expected with
    | .ok b => return b
    | .error .interrupted => throwInterruptException
    | .error ex => throwError "relink · {ex.toMessageData (← getOptions)}"
  | .error (.appTypeMismatch ..) | .error (.letTypeMismatch ..)
  | .error (.exprTypeMismatch ..) => return false
  | .error .interrupted => throwInterruptException
  | .error ex => throwError "relink · {ex.toMessageData (← getOptions)}"

private abbrev Subst := NameMap Expr
private def applySubst (e : Expr) (s : Subst) : Expr :=
  e.replace fun t => do
    let .const name [] := t | none
    s.find? name

/-- A caller can pass a certificate P f alongside f. Transport the
    entire certificate to P g under f = g, then eliminate that equality
    to justify the new caller. Proof irrelevance discharges the base case.
    Only named monomorphic theorems are moved, never arbitrary data. -/
private def replace? (d : DefinitionVal) (dep : Name) (edge : Edge)
    (prior : Subst) : MetaM (Option (Subst × Expr)) := do
  let ty := (← getConstInfo dep).type
  let final := prior.insert dep (mkConst edge.target)
  let eq := mkConst edge.witness
  let ctx ← withLocalDeclD `callee ty fun x =>
    mkLambdaFVars #[x] (applySubst d.value (prior.insert dep x))
  if ← fits ctx (← mkArrow ty d.type) then return some (final, ← mkCongrArg ctx eq)
  withLocalDeclD `callee ty fun x => do
    let e ← mkEq (mkConst dep) x
    withLocalDeclD `same e fun h => do
      let mut localMap := prior.insert dep x
      let mut actual := final
      for n in d.value.getUsedConstants do
        if prior.contains n then continue
        let .thmInfo th ← getConstInfo n | continue
        unless th.levelParams.isEmpty && th.type.getUsedConstants.contains dep do continue
        let family ← mkLambdaFVars #[x] (applySubst th.type (({} : Subst).insert dep x))
        unless ← fits family (← mkArrow ty (mkSort .zero)) do return none
        localMap := localMap.insert n (← mkEqMP (← mkCongrArg family h) (mkConst n))
        actual := actual.insert n (← mkEqMP (← mkCongrArg family eq) (mkConst n))
      if actual.size == final.size then return none
      let newBody := applySubst d.value localMap
      unless ← fits newBody d.type do return none
      let oldBody := applySubst d.value prior
      let motive ← mkLambdaFVars #[x,h] (← mkEq oldBody newBody)
      let proof ← mkEqRec motive (← mkEqRefl oldBody) eq
      return some (actual,proof)

private partial def visit (inside : Bool) (env : Environment) (root dst : Name) (changes : Changes)
    (n : Name) (depth : Nat) : M Unit := do
  if (← get).seen.contains n then return
  if depth > 128 || (← get).seen.size ≥ 4096 then
    throwError "relink · caller traversal limit"
  modify fun s => {s with seen := s.seen.insert n}
  if let some edge := changes.find? n then
    -- A replacement can keep a shared callee. Redirect its uses as
    -- well as the uses reached through unmodified siblings. Mark the
    -- source seen first so an explicit fallback cannot expand forever.
    if inside then
      visit inside env root dst changes edge.target (depth+1)
      if (← get).refused.isSome then return
      if let some t := (← get).results.find? edge.target then
        let witness := (dst ++ n).appendAfter "_via"
        let ty ← mkEq (mkConst n) (mkConst t.target)
        let proof ← mkEqTrans (mkConst edge.witness) (mkConst t.witness)
        addDecl (.thmDecl {name := witness,levelParams := [],type := ty,value := proof})
        let e := {t with witness, sources := t.sources ++ edge.sources}
        modify fun s => {s with used := s.used.insert n,results := s.results.insert n e}
        return
    modify fun s => {s with used := s.used.insert n,results := s.results.insert n edge}
    return
  let some (.defnInfo d) := env.find? n | return
  unless d.safety == .safe && d.levelParams.isEmpty do return
  let mut proof? := none
  let mut prior : Subst := {}
  let mut sources : NameSet := {}
  for dep in d.value.getUsedConstants do
    visit inside env root dst changes dep (depth+1)
    if (← get).refused.isSome then return
    let some edge := (← get).results.find? dep | continue
    let some (updated,h) ← replace? d dep edge prior | do
      let why := s!"dependent use of {dep} in {n} requires transport"
      modify fun s => {s with refused := some (edge.sources,why)}
      return
    proof? ← match proof? with
      | some prev => some <$> mkEqTrans prev h
      | none => pure (some h)
    prior := updated
    sources := sources ++ edge.sources
  let some proof := proof? | return
  -- Preserve the names of generated step functions and matchers under
  -- the new prefix so OleanLower can still recognize recursor bodies.
  let dest := if n == root then dst else dst ++ n
  let edge ← publish d dest (applySubst d.value prior) proof
  modify fun s => {s with results := s.results.insert n {edge with sources}, count := s.count+1}

/-- Generate `dst` and `dst_link : root = dst` from an array of
    (source, replacement, source-to-replacement theorem). Replacements
    are cuts in the original graph. Every supplied cut must be reached.
    A rejected branch leaves no generated callers in the environment.
    This command never registers a csimp rule. -/
private def attempt (root dst : Name) (changes : Array (Name × Name × Name)) (inside := false) :
    MetaM (Option (NameSet × String)) := do
  if changes.isEmpty then throwError "relink · empty replacement set"
  let d ← definition root
  let inherited ← audit root true
  let mut cuts : Changes := {}
  for (src,t,h) in changes do
    if cuts.contains src then throwError "relink · duplicate source {src}"
    validate src t h
    cuts := cuts.insert src ⟨t,h,({} : NameSet).insert src⟩
  let env ← getEnv
  let saved ← saveState
  try
    withOptions (fun opts => Elab.async.set opts false) do
      let (_,s) ← (visit inside env root dst cuts root 0).run {}
      if s.refused.isSome then
        saved.restore
        return s.refused
      for (src,_,_) in changes do
        unless s.used.contains src && s.results.contains root do
          throwError "relink · unreached change {src} from {root}"
      if cuts.contains root then
        let some e := s.results.find? root | throwError "missing root link"
        discard <| publish d dst (mkConst e.target) (mkConst e.witness)
      discard <| audit dst inherited
      discard <| audit (dst.appendAfter "_link") inherited
      logInfo m!"{root} → {dst} · {changes.size} checked cuts, {s.count} callers rebuilt"
      return none
  catch ex =>
    saved.restore
    throw ex

/-- Require every caller in the supplied cut to be transportable. -/
def relink (root dst : Name) (changes : Array (Name × Name × Name)) : MetaM Unit := do
  if let some (_,why) ← attempt root dst changes then throwError "relink · {why}"

/-- Follow dependencies of selected implementations. Every requested
    change must be reached through the resulting graph. -/
def relinkInside (root dst : Name) (changes : Array (Name × Name × Name)) : MetaM Unit := do
  if let some (_,why) ← attempt root dst changes true then throwError "relink · {why}"

/-- Remove the sources of a blocked edge and retry against the original
    environment. Validation errors and kernel declaration failures remain
    fatal. When no changes survive no declaration is produced. -/
def relinkSupported (root dst : Name) (changes : Array (Name × Name × Name)) :
    MetaM (Array (Name × Name × Name) × Array (Name × String)) := do
  let mut active := changes
  let mut refused := #[]
  for _ in [:changes.size] do
    let some (blocked,why) ← attempt root dst active | return (active,refused)
    let (bad,keep) := active.partition fun c => blocked.contains c.1
    if bad.isEmpty then throwError "relink · missing origin for {why}"
    refused := refused ++ bad.map (fun c => (c.1,why))
    if keep.isEmpty then return (#[],refused)
    active := keep
  return (active,refused)

end Sinter.Elab.ObservationRelink
