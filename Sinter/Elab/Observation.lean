-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Compiler.CSimpAttr
import Lean.Elab.BuiltinEvalCommand
import Lean.Meta.Tactic.Simp
import Lean.Meta.Tactic.Simp.BuiltinSimprocs
import Lean.Util.CollectAxioms

/-!
# Pure source observation splices

Mark pointwise transport equations with `@[sinter_observation]`.
`splice_observations f as g within [x, y]` simplifies the body of f
using this database, checks the free arguments of the resulting term,
and proves `g_correct : f = g`. The command publishes that equality
through Lean's csimp extension. Sinter checks the proof dependency cone
when importing the rule. The original function type is preserved.

If any arguments disappear, `g_core` takes just the remaining inputs
and `g_frame` proves independence from the omitted arguments. The
optional input bound concerns mathematical dependence. It does not
authorize dropping effects of evaluating an argument, releasing an
owner or overlooking a machine memory access.

This opt-in command operates on transparent, safe definitions with
nondependent parameters and result types. See tests/observations.
-/
open Lean Meta Elab Command
namespace Sinter.Elab.Observation

initialize rules : SimpExtension ←
  registerSimpAttr `sinter_observation "An equation transporting a pure observation through an operation"

/-- Read the support of the generated function. The proof quantifies over
    arbitrary simultaneous replacements of all unneeded arguments, in
    terms of the source function. Restrict the first version to ordinary
    nondependent function spaces. -/
private def frame (d : DefinitionVal) (dst witness : Name) (plan : Expr) : MetaM (Array Name) := do
  let us := d.levelParams.map Level.param
  forallTelescope d.type fun xs result => do
    if result.hasFVar then throwError "dependent results require a transport between result types"
    let mut names := #[]
    let residual := (mkAppN plan xs).headBeta
    for x in xs do
      let localDecl ← x.fvarId!.getDecl
      if localDecl.type.hasFVar then throwError "dependent input telescope"
      if residual.containsFVar x.fvarId! then names := names.push localDecl.userName
    forallTelescope d.type fun ys _ => do
      let mut replacements := #[]
      let mut zs := #[]
      for x in xs, y in ys do
        if residual.containsFVar x.fvarId! then zs := zs.push x
        else
          replacements := replacements.push y
          zs := zs.push y
      if !replacements.isEmpty then
        let kept := xs.filter fun x => residual.containsFVar x.fvarId!
        let core := dst.appendAfter "_core"
        let coreVal ← mkLambdaFVars kept residual
        let coreType ← mkForallFVars kept result
        addAndCompile (.defnDecl {
          name := core
          levelParams := d.levelParams
          type := coreType
          value := coreVal
          hints := .abbrev
          safety := .safe })
        let h := mkConst witness us
        let a ← xs.foldlM mkCongrFun h
        let b ← zs.foldlM mkCongrFun h
        let proof ← mkEqTrans a (← mkEqSymm b)
        let closed ← mkLambdaFVars (xs ++ replacements) proof
        let type ← mkForallFVars (xs ++ replacements)
          (← mkEq (mkAppN (mkConst d.name us) xs) (mkAppN (mkConst d.name us) zs))
        addDecl (.thmDecl {name := dst.appendAfter "_frame", levelParams := d.levelParams, type, value := closed})
      return names

/-- A footprint is an upper bound on the inputs the residual term can
    inspect. Discard every plan outside it. Retry with a used rewrite
    disabled to expose alternatives hidden by simp priorities. -/
private def support (d : DefinitionVal) (plan : Expr) : MetaM (Array Name × Array Name) :=
  forallTelescope d.type fun xs _ => do
    let residual := (mkAppN plan xs).headBeta
    let mut all := #[]
    let mut reads := #[]
    for x in xs do
      let n := (← x.fvarId!.getDecl).userName
      all := all.push n
      if residual.containsFVar x.fvarId! then reads := reads.push n
    return (all,reads)

private def attempt (d : DefinitionVal) (laws : SimpTheorems) :
    MetaM (Simp.Result × Array Name) := do
  let ctx ← Simp.mkContext (config := {maxSteps := 5000})
    (simpTheorems := #[laws]) (congrTheorems := ← getSimpCongrTheorems)
  let (r,stats) ← Meta.simp d.value ctx
  let used := stats.usedTheorems.toArray.filterMap fun
    | id@(.decl n ..) => if laws.isLemma id then some n else none
    | _ => none
  return (r,used)

private def choose (d : DefinitionVal) (budget : Option (Array Name)) :
    MetaM (Simp.Result × Array Name) := do
  let laws ← rules.getTheorems
  let (r,used) ← attempt d laws
  if used.isEmpty || r.expr == d.value then throwError "no applicable observation law"
  let some allowed := budget | return (r,used)
  let (args,reads) ← support d r.expr
  unless args.toList.eraseDups.length == args.size && allowed.all args.contains do
    throwError "footprint must name unambiguous parameters of {d.name}"
  if reads.all allowed.contains then return (r,used)
  for name in used.take 12 do
    let (alt,ids) ← attempt d (laws.eraseCore (.decl name))
    unless ids.isEmpty || alt.expr == d.value do
      let (_,needs) ← support d alt.expr
      if needs.all allowed.contains then
        logInfo m!"retried without {name} after a plan read {reads.toList}"
        return (alt,ids)
  throwError "no observation plan fits the requested footprint"

syntax (name := observationSplice) "splice_observations " ident " as " ident (" within " "[" ident,* "]")? : command

@[command_elab observationSplice] def elaborate : CommandElab := fun stx => do
  let `(splice_observations $source:ident as $target:ident $[within [$allowed:ident,*]]?) := stx | throwUnsupportedSyntax
  let src ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo source
  let dst := (← getCurrNamespace) ++ target.getId
  let witness := dst.appendAfter "_correct"
  liftTermElabM do
    let .defnInfo d ← getConstInfo src | throwErrorAt source "expected a transparent definition"
    unless d.safety == .safe do throwErrorAt source "expected a safe definition"
    let (r,used) ← choose d (allowed.map fun ids => ids.getElems.map (·.getId))
    let proof ← r.getProof
    let us := d.levelParams.map Level.param
    let impl : DefinitionVal := {
      name := dst
      levelParams := d.levelParams
      type := d.type
      value := r.expr
      hints := .abbrev
      safety := .safe }
    addAndCompile (.defnDecl impl)
    let ty ← mkEq (mkConst src us) (mkConst dst us)
    addDecl (.thmDecl {name := witness, levelParams := d.levelParams, type := ty, value := proof})
    let reads ← frame d dst witness r.expr
    for ax in ← collectAxioms witness do
      unless ax == ``propext || ax == ``Quot.sound do
        throwError "observation depends on {ax}"
    Lean.Compiler.CSimp.add witness .global
    logInfoAt source m!"{src} → {dst} reads {reads.toList} using {used.toList}\n{r.expr}"

end Sinter.Elab.Observation
