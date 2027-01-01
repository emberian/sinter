-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationIterator
import Sinter.Elab.ObservationRecurrence

/-!
Compile a finite pure iterator by transporting a fold to the producer.
A list is an intermediate proof object. Reject a newly materialized stream.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationIterator
open Lean Meta Elab Command Std Sinter.Core.Observation.Iterator

def candidate (_ : Environment) (d : DefinitionVal) : Bool :=
  (d.value.find? fun e => e.isConstOf ``Iter.fold || e.isConstOf ``Iter.length ||
    e.isAppOfArity ``Array.range 1).isSome

private def reduce (laws : List Name) (e : Expr) (expand := false) : MetaM Simp.Result := do
  let mut thms : SimpTheorems := {}
  if expand then thms ← thms.addConst ``Iter.foldl_toList (inv := true)
  for name in laws do thms ← thms.addConst name
  let ctx ← Simp.mkContext (config := {maxSteps := 4500, zeta := false, zetaDelta := false})
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (← Meta.simp e ctx).1

def planWith (d : DefinitionVal) (laws : List Name) : MetaM (Expr × Expr) := do
  unless d.safety == .safe && d.levelParams.isEmpty do throwError "expected a safe monomorphic client"
  unless candidate (← getEnv) d do throwError "expected a standard iterator fold"
  if !(d.value.find? fun e => e.isConstOf ``Iter.fold || e.isConstOf ``Iter.length).isSome then
    -- Simplifying the whole client here can change the lifetime of
    -- unrelated arrays in a following loop. Transport the function
    -- equality through the original body, preserving all let bindings.
    let replace := fun fn => d.value.replace fun e =>
      if e.isConstOf ``Array.range then some fn else none
    let context ← withLocalDeclD `range (← inferType (mkConst ``Array.range)) fun fn =>
      mkLambdaFVars #[fn] (replace fn)
    return (replace (mkConst ``materialize),← mkCongrArg context (mkConst ``range_eq))
  let seen ← reduce (laws ++ [``Iter.length_eq_fold, ``Iter.toList_map, ``Iter.toList_filter, ``Iter.toList_filterMap,
      ``Array.toList_iter,``Array.toList_range,``List.toList_iter,``Iter.toList_take_of_finite,``Iter.toList_drop,
      ``decideTop, ``rangeList, ``startList, ``inclusiveList, ``Sinter.Core.Observation.Iterator.all]) d.value true
  if seen.expr == d.value || (seen.expr.find? fun e =>
      e.isConstOf ``Iter.fold || e.isConstOf ``Iter.length || e.isConstOf ``Iter.toList).isSome then
    throwError "no complete iterator law"
  let mut body := seen.expr
  let mut proof ← seen.getProof
  if (body.find? (·.isConstOf ``Prod.fst)).isSome || (body.find? (·.isConstOf ``Prod.snd)).isSome then
    if let some (v,h) ← observing? (ObservationRecurrence.plan {d with value := body}) then
      body := v
      proof ← mkEqTrans proof h
  let fused ← reduce [``throughMap, ``List.foldl_filter,``List.foldl_filterMap,``sumRange,
    ``List.foldl_add_const,``List.length_range,``List.length_range',``Nat.one_mul] body
  let lowered ← reduce [``Sinter.Core.Observation.Spine.foldRange,``walkFrom,``Nat.zero_add,
    ``Array.foldl_toList,``takeArray,``dropArray] fused.expr
  if (lowered.expr.find? fun e => e.isConstOf ``List.range ||
      e.isConstOf ``List.range' ||
      e.isConstOf ``Array.toList || e.isConstOf ``List.take || e.isConstOf ``List.drop).isSome then
    throwError "would retain list materialization"
  return (lowered.expr,← mkEqTrans proof (← mkEqTrans (← fused.getProof) (← lowered.getProof)))

def strategy : ObservationSynthesis.Strategy :=
  ⟨"_iterator",candidate,fun d => planWith d []⟩

/-- Check a specialized entry without changing any existing compiler
    rule. Optional laws expose a library iterator's output stream. -/
syntax (name := specializeIterator) "specialize_iterator " ident " as " ident (" using " "[" ident,* "]")? : command

@[command_elab specializeIterator] def elaborate : CommandElab := fun stx => do
  let `(specialize_iterator $src:ident as $dst:ident $[using [$laws:ident,*]]?) := stx | throwUnsupportedSyntax
  let n ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo src
  let mut rules := #[]
  if let some names := laws then
    for id in names.getElems do rules := rules.push (← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id)
  let name := (← getCurrNamespace) ++ dst.getId
  liftTermElabM do
    let .defnInfo d ← getConstInfo n | throwError "expected a definition"
    let inherited := (← collectAxioms n).contains ``Classical.choice
    let (v,h) ← planWith d rules.toList
    let link := name.appendAfter "_link"
    let saved ← saveState
    try
      withOptions (fun opts => Elab.async.set opts false) do
        addAndCompile (.defnDecl {name, type := d.type, value := v, levelParams := [], hints := .abbrev, safety := .safe})
        let type ← mkEq (mkConst n) (mkConst name)
        addDecl (.thmDecl {name := link, levelParams := [], type, value := h})
        for ax in ← collectAxioms link do
          unless ax == ``propext || ax == ``Quot.sound || (inherited && ax == ``Classical.choice) do
            throwError "rejected axiom {ax}"
        logInfo m!"{n} → {name} via {link} · no csimp"
    catch ex =>
      saved.restore
      throw ex

end Sinter.Elab.ObservationIterator
