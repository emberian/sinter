/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.SpecConstr
import Sinter.Perceus.Uplift
import Sinter.Perceus.DecisionTree
import Sinter.Perceus.CallArityExitify

/-!
After erasure, specialize recursive calls and joins before the existing
dictionary and closure specializer. Forward unboxed constructor
fields before ownership inference. Contification preserves procedure indices
so the same remapped exports work after either bundle strategy.
-/
set_option autoImplicit false
namespace Sinter.Frontend.Specialize

open Sinter.Ir Sinter.Perceus Sinter.Perceus.Specialize

abbrev Exports := List (String × Nat)

/-- The replay checks the whole worker table once. For each export we
    additionally require its plain key and use exactly that key's index. -/
private def together? (m : AnfModule) (exports : Exports) (roots : List Nat) (l : Limits) :
    Option (AnfModule × Exports) := do
  let (out,ws) ← specializeRoots? m roots l
  guard (checkAnfSpecialize m out ws l)
  let remapped ← exports.mapM fun (name,i) => do
    let d ← m.funcs[i]?
    let key := plain i d.params.length
    guard (ws.contains key)
    return (name,ws.idxOf key)
  return (out,remapped)

/-- Prefer a compact shared table. If any export is unsupported or the
    bundle exceeds its budget, give each root a separate attempt and
    retain original function indices for all exports and skipped code. -/
def specializeEntries (m : AnfModule) (exports : Exports) (l : Limits := {}) :
    AnfModule × Exports :=
  -- Match complete list producers before specialization changes their arities.
  let m := specConstr (upliftLists m)
  let roots := m.entryFunc :: exports.map Prod.snd
  match together? m exports roots l with
  | some (out, names) => (inlineSmallFuncs (tailModMonoid (UnboxContify.unboxContify out)), names)
  | none => (inlineSmallFuncs (tailModMonoid (UnboxContify.unboxContify (specializeIndependently m roots l))), exports)

/-- Run after worker construction so local closures and lexical loops are
    visible, before ownership inference. -/
def optimizeEntries (m : AnfModule) (exports : Exports) (l : Limits := {}) :
    AnfModule × Exports :=
  let (workers, names) := specializeEntries m exports l
  (optimizeDecisionTrees (callArityExitify workers), names)

/-- The first component is precisely the pure program used for RC. -/
def compileAnf (m : AnfModule) (l : Limits := {}) : AnfModule × AnfModule :=
  let workers := callArityExitify (inlineSmallFuncs (tailModMonoid (UnboxContify.unboxContify (optimizeAnf (specConstr (upliftLists m)) l))))
  let opt := optimizeDecisionTrees workers
  (opt, perceusCompileModule opt)

def compileSsa (m : AnfModule) (rt : Array SinterFunc := #[]) (l : Limits := {}) : SinterModule :=
  Scalar.lower (compileAnf m l).2 rt

set_option maxRecDepth 16384 in
example : evalPureModule 32 (compileAnf dictBench).1 [.scalar 15] = some (.scalar 42) := rfl

theorem compileAnf_pure_sound (m : AnfModule) (l : Limits) (xs : List PureVal) (v : PureVal) :
    (∃ f, evalPureModule f m xs = some v) ↔
    (∃ g, evalPureModule g (compileAnf m l).1 xs = some v) := by
  simp only [compileAnf, optimizeDecisionTrees_sound]
  exact ((upliftLists_sound m xs v).trans <|
    (specConstr_sound (upliftLists m) xs v).trans <|
      (UnboxContify.optimize_unboxContify_sound _ l xs v).trans <|
        (tailModMonoid_sound _ xs v).trans (inlineSmallFuncs_sound _ xs v)).trans
    (callArityExitify_sound _ xs v)

#trjitt_verify_axioms compileAnf_pure_sound

def twoExports := optimizeEntries dictBench [("twice",0),("add",2)]

set_option maxRecDepth 16384 in
example : evalPureModule 32 {dictBench with entryFunc := 2} [.scalar 10,.scalar 32] =
    some (.scalar 42) := rfl

set_option maxRecDepth 16384 in
theorem public_method_retained :
    twoExports.2 = [("twice",0),("add",1)] ∧
    evalPureModule 32 twoExports.1 [.scalar 15] = some (.scalar 42) ∧
    evalPureModule 32 {twoExports.1 with entryFunc := 1} [.scalar 10,.scalar 32] =
      some (.scalar 42) :=
  ⟨rfl,rfl,rfl⟩

#trjitt_verify_axioms public_method_retained

/-- An unsupported entry calls the eligible export through its original
    index. Repeated exports of that function share one private worker. -/
private def arrayBundle : AnfModule :=
  let d : AnfFunDecl := {
    name := "viaArray", params := [(0,.owned)]
    body := .letVal 1 (.mkArray [.var 0]) (
      .letVal 2 (.arrayGet 1 (.scalar 0)) (.tailCall 0 [.var 2])) }
  ⟨dictBench.funcs ++ [d],3⟩

private def mixedExports := [("array",3),("twice",0),("alias",0),("add",2)]
private def mixed := optimizeEntries arrayBundle mixedExports

set_option maxRecDepth 32768 in
theorem independent_exports :
    specializeRoots? arrayBundle [3,0,2] = none ∧
    mixed.2 = mixedExports ∧ mixed.1.entryFunc = 3 ∧
    mixed.1.funcs.length = 5 ∧ mixed.1.funcs[3]? = arrayBundle.funcs[3]? ∧
    count ⟨[mixed.1.funcs[0]!,mixed.1.funcs[4]!],0⟩ = ⟨0,0,0,0⟩ ∧
    evalPureModule 32 mixed.1 [.scalar 15] = some (.scalar 42) ∧
    evalPureModule 32 {mixed.1 with entryFunc := 0} [.scalar 15] = some (.scalar 42) ∧
    evalPureModule 32 {mixed.1 with entryFunc := 2} [.scalar 7,.scalar 35] = some (.scalar 42) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms independent_exports

private def smallBudget := optimizeEntries dictBench [("add",2)] { maxWorkers := 2 }

set_option maxRecDepth 32768 in
theorem per_root_budget :
    specializeRoots? dictBench [0,2] { maxWorkers := 2 } = none ∧
    smallBudget.2 = [("add",2)] ∧ smallBudget.1.funcs.length = 4 ∧
    (count smallBudget.1).pap = 0 ∧
    evalPureModule 32 smallBudget.1 [.scalar 15] = some (.scalar 42) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms per_root_budget

set_option maxRecDepth 16384 in
example : Scalar.runWord (compileSsa dictBench) 15 = some (tagScalar 42) := by decide +kernel

set_option maxRecDepth 32768 in
theorem specialized_ssa :
    checkModuleWf (compileSsa dictBench) = true ∧
    Scalar.runWord (compileSsa dictBench) 15 = some (tagScalar 42) ∧
    checkModuleWf (compileSsa foldBench) = true ∧
    Scalar.runWord (compileSsa foldBench) 10 = some (tagScalar 42) := by decide +kernel

#trjitt_verify_axioms specialized_ssa

end Sinter.Frontend.Specialize

