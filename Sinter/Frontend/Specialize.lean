/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.SpecConstr
import Sinter.Perceus.Uplift
import Sinter.Perceus.DecisionTree
import Sinter.Core.BidirFlow
import Sinter.Perceus.DemandUnpack
import Sinter.Perceus.Prune
import Sinter.Perceus.AlphaHygiene

/-!
After erasure, specialize recursive calls and joins before the existing
dictionary and closure specializer. Forward unboxed constructor
fields before ownership inference. Contification preserves procedure indices
so the same remapped exports work after either bundle strategy.
-/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Frontend.Specialize

open Sinter.Ir Sinter.Perceus Sinter.Perceus.Specialize

abbrev Exports := List (String × Nat)

/- A closed specialization can leave chains of plain forwarding workers
   that the hybrid path already removed. Compress only matching call
   conventions. The checked copier still decides whether to inline. -/
private def relayPlan (ds : List AnfFunDecl) : List (Nat × Inline.Plan) := Id.run do
  let rows := ds.toArray
  let mut todo := []
  for d in rows, i in [:rows.size] do
    let .tailCall j xs := d.body | continue
    if i == j || xs != d.params.map (fun p => AnfAtom.var p.1) then continue
    let some g := rows[j]? | continue
    unless g.body matches .tailCall .. | .ret .. do continue
    if d.signature.returns.isSome || g.signature.returns.isSome ||
        d.signature.result != g.signature.result || d.paramReps != g.paramReps ||
        d.params.map Prod.snd != g.params.map Prod.snd then continue
    let cost := g.params.length + 1
    let plan : Inline.Plan := {
      cost := fun _ f => if f == j then cost else 0
      hot := false
      growth := g.params.length }
    todo := (i, plan) :: todo
  return todo.reverse

private def compress (m : AnfModule) (todo : List (Nat × Inline.Plan)) : AnfModule :=
  let ds := Inline.sweep m.funcs todo
  let changed := VarBits.ofList (todo.map Prod.fst)
  {m with funcs := simplifyAt ds {} changed.contains}

private theorem compress_ok (m : AnfModule) (todo : List (Nat × Inline.Plan))
    (i : Nat) (xs : List PureVal) (v : PureVal) :
    (∃ k, evalPureModule k {m with entryFunc := i} xs = some v) ↔
    (∃ k, evalPureModule k {compress m todo with entryFunc := i} xs = some v) :=
  (Inline.sweep_sound todo m.funcs i xs v).trans
    (Inline.equivalent (fun n =>
      (Inline.simulation (simplifyAtCorrect (Inline.sweep m.funcs todo) {}
        (VarBits.ofList (todo.map Prod.fst)).contains) n).2.1 i xs) v)

/-- Only continue while an independently checked prune retires slots.
    Escaping closures can force the original table to remain in place. -/
def collapseRelays : Nat → AnfModule → Exports → AnfModule × Exports
  | 0,m,es => (m,es)
  | n+1,m,es =>
    let todo := relayPlan m.funcs
    if todo.isEmpty then (m,es) else
    let next := pruneUnreachableAnf (compress m todo) es
    if next.1.funcs.length < m.funcs.length then collapseRelays n next.1 next.2 else (m,es)

theorem collapseRelays_sound (n : Nat) (m : AnfModule) (es : Exports)
    (xs : List PureVal) (v : PureVal) :
    (∃ k, evalPureModule k m xs = some v) ↔
    (∃ k, evalPureModule k (collapseRelays n m es).1 xs = some v) := by
  induction n generalizing m es with
  | zero => rfl
  | succ n ih =>
    rw [collapseRelays]
    dsimp only
    split
    · rfl
    split
    · refine (compress_ok m (relayPlan m.funcs) m.entryFunc xs v).trans ?_
      refine Iff.trans ?_ (ih _ _)
      exact exists_congr fun k =>
        iff_of_eq (congrArg (· = some v)
          (pruneUnreachableAnf_sound (compress m (relayPlan m.funcs)) es xs k))
    · rfl

/-- Closed worker tables share plain keys across repeated exports. -/
private def remap? (m : AnfModule) (exports : Exports) (bundle : Bundle m) :
    Option (Bundle m × Exports) := do
  let ws := bundle.keys
  let remapped ← exports.mapM fun (name,i) => do
    let d ← m.funcs[i]?
    let key := plain i d.params.length
    guard (ws.contains key)
    return (name,ws.idxOf key)
  return (bundle,remapped)

def selectBundle (m : AnfModule) (exports : Exports) (l : Limits) :
    Bundle m × Exports :=
  let roots := m.entryFunc :: exports.map Prod.snd
  match (bundle? m roots l).bind (remap? m exports) with
  | some pair => pair
  | none =>
    if rootsFit roots l then (openBundle m l,exports)
    else (⟨simplify m l,[],simplify_sound m l⟩,exports)

/-- Keep the external ABI if dynamic application remains. In either mode
    simplify once more after exposing the callee's branches and closures. -/
def specializeEntries (m : AnfModule) (exports : Exports) (l : Limits := {}) :
    AnfModule × Exports :=
  let m := specConstr (upliftLists m)
  let (bundle,names) := selectBundle m exports l
  (inlineSmallFuncs (tailModMonoid (UnboxContify.unboxContify bundle.out)),names)

mutual
private def protectedPap (raw : Array Bool) : AnfExp → Bool
  | .letVal _ (.mkPap f _ _) b _ => raw[f]?.getD true || protectedPap raw b
  | .letVal _ _ b _ | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => protectedPap raw b
  | .ifScalar _ l r | .jp _ _ l r => protectedPap raw l || protectedPap raw r
  | .cases _ as d => protectedArms raw as || d.any (protectedPap raw)
  | _ => false
private def protectedArms (raw : Array Bool) : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: as => protectedPap raw b || protectedArms raw as
end

/-- Saturation in the arena and exit passes assumes generic storage
    on both ends. A boxed caller can capture a concrete worker with
    unboxed parameters or an unboxed result. Keep its dispatcher. -/
def guarded (raw : Array Bool) (pass : Core.VerifiedAnfPass) : Core.VerifiedAnfPass where
  edit d := if protectedPap raw d.body then d.body else pass.edit d
  ok := by
    intro d xs len ds
    dsimp only
    split
    · exact Core.Pass.refl _ _ _ _
    · exact pass.ok d xs len ds

def guards (m : AnfModule) := m.funcs.toArray.map fun d =>
  d.signature.result.wide || d.signature.returns.isSome ||
  d.params.any (fun p => (d.signature.rep p.1).wide)

def safeSweep (m : AnfModule) : AnfModule :=
  let raw := guards m
  let a := (guarded raw Core.bidirPass).run m
  let b := guarded raw ⟨CallArity.decl, CallArity.decl_ok⟩
  {a with funcs := CallArity.edited a.funcs b.edit}

private theorem safeSweep_sound (m : AnfModule) (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m xs = some v) ↔
    (∃ j, evalPureModule j (safeSweep m) xs = some v) := by
  let raw := guards m
  let a := (guarded raw Core.bidirPass).run m
  let b := guarded raw ⟨CallArity.decl, CallArity.decl_ok⟩
  refine ((guarded raw Core.bidirPass).sound m xs v).trans ?_
  have run (n : Nat) := (CallArity.transfer b.ok a.funcs n).2.1 a.entryFunc xs
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨j,hj⟩ := (run (i+1)).1 i (by omega) v h
    exact ⟨j,hj j (Nat.le_refl _)⟩
  · rintro ⟨i,h⟩
    obtain ⟨j,hj⟩ := (run (i+1)).2 i (by omega) v h
    exact ⟨j,hj j (Nat.le_refl _)⟩

def finish (m : AnfModule) (l : Limits) : AnfModule :=
  let m := simplify m l
  let m := eliminateAbsentParams m
  -- Loop-carried PAPs and exit floating need the loop invariant pass.
  -- The arena sweep handles local products, tags and saturated PAPs.
  optimizeDecisionTrees (safeSweep m)

def optimizeEntries (m : AnfModule) (exports : Exports) (l : Limits := {}) :
    AnfModule × Exports :=
  let (workers, names) := specializeEntries m exports l
  (finish workers l, names)

/-- Resume the ordinary optimizer after a successful closed build. A
    caller must supply the defining equation for this exact source and
    export order. The equality also covers the final worker numbering. -/
def resumeClosed (m : AnfModule) (exports : Exports) (l : Limits)
    (b : Bundle (specConstr (upliftLists m)))
    (hb : build (specConstr (upliftLists m))
      ((specConstr (upliftLists m)).entryFunc :: exports.map Prod.snd) l = some b) :
    Option {r // r = optimizeEntries m exports l} := do
  match h : remap? _ exports b with
  | none => none
  | some (bundle,names) =>
    let workers := inlineSmallFuncs (tailModMonoid (UnboxContify.unboxContify bundle.out))
    return ⟨(finish workers l,names),by
      simp only [optimizeEntries,specializeEntries,selectBundle,bundle?,hb,Option.bind_some,h] <;> rfl⟩

/-- The first component is precisely the pure program used for RC. -/
def compileAnf (m : AnfModule) (l : Limits := {}) : AnfModule × AnfModule :=
  let opt := freshenModule (pruneUnreachableAnf (optimizeEntries m [] l).1 []).1
  (opt, perceusCompileModule opt)

def compileSsa (m : AnfModule) (rt : Array SinterFunc := #[]) (l : Limits := {}) : SinterModule :=
  Scalar.lower (compileAnf m l).2 rt

local instance (x : Option PureVal) (z : UInt64) : Decidable (x = some (.scalar z)) := by
  cases x with
  | none => exact isFalse (by simp)
  | some v =>
    cases v with
    | scalar y => exact decidable_of_iff (y = z) (by simp)
    | _ => exact isFalse (by simp)

set_option maxRecDepth 16384 in
example : evalPureModule 32 (compileAnf dictBench).1 [.scalar 15] = some (.scalar 42) := by decide +kernel

/-- The entry observes the same result for every export set. The selected
    bundle supplies the simulation of the actual worker table. -/
theorem optimizeEntries_sound (m : AnfModule) (exports : Exports) (l : Limits)
    (xs : List PureVal) (v : PureVal) :
    (∃ f, evalPureModule f m xs = some v) ↔
    (∃ g, evalPureModule g (optimizeEntries m exports l).1 xs = some v) := by
  simp only [optimizeEntries, specializeEntries, finish, optimizeDecisionTrees_sound]
  refine Iff.trans ?_ (safeSweep_sound _ xs v)
  simp only [eliminateAbsentParams_sound]
  exact (upliftLists_sound m xs v).trans <|
    (specConstr_sound _ xs v).trans <|
    ((selectBundle (specConstr (upliftLists m)) exports l).1.sound xs v).trans <|
    (UnboxContify.unboxContify_sound _ xs v).trans <|
    (tailModMonoid_sound _ xs v).trans <|
    (inlineSmallFuncs_sound _ xs v).trans (simplify_sound _ l xs v)

theorem compileAnf_pure_sound (m : AnfModule) (l : Limits) (xs : List PureVal) (v : PureVal) :
    (∃ f, evalPureModule f m xs = some v) ↔
    (∃ g, evalPureModule g (compileAnf m l).1 xs = some v) :=
  by
    simp only [compileAnf, freshenModule_evalPure_eq, ← pruneUnreachableAnf_sound]
    exact optimizeEntries_sound m [] l xs v

def twoExports := optimizeEntries dictBench [("twice",0),("add",2)]

set_option maxRecDepth 16384 in
example : evalPureModule 32 {dictBench with entryFunc := 2} [.scalar 10,.scalar 32] =
    some (.scalar 42) := by decide +kernel

set_option maxRecDepth 16384 in
theorem public_method_retained :
    twoExports.2 = [("twice",0),("add",1)] ∧
    evalPureModule 32 twoExports.1 [.scalar 15] = some (.scalar 42) ∧
    evalPureModule 32 {twoExports.1 with entryFunc := 1} [.scalar 10,.scalar 32] =
      some (.scalar 42) :=
  by decide +kernel

/-- Arrays are ordinary residual operations, including in shared bundles. -/
private def arrayBundle : AnfModule :=
  let d : AnfFunDecl := {
    name := "viaArray", params := [(0,.owned)]
    body := .letVal 1 (.mkArray [.var 0]) (
      .letVal 2 (.arrayGet 1 (.scalar 0)) (.tailCall 0 [.var 2])) }
  ⟨dictBench.funcs ++ [d],3⟩

private def mixedExports := [("array",3),("twice",0),("alias",0),("add",2)]
private def mixed := optimizeEntries arrayBundle mixedExports

set_option maxRecDepth 32768 in
theorem shared_exports :
    (specializeRoots? arrayBundle [3,0,2]).isSome = true ∧
    mixed.2 = [("array",0),("twice",1),("alias",1),("add",2)] ∧ mixed.1.entryFunc = 0 ∧
    (count mixed.1).pap = 0 ∧ (count mixed.1).apply = 0 ∧
    evalPureModule 32 mixed.1 [.scalar 15] = some (.scalar 42) ∧
    evalPureModule 32 {mixed.1 with entryFunc := 1} [.scalar 15] = some (.scalar 42) ∧
    evalPureModule 32 {mixed.1 with entryFunc := 2} [.scalar 7,.scalar 35] = some (.scalar 42) :=
  by decide +kernel

private def smallBudget := optimizeEntries dictBench [("add",2)] { maxWorkers := 2 }

set_option maxRecDepth 32768 in
theorem per_root_budget :
    (specializeRoots? dictBench [0,2] { maxWorkers := 2 }).isNone = true ∧
    smallBudget.2 = [("add",2)] ∧ smallBudget.1.funcs.length = 3 ∧
    (count smallBudget.1).pap = 0 ∧
    evalPureModule 32 smallBudget.1 [.scalar 15] = some (.scalar 42) :=
  by decide +kernel

end Sinter.Frontend.Specialize
