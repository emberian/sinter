/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.OleanCursor

set_option autoImplicit false
namespace Sinter.Frontend
open Sinter.Perceus

namespace ConePrune

/-- Relate calls with identical live arguments. Extra arguments beyond a
known telescope are always live, even on a partially applied function. -/
inductive SameLive : List Bool → List KExpr → List KExpr → Prop where
  | stop (mask) : SameLive mask [] []
  | extra (args) : SameLive [] args args
  | skip {xs ys mask} (a b) : SameLive mask xs ys → SameLive (true::mask) (a::xs) (b::ys)
  | keep {xs ys mask} (a) : SameLive mask xs ys → SameLive (false::mask) (a::xs) (a::ys)

theorem SameLive.erase {mask xs ys} (h : SameLive mask xs ys) :
    EraseM.filterCompArgs mask xs = EraseM.filterCompArgs mask ys := by
  induction h with
  | stop | extra => rfl
  | skip _ _ _ ih => exact ih
  | keep _ _ ih => exact congrArg (List.cons _) ih

private theorem propFormer (ty : KExpr) (h : codomainIsAlwaysSortZero ty = true) :
    isTypeOrMotiveFormer ty = true := by
  induction ty with
  | sort => rfl
  | forallE _ _ _ _ ih => exact ih h
  | _ => cases h

/-- Interpret a complete telescope after all referenced predicate headers
are available. The replacement can contain any expression, even a name
absent from the pruned environment. Extra and Type arguments are retained. -/
def proofArgs (env : CompileEnv) (replace : KExpr → KExpr) : KExpr → List KExpr → List KExpr
  | .forallE _ d t, a::as =>
    (if codomainIsAlwaysSortZero d || isPropProofType env d then replace a else a) ::
      proofArgs env replace t as
  | _, args => args

private theorem proofArgs_live (env : CompileEnv) (replace : KExpr → KExpr)
    (ctx : List KExpr) (ty : KExpr) (args : List KExpr) :
    SameLive (TypedCore.paramMaskFrom env ctx ty) args (proofArgs env replace ty args) := by
  induction ty generalizing ctx args with
  | forallE n d t _ ih =>
    cases args with
    | nil => exact .stop _
    | cons a as =>
      simp only [TypedCore.paramMaskFrom, proofArgs]
      split
      · rename_i h
        have z : isErasedParamType env d = true := by
          rcases Bool.or_eq_true_iff.mp h with h|h
          · simp [isErasedParamType, propFormer d h]
          · simp [isErasedParamType, h]
        rw [z, Bool.true_or]
        exact .skip _ _ (ih (d :: ctx) as)
      · cases (isErasedParamType env d || TypedCore.boundProof env ctx d)
        · exact .keep _ (ih (d :: ctx) as)
        · exact .skip _ _ (ih (d :: ctx) as)
  | _ => exact .extra args

theorem proofArgs_erasure_eq (env : CompileEnv) (replace : KExpr → KExpr)
    (ty : KExpr) (args : List KExpr) :
    EraseM.filterCompArgs (paramErasureMask env ty) (proofArgs env replace ty args) =
      EraseM.filterCompArgs (paramErasureMask env ty) args :=
  (proofArgs_live env replace [] ty args).erase.symm

/-- Compare every binder, opcode, slot representation and alternative.
UnitLower's comparison returns kernel equality evidence. No hashing or
finite sampling of the evaluator is involved. -/
private def compareRows : (xs ys : List AnfFunDecl) → Option (PLift (xs = ys))
  | [], [] => some ⟨rfl⟩
  | x::xs, y::ys => do
    let ⟨e⟩ ← UnitLower.sameDecl x y
    let ⟨es⟩ ← compareRows xs ys
    return ⟨by cases e; cases es; rfl⟩
  | _, _ => none

def erase (e : KEnv) (entry : KName) (fuel : Nat) : Option AnfModule := do
  let rules ← (verifyAllCsimps e).toOption
  let (m,_,_) ← (eraseEntriesWith e [(entry.toString,entry)] fuel true false {} rules).toOption
  return m

/-- Independent translation validation for an arbitrary pair of cones.
Reject failures on either side, even if both fail with the same error.
This check runs in tests, outside the timed demand walk. -/
def compareModules : Option AnfModule → Option AnfModule → Bool
  | some a, some b => a.entryFunc == b.entryFunc && (compareRows a.funcs b.funcs).isSome
  | _, _ => false

def check (full pruned : KEnv) (entry : KName) (fuel : Nat) : Bool :=
  compareModules (erase full entry fuel) (erase pruned entry fuel)

theorem checked {a b : Option AnfModule} (pass : compareModules a b = true) :
    ∃ m, a = some m ∧ b = some m := by
  match a, b with
  | some ⟨xs,i⟩, some ⟨ys,j⟩ =>
    simp only [compareModules, Bool.and_eq_true, beq_iff_eq] at pass
    obtain ⟨rfl,hrows⟩ := pass
    cases e : compareRows xs ys with
    | none => simp [e] at hrows
    | some eq => cases eq.down; exact ⟨_, rfl, rfl⟩
  | none, _ => cases pass
  | some _, none => cases pass

end ConePrune

/-- A successful erasure audit certifies *all* emitted workers, before
specialization, and all fuel bounds and inputs to the pure evaluator. -/
theorem relevantCone_erasure_eq {full pruned : KEnv} {entry : KName} {fuel : Nat}
    (pass : ConePrune.check full pruned entry fuel = true) :
    ∃ a b, ConePrune.erase full entry fuel = some a ∧ ConePrune.erase pruned entry fuel = some b ∧
      a.funcs = b.funcs ∧ a.entryFunc = b.entryFunc ∧
      ∀ steps args, evalPureModule steps a args = evalPureModule steps b args := by
  obtain ⟨m,ha,hb⟩ := ConePrune.checked (a := ConePrune.erase full entry fuel)
    (b := ConePrune.erase pruned entry fuel) pass
  exact ⟨m,m,ha,hb,rfl,rfl,fun _ _ => rfl⟩

namespace ConePrune.Test
open OleanPlugin

private def nat := KExpr.const (.mkSimple "Nat") []
private def yes := KExpr.const (.mkSimple "True") []
private def use := KName.mkSimple "use"
private def live := KName.mkSimple "value"
private def proofName := KName.mkSimple "proof"
private def entry := KName.mkSimple "entry"
private def useTy := KExpr.forallE .anonymous yes (.forallE .anonymous nat nat)
private def ref (n : KName) := KExpr.const n []
private def body := KExpr.mkApps (ref use) [ref proofName,ref live]
private def base : List KDecl :=
  [.defn entry [] nat body none,
   .defn use [] useTy (.lam .anonymous yes (.lam .anonymous nat (.bvar 0))) none]
private def slim : KEnv := {decls := base ++ [.defn live [] nat (.lit (.natVal 42)) none]}
private def full : KEnv := {decls := slim.decls ++
  [.thm proofName [] yes (ref (.mkStr2 "True" "intro"))]}

/-- #tooth. Removing the live Nat (in Type 0) must be refused. -/
def tooth_live_argument : Bool :=
    check full slim entry 32 && !check full {decls := base} entry 32 &&
    (match erase slim entry 32 with
     | none => false
     | some m => evalPureModule 64 m [] == some (.scalar 42))

#guard tooth_live_argument

private def walkTest : Bool := Id.run do
  let mayLoad := fun _ : KName => true
  let hidden := atom (ref proofName)
  let visible := atom (ref live)
  let call := app 16 (app 8 (atom (ref use)) hidden) visible
  let w := visit mayLoad 0 call.deps .live {}
  unless w.refs == [use] do return false
  let w := register mayLoad w use (header useTy)
  let w := register mayLoad w (.mkSimple "Nat") (header (.sort (.succ .zero)))
  unless w.refs == [live,use] && w.waiting.isEmpty do return false
  -- A shared subtree first seen under a proof must still open later.
  let shared := fork 40 hidden.deps visible.deps
  let w := visit mayLoad 0 shared .erased w
  let w := visit mayLoad 0 shared .live w
  let w := visit mayLoad 1 shared .live w
  unless w.refs.count proofName == 2 do return false
  let a := audit 0 call.deps {}
  return a.refs.contains proofName && a.refs.contains live

#guard walkTest

/-- A predicate may arrive after both the call and the callee. The
second argument to this one-field constructor is a dependent proof. -/
private def delayedTest : Bool := Id.run do
  let load := fun _ : KName => true
  let p := KName.mkSimple "Predicate"
  let prop := KExpr.sort .zero
  let a := KExpr.forallE .anonymous (ref p) nat
  let g := Gate.slot use 0
  let w := visit load 0 (.ref proofName) g {}
  let w := register load w use (header a)
  unless w.refs.isEmpty && w.waiting.contains p do return false
  let computational := register load w p (header (.sort (.succ .zero)) false true)
  unless computational.refs == [proofName] do return false
  let w := register load w p (header prop false true)
  unless w.refs.isEmpty && w.waiting.isEmpty do return false
  let ctorTy := KExpr.forallE .anonymous prop (.forallE .anonymous (.bvar 0) nat)
  let ctor := header ctorTy true
  unless ctor.argument 0 == .live && ctor.argument 1 == .erased && ctor.argument 2 == .live do
    return false
  let yesName := KName.mkSimple "True"
  let propArg := visit load 0 (.ref yesName) (ctor.argument 0) {}
  unless propArg.refs == [yesName] do return false
  let miss := visit (fun _ => false) 0 (.ref live) (.slot .anonymous 0) {}
  let thm := register load {} proofName {proof := true}
  return miss.refs == [live] &&
    (visit load 0 (.ref live) (.slot proofName 7) thm).refs.isEmpty

#guard delayedTest

/-- #tooth. The empty case has no successful evaluation or continuation.
Changing a source name, universe or the result type disables recognition. -/
theorem tooth_panic_shape :
    ColdPanic.arity? (.mkStr2 "Custom" "panic") = none ∧
    ColdPanic.signature (.mkSimple "panic") [.mkSimple "u"] useTy = false ∧
    ColdPanic.recognized (.mkSimple "panicCore") [] nat (.lit (.natVal 0)) = false :=
  by decide +kernel

theorem trap_never_returns (x fuel : Nat) (decls : List AnfFunDecl) :
    evalPureExp fuel decls [] [] (ColdPanic.trap x) = none := by
  cases fuel with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ k =>
      simp [ColdPanic.trap, evalPureExp, evalPureRhs, evalPureAtom, PureEnv.lookup?,
        PureEnv.bind, findMatchingPureAlt]

open OleanTestBuilder in
/-- Four actual ConstantInfo records. The caller precedes its callee.
A corrupted proof value may never be decoded in a computational walk. -/
private def input (broken : Bool) : ByteArray :=
  let b : Buf := {}
  let z := boxScalar 0
  let (n,b) := b.emitNameStr z "Nat"
  let (t,b) := b.emitNameStr z "True"
  let (ti,b) := b.emitNameStr t "intro"
  let (e,b) := b.emitNameStr z "entry"
  let (u,b) := b.emitNameStr z "use"
  let (p,b) := b.emitNameStr z "proof"
  let (x,b) := b.emitNameStr z "value"
  let (nat,b) := b.emitCtor 4 [n,z]
  let (yes,b) := b.emitCtor 4 [t,z]
  let (intro,b) := b.emitCtor 4 [ti,z]
  let (f,b) := b.emitCtor 4 [u,z]
  let (a,b) := b.emitCtor 4 [p,z]
  let (v,b) := b.emitCtor 4 [x,z]
  let (one,b) := b.emitCtor 5 [f,a]
  let (both,b) := b.emitCtor 5 [one,v]
  let (arrow,b) := b.emitCtor 7 [z,nat,nat]
  let (ty,b) := b.emitCtor 7 [z,yes,arrow]
  let (bvar,b) := b.emitCtor 0 [z]
  let (lam,b) := b.emitCtor 6 [z,nat,bvar]
  let (val,b) := b.emitCtor 6 [z,yes,lam]
  let (lit,b) := b.emitCtor 0 [boxScalar 42]
  let (answer,b) := b.emitCtor 9 [lit]
  let mk (b : Buf) (nm ty val : UInt64) :=
    let (cv,b) := b.emitCtor 0 [nm,z,ty]
    let (dv,b) := b.emitCtor 0 [cv,val,boxScalar 1,z] [1,0,0,0,0,0,0,0]
    b.emitCtor 1 [dv]
  let (entry,b) := mk b e nat both
  let (use,b) := mk b u ty val
  let (live,b) := mk b x nat answer
  let (cv,b) := b.emitCtor 0 [p,z,yes]
  let (tv,b) := b.emitCtor 0 [cv,if broken then 0 else intro,z]
  let (proof,b) := b.emitCtor 2 [tv]
  let (empty,b) := b.emitArray []
  let (names,b) := b.emitArray [e,u,x,p]
  let (infos,b) := b.emitArray [entry,use,live,proof]
  let (root,b) := b.emitCtor 0 [empty,names,infos,empty,empty,z,z] [0,0,0,0,0,0,0,0]
  b.finalize root

private def decoderTest : Bool := Id.run do
  let .ok env := decodeOleanToKEnv (input false) | return false
  if (decodeOleanToKEnv (input true)).isOk then return false
  for broken in [false,true] do
    let bytes := input broken
    let .ok graph := decodeOleanCone [bytes] [entry] | return false
    let .ok forest := OleanForest.ofBuffers #[bytes] | return false
    let .ok cursor := pullReachableCone forest [entry] true | return false
    for c in [graph,cursor] do
      unless c.decoded == 3 && (c.kenv.findDecl? proofName).isNone &&
          (c.kenv.findDecl? live).isSome && check env c.kenv entry 32 do return false
  return true

#guard decoderTest

end ConePrune.Test
end Sinter.Frontend
