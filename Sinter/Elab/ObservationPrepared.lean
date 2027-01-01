-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationPrepared
import Sinter.Elab.ObservationRuns
import Sinter.Elab.ObservationSpine

/-!
# Discover a run fold whose initial state depends on the output count

Use the adjacent-run equations on symbolic arrays. Then recover the
consumer as an affine action, independent of its initial hash. If the
index is only observed through a quotient, traverse the image of that
quotient. Consecutive buckets can still generate the same value.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationPrepared
open Lean Meta Sinter.Core.Observation.Prepared

/-- A checked decomposition in the caller's context. The proof connects
    the *original* body to `value`, including bucket elimination, when
    applicable. The unreduced extent is retained for use by later clients. -/
structure Stream where
  b : Expr
  m : Expr
  n : Expr
  g : Expr
  width : Option Expr
  proof : Expr
  deriving Inhabited

def Stream.extent (s : Stream) : Expr :=
  match s.width with
  | none => s.n
  | some w => mkApp2 (mkConst ``bucketCount) s.n w

def Stream.value (s : Stream) : Expr :=
  mkApp4 (mkConst ``one) s.b s.m s.g s.extent

def candidate (_ : Environment) (d : DefinitionVal) : Bool :=
  d.safety == .safe && d.levelParams.isEmpty && d.type.getForallBody.isConstOf ``Nat &&
    let names := d.value.getUsedConstants
    [``Array.foldl, ``Array.size, ``Array.range, ``Array.map].all names.contains

/-- Open the outer spine of array builders without descending into the
    generator. Strict surrounding captures are handled by `region` below. -/
private def head (e : Expr) : MetaM (Expr × Array Expr) := do
  let mut t := e
  let mut opened := #[]
  for _ in [:32] do
    t := t.consumeMData.headBeta
    let .letE _ _ v b _ := t | return (t,opened)
    if v.isApp then opened := opened.push v
    t := b.instantiate1 v
  throwError "too many nested bindings in run observation"

/-- Expose at most one named wrapper. Do not unfold a primitive
    operation into the representation used by its implementation. -/
private def wrapper (e : Expr) : MetaM Expr := do
  let some n := e.getAppFn.constName? | return e
  let env ← getEnv
  if let some i := env.getModuleIdxFor? n then
    if [`Init,`Std,`Lean].contains env.header.moduleNames[i.toNat]!.getRoot then return e
  let some (.defnInfo d) := env.find? n | return e
  if d.safety != .safe || d.value.approxDepth > 64 || e.getAppNumArgs != d.type.getForallArity then
    return e
  let some val ← unfoldDefinition? e | return e
  return val.headBeta

private def matchesKernel (a b : Expr) : MetaM Bool := do
  match Kernel.isDefEq (← getEnv) (← getLCtx) a b with
  | .ok eq => return eq
  | .error .interrupted => throwInterruptException
  | .error ex => throwError "run conversion · {ex.toMessageData (← getOptions)}"

private def parameters (f : Expr) : MetaM (Expr × Expr) := do
  if f.isAppOfArity ``roll 2 then return (f.appFn!.appArg!, f.appArg!)
  withLocalDeclD `state (mkConst ``Nat) fun h =>
    withLocalDeclD `value (mkConst ``Nat) fun v => do
      let (r,_) ← head (← wrapper (mkApp2 f h v).headBeta)
      unless r.isAppOfArity ``HMod.hMod 6 || r.isAppOfArity ``Nat.mod 2 do
        throwError "expected a modular update"
      let a := r.appFn!.appArg!
      unless a.isAppOfArity ``HAdd.hAdd 6 || a.isAppOfArity ``Nat.add 2 do
        throwError "expected a sum"
      let t := a.appFn!.appArg!
      unless t.isAppOfArity ``HMul.hMul 6 || t.isAppOfArity ``Nat.mul 2 do
        throwError "expected a product"
      let b := t.appArg!
      let m := r.appArg!
      if [b,m].any (fun x => x.containsFVar h.fvarId! || x.containsFVar v.fvarId!) then
        throwError "state-dependent action parameters"
      unless ← matchesKernel f (mkApp2 (mkConst ``roll) b m) do
        throwError "update is not a modular roll"
      return (b,m)

/-- Require all uses of the index to factor through the same quotient.
    A fallback to the full range still eliminates both arrays. -/
private def bucket? (f : Expr) : MetaM (Option (Expr × Expr)) :=
  withLocalDeclD `i (mkConst ``Nat) fun i => do
    let body ← wrapper (mkApp f i).headBeta
    let some q := body.find? fun t =>
      (t.isAppOfArity ``HDiv.hDiv 6 || t.isAppOfArity ``Nat.div 2) &&
      t.appFn!.appArg! == i && !t.hasLooseBVars && !t.appArg!.containsFVar i.fvarId!
      | return none
    let w := q.appArg!
    unless ← matchesKernel q (mkApp2 (mkConst ``Nat.div) i w) do return none
    withLocalDeclD `bucket (mkConst ``Nat) fun k => do
      let next := body.replace fun t => if t == q then some k else none
      if next.containsFVar i.fvarId! then return none
      -- Contracts often give the quotient a name before using it.
      -- Inline that alias only. Preserve any other sharing inside f.
      let next := match next with
        | .letE _ _ v b _ => if v == k then b.instantiate1 k else next
        | _ => next
      return some (← mkLambdaFVars #[k] next, w)

/-- Recover a complete stream from an open natural-valued client.
    A successful shape match alone does not authorize a change. Check
    the final term against the unmodified source in the local context. -/
def extract (body : Expr) : MetaM Stream := do
  let (fold,opened) ← head body
  unless fold.isAppOfArity ``Array.foldl 7 do throwError "expected an array fold"
  let args := fold.getAppArgs
  unless args[0]!.isConstOf ``Nat && args[1]!.isConstOf ``Nat do
    throwError "expected natural runs and a natural accumulator"
  let ys := args[4]!
  unless ys.isApp && args[3]!.isAppOfArity ``Array.size 2 &&
      args[3]!.appArg! == ys && args[6]! == args[3]! &&
      (← getNatValue? args[5]!) == some 0 do
    throwError "expected full traversal seeded with the compressed size"
  let xs := ys.appArg!
  unless xs.isAppOfArity ``Array.map 4 && xs.appArg!.isAppOfArity ``Array.range 1 do
    throwError "expected a mapped range"
  let n := xs.appArg!.appArg!
  let g := xs.appFn!.appArg!
  let (b,m) ← parameters args[2]!
  let src := ys.appFn!
  let standard := (← mkAppM ``Sinter.Core.Observation.Runs.compress #[xs]).appFn!
  let sourceProof ← if ← matchesKernel src standard then mkEqRefl standard
    else Prod.snd <$> ObservationRuns.recover src
  let ctx ← withLocalDeclD `runs (← inferType ys) fun y =>
    mkLambdaFVars #[y] (fold.replace fun t => if t == ys then some y else none)
  let surface ← mkCongrArg ctx (← mkCongrFun sourceProof xs)
  let (gen,width,law) ← match ← bucket? g with
    | some (gen,w) => pure (gen,some w,mkApp5 (mkConst ``bucket_eq) b m gen n w)
    | none => pure (g,none,mkApp4 (mkConst ``one_eq) b m g n)
  let s : Stream := ⟨b,m,n,gen,width,← mkEqTrans surface law⟩
  -- Opening a strict outer let is only a discovery operation. Never
  -- re-emit a captured array or computation inside the new generator.
  if !opened.isEmpty && (gen.find? opened.contains).isSome then
    throwError "stream would sink a strict binding into the generator"
  match Kernel.check (← getEnv) (← getLCtx) s.proof with
  | .ok ty =>
    unless ← matchesKernel ty (← mkEq body s.value) do
      throwError "run certificate has different endpoints"
  | .error .interrupted => throwInterruptException
  | .error ex => throwError "run certificate · {ex.toMessageData (← getOptions)}"
  return s

/-- A capture may be much more expensive than a source element. Keep
    strict lets outside the loop even when they are used only once in
    the generator's syntax. -/
private def region : Nat → Expr → MetaM (Expr × Expr)
  | 0, _ => throwError "run capture depth limit"
  | k+1, e => do
    if let .letE name ty v body nd := e.consumeMData then
      let preserve : MetaM (Expr × Expr) := withLocalDeclD name ty fun x => do
        let (res,h) ← region k (body.instantiate1 x)
        return (.letE name ty v (res.abstract #[x]) nd,mkApp (← mkLambdaFVars #[x] h) v)
      if !ty.isAppOf ``Array then return ← preserve
      -- The first array might be an unrelated lookup table. Prefer
      -- the innermost sufficient cut so such bindings remain shared.
      try return ← preserve
      catch ex =>
        if let .internal .. := ex then throw ex
        if ex.isRuntime then throw ex
    let s ← extract e
    return (s.value,s.proof)

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  unless candidate (← getEnv) d do throwError "expected a mapped range with a size-seeded fold"
  ObservationSpine.screen (← getEnv) d
  lambdaTelescope d.value fun xs body => do
    let (value,h) ← region 32 body
    let mut proof := h
    for x in xs.reverse do proof ← mkFunExt (← mkLambdaFVars #[x] proof)
    return (← mkLambdaFVars xs value,proof)

def strategy : ObservationSynthesis.Strategy := ⟨"_streamRuns", candidate, plan⟩

end Sinter.Elab.ObservationPrepared
