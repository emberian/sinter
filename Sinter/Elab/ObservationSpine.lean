-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationSpine
import Sinter.Elab.ObservationSynthesis

/-!
Transport a terminal scalar observation through a pure list pipeline.
Only expose small saturated producer or observer wrappers. The proof
covers all inputs, including empty lists and both arms of a condition.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationSpine
open Lean Meta Elab Command Sinter.Core.Observation.Spine

private def query (e : Expr) : Bool :=
  e.isAppOfArity ``List.length 2 || e.isAppOfArity ``List.isEmpty 2 ||
  e.isAppOfArity ``List.head? 2 || e.isAppOfArity ``List.countP 3 ||
  e.isAppOfArity ``List.any 3 || e.isAppOfArity ``List.all 3

private def stageName (n : Name) : Bool :=
  [``List.map,``List.filter,``List.filterMap,``List.reverse,``List.flatMap,
   ``List.range,``List.range',``List.zipIdx,``List.mapIdx,``List.replicate,
   ``List.append,``HAppend.hAppend].contains n

private def stage (e : Expr) : Bool :=
  e.isApp && e.getAppFn.constName?.any stageName

private def system (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i =>
    [`Init,`Lean,`Std].contains env.header.moduleNames[i.toNat]!.getRoot

-- Exposing a product merely because one field contains a query can
-- duplicate a shared traversal under projections of the other fields.
-- Keep the product boundary and discover eligible callees independently.
private def observerType (ty : Expr) : Bool :=
  ty.isConstOf ``Nat || ty.isConstOf ``Bool || ty.isAppOf ``Option

private def wrapper? (env : Environment) (n : Name) : Option Nat := do
  guard (!system env n)
  let some (.defnInfo d) := env.find? n | none
  guard (d.safety == .safe && d.value.approxDepth < 48)
  let ty := d.type.getForallBody
  guard ((ty.isAppOf ``List && (d.value.find? stage).isSome) ||
         (observerType ty && (d.value.find? query).isSome))
  let arity := d.type.getForallArity
  guard (arity > 0 && arity ≤ 8)
  return arity

def candidate (env : Environment) (d : DefinitionVal) : Bool :=
  let ty := d.type.getForallBody
  observerType ty &&
    ((d.value.find? query).isSome ||
     d.value.getUsedConstants.any fun n => (wrapper? env n).isSome)

/-- The equations assume pure total values. Decline an open callback
    at the boundary, as well as visible partial or opaque project
    helpers, debug hooks, panics and IO. These conservative checks do
    not constitute a general effect system. -/
def screen (env : Environment) (d : DefinitionVal) : MetaM Unit := do
  forallTelescope d.type fun xs _ => do
    for x in xs do
      if (← whnf (← inferType x)).isForall then
        throwError "unresolved function input {x}"
  let mut seen : NameSet := {}
  let mut todo := d.value.getUsedConstants ++ d.type.getUsedConstants
  -- Bound source expansion separately from repeated references to
  -- shared declarations. A single consumer may have many such edges.
  let mut expanded := 0
  let mut i := 0
  while i < todo.size do
    if todo.size > 16384 then throwError "spine dependency edge limit"
    let n := todo[i]!
    i := i+1
    if seen.contains n then continue
    seen := seen.insert n
    if [`IO,`EIO,`BaseIO,`ST,`unsafeCast,`unsafeIO].contains n.getRoot ||
       [`dbgTrace,`dbgTraceVal,`dbgTraceIfShared,`dbgSleep,`panic,`panicWithPos,`panicWithPosWithDecl].contains n then
      throwError "non-pure observation dependency {n}"
    if system env n then continue
    let some info := env.find? n | throwError "missing source dependency {n}"
    if info.isUnsafe || info.isPartial || info.isAxiom || (info matches .opaqueInfo _) then
      throwError "unsupported observation dependency {n}"
    if let .defnInfo v := info then
      if expanded == 512 then throwError "spine definition limit"
      expanded := expanded + 1
      todo := todo ++ v.value.getUsedConstants ++ v.type.getUsedConstants

/-- Only inline an application if no compound argument occurs twice in
    the result. Leaves reused by an enclosing let remain variables. -/
private def linear (body arg : Expr) : Bool := Id.run do
  if arg.isFVar || arg.isConst || arg.isLit then return true
  let mut todo := [body]
  let mut hit := false
  for _ in [:256] do
    let x::xs := todo | return true
    todo := xs
    if x == arg then
      if hit then return false
      hit := true
      continue
    match x with
    | .app f a | .forallE _ f a _ | .lam _ f a _ => todo := f :: a :: xs
    | .letE _ t v b _ => todo := t :: v :: b :: xs
    | .mdata _ v | .proj _ _ v => todo := v :: xs
    | _ => pure ()
  return false

private def expose (env : Environment) (e : Expr) : MetaM Expr := do
  let mut out := e
  for _ in [:3] do
    let budget ← IO.mkRef 256
    let next ← Meta.transform out (pre := fun a => do
      if (← budget.get) == 0 then throwError "spine exposure limit"
      budget.modify (· - 1)
      if let .letE _ _ v b _ := a then
        if query b && b.getAppNumArgs == 2 && b.appArg! == .bvar 0 then
          return .visit (b.instantiate1 v)
      return .continue) (post := fun a => do
      if a.isApp && a.getAppFn.constName?.any (fun n => wrapper? env n == some a.getAppNumArgs) then
        if let some val ← unfoldDefinition? a then
          let v := val.headBeta
          if a.getAppArgs.all (linear v) then return .done v
      return .done a)
    if next == out then break
    out := next
  return out

private def laws : List Name :=
  [``List.length_map,``List.length_reverse,``List.length_mapIdx,``List.length_zipIdx,
   ``List.length_replicate,``List.length_append,``List.length_range,``List.length_range',
   ``lengthFilter,``List.length_filterMap_eq_countP,``lengthFlatMap,
   ``List.countP_map,``List.countP_filterMap,``List.countP_reverse,``countFilter,
   ``countRange,``foldRange,``findRange,``anyRange,
   ``List.isEmpty_map,``List.isEmpty_reverse,``List.isEmpty_replicate,``emptyAppend,``emptyFilter,
   ``List.head?_map,``List.head?_filter,``List.head?_filterMap,``List.head?_reverse,
   ``List.any_filter,``List.any_map,``List.any_filterMap,``List.all_map,``List.all_filter]

-- The first rewrite needs both a consumer and a producer. A producer
-- in a separate top-level let value cannot reach a variable in the body
-- because this simplification disables zeta and zetaDelta. Do this
-- *after* exposure so single-use lets and wrapper calls still compose.
-- Stay conservative inside a component, where beta, iota, or projection
-- can connect the two even if they are not yet adjacent.
private def possible : Expr → Bool
  | .lam _ t b _ => possible t || possible b
  | .letE _ t v b _ => possible t || possible v || possible b
  | e => Id.run do
    let consumer := fun (a : Expr) =>
      query a || a.isAppOfArity ``List.find? 3 || a.isAppOfArity ``List.foldl 5
    if (e.find? fun a => consumer a && !a.appArg!.isBVar).isSome then return true
    -- Include heads used as values, before the arguments arrive.
    let names := e.getUsedConstants
    return names.any stageName && names.any fun n =>
      [``List.length,``List.isEmpty,``List.head?,``List.countP,``List.any,``List.all,
       ``List.find?,``List.foldl].contains n

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  let env ← getEnv
  unless d.levelParams.isEmpty && d.safety == .safe && candidate env d do
    throwError "expected a safe monomorphic list observer"
  screen env d
  let exposed ← expose env d.value
  unless possible exposed do
    throwError "no spine observation transported"
  let mut thms : SimpTheorems := {}
  for n in laws do thms ← thms.addConst n
  let ctx ← Simp.mkContext (config := {maxSteps := 3000, zeta := false, zetaDelta := false})
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r,stats) ← Meta.simp exposed ctx
  unless stats.usedTheorems.toArray.any (fun t => thms.isLemma t) do
    throwError "no spine observation transported"
  return (r.expr,← r.getProof)

def strategy : ObservationSynthesis.Strategy := ⟨"_spine",candidate,plan⟩
end Sinter.Elab.ObservationSpine
