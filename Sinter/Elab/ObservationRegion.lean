-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationSelector

/-!
# Eliminate a bounded constructor region under a scalar observation

The outer loop and the values stored in each node can remain unknown.
A literal recursion depth bounds the producer's shape. Expose equations
inside the caller, including under binders, until the intermediate tree
has disappeared. Reject any surviving project computation. No mutable
arena operations or assumptions about reference counts are introduced.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationRegion
open Lean Meta

private theorem seed (x i : Nat) : x + (i+x) = 2*x+i := by omega
private theorem step (x i n b : Nat) : n*x+b+(i+x) = (n+1)*x+(b+i) := by
  rw [Nat.add_mul,Nat.one_mul]
  omega

private def project (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).all fun k =>
    ![`Init,`Lean,`Std].contains env.header.moduleNames[k.toNat]!.getRoot

private def small (e : Expr) : Bool := Id.run do
  let v := if e.isAppOfArity ``OfNat.ofNat 3 then e.getAppArgs[1]! else e
  let .lit (.natVal n) := v | return false
  return n ≤ 64

private def builder (env : Environment) (e : Expr) : Bool := Id.run do
  if !e.isApp || !small e.appArg! then return false
  let some n := e.getAppFn.constName? | return false
  unless project env n do return false
  let some (.defnInfo d) := env.find? n | return false
  unless d.safety == .safe && d.type.getForallArity == e.getAppNumArgs do return false
  let some name := d.type.getForallBody.getAppFn.constName? | return false
  unless project env name do return false
  let some (.inductInfo _) := env.find? name | return false
  return (d.value.find? (·.isConstOf ``Nat.brecOn)).isSome

def candidate (env : Environment) (d : DefinitionVal) : Bool :=
  d.levelParams.isEmpty && d.safety == .safe && d.type.getForallBody.isConstOf ``Nat &&
    d.value.approxDepth ≤ 96 && (d.value.find? (builder env)).isSome

/-- Count occurrences instead of distinct DAG nodes. A repeated subtree
    can cost as much on its second use as on its first. -/
private def size (e : Expr) (limit : Nat) : MetaM Nat := do
  let mut todo := [e]
  for i in [:limit] do
    let t::ts := todo | return i
    todo := match t with
      | .app a b | .forallE _ a b _ | .lam _ a b _ => a::b::ts
      | .letE _ t v b _ => t::v::b::ts
      | .mdata _ b | .proj _ _ b => b::ts
      | _ => ts
  throwError "region expression exceeds {limit} nodes"

private def screen (env : Environment) (d : DefinitionVal) : MetaM Unit := do
  forallTelescope d.type fun xs _ => do
    unless 0 < xs.size && xs.size ≤ 8 do throwError "unsupported scalar arity"
    for x in xs do
      unless (← inferType x).isConstOf ``Nat do throwError "expected natural arguments"
  let mut seen : NameSet := {}
  let mut todo := d.value.getUsedConstants
  let mut i := 0
  let mut count := 0
  while i < todo.size do
    if todo.size > 4096 then throwError "region dependency limit"
    let n := todo[i]!
    i := i+1
    if seen.contains n then continue
    seen := seen.insert n
    if [`IO,`EIO,`BaseIO,`ST,`unsafeCast,`unsafeIO].contains n.getRoot ||
        [`dbgTrace,`dbgTraceVal,`dbgTraceIfShared,`dbgSleep,`panic,`panicWithPos,`panicWithPosWithDecl].contains n then
      throwError "non-pure region dependency {n}"
    unless project env n do continue
    if (isCtorIdxCore? env n).isSome then continue
    let some info := env.find? n | throwError "unknown region dependency {n}"
    if info.isUnsafe || info.isPartial || info.isAxiom || (info matches .opaqueInfo _) ||
        isExtern env n || (Compiler.getImplementedBy? env n).isSome then
      throwError "unsupported region dependency {n}"
    if let .defnInfo f := info then
      if count == 64 then throwError "region declaration limit"
      count := count+1
      todo := todo ++ f.value.getUsedConstants

private def simplify (e : Expr) (thms : SimpTheorems) (steps : Nat) (ground := false) :
    MetaM (Expr × Expr) := do
  let ctx ← Simp.mkContext (config := {maxSteps := steps, implicitDefEqProofs := false, ground})
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r,_) ← Meta.simp e ctx
  discard <| size r.expr 32768
  return (r.expr,← r.getProof)

/-- New heads can become visible as constructors cancel. Add only
    the equations reached on the previous pass. -/
private def expose (env : Environment) (e : Expr) : MetaM (Expr × Expr) := do
  let mut thms : SimpTheorems := {}
  let mut seen : NameSet := {}
  let mut out := e
  let mut pf ← mkEqRefl e
  for _ in [:4] do
    let before := seen.size
    for n in out.getUsedConstants do
      unless project env n && !seen.contains n do continue
      if let some (.defnInfo d) := env.find? n then
        if d.type.getForallBody.isSort then continue
        if seen.size == 12 then throwError "too many exposed definitions"
        seen := seen.insert n
        thms ← thms.addDeclToUnfold n
    if seen.size == before then break
    let (v,h) ← simplify out thms 20000
    if v == out then break
    out := v
    pf ← mkEqTrans pf h
  for n in out.getUsedConstants do
    unless project env n do continue
    match env.find? n with
    | some (.defnInfo d) =>
      unless d.type.getForallBody.isSort do throwError "region still calls {n}"
    | some (.ctorInfo c) =>
      if c.numFields != 0 then throwError "constructor {n} remains"
    | some (.inductInfo _) => pure ()
    | _ => throwError "residual region dependency {n}"
  return (out,pf)

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := ObservationSelector.bounded do
  let env ← getEnv
  unless candidate env d do throwError "missing bounded data producer"
  screen env d
  let original ← size d.value 2048
  let (e,h) ← expose env d.value
  -- Collect runs of the same symbolic summand with literal offsets.
  -- These rules specialize only standard natural-number addition.
  let thms ← (← ({} : SimpTheorems).addConst ``seed).addConst ``step
  let (v,h') ← simplify e thms 4000 true
  if v == d.value then throwError "unchanged region"
  discard <| size v (original+128)
  return (v,← mkEqTrans h h')

def strategy : ObservationSynthesis.Strategy := ⟨"_region",candidate,plan⟩

end Sinter.Elab.ObservationRegion
