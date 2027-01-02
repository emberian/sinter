-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationSynthesis

/-! Expose a choice of constructor shapes under a scalar observer.
The discriminator is symbolic. Only the two possible shapes are split,
not the values in the fields or the entire input domain. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationShape
open Lean Meta

private def system (env : Environment) (n : Name) : Bool :=
  (env.getModuleIdxFor? n).any fun i =>
    [`Init,`Lean,`Std].contains env.header.moduleNames[i.toNat]!.getRoot

private def container (e : Expr) : Bool :=
  e.isAppOf ``List || e.isAppOf ``Option || e.isAppOf ``Prod

def candidate (env : Environment) (d : DefinitionVal) : Bool :=
  d.levelParams.isEmpty && d.type.getForallBody.isConstOf ``Nat &&
    d.value.approxDepth ≤ 64 && d.value.getUsedConstants.any fun n =>
      if system env n then false else
      (env.find? n).any fun i => i.isDefinition && container i.type.getForallBody

private def equations (src : DefinitionVal) : MetaM SimpTheorems := do
  let env ← getEnv
  let mut thms : SimpTheorems := {}
  for t in [``Option.map_some,``Option.map_none,``Option.getD_some,``Option.getD_none,
      ``List.length_nil,``List.length_cons,``List.head?_nil,``List.head?_cons,
      ``Nat.zero_add,``Nat.mul_zero,``Nat.add_zero] do
    thms ← thms.addConst t
  let mut seen : NameSet := {}
  let mut todo := src.value.getUsedConstants
  let mut i := 0
  let mut count := 0
  while i < todo.size do
    if todo.size > 1024 then throwError "shape dependency limit"
    let name := todo[i]!
    i := i+1
    if seen.contains name then continue
    seen := seen.insert name
    if [`IO,`EIO,`BaseIO,`ST,`unsafeCast,`unsafeIO].contains name.getRoot ||
       [`dbgTrace,`dbgTraceVal,`dbgTraceIfShared,`dbgSleep,`panic,`panicWithPos,`panicWithPosWithDecl].contains name then
      throwError "non-pure shape dependency {name}"
    if system env name then continue
    let some info := env.find? name | throwError "missing dependency {name}"
    if info.isUnsafe || info.isPartial || info.isAxiom || (info matches .opaqueInfo _) then
      throwError "unsupported dependency {name}"
    if let .defnInfo d := info then
      count := count + 1
      if count > 20 || d.value.approxDepth > 64 then throwError "shape definition limit"
      todo := todo ++ d.value.getUsedConstants
      if d.type.getForallBody.isConstOf ``Nat || container d.type.getForallBody ||
          d.type.getForallBody.isConstOf ``Bool then
        -- A nonrecursive wrapper can be exposed by conversion without
        -- generating equation declarations for every candidate.
        if ← isRecursiveDefinition name then thms ← thms.addDeclToUnfold name
        else thms := thms.addDeclToUnfoldCore name
  return thms

private def bound (e : Expr) : MetaM Unit := do
  let count ← IO.mkRef 0
  e.forEach fun _ => do
    count.modify (· + 1)
    if (← count.get) > 512 then throwError "shape expression limit"

/-- Push the continuation onto each alternative of a data-valued
    conditional. Operate only on closed-over-input expressions.
    Use the original Decidable instance in both the resulting term and the equality proof. -/
private def derive (ctx : Simp.Context) (e : Expr) : Nat → MetaM (Expr × Expr)
  | 0 => throwError "shape split depth"
  | depth+1 => do
    let (r,_) ← Meta.simp e ctx
    bound r.expr
    let h ← r.getProof
    let some test := r.expr.find? (fun q =>
        q.isAppOfArity ``ite 5 && !q.hasLooseBVars && container q.getAppArgs[0]!)
      | return (r.expr,h)
    let args := test.getAppArgs
    let ty := args[0]!
    let prop := args[1]!
    let dec := args[2]!
    let replace := fun value => r.expr.replace fun t => if t == test then some value else none
    let f ← withLocalDeclD `shape ty fun x => mkLambdaFVars #[x] (replace x)
    let lhs ← mkAppOptM ``apply_ite #[none,none,some f,some prop,some dec,some args[3]!,some args[4]!]
    let (a,ha) ← derive ctx (replace args[3]!) depth
    let (b,hb) ← derive ctx (replace args[4]!) depth
    let branch := mkApp3 (mkConst ``ite [1]) (mkConst ``Nat) prop dec
    let out := mkApp2 branch a b
    bound out
    let both ← mkCongr (← mkCongrArg branch ha) hb
    let inner := mkApp6 (mkConst ``Eq.trans [1]) (mkConst ``Nat) r.expr
      (mkApp2 branch (replace args[3]!) (replace args[4]!)) out lhs both
    return (out,mkApp6 (mkConst ``Eq.trans [1]) (mkConst ``Nat) e r.expr out h inner)

/-- A projection can survive in the Decidable instance even after
    simplification of the proposition itself. Unfold transparent
    scalar wrappers and project their known records in that position. -/
private def instances (env : Environment) (e : Expr) : MetaM Expr := do
  let steps ← IO.mkRef 128
  Meta.transform e (pre := fun t => do
    if let .const n _ := t.getAppFn then
      if t.isApp && !system env n then
        if let some (.defnInfo d) := env.find? n then
          if d.type.getForallBody.isConstOf ``Nat || d.type.getForallBody.isConstOf ``Bool then
            if (← steps.get) == 0 then throwError "scalar wrapper limit"
            if let some v ← unfoldDefinition? t then
              steps.modify (· - 1)
              return .visit v.headBeta
    return .continue) (post := fun t => do
      if t.isProj then
        if let some v ← reduceProj? t then return .done v
      return .done t)

/-- Reuse repeated field calculations already demanded by the outer
    decision. Never hoist an expression occurring only in an arm. -/
private def share (e : Expr) : MetaM Expr := do
  unless e.isAppOfArity ``ite 5 do return e
  let a := e.getAppArgs
  let mut body := e
  let vars ← IO.mkRef (#[] : Array Expr)
  a[1]!.forEach fun q => do
    if (← vars.get).size ≥ 4 || q.hasLooseBVars then return
    if q.isAppOfArity ``HMod.hMod 6 || q.isAppOfArity ``HDiv.hDiv 6 ||
        (q.isAppOfArity ``ite 5 && q.getAppArgs[0]!.isConstOf ``Nat) then
      if a[3]!.find? (· == q) |>.isSome then
        if (← inferType q).isConstOf ``Nat then vars.modify (·.push q)
  for q in (← vars.get) do
    if (body.find? (· == q)).isNone then continue
    body ← withLocalDeclD `part (mkConst ``Nat) fun v => do
      let b := body.replace fun t => if t == q then some v else none
      return .letE `part (mkConst ``Nat) q (b.abstract #[v]) false
  return body

private theorem remUpper (x k : Nat) : x % (k+1) ≤ k :=
  Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _))

private theorem quotUpper (x y k : Nat) (h : x ≤ y) : x / k ≤ y / k :=
  Nat.div_le_div_right h

private theorem subUpper (x y k : Nat) (h : x ≤ y) : x - k ≤ y - k :=
  Nat.sub_le_sub_right h k

private theorem plusUpper (x y k : Nat) (h : x ≤ y) : x+k ≤ y+k :=
  Nat.add_le_add_right h k

private theorem remove (x y d : Nat) (h : x ≤ y) (l : Nat.blt y d = true) :
    x % d = x :=
  Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (Nat.blt_eq.mp l))

private theorem guarded (x k other : Nat) :
    (if x ≤ k then x % (k+1) else other) = if x ≤ k then x else other := by
  split
  next h => exact Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)
  next => rfl

private def op (e : Expr) (name orig : Name) : MetaM (Option (Expr × Nat)) := do
  if !(e.isAppOfArity name 6 || e.isAppOfArity orig 2) then return none
  let x := e.appFn!.appArg!
  let some k ← getNatValue? e.appArg! | return none
  if k > 2^32 || !(← inferType x).isConstOf ``Nat then return none
  unless ← isDefEq e (mkApp2 (mkConst orig) x (mkNatLit k)) do return none
  return some (x,k)

/-- Infer an inclusive upper bound paired with its proof. Refusing a
    transfer leaves the original arithmetic in place. -/
private def upper (e : Expr) : Nat → MetaM (Option (Nat × Expr))
  | 0 => pure none
  | d+1 => do
    if let some (x,k+1) ← op e ``HMod.hMod ``Nat.mod then
      return some (k,mkApp2 (mkConst ``remUpper) x (mkNatLit k))
    for (a,b,c,f) in [(``HAdd.hAdd,``Nat.add,``plusUpper,Nat.add),
        (``HSub.hSub,``Nat.sub,``subUpper,Nat.sub),(``HDiv.hDiv,``Nat.div,``quotUpper,Nat.div)] do
      if let some (x,k) ← op e a b then
        let some (y,h) ← upper x d | return none
        return some (f y k,mkApp4 (mkConst c) x (mkNatLit y) (mkNatLit k) h)
    return none

/-- Replace a remainder by its dividend only under a proved upper
    bound. An outer threshold can also justify the replacement on
    the corresponding branch while preserving its complement. -/
private def pruneMod (e : Expr) : MetaM (Expr × Expr) := do
  let keys ← IO.mkRef (#[] : Array Expr)
  e.forEach fun t => do
    if !t.hasLooseBVars && (t.isAppOfArity ``HMod.hMod 6 || t.isAppOfArity ``Nat.mod 2) then
      keys.modify (·.push t)
  let mut body := e
  let mut proof ← mkEqRefl e
  for k in (← keys.get).take 12 do
    let some (x,d) ← op k ``HMod.hMod ``Nat.mod | continue
    let some (y,h) ← upper x 6 | continue
    if !(y < d) then continue
    let pf := mkApp5 (mkConst ``remove) x (mkNatLit y) (mkNatLit d) h (← mkEqRefl (mkConst ``Bool.true))
    let replace := fun v => body.replace fun t => if t == k then some v else none
    let ctx ← withLocalDeclD `term (mkConst ``Nat) fun t => mkLambdaFVars #[t] (replace t)
    proof ← mkEqTrans proof (← mkCongrArg ctx pf)
    body := replace x
  if body.isAppOfArity ``ite 5 && body.getAppArgs[1]!.isAppOfArity ``LE.le 4 then
    let args := body.getAppArgs
    if let some (x,k+1) ← op args[3]! ``HMod.hMod ``Nat.mod then
      let pf := mkApp3 (mkConst ``guarded) x (mkNatLit k) args[4]!
      if let some (_,lhs,rhs) := (← inferType pf).eq? then
        if ← isDefEq lhs body then return (rhs,← mkEqTrans proof pf)
  return (body,proof)

-- Costly repeated Nat terms in the same strict binary arithmetic should
-- remain shared. Never move a calculation out of a branch.
private def arithmetic (x : Expr) :=
  x.isAppOfArity ``HAdd.hAdd 6 || x.isAppOfArity ``HSub.hSub 6 ||
  x.isAppOfArity ``HMul.hMul 6 || x.isAppOfArity ``HDiv.hDiv 6 ||
  x.isAppOfArity ``HMod.hMod 6

private def shareLocal (e : Expr) : MetaM Expr := do
  let mut todo := #[e]
  let mut seen := #[]
  let mut i := 0
  while i < todo.size && i < 64 do
    let q := todo[i]!
    i := i+1
    unless arithmetic q do continue
    if seen.contains q && (← inferType q).isConstOf ``Nat then
      return ← withLocalDeclD `part (mkConst ``Nat) fun v => do
        let b := e.replace fun t => if t == q then some v else none
        return .letE `part (mkConst ``Nat) q (b.abstract #[v]) false
    seen := seen.push q
    todo := (todo.push q.appFn!.appArg!).push q.appArg!
  return e

private def shareBranches (e : Expr) : MetaM Expr := do
  if !e.isAppOfArity ``ite 5 then return ← shareLocal e
  return mkApp2 e.appFn!.appFn! (← shareLocal e.appFn!.appArg!) (← shareLocal e.appArg!)

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  let env ← getEnv
  unless candidate env d do throwError "no shape"
  forallTelescope d.type fun xs _ => do
    unless xs.size > 0 && xs.size ≤ 8 do throwError "arity limit"
    for x in xs do
      unless (← inferType x).isConstOf ``Nat do throwError "expected natural input"
    let input := (mkAppN d.value xs).headBeta
    bound input
    -- Generate recursive equations only after checking input eligibility.
    let thms ← equations d
    -- Preserve simplification evidence even for definitional steps.
    -- Reconstructing a large symbolic remainder by conversion alone
    -- can exhaust kernel recursion in the final congruence.
    let ctx ← Simp.mkContext (config := {maxSteps := 2048, implicitDefEqProofs := false}) (simpTheorems := #[thms])
      (congrTheorems := ← getSimpCongrTheorems)
    let (out,h) ← derive ctx input 3
    let out ← instances env out
    let (out,h2) ← pruneMod out
    let h ← mkEqTrans h h2
    let out ← shareBranches out
    let out ← share out
    bound out
    if out == input || out.getUsedConstants.any (fun n =>
        !system env n || [`List,`Option,`Prod].contains n.getRoot) then
      throwError "shape survives reduction"
    let mut proof := h
    for x in xs.reverse do proof ← mkFunExt (← mkLambdaFVars #[x] proof)
    return (← mkLambdaFVars xs out,proof)

def strategy : ObservationSynthesis.Strategy := ⟨"_shape",candidate,plan⟩

end Sinter.Elab.ObservationShape
