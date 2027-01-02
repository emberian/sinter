-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationSelector

/-!
# Lift a finite question across a recursive caller
Expose a tail recursion under the actual fixed parameter supplied by
its caller. A question in its step may become a bounded decision, even
though the producer by itself ranges over arbitrary structures.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationContext
open Lean Meta ObservationSelector

-- Keep the identity minor as an explicit lambda. NatTail can then
-- verify the state arity before converting saturated calls to jumps.
private theorem loop_eq (f g : Nat → Nat → Nat) (n seed : Nat)
    (base : ∀ x, f 0 x = x)
    (step : ∀ i x, f (Nat.succ i) x = f i (g i x)) :
    f n seed = Nat.rec (motive := fun _ => Nat → Nat) (fun x => x)
      (fun i ih x => ih (g i x)) n seed := by
  induction n generalizing seed with
  | zero => exact base _
  | succ i ih => rw [step]; exact ih _

private theorem onBool (f g : Bool → Nat) (x : Bool)
    (a : f false = g false) (b : f true = g true) : f x = g x := by
  cases x
  exact a
  exact b

-- A failed lookup can already return a default independent of every
-- flag in the caller's data. Stop there instead of enumerating them.
private def flagRows (body : Expr) : List Expr → MetaM (Expr × Expr)
  | [] => literal body
  | t::ts => do
    try return ← literal body
    catch ex =>
      if ex.isRuntime then throw ex
      if let .internal .. := ex then throw ex
    withLocalDeclD `cond (mkConst ``Bool) fun x => do
      let row := body.replace fun e => if e == t then some x else none
      let (a,ha) ← flagRows (row.replaceFVar x (mkConst ``Bool.false)) ts
      let (b,hb) ← flagRows (row.replaceFVar x (mkConst ``Bool.true)) ts
      let v ← if a == b then pure a else mkAppM ``ite #[← mkEq x (mkConst ``Bool.true), b,a]
      let f ← mkLambdaFVars #[x] row
      let g ← mkLambdaFVars #[x] v
      return (v.replaceFVar x t, mkAppN (mkConst ``onBool) #[f,g,t,ha,hb])

private def nat := mkConst ``Nat

private def operands (e : Expr) (op raw : Name) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOfArity op 6 || e.isAppOfArity raw 2 do return none
  let x := e.appFn!.appArg!
  let y := e.appArg!
  unless ← isDefEq e (mkApp2 (mkConst raw) x y) do return none
  return some (x,y)

private def simple (e : Expr) : MetaM Bool := do
  if e.isFVar then return true
  if let some (x,y) ← operands e ``HAdd.hAdd ``Nat.add then
    return x.isFVar && y.isFVar
  if let some (x,y) ← operands e ``HDiv.hDiv ``Nat.div then
    return x.isFVar && (← getNatValue? y).isSome
  return false

/-- Keep cheap residue tests that depend on the current step distinct
    from Boolean payloads captured when the context was constructed.
    Check each combination without assuming that rows are independent. -/
private def classify (question : Expr) (i s : Expr) : MetaM (Array Key × Array Expr) := do
  let keys ← IO.mkRef (#[] : Array Key)
  let flags ← IO.mkRef (#[] : Array Expr)
  let length ← IO.mkRef 0
  question.forEach fun e => do
    length.modify (· + 1)
    if (← length.get) > 512 then throwError "large recursive question"
    if e.hasLooseBVars || !e.hasFVar then return
    if e.containsFVar i.fvarId! || e.containsFVar s.fvarId! then
      let some (x,y) ← operands e ``HMod.hMod ``Nat.mod | return
      let some k ← getNatValue? y | return
      if 2 ≤ k && k ≤ 16 && (← simple x) then keys.modify (·.push ⟨e,x,k⟩)
    else if e.isAppOfArity ``BEq.beq 4 then
      let some (x,y) ← operands e.appFn!.appArg! ``HMod.hMod ``Nat.mod | return
      unless x.isFVar && (← getNatValue? y).isSome && (← getNatValue? e.appArg!).isSome do return
      unless ← isDefEq e (mkApp2 (mkConst ``Nat.beq) e.appFn!.appArg! e.appArg!) do return
      flags.modify (·.push e)
  let ks ← keys.get
  let fs ← flags.get
  unless 0 < ks.size && ks.size ≤ 4 && fs.size ≤ 3 &&
      ks.foldl (fun n k => n*k.width) (2^fs.size) ≤ 128 do
    throwError "recursive decision exceeds budget"
  return (ks.qsort (·.width > ·.width),fs)

/-- Probe only a strict arithmetic operand. The subcomputation itself
    must reduce to one checked payload in every demanded case. -/
private def question? (body i s : Expr) : Nat → MetaM (Option Expr)
  | 0 => return none
  | fuel+1 => do
    for (op,raw) in [(``HAdd.hAdd,``Nat.add),(``HMul.hMul,``Nat.mul),(``HMod.hMod,``Nat.mod)] do
      if let some (x,y) ← operands body op raw then
        if let some k ← question? y i s fuel then return some k
        return ← question? x i s fuel
    if body.isApp && (body.containsFVar i.fvarId! || body.containsFVar s.fvarId!) then
      return some body
    return none

private def user (env : Environment) (n : Name) : Bool :=
  !(env.getModuleIdxFor? n).any fun i =>
    [`Lean,`Init,`Std].contains env.header.moduleNames[i.toNat]!.getRoot

-- Restrict specialization to transparent, ordinary pure declarations.
-- In particular never treat the logical fallback of a partial or
-- foreign function as evidence for dropping its execution.
private def screen (env : Environment) (d : DefinitionVal) : Bool := Id.run do
  let mut todo := #[d.name]
  let mut seen : NameSet := {}
  let mut i := 0
  while i < todo.size do
    if todo.size > 8192 || seen.size ≥ 512 then return false
    let n := todo[i]!
    i := i+1
    if seen.contains n then continue
    seen := seen.insert n
    if [`IO,`EIO,`ST,`BaseIO,`unsafeCast,`unsafeIO].contains n.getRoot ||
        [`dbgTrace,`dbgTraceVal,`dbgTraceIfShared,`dbgSleep,`panic,`panicWithPos,
         `panicWithPosWithDecl].contains n then return false
    unless user env n do continue
    let some info := env.find? n | return false
    if info.isUnsafe || info.isPartial || info.isAxiom || (info matches .opaqueInfo _) then
      return false
    if let .defnInfo v := info then
      if !ObservationSynthesis.ordinary env n then return false
      todo := todo ++ v.value.getUsedConstants
  return true

private def terminal : Nat → Expr → Option Name
  | 0,_ => none
  | f+1,.letE _ _ _ b _ | f+1,.lam _ _ b _ | f+1,.mdata _ b => terminal f b
  | _,e => if e.getAppNumArgs == 3 then e.getAppFn.constName? else none

def candidate (env : Environment) (d : DefinitionVal) : Bool := Id.run do
  unless d.safety == .safe && d.levelParams.isEmpty && d.type.getForallBody.isConstOf ``Nat do
    return false
  let some n := terminal 16 d.value | return false
  let some (.defnInfo k) := env.find? n | return false
  return user env n && k.safety == .safe && k.levelParams.isEmpty &&
    k.type.getForallArity == 3 && k.type.getForallBody.isConstOf ``Nat &&
    (k.value.find? (·.isConstOf ``Nat.brecOn)).isSome

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := bounded do
  let env ← getEnv
  unless candidate env d && screen env d do throwError "unsupported recursive client"
  forallTelescope d.type fun xs _ => do
    for x in xs do
      unless (← inferType x).isConstOf ``Nat do throwError "non-numeric argument"
    let source ← zetaReduce (mkAppN d.value xs).headBeta
    let .const name [] := source.getAppFn | throwError "not a named recursive client"
    let #[fixed,count,seed] := source.getAppArgs | throwError "not a single-context recursion"
    let orig := mkApp (mkConst name) fixed
    unless ← isDefEq (← inferType orig) (← mkArrowN #[nat,nat] nat) do
      throwError "expected a Nat countdown and accumulator"
    withLocalDeclD `i nat fun i => withLocalDeclD `s nat fun s => do
      let succ := mkApp2 orig (mkApp (mkConst ``Nat.succ) i) s
      unless ← isDefEq (mkApp2 orig (mkNatLit 0) s) s do
        throwError "not an identity base"
      let next ← withTransparency .all <| whnf succ
      unless next.isApp && next.appFn! == mkApp orig i do
        throwError "not a tail step {next}"
      let body ← zetaReduce next.appArg!
      let body ← Meta.transform body (pre := fun e => do if e.isMData then return .visit e.consumeMData else return .continue)
      let some q ← question? body i s 4 | throwError "no demand in {body}"
      unless (← inferType q).isConstOf ``Nat && (q.find? (· == fixed)).isSome do
        throwError "no observation of the fixed context"
      let (ks,flags) ← classify q i s
      let (fast,h) ← splitBoolWith (fun r => flagRows r flags.toList) q ks.toList
      let replace := fun x => body.replace fun t => if t == q then some x else none
      let ctx ← withLocalDeclD `v nat fun v => mkLambdaFVars #[v] (mkApp2 orig i (replace v))
      let g ← mkLambdaFVars #[i,s] (replace fast)
      let step ← mkLambdaFVars #[i,s] (← mkCongrArg ctx h)
      let base ← mkLambdaFVars #[s] (← mkEqRefl s)
      let mut pf := mkAppN (mkConst ``loop_eq) #[orig,g,count,seed,base,step]
      let some (_,_,result) := (← inferType pf).eq? | throwError "not an equation"
      for x in xs.reverse do pf ← mkFunExt (← mkLambdaFVars #[x] pf)
      return (← mkLambdaFVars xs result,pf)

def strategy : ObservationSynthesis.Strategy := ⟨"_context",candidate,plan⟩
end Sinter.Elab.ObservationContext
