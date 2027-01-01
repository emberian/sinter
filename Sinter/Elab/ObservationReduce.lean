-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationReduce
import Sinter.Elab.ObservationRelink
import Sinter.Elab.ObservationSelector

/-! Keep a finite residual producer at runtime when it cannot be
normalized during proof search. Select an actual strict question in a
tail-loop transition and share its answer across later transitions. -/
set_option autoImplicit false
namespace Sinter.Elab.ObservationReduce
open Lean Meta Sinter.Core.Observation.Reduce
private def nat := mkConst ``Nat

private def user (env : Environment) (n : Name) : Bool := Id.run do
  if let some idx := env.getModuleIdxFor? n then
    return ![`Lean,`Init,`Std].contains env.header.moduleNames[idx.toNat]!.getRoot
  return true

private def candidate (env : Environment) (n : Name) (arity : Nat) : Option DefinitionVal := do
  guard (user env n)
  let .defnInfo d ← env.find? n | none
  guard (d.safety == .safe && d.levelParams.isEmpty && d.type.getForallArity == arity)
  guard (d.type.getForallBody == nat && d.value.approxDepth ≤ 256)
  return d

/-- Do not turn a potentially delayed argument of a user function
    into a strict one. Only follow the two arguments of a known strict
    natural operator using its standard instance. -/
private def strictArgs (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let .const n _ := e.getAppFn | return none
  let ops := [(``HAdd.hAdd,``Nat.add),(``HSub.hSub,``Nat.sub),(``HMul.hMul,``Nat.mul),
              (``HDiv.hDiv,``Nat.div),(``HMod.hMod,``Nat.mod)]
  let some (_,op) := ops.find? (fun (h,f) => (h == n && e.getAppNumArgs == 6) ||
      (f == n && e.getAppNumArgs == 2)) | return none
  let x := e.appFn!.appArg!
  let y := e.appArg!
  unless (← inferType x) == nat && (← inferType y) == nat do return none
  unless ← isDefEq e (mkApp2 (mkConst op) x y) do return none
  return some (x,y)

private structure Request where
  call : Expr
  key : Expr
  answer : Expr
  equation : Expr
  width : Nat
  deriving Inhabited

/-- A source equality concerns pure values. Reject user callbacks,
    tracing, unsafe and operational project definitions when inspecting
    a first-use plan. Initial library routines (including opaque string
    primitives) keep their ordinary implementation. -/
private def screen (env : Environment) (d : DefinitionVal) : Bool := Id.run do
  let mut todo := d.value.getUsedConstants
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
    if let .defnInfo v := info then todo := todo ++ v.value.getUsedConstants
  return true

/-- Combine remainders of one dividend into a finite request key.
    The proposed period is never trusted: each projection is justified
    by a divisibility witness and the resulting equality is checked at
    the original loop step. -/
private def expose (call : Expr) : MetaM (Option Request) := do
  let .app (.const f []) arg := call | return none
  let env ← getEnv
  let some d := candidate env f 1 | return none
  unless d.type.bindingDomain! == nat && arg.hasFVar do return none
  withLocalDeclD `x nat fun x => withLocalDeclD `k nat fun k => do
    let body := (mkApp d.value x).headBeta
    let keys ← IO.mkRef #[]
    body.forEach fun t => do
      if (t.isAppOfArity ``HMod.hMod 6 || t.isAppOfArity ``Nat.mod 2) &&
          !t.hasLooseBVars && t.containsFVar x.fvarId! then keys.modify (·.push t)
    let keys ← keys.get
    let some first := keys[0]? | return none
    if keys.size > 8 || !screen env d then return none
    let input := first.appFn!.appArg!
    if input != x then
      unless input.isAppOfArity ``HDiv.hDiv 6 || input.isAppOfArity ``Nat.div 2 do return none
      let some (a,b) ← strictArgs input | return none
      unless a == x && (← getNatValue? b).isSome do return none
    let mut width := 1
    let mut terms := #[]
    for key in keys do
      let some (a,m) ← strictArgs key | return none
      let some n ← getNatValue? m | return none
      unless a == input && 2 ≤ n && n ≤ 16 do return none
      width := Nat.lcm width n
      if width > 16 then return none
      terms := terms.push (key,n)
    let period := mkNatLit width
    let index := mkApp2 (mkConst ``Nat.mod) input period
    let mut actual := body
    let mut residual := body
    let mut proof ← mkEqRefl body
    for (key,n) in terms do
      if width == n then
        residual := residual.replace fun e => if e == key then some k else none
        continue
      let m := mkNatLit n
      let dvd := mkApp3 (mkConst ``Nat.dvd_of_mod_eq_zero) m period (← mkEqRefl (mkNatLit 0))
      let eq := mkApp4 (mkConst ``Nat.mod_mod_of_dvd) m period input dvd
      let mod := fun v => mkApp2 (mkConst ``Nat.mod) v m
      let replace := fun (e t : Expr) => e.replace fun z => if z == key then some t else none
      let ctx ← mkLambdaFVars #[k] (replace actual k)
      proof ← mkEqTrans proof (← mkCongrArg ctx (← mkEqSymm eq))
      actual := replace actual (mod index)
      residual := replace residual (mod k)
    if residual.containsFVar x.fvarId! then return none
    let answer ← mkLambdaFVars #[k] residual
    return some ⟨call,index.replaceFVar x arg,answer,proof.replaceFVar x arg,width⟩

private def find? : Nat → Expr → MetaM (Option Request)
  | 0,_ => pure none
  | depth+1,e => do
    if let some r ← expose e then return some r
    let some (a,b) ← strictArgs e | return none
    if let some r ← find? depth a then return some r
    find? depth b

private structure Plan where
  value : Expr
  link : Expr
  certificate : Expr
  width : Nat
  deriving Inhabited

private def plan (d : DefinitionVal) : MetaM (Option Plan) := do
  unless d.type == (← mkArrowN #[nat,nat] nat) &&
    (d.value.find? (·.isConstOf ``Nat.brecOn)).isSome do return none
  withLocalDeclD `i nat fun i => withLocalDeclD `s nat fun s => do
    let source := mkConst d.name
    let succ := mkApp2 source (mkApp (mkConst ``Nat.succ) i) s
    let e ← withTransparency .all <| whnf succ
    unless e.isAppOfArity d.name 2 && e.appFn!.appArg! == i do return none
    let next := e.appArg!
    let some r ← find? 12 next | return none
    unless screen (← getEnv) d do return none
    let z ← withLocalDeclD `initial nat fun a => do
      let raw := mkApp2 source (mkNatLit 0) a
      let result ← withTransparency .all (whnf raw)
      mkLambdaFVars #[a] (if result == a || result.isLit then result else raw)
    let select ← mkLambdaFVars #[i,s] r.key
    let advance ← withLocalDeclD `v nat fun v =>
      mkLambdaFVars #[i,s,v] (next.replace fun t => if t == r.call then some v else none)
    let base ← mkLambdaFVars #[s] (← mkEqRefl (mkApp2 source (mkNatLit 0) s))
    let eq ← withLocalDeclD `v nat fun v => do
      let ctx ← mkLambdaFVars #[v] (mkApp2 source i (mkApp3 advance i s v))
      mkCongrArg ctx r.equation
    let step ← mkLambdaFVars #[i,s] eq
    let h := mkAppN (mkConst ``correct) #[source,z,select,r.answer,advance,base,step]
    let f := mkAppN (mkConst ``run) #[z,select,r.answer,advance,i,s,mkConst ``Cache.empty]
    let k := mkNatLit r.width
    let lt := mkApp3 (mkConst ``Nat.mod_lt) r.key.appFn!.appArg! k
      (mkApp (mkConst ``Nat.succ_pos) (mkNatLit (r.width-1)))
    let bound ← mkLambdaFVars #[i,s] lt
    let miss := mkAppN (mkConst ``trace_bound) #[z,select,r.answer,advance,k,i,s,bound]
    let erase := mkAppN (mkConst ``trace_fst) #[z,select,r.answer,advance,i,s,mkConst ``Cache.empty]
    let certificate ← mkLambdaFVars #[i,s] (← mkAppM ``And.intro #[erase,miss])
    return some ⟨← mkLambdaFVars #[i,s] f,h,certificate,r.width⟩

private def search (root dst : Name) : MetaM (Name × Nat) := do
  let env ← getEnv
  let mut todo := #[root]
  let mut seen : NameSet := {}
  let mut i := 0
  while i < todo.size && i < 1024 do
    let n := todo[i]!
    i := i+1
    if seen.contains n || !user env n then continue
    seen := seen.insert n
    let some (.defnInfo d) := env.find? n | continue
    unless d.safety == .safe && d.levelParams.isEmpty do continue
    if let some p ← plan d then
      let target := dst ++ `cached
      let link := target.appendAfter "_link"
      addDecl (.defnDecl {name := target, type := d.type, value := p.value, levelParams := [], hints := .abbrev, safety := .safe})
      let type ← mkEq (mkConst n) (mkConst target)
      addDecl (.thmDecl {name := link,levelParams := [],type,value := p.link})
      let receipt := target.appendAfter "_trace"
      let ty ← inferType p.certificate
      addDecl (.thmDecl {name := receipt,levelParams := [],type := ty,value := p.certificate})
      ObservationRelink.relink root dst #[(n,target,link)]
      logInfo m!"{n} · first-use memo, width {p.width}, checked by {receipt}"
      return (n,p.width)
    todo := todo ++ d.value.getUsedConstants
  throwError "no finite residual through an eligible tail loop"

def optimizeWithReceipt (root dst : Name) : MetaM (Name × Nat) := do
  let saved ← saveState
  try
    withOptions (fun opts => Elab.async.set opts false) do
      ObservationSelector.bounded (search root dst)
  catch ex =>
    saved.restore
    throw ex

def optimize (root dst : Name) : MetaM Unit := discard <| optimizeWithReceipt root dst

end Sinter.Elab.ObservationReduce
