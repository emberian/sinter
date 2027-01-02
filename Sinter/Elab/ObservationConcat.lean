-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationConcat
import Sinter.Elab.ObservationSynthesis
import Sinter.Elab.ObservationSpine
import Sinter.Elab.ObservationGuard

/-!
# Fold over the fragments of a constructed string

Expose only the operand of a fold. Preserve the original wrapper for
clients which need the string itself. Limit expansion to small producers.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationConcat
open Lean Meta Sinter.Core.Observation.Concat

private def stringFold (e : Expr) : Bool :=
  e.isAppOfArity ``String.foldl 4 || e.isAppOfArity ``String.foldr 4

private def listFold (e : Expr) : Bool :=
  e.isAppOfArity ``List.foldl 5 || e.isAppOfArity ``List.foldr 5

private def client (e : Expr) : Bool :=
  stringFold e || (listFold e && e.appArg!.isAppOfArity ``String.toList 1)

def candidate (_ : Environment) (d : DefinitionVal) : Bool :=
  d.levelParams.isEmpty && d.safety == .safe &&
    (d.value.find? client).isSome

-- Exposing a logical body would bypass its runtime replacement.
private def wrapper (env : Environment) (e : Expr) : Bool := Id.run do
  let some n := e.getAppFn.constName? | return false
  unless ObservationSynthesis.ordinary env n do return false
  if let some i := env.getModuleIdxFor? n then
    if [`Init,`Lean,`Std].contains env.header.moduleNames[i.toNat]!.getRoot then return false
  let some (.defnInfo d) := env.find? n | return false
  return d.type.getForallBody.isConstOf ``String && d.safety == .safe &&
    d.type.getForallArity == e.getAppNumArgs && d.value.approxDepth ≤ 64 &&
    e.getAppArgs.all (fun x => x.isFVar || x.isLit) &&
    e.getAppArgs.all (fun x => x.isFVar || x.isConst || x.isLit)

private def expose (env : Environment) (e : Expr) : MetaM Expr := do
  let budget ← IO.mkRef 0
  Meta.transform e (pre := fun t => do
    budget.modify (·+1)
    if (← budget.get) > 2048 then throwError "string fold exposure limit"
    if let .letE _ _ v body _ := t then
      if client body then
        let operand := if listFold body then body.appArg!.appArg! else body.appArg!
        if operand == .bvar 0 && !body.appFn!.hasLooseBVar 0 then
          return .visit (body.instantiate1 v)
    unless client t do return .continue
    let arg := t.appArg!
    let list := listFold t
    let mut src := if list then arg.appArg! else arg
    for _ in [:4] do
      unless wrapper env src do break
      let some u ← unfoldDefinition? src | break
      src := u.headBeta
    return .done (mkApp t.appFn! (if list then mkApp arg.appFn! src else src)))

private def strings? (env : Environment) (t : Expr) : Option (Array String) := do
  let some n := t.constName? | none
  guard (ObservationSynthesis.ordinary env n)
  let some (.defnInfo d) := env.find? n | none
  guard (d.safety == .safe && d.levelParams.isEmpty && d.value.isAppOfArity ``List.toArray 2)
  let mut e := d.value.appArg!
  let mut out := #[]
  for _ in [:33] do
    if e.isAppOfArity ``List.nil 1 then return out
    guard (e.isAppOfArity ``List.cons 3)
    let .lit (.strVal s) := e.appFn!.appArg! | none
    guard (s.utf8ByteSize ≤ 24)
    out := out.push s
    e := e.appArg!
  none

/-- Compile literal fragments once. The proposed tree maps the original
    index to a packed scale and offset. Zero encodes the identity action.
    Reusing a let-bound seed matters when the input is itself a fold. -/
private def table? (indexed : Option (IO.Ref (Array Expr))) (e : Expr) : MetaM (Option Simp.Result) := do
  unless e.isAppOfArity ``String.foldl 4 do return none
  let #[α,step,z,text] := e.getAppArgs | return none
  unless α.isConstOf ``Nat && text.isAppOfArity ``getElem 8 do return none
  let #[_,idx,_,_,_,a,i,_] := text.getAppArgs | return none
  unless idx.isAppOfArity ``Fin 1 && a.isConst do return none
  let some names := strings? (← getEnv) a | return none
  let .lam _ _ (.lam _ _ r _) _ := step | return none
  unless r.isAppOfArity ``HMod.hMod 6 || r.isAppOfArity ``Nat.mod 2 do return none
  let add := r.appFn!.appArg!
  unless add.isAppOfArity ``HAdd.hAdd 6 || add.isAppOfArity ``Nat.add 2 do return none
  let prod := add.appFn!.appArg!
  unless prod.isAppOfArity ``HMul.hMul 6 || prod.isAppOfArity ``Nat.mul 2 do return none
  unless prod.appFn!.appArg! == .bvar 1 && add.appArg!.isAppOfArity ``Char.toNat 1 &&
      add.appArg!.appArg! == .bvar 0 do return none
  unless ← isDefEq idx.appArg! (← mkAppM ``Array.size #[a]) do return none
  if prod.appArg!.hasLooseBVars || r.appArg!.hasLooseBVars then return none
  let some b ← getNatValue? prod.appArg! | return none
  let some m ← getNatValue? r.appArg! | return none
  if b < 2 || b > 65536 then return none
  let coefficients := names.map fun s => weight b s.toList
  let maxOffset := coefficients.foldl (fun acc v => max acc v.2) 0
  let q := 2^(maxOffset.log2+1)
  let mut rows := #[]
  let mut proof := mkConst ``True.intro
  for s in names, (scale,offset) in coefficients do
    let v := if s.isEmpty then 0 else scale*q+offset
    if v ≥ 2^61 then return none
    rows := rows.push (mkNatLit v)
    let eq ← mkEqRefl (mkApp2 (mkConst ``decode) (mkNatLit q) (mkNatLit v))
    proof ← mkAppM ``And.intro #[proof,eq]
  let f ← withLocalDeclD `index (mkConst ``Nat) fun x => do
    if let some store := indexed then
      let data ← mkArrayLit (mkConst ``Nat) rows.toList
      unless (← store.get).contains data do
        if (← store.get).size ≥ 4 then throwError "action table budget"
        store.modify (·.push data)
      return mkApp (mkConst ``packed) data
    mkLambdaFVars #[x] (← ObservationGuard.dispatch x rows 32)
  let args := #[a,mkNatLit b,mkNatLit q,f,proof,i,mkNatLit m,z]
  let pf := mkAppN (mkConst ``table) args
  let some (_,lhs,_) := (← inferType pf).eq? | return none
  unless ← isDefEq lhs e do return none
  let key ← mkAppM ``Fin.val #[i]
  let out ← withLetDecl `seed (mkConst ``Nat) z fun seed => do
    let some (_,_,.letE _ ty _ body _) := (← inferType (mkApp pf.appFn! seed)).eq?
      | throwError "unexpected table theorem"
    withLetDecl `slot (mkConst ``Nat) key fun slot => do
      let selected := (mkApp f slot).headBeta
      mkLetFVars #[seed,slot] (.letE `action ty selected body false)
  return some {expr := out,proof? := some pf}

private def tables (indexed : Option (IO.Ref (Array Expr))) (v : Expr) : MetaM Simp.Result := do
  let ctx ← Simp.mkContext (config := {maxSteps := 5000, zeta := false, zetaDelta := false})
    (congrTheorems := ← getSimpCongrTheorems)
  let (r,_) ← Simp.main v ctx (methods := {post := fun e => do
    if let some result ← table? indexed e then return .done result
    return .done {expr := e}})
  return r

private def small? (env : Environment) (e : Expr) (kind : Name) : Bool := Id.run do
  let some n := e.getAppFn.constName? | return false
  unless ObservationSynthesis.ordinary env n do return false
  if let some i := env.getModuleIdxFor? n then
    if [`Init,`Lean,`Std].contains env.header.moduleNames[i.toNat]!.getRoot then return false
  let some (.defnInfo d) := env.find? n | return false
  return (d.type.getForallBody.isAppOf kind || d.type.getForallBody.isConstOf kind) && d.safety == .safe &&
    d.type.getForallArity == e.getAppNumArgs && d.value.approxDepth ≤ 64 &&
    e.getAppArgs.all (fun x => x.isFVar || x.isLit)

/-- Transport the consumer into the producer branches without duplicating
    an intermediate computation used by the guard and by its payload. -/
private def openChoice (f arg : Expr) : Nat → MetaM (Option Simp.Result)
  | 0 => pure none
  | fuel+1 => do
    if let .letE n t v b _ := arg then
      return ← withLetDecl n t v fun x => do
        let some r ← openChoice f (b.instantiate1 x) fuel | return none
        return some {expr := ← mkLetFVars #[x] r.expr,proof? := ← mkLetFVars #[x] (← r.getProof)}
    if arg.isAppOfArity ``ite 5 || arg.isAppOfArity ``dite 5 then
      let a := arg.getAppArgs
      let law := if arg.isAppOf ``ite then ``apply_ite else ``apply_dite
      let h ← mkAppOptM law #[none,none,some f,some a[1]!,some a[2]!,some a[3]!,some a[4]!]
      let some (_,_,rhs) := (← inferType h).eq? | return none
      return some {expr := rhs,proof? := h}
    let call := (mkApp f arg).headBeta
    let some v ← withTransparency .all (reduceRecMatcher? call) | return none
    return some {expr := v.headBeta}

/-- After splitting a string fold, selecting the fragments can still
    materialize a record and wrap it in an option. Move the actual
    one-discriminant matcher through a small ordinary decision. -/
private def eliminate? (e : Expr) : MetaM (Option Simp.Result) := do
  let some n := e.getAppFn.constName? | return none
  let some info ← getMatcherInfo? n | return none
  unless info.numDiscrs == 1 && e.getAppNumArgs == info.arity do return none
  let args := e.getAppArgs
  let pos := info.getFirstDiscrPos
  let arg := args[pos]!
  let name := arg.getAppFn.constName?.getD .anonymous
  let wrapper := small? (← getEnv) arg ``Option
  unless arg.isLet || wrapper || [``Pure.pure,``ite,``dite,``Option.none,``Option.some].contains name do
    return none
  let ty ← inferType arg
  unless ty.isAppOf ``Option do return none
  let val ← if wrapper then do
      if ← isRecursiveDefinition name then return none
      let some v ← withTransparency .all (unfoldDefinition? arg) | return none
      pure v.headBeta
    else pure arg
  let f ← withLocalDeclD `choice ty fun x =>
    mkLambdaFVars #[x] (mkAppN e.getAppFn (args.set! pos x))
  openChoice f val 16

private def project (v : Expr) : MetaM Simp.Result := do
  let ctx ← Simp.mkContext (config := {maxSteps := 12000,zeta := false,zetaDelta := false})
    (congrTheorems := ← getSimpCongrTheorems)
  let (r,_) ← Simp.main v ctx (methods := {pre := fun e => do
    if e.isApp then
      if let some r ← eliminate? e then return .visit r
      if small? (← getEnv) e ``Char then
        if let some u ← withTransparency .all (unfoldDefinition? e) then return .visit {expr := u.headBeta}
    return .continue})
  return r

private def transformClient (indexed : Option (IO.Ref (Array Expr))) (d : DefinitionVal) : MetaM (Expr × Expr) := do
  let env ← getEnv
  unless candidate env d && ObservationSynthesis.ordinary env d.name do throwError "expected a string fold"
  ObservationSpine.screen env d
  let exposed ← expose env d.value
  let mut thms : SimpTheorems := {}
  for n in [``appendL,``appendR,``pushL,``pushR,``listL,``listR] do
    thms ← thms.addConst n
  let ctx ← Simp.mkContext (config := {maxSteps := 4000, zeta := false, zetaDelta := false})
    (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r,stats) ← Meta.simp exposed ctx
  let out ← if (r.expr.find? (·.isAppOf ``getElem)).isSome then tables indexed r.expr else pure {expr := r.expr}
  unless stats.usedTheorems.toArray.any (fun t => thms.isLemma t) || out.proof?.isSome do
    throwError "no concatenation, character-list conversion or table consumed"
  -- Restrict this additional pass to actual table clients. An unsupported
  -- dependent matcher must not lose an otherwise successful fold rewrite.
  let q ← if out.proof?.isSome then do
      try project out.expr catch ex =>
        if ex.isRuntime then throw ex
        if let .internal .. := ex then throw ex
        pure {expr := out.expr}
    else pure ({expr := out.expr} : Simp.Result)
  return (q.expr,← mkEqTrans (← mkEqTrans (← r.getProof) (← out.getProof)) (← q.getProof))

private def nat := mkConst ``Nat

/-- Recognize an equation-compiler natural recursion with one Nat state.
    The actual successor and base equations are checked again below. -/
private def minor? (env : Environment) (d : DefinitionVal) : Option DefinitionVal := do
  guard (d.safety == .safe && d.levelParams.isEmpty && ObservationSynthesis.ordinary env d.name)
  let .forallE _ t (.forallE _ u r _) _ := d.type | none
  guard (t == nat && u == nat && r == nat)
  let .lam _ _ (.lam _ _ body _) _ := d.value | none
  guard (body.isAppOfArity ``Nat.brecOn 4)
  let args := body.getAppArgs
  guard (args[1]! == .bvar 1 && args[3]! == .bvar 0)
  let .const name [] := args[2]! | none
  guard (ObservationSynthesis.ordinary env name)
  let some (.defnInfo k) := env.find? name | none
  guard (candidate env k)
  guard ((k.value.find? (·.isAppOfArity ``getElem 8)).isSome ||
    k.value.getUsedConstants.any fun n =>
      (env.find? n).any fun v => v.type.getForallBody.isConstOf ``String)
  return k

/-- Preserve the let bindings dominating the tail call. Refuse to
    expose the history itself in the replacement transition. -/
private def update (hist : Expr) : Expr → Option Expr
  | .letE n t v b nd => return .letE n t v (← update hist b) nd
  | .app (.proj ``PProd 0 x) a => if x == hist then some a else none
  | _ => none

private def transition (k : DefinitionVal) : MetaM Expr :=
  withLocalDeclD `i nat fun i => withLocalDeclD `s nat fun s => do
    let .lam _ ty _ _ := (mkApp k.value (mkApp (mkConst ``Nat.succ) i)).headBeta
      | throwError "no natural recursion step"
    withLocalDeclD `history ty fun hist => do
      let arg := (mkApp3 k.value (mkApp (mkConst ``Nat.succ) i) hist s).headBeta
      let some t ← withTransparency .all (reduceRecMatcher? arg)
        | throwError "cannot expose successor arm"
      let some b := update hist t.headBeta | throwError "no tail update"
      if b.containsFVar hist.fvarId! then throwError "update observes additional history"
      mkLambdaFVars #[i,s] b

/-- Prepare the literal action tables outside a direct countdown.
    Lifting through the original history-passing recursor would also
    capture those tables in closures created at each step. -/
def loopPlan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  let env ← getEnv
  let some k := minor? env d | throwError "expected an ordinary Nat loop over fragments"
  ObservationSpine.screen env d
  let step ← transition k
  let inputs ← IO.mkRef (#[] : Array Expr)
  let (value,h) ← transformClient (some inputs) {d with value := step}
  let tables ← inputs.get
  if tables.isEmpty then throwError "no literal action table"
  let base ← withLocalDeclD `z nat fun z => do mkLambdaFVars #[z] (← mkEqRefl z)
  let succ ← withLocalDeclD `i nat fun i => withLocalDeclD `s nat fun s => do
    mkLambdaFVars #[i,s] (← mkEqRefl (mkApp2 (mkConst d.name) i (mkApp2 step i s)))
  let h1 := mkApp4 (mkConst ``descend_eq) (mkConst d.name) step base succ
  match Kernel.check env (← getLCtx) h1 with
  | .ok _ => pure ()
  | .error .interrupted => throwInterruptException
  | .error _ => throwError "source is not a countdown with the inferred update"
  let proof ← mkEqTrans h1 (← mkCongrArg (mkConst ``descend) h)
  let ty ← mkAppM ``Array #[nat]
  let .defnInfo descent ← getConstInfo ``descend | failure
  let out ← forallTelescope d.type fun xs _ => do
    let mut cur := (mkAppN (mkApp descent.value value) xs).headBeta
    for table in tables do
      let tmp := cur
      cur ← withLetDecl `actions ty table fun slot => do
        mkLetFVars #[slot] (tmp.replace fun x => if x == table then some slot else none)
    mkLambdaFVars xs cur
  return (out,proof)

def plan (d : DefinitionVal) : MetaM (Expr × Expr) := transformClient none d
def strategy : ObservationSynthesis.Strategy := ⟨"_concat",candidate,plan⟩
def loopStrategy : ObservationSynthesis.Strategy :=
  ⟨"_concatLoop",fun env d => (minor? env d).isSome,loopPlan⟩

end Sinter.Elab.ObservationConcat
