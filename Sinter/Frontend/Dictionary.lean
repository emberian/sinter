/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.OleanLower

set_option autoImplicit false
namespace Sinter.Frontend.Dictionary

/-- Only unfold ordinary definitions, never an opaque declaration,
    external primitive or operational replacement. -/
private def body? (env : CompileEnv) (n : KName) : Option KExpr := do
  let some (.defn _ _ _ v none) := env.findDecl? n | none
  return v

private def args? (e : KExpr) (name : KName) : Option (List KExpr) := do
  let (.const n _, args) := e.getAppFnArgs | none
  guard (n == name)
  return args

private def monad? (method : KName) (m dict : KExpr) : Option KExpr := do
  if method == .mkStr2 "Bind" "bind" then
    let [ty, inst] ← args? dict (.mkStr2 "Monad" "toBind") | none
    guard (ty == m)
    return inst
  let field := if method == .mkStr2 "Pure" "pure" then "toPure" else "toSeqRight"
  let [ty, app] ← args? dict (.mkStr2 "Applicative" field) | none
  let [mt, inst] ← args? app (.mkStr2 "Monad" "toApplicative") | none
  guard (ty == m && mt == m)
  return inst

/-- Follow the actual projection path through Monad.mk and Applicative.mk.
    In particular, an overridden seqRight is not interchangeable with bind. -/
private def project? (env : CompileEnv) (method : KName) (inst : KExpr) : Option KExpr := do
  let (.const nm _, xs) := inst.getAppFnArgs | none
  let val := betaApps (← body? env nm) xs
  let [_,app,bind] ← args? val (.mkStr2 "Monad" "mk") | none
  if method == .mkStr2 "Bind" "bind" then
    let [_,f] ← args? bind (.mkStr2 "Bind" "mk") | none
    return f
  let [_,_,pureField,_,_,seqRight] ← args? app (.mkStr2 "Applicative" "mk") | none
  if method == .mkStr2 "Pure" "pure" then
    let [_,f] ← args? pureField (.mkStr2 "Pure" "mk") | none
    return f
  let [_,f] ← args? seqRight (.mkStr2 "SeqRight" "mk") | none
  return f

/-! Local ST references. A cell is identified by its allocation binder,
    independently of the current payload binder. Aliases share an identity,
    reads retain their old value, and each store binds its RHS exactly once.
    Only straight-line blocks with the standard ST dictionaries are eligible. -/
private abbrev Cells := List (Nat × Nat)

private def shiftCells (xs : Cells) : Cells :=
  xs.map fun (cell,v) => (cell+1, v+1)

private def noEscape (xs : Cells) (depth : Nat) : KExpr → Bool
  | .bvar k => k < depth || (xs.lookup (k-depth)).isNone
  | .app f a => noEscape xs depth f && noEscape xs depth a
  | .lam _ t e | .forallE _ t e => noEscape xs depth t && noEscape xs (depth+1) e
  | .letE _ t v b => noEscape xs depth t && noEscape xs depth v && noEscape xs (depth+1) b
  | .proj _ _ e => noEscape xs depth e
  | _ => true

private def stMonad (method : KName) (m dict : KExpr) : Option Unit := do
  let [world] ← args? m (.mkSimple "ST") | none
  let inst ← monad? method m dict
  let [w] ← args? inst (.mkSimple "instMonadST") | none
  guard (world == w)

private def refArgs (e : KExpr) : Option (KName × KExpr × List KExpr) := do
  let (.const op _, w :: m :: lift :: t :: rest) := e.getAppFnArgs | none
  let [world] ← args? m (.mkSimple "ST") | none
  let [target] ← args? lift (.mkSimple "instMonadLiftT") | none
  guard (w == world && target == m)
  return (op,t,rest)

private def readRef (xs : Cells) (e : KExpr) : Option KExpr := do
  let (op,_,[.bvar id]) ← refArgs e | none
  guard (op == .mkStr3 "ST" "Ref" "get")
  return .bvar (← xs.lookup id)

private def localST : Nat → Cells → KExpr → Option KExpr
  | 0, _, _ => none
  | fuel+1, xs, e => do
    if let .letE n t v body := e then
      if let .bvar i := v then
        if (xs.lookup i).isSome then
          return ← localST fuel xs (substBVar0 0 v body)
      guard (noEscape xs 0 v)
      return .letE n t v (← localST fuel (shiftCells xs) body)
    if let some v := readRef xs e then return v
    let (.const method _, m :: dict :: args) := e.getAppFnArgs | none
    if method == .mkStr2 "Pure" "pure" then
      stMonad method m dict
      let [_,v] := args | none
      guard (noEscape xs 0 v)
      return v
    guard (method == .mkStr2 "Bind" "bind")
    stMonad method m dict
    let [_,_,action,.lam name ty body] := args | none
    if let some value := readRef xs action then
      return .letE name ty value (← localST fuel (shiftCells xs) body)
    let (op,t,params) ← refArgs action
    if op == .mkStr2 "ST" "mkRef" then
      let [v] := params | none
      guard (noEscape xs 0 v)
      return .letE name t v (← localST fuel ((0,0)::shiftCells xs) body)
    let [.bvar id,arg] := params | none
    let prev ← xs.lookup id
    guard (noEscape xs 0 arg)
    let swap := op == .mkStr3 "ST" "Ref" "swap"
    let modify := op == .mkStr3 "ST" "Ref" "modify"
    guard (swap || modify || op == .mkStr3 "ST" "Ref" "set")
    let v := if modify then betaApps arg [.bvar prev] else arg
    if swap then
      -- Bind the old payload under its own fresh binder so it never collides
      -- with cell `id` when `prev == id` (e.g. swapping immediately after `mkRef`).
      let updated := xs.map fun (k,i) => (k+2, if k == id then 1 else i+2)
      return .letE .anonymous t v
        (.letE name (liftBVar 0 1 ty) (.bvar (prev + 1)) (← localST fuel updated (liftBVar 1 1 body)))
    let next := liftBVar 0 1 (substBVar0 0 (.const (.mkStr2 "Unit" "unit") []) body)
    let updated := xs.map fun (k,i) => (k+1, if k == id then 0 else i+1)
    return .letE .anonymous t v (← localST fuel updated next)

-- #tooth. Reading a captured cell outside a recognized reference operation
-- is an escape, even under a lambda. A different local binder is harmless.
theorem tooth_cell_escape :
    let t := KExpr.const (.mkSimple "Nat") []
    noEscape [(0,2)] 0 (.lam .anonymous t (.bvar 1)) = false ∧
    noEscape [(0,2)] 0 (.lam .anonymous t (.bvar 0)) = true ∧
    noEscape [(0,2)] 0 (.bvar 2) = true := ⟨rfl,rfl,rfl⟩

#trjitt_verify_axioms tooth_cell_escape

/-- Specialize concrete dictionaries at the application, before erasure
    of the type and monad parameters. Unknown dictionaries fall through. -/
def reduce? (env : CompileEnv) (nm : KName) (args : List KExpr) : Option KExpr := do
  if nm == .mkSimple "runST" then
    let [_,.lam _ _ body] := args | none
    return ← localST 512 [] (substBVar0 0 (.const (.mkSimple "Unit") []) body)
  if nm == .mkStr2 "EmptyCollection" "emptyCollection" then
    let [_,inst] := args | none
    let [_] ← args? inst (.mkStr2 "Array" "instEmptyCollection") | none
    return .app (.const (.mkStr2 "Array" "empty") []) (.sort .zero)
  if nm == .mkStr2 "Pure" "pure" || nm == .mkStr2 "Bind" "bind" ||
      nm == .mkStr2 "SeqRight" "seqRight" then
    let m :: dict :: rest := args | none
    let inst ← monad? nm m dict
    if let .const name _ := inst then
      let isExactId := match m with | .const (.mkSimple "Id") _ => true | _ => false
      if name == .mkStr2 "Id" "instMonad" && isExactId then
        if nm == .mkStr2 "Pure" "pure" then
          let _ :: x :: extra := rest | none
          return betaApps x extra
        let a :: _ :: x :: f :: extra := rest | none
        if nm == .mkStr2 "Bind" "bind" then
          -- Preserve evaluation and sharing even for non-linear continuations.
          return .letE .anonymous a x (betaApps (liftBVar 0 1 f) (.bvar 0 :: extra.map (liftBVar 0 1)))
        let cont := betaApps f (.const (.mkStr2 "Unit" "unit") [] :: extra)
        return .letE .anonymous a x (liftBVar 0 1 cont)
    return betaApps (← project? env nm inst) rest
  let _ :: inst :: _ := args | none
  let some (.defn _ _ (.forallE _ _ (.forallE _ dom _)) v none) := env.findDecl? nm | none
  guard (extractHeadConst? dom == some (.mkSimple "Monad"))
  guard (!(exprUsedConsts v).contains nm)
  let (.const name _, _) := inst.getAppFnArgs | none
  guard (name == .mkStr2 "Id" "instMonad" || (body? env name).isSome)
  return betaApps v args

/-- Expose a state argument hidden under a stack of reducible type aliases.
    Only a function type reached through aliases is eta-expanded. -/
private def stateDomain? (env : CompileEnv) : Nat → KExpr → Option KExpr
  | 0, _ => none
  | k+1, ty => do
    let (.const n _, args) := ty.getAppFnArgs | none
    let v := betaApps (← body? env n) args
    if let .forallE _ dom _ := v then
      guard (!isErasedParamType env dom && !isPropProofType env v)
      return dom
    stateDomain? env k v

private def exposeState (env : CompileEnv) : KExpr → KExpr → KExpr
  | .forallE _ _ t, .lam n a b => .lam n a (exposeState env t b)
  | _, v@(.lam ..) => v
  | t, v =>
    match stateDomain? env 8 t with
    | some dom => .lam .anonymous dom (.app (liftBVar 0 1 v) (.bvar 0))
    | none => v

def prepare (env : CompileEnv) (ty v : KExpr) : KExpr :=
  exposeState env ty (OleanLower.prepareBody env v)

/-- #tooth. An arbitrary instance for Id must not be treated as identity. -/
theorem tooth_pure_instance :
    let id := KExpr.const (.mkSimple "Id") []
    let val := KExpr.lit (.natVal 7)
    let run := fun n =>
      let app := KExpr.mkApps (.const (.mkStr2 "Monad" "toApplicative") []) [id, .const n []]
      let pureInst := KExpr.mkApps (.const (.mkStr2 "Applicative" "toPure") []) [id,app]
      reduce? {} (.mkStr2 "Pure" "pure") [id,pureInst,.const (.mkSimple "Nat") [],val]
    run (.mkStr2 "Id" "instMonad") = some val ∧ run (.mkSimple "overridden") = none := by
  decide +kernel

#trjitt_verify_axioms tooth_pure_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
/-- #tooth. Swapping a freshly allocated `ST.Ref` (where `prev == id`) must keep the
    returned old value distinct from the cell binder and pass `noEscape`, evaluating to `10 + 20 = 30`. -/
theorem tooth_swap_fresh_ref :
    let nat := KExpr.const (.mkSimple "Nat") []
    let stW := KExpr.app (.const (.mkSimple "ST") []) (.bvar 0)
    let stW1 := KExpr.app (.const (.mkSimple "ST") []) (.bvar 1)
    let stW2 := KExpr.app (.const (.mkSimple "ST") []) (.bvar 2)
    let stW3 := KExpr.app (.const (.mkSimple "ST") []) (.bvar 3)
    let mkBind (w m a b act cont : KExpr) :=
      let inst := KExpr.app (.const (.mkSimple "instMonadST") []) w
      let bindInst := KExpr.mkApps (.const (.mkStr2 "Monad" "toBind") []) [m, inst]
      KExpr.mkApps (.const (.mkStr2 "Bind" "bind") []) [m, bindInst, a, b, act, cont]
    let mkPure (w m a v : KExpr) :=
      let inst := KExpr.app (.const (.mkSimple "instMonadST") []) w
      let appInst := KExpr.mkApps (.const (.mkStr2 "Monad" "toApplicative") []) [m, inst]
      let pureInst := KExpr.mkApps (.const (.mkStr2 "Applicative" "toPure") []) [m, appInst]
      KExpr.mkApps (.const (.mkStr2 "Pure" "pure") []) [m, pureInst, a, v]
    let mkOp (op : KName) (w m : KExpr) (extra : List KExpr) :=
      let lift := KExpr.app (.const (.mkSimple "instMonadLiftT") []) m
      KExpr.mkApps (.const op []) (w :: m :: lift :: nat :: extra)
    -- `runST fun σ => do let r ← ST.mkRef 10; let old ← r.swap 20; let cur ← r.get; pure (old + cur)`
    let retAdd := mkPure (.bvar 3) stW3 nat
      (KExpr.mkApps (.const (.mkStr2 "Nat" "add") []) [.bvar 1, .bvar 0])
    let stepGet := mkBind (.bvar 2) stW2 nat nat
      (mkOp (.mkStr3 "ST" "Ref" "get") (.bvar 2) stW2 [.bvar 1])
      (.lam (.mkSimple "cur") nat retAdd)
    let stepSwap := mkBind (.bvar 1) stW1 nat nat
      (mkOp (.mkStr3 "ST" "Ref" "swap") (.bvar 1) stW1 [.bvar 0, .lit (.natVal 20)])
      (.lam (.mkSimple "old") nat stepGet)
    let body := mkBind (.bvar 0) stW nat nat
      (mkOp (.mkStr2 "ST" "mkRef") (.bvar 0) stW [.lit (.natVal 10)])
      (.lam (.mkSimple "r") nat stepSwap)
    (match reduce? {} (.mkSimple "runST") [nat, .lam (.mkSimple "σ") (.sort (.succ .zero)) body] with
     | some lowered =>
       match (EraseM.lowerExprCps 64 [] [] lowered (fun a => pure (.ret a))).run { env := {} } with
       | .ok (anf, st) => Sinter.Perceus.evalPureExp 64 st.outFuncs.toList [] [] anf == some (.scalar 30)
       | .error _ => false
     | none => false) = true := by decide +kernel

/-- #tooth. A self-recursive `[Monad m]` function must NOT be unfolded unconditionally by `reduce?`. -/
theorem tooth_recursive_monad_no_unroll :
    let nat := KExpr.const (.mkSimple "Nat") []
    let mRec := KName.mkSimple "monadLoop"
    let monadApp := KExpr.app (.const (.mkSimple "Monad") []) (.bvar 0)
    let ty := KExpr.forallE (.mkSimple "m") (.sort (.succ .zero))
      (.forallE (.mkSimple "inst") monadApp (.forallE (.mkSimple "n") nat nat))
    let body := KExpr.lam (.mkSimple "m") (.sort (.succ .zero))
      (.lam (.mkSimple "inst") monadApp
        (.lam (.mkSimple "n") nat
          (KExpr.mkApps (.const mRec []) [.bvar 2, .bvar 1, .bvar 0])))
    let env : KEnv := { decls := [.defn mRec [] ty body none] }
    reduce? env mRec [.const (.mkSimple "Id") [], .const (.mkStr2 "Id" "instMonad") [], .lit (.natVal 3)] = none := by
  decide +kernel

#trjitt_verify_axioms tooth_swap_fresh_ref
#trjitt_verify_axioms tooth_recursive_monad_no_unroll

end Sinter.Frontend.Dictionary
