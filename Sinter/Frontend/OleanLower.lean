/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.LeanExpr

/-! Recover ordinary structural recursion from the course-of-values form
    produced by Lean's equation compiler. This runs after decoding, leaving
    the original kernel environment available for inspection. -/

set_option autoImplicit false
namespace Sinter.Frontend.OleanLower

private def body? (env : CompileEnv) (n : KName) : Option KExpr := do
  let some (.defn _ _ _ v none) := env.findDecl? n | none
  return v

/-- Reduce generated matchers only on a known constructor. Leave other
    applications alone. Recursive calls are still represented by the IH. -/
private def reduceMatch (env : CompileEnv) : Nat → KExpr → KExpr
  | 0, e => e
  | fuel+1, e => Id.run do
    -- A function-valued motive can leave trailing arguments under a
    -- lambda (e.g. the second list in append). Expose its matcher before
    -- deciding whether the result actually needs any history.
    if let .lam n t b := e then return .lam n t (reduceMatch env fuel b)
    let (head, args) := e.getAppFnArgs
    if let .lam .. := head then
      if !args.isEmpty then return reduceMatch env fuel (betaApps head args)
    let .const (.str parent name) _ := head | return e
    if name == "_f" || name.startsWith "match_" then
      let some v := body? env (.str parent name) | return e
      return reduceMatch env fuel (betaApps v args)
    if name == "casesOn" then
      let some iv := env.findIndType? parent | return e
      let _ :: major :: rest := args.drop iv.numParams | return e
      let (.const ctor _, allFields) := major.getAppFnArgs | return e
      let some cv := env.findCtor? ctor | return e
      unless cv.induct == parent && cv.numParams == iv.numParams && iv.numIndices == 0 &&
          allFields.length == iv.numParams + cv.numFields &&
          allFields.take iv.numParams == args.take iv.numParams &&
          iv.ctors[cv.cidx]? == some ctor do return e
      let fields := allFields.drop iv.numParams
      let some branch := rest[cv.cidx]? | return e
      return reduceMatch env fuel (betaApps branch (fields ++ rest.drop iv.ctors.length))
    return e

private def pprod := KName.mkSimple "PProd"

private def pair? (e : KExpr) : Option (KExpr × KExpr) :=
  match e.getAppFnArgs with
  | (.const n _, [_, _, a, b]) => if n == .str pprod "mk" then some (a,b) else none
  | _ => none

private def project : KExpr → KExpr
  | .proj n i e =>
    let v := project e
    match pair? v with
    | some (a,b) => if n == pprod && i < 2 then (if i == 0 then a else b) else .proj n i v
    | none => .proj n i v
  | e => e

/-- Each induction hypothesis used to contain a pair (result, history).
    Replace direct result projections by the new IH. Abort the rewrite if
    any branch needs the history or passes the pair on to another function. -/
private def stripHistory (count depth : Nat) : KExpr → Option KExpr
  | .bvar i => if depth ≤ i && i < depth + count then none else some (.bvar i)
  | .proj n i e => do
    let v := project e
    if let .bvar j := v then
      if n == pprod && i == 0 && depth ≤ j && j < depth + count then return v
    return .proj n i (← stripHistory count depth e)
  | .app f a => return .app (← stripHistory count depth f) (← stripHistory count depth a)
  | .lam n t b => return .lam n (← stripHistory count depth t) (← stripHistory count (depth+1) b)
  | .forallE n t b => return .forallE n (← stripHistory count depth t) (← stripHistory count (depth+1) b)
  | .letE n t v b =>
    return .letE n (← stripHistory count depth t) (← stripHistory count depth v)
      (← stripHistory count (depth+1) b)
  | e => some e

private def uses (i : Nat) : KExpr → Bool
  | .bvar j => i == j
  | .lam _ t b | .forallE _ t b => uses i t || uses (i+1) b
  | .letE _ t v b => uses i t || uses i v || uses (i+1) b
  | .app f a => uses i f || uses i a
  | .proj _ _ a => uses i a
  | _ => false

/-- A second discriminant can leave the history argument *outside* a
    stuck match. Commute application to this variable into both arms.
    Do not duplicate arbitrary arguments, or discard dependencies on the
    matched value. The ordinary history check still visits both arms. -/
private def exposeHistory (depth : Nat) : Nat → KExpr → KExpr
  | 0, e => e
  | fuel+1, .lam n t b => .lam n t (exposeHistory (depth+1) fuel b)
  | fuel+1, e => Id.run do
    let (head, [.lam x t mot, k, z, .lam i ty s, .bvar j]) := e.getAppFnArgs | return e
    let .const name _ := head | return e
    unless name == .mkStr2 "Nat" "casesOn" && j == depth do return e
    let (fn,args) := mot.getAppFnArgs
    let .forallE _ dom result := betaApps fn args | return e
    unless extractHeadConst? dom == some (.mkStr2 "Nat" "below") &&
        !uses 0 dom && !uses 0 result do return e
    let motive := KExpr.lam x t (substBVar0 0 (.sort .zero) result)
    let apply := fun d (arm : KExpr) =>
      let (f,as) := arm.getAppFnArgs
      betaApps f (as ++ [.bvar d])
    let zero := exposeHistory depth fuel (apply depth z)
    let succ := exposeHistory (depth+1) fuel (apply (depth+1) s)
    return KExpr.mkApps head [motive,k,zero,.lam i ty succ]

private def minor? (env : CompileEnv) (fields ihs : Nat) : KExpr → Option KExpr
  | .lam n t b => do
    if fields > 0 then return .lam n t (← minor? env (fields-1) ihs b)
    let (.const nm _, [resultTy, _]) := t.getAppFnArgs | none
    guard (nm == pprod)
    let (fn, args) := resultTy.getAppFnArgs
    return .lam n (betaApps fn args) (← minor? env 0 (ihs+1) b)
  | e => do
    guard (fields == 0)
    let (result, _) ← pair? e
    let body := reduceMatch env 16 result
    if let some stripped := stripHistory ihs 0 body then return stripped
    guard (ihs == 1)
    stripHistory 1 0 (exposeHistory 0 16 body)

/-- A rebuilt client can supply a fresh step to Nat.brecOn. Its name
    need not end in the equation compiler's conventional "_f". Expose
    one closed, monomorphic kernel definition in the step position only.
    The ordinary minor and history checks still decide whether to use
    the unfolding. A failed specialization keeps the original application. -/
private def exposeNatStep (env : CompileEnv) (ind : KName) (step : KExpr) : KExpr := Id.run do
  unless ind == .mkSimple "Nat" do return step
  let .const n [] := step | return step
  let some (.defn _ [] signature v none) := env.findDecl? n | return step
  -- Simplification may unfold below inside the lambda annotations but
  -- the checked declaration keeps the original type of the step.
  let .forallE _ (.const ty []) (.forallE _ hist _) := signature | return step
  let .lam _ _ (.lam ..) := v | return step
  let (.const below _, [_, .bvar 0]) := hist.getAppFnArgs | return step
  unless ty == ind && below == .str ind "below" do return step
  return v

/-- Use the actual `brecOn.go` minors. A different layout, mutual or indexed
    recursion, or a deeper course-of-values access keeps the original term. -/
private def specialize? (env : CompileEnv) (e : KExpr) : Option KExpr := do
  let (.const (.str ind "brecOn") us, actuals) := e.getAppFnArgs | none
  let iv ← env.findIndType? ind
  guard (iv.numIndices == 0 && iv.all == [ind] && iv.numNested == 0)
  let params := actuals.take iv.numParams
  let motive :: major :: step :: extra := actuals.drop iv.numParams | none
  let step := exposeNatStep env ind step
  let wrapper ← body? env (.str ind "brecOn")
  let .proj p 0 call := betaApps wrapper (params ++ [motive,major,step]) | none
  guard (p == pprod)
  let (.const go _, goArgs) := call.getAppFnArgs | none
  guard (go == .str (.str ind "brecOn") "go")
  let goBody ← body? env go
  let (.const recName _, recArgs) := (betaApps goBody goArgs).getAppFnArgs | none
  guard (recArgs.take iv.numParams == params)
  let _ :: args := recArgs.drop iv.numParams | none
  guard (recName == .str ind "rec" && args.length == iv.ctors.length + 1 && args.getLast? == some major)
  let minors ← (iv.ctors.zip args).mapM fun (ctor, minor) => do
    let cv ← env.findCtor? ctor
    guard (cv.numParams == iv.numParams && cv.induct == ind)
    minor? env cv.numFields 0 minor
  return KExpr.mkApps (.const recName us) (params ++ motive :: minors ++ major :: extra)

namespace StateBind
open TypedCore

private def prodTy := KName.mkSimple "Prod"

/-- Inspect the actual closed Monad instance. Only its literal Bind
    field is eligible. In particular, a type name, a two-field result
    and a function-valued record do not suffice to identify the law. -/
private def view? (env : CompileEnv) (allowed : KName → Bool)
    (cls carrier : KName) (levels : List KLevel) (dict : KExpr) :
    Option (KName × KExpr) := do
  let (.const proj _, [.const m [], .const inst []]) := dict.getAppFnArgs | none
  guard (proj == .mkStr2 "Monad" "toBind" && m == carrier)
  guard ([cls,proj,inst].all allowed)
  let record ← structureCtor? env carrier
  guard (record.numParams == 1 && record.numFields == 1)
  let some (.defn _ [] _ instanceBody none) := env.findDecl? inst | none
  let field ← normalizeProj? env (.mkSimple "Monad") 1 instanceBody
  let bind ← normalizeProj? env (.mkSimple "Bind") 0 field
  let method ← reduceProjectionWith? true env (KExpr.mkApps (.const cls levels) [.const carrier [],dict])
  guard (method == bind)
  -- In the step body the binders are state, continuation, action,
  -- output type, input type (innermost first).
  let .lam _ (.sort (.succ .zero)) (.lam _ (.sort (.succ .zero)) (.lam _ _ (.lam _ _ result))) := method | none
  let (.const ctor [], [.bvar 2,.lam _ state body]) := result.getAppFnArgs | none
  guard (ctor == record.name)
  let .const sigma [] := state | none
  let cv ← structureCtor? env sigma
  let some iv := env.findIndType? sigma | none
  guard (iv.type == .sort (.succ .zero))
  guard (iv.numIndices == 0 && iv.numNested == 0 && iv.all == [sigma] &&
    cv.numParams == 0 && cv.numFields ≤ 64)
  let (matcher,[.bvar 4,motive,first,cont]) := body.getAppFnArgs | none
  let .const branch _ := matcher | none
  let (.const run [], [.bvar 4,.bvar 2,.bvar 0]) := first.getAppFnArgs | none
  let some (.defn _ [] _ (.lam _ _ (.lam _ _ (.proj owner 0 (.bvar 0)))) none) := env.findDecl? run | none
  guard (owner == carrier && [branch,run,.str prodTy "casesOn",.str sigma "casesOn"].all allowed)
  -- The instance is closed. Fresh distinct variables stand for the
  -- result and every state field. Reducing the matcher on this general
  -- constructor must yield exactly k x applied to that very state.
  let x := KExpr.bvar 5
  let st := KExpr.mkApps (.const cv.name []) ((List.range cv.numFields).map fun i => .bvar (6+i))
  let p := KExpr.mkApps (.const (.str prodTy "mk") []) [.bvar 4,state,x,st]
  let view := {env with findDecl? := fun n => if allowed n then env.findDecl? n else none}
  let got := reduceMatch view 16 (KExpr.mkApps matcher [.bvar 4,motive,p,cont])
  let want := KExpr.mkApps (.const run []) [.bvar 3,.app (.bvar 1) x,st]
  guard (got == want)
  return (ctor,state)

/-- Consume the next action once. Only contract a projection of a literal
    one-field constructor containing a lambda. Preserve the action let
    introduced by a preceding fusion, even when the lambda ignores it. -/
private def runAction (env : CompileEnv) (carrier : KName) (b next seed : KExpr) : KExpr := Id.run do
  if let .letE n ty action tail := next then
    if let some (.lam t arg body) := normalizeProj? env carrier 0 tail then
      return .letE n ty action (.letE t arg (liftBVar 0 1 seed) body)
  if let some (.lam t arg body) := normalizeProj? env carrier 0 next then
    return .letE t arg seed body
  return .letE .anonymous (.app (.const carrier []) b) next
    (.app (.proj carrier 0 (.bvar 0)) (liftBVar 0 1 seed))

private abbrev View := KName → KName → List KLevel → KExpr → Option (KName × KExpr)
private def methodName := KName.mkStr2 "Bind" "bind"
private def monomorphic : List KLevel := [.zero,.zero]

/-- Closed instances carry the same state law at every use in this
    compilation. Cache both success and failure. The deferred check
    remains tied to the immutable environment and the active overrides. -/
private structure Cached (env : CompileEnv) (allowed : KName → Bool) where
  carrier : KName
  dict : KExpr
  law : Thunk (Option (KName × KExpr))
  correct : law.get = view? env allowed methodName carrier monomorphic dict

private def closed? (env : CompileEnv) (allowed : KName → Bool) (d : KDecl) :
    Option (Cached env allowed) := do
  let .defn inst [] (.app (.const c _) (.const m [])) _ none := d | none
  guard (c == .mkSimple "Monad")
  let dict := KExpr.mkApps (.const (.mkStr2 "Monad" "toBind") monomorphic)
    [.const m [],.const inst []]
  return ⟨m,dict,Thunk.mk fun _ => view? env allowed methodName m monomorphic dict,rfl⟩

private def lookup (env : CompileEnv) (allowed : KName → Bool)
    (cls carrier : KName) (levels : List KLevel) (dict : KExpr) :
    List (Cached env allowed) → {r // r = view? env allowed cls carrier levels dict}
  | [] => ⟨_,rfl⟩
  | row :: rest =>
    if h : cls = methodName ∧ carrier = row.carrier ∧ levels = monomorphic ∧ dict = row.dict then
      ⟨row.law.get, by rw [h.1,h.2.1,h.2.2.1,h.2.2.2]; exact row.correct⟩
    else lookup env allowed cls carrier levels dict rest

/-- Keep the thunk in the compilation-specific environment. A curried
    function returning a closure can be eta-expanded by code generation
    and rebuild the entire instance table on every bind. -/
structure Table (env : CompileEnv) (allowed : KName → Bool) where
  private rows : Thunk (List (Cached env allowed))

@[noinline] def table (env : CompileEnv) (allowed : KName → Bool) (decls : List KDecl) : Table env allowed :=
  ⟨Thunk.mk fun _ => (decls.filterMap (closed? env allowed)).take 32⟩

private def indexedView (env : CompileEnv) (allowed : KName → Bool) (cache : Table env allowed) : View :=
  fun c m ls d => (lookup env allowed c m ls d cache.rows.get).val

private theorem indexedView_eq (env : CompileEnv) (allowed : KName → Bool) (cache : Table env allowed) :
    indexedView env allowed cache = view? env allowed := by
  funext c m ls d
  exact (lookup env allowed c m ls d _).property

private def fuseBy (env : CompileEnv) (read : View) (e : KExpr) : Option KExpr := do
  let .app (.app (.app (.app (.app (.app (.const cls levels) (.const carrier [])) dict) a) b) action) (.lam n _ next) := e | none
  guard (cls == .mkStr2 "Bind" "bind")
  let supported := fun (ty : KExpr) => match storageRep env ty with
    | .word64 | .f64 | .f32 | .erased => false
    | _ => true
  guard (supported a && supported b)
  let (ctor,state) ← read cls carrier levels dict
  -- Evaluate the input action outside the new function. A repeated
  -- run shares the original action, and each state pair is read once.
  let pairTy := KExpr.mkApps (.const prodTy [.zero,.zero]) [liftBVar 0 2 a,state]
  let input := KExpr.app (.proj carrier 0 (.bvar 1)) (.bvar 0)
  -- The continuation keeps its own result binder. Its outer variables
  -- move past three new binders for the action, state, and pair.
  let seed := KExpr.proj prodTy 1 (.bvar 1)
  let rest := runAction env carrier (liftBVar 0 4 b) (liftBVar 1 3 next) seed
  let out := KExpr.letE n (liftBVar 0 3 a) (.proj prodTy 0 (.bvar 0)) rest
  let run := KExpr.lam .anonymous state (.letE .anonymous pairTy input out)
  return .letE .anonymous (.app (.const carrier []) a) action
    (KExpr.mkApps (.const ctor []) [liftBVar 0 1 b,run])

def fuse? (env : CompileEnv) (allowed : KName → Bool) := fuseBy env (view? env allowed)

def indexed (env : CompileEnv) (allowed : KName → Bool) (cache : Table env allowed) :=
  fuseBy env (indexedView env allowed cache)

theorem indexed_eq (env : CompileEnv) (allowed : KName → Bool) (cache : Table env allowed) :
    indexed env allowed cache = fuse? env allowed := by
  rw [indexed,indexedView_eq]; rfl

end StateBind

/-- The canonical Nat literal dictionary is a single-field wrapper around
    the literal. Custom `OfNat` instances must keep their own behavior. -/
private def literals (fuse : KExpr → Option KExpr) : KExpr → KExpr
  | .app f a =>
    match f, a with
    | .app (.app (.const ofNat _) (.const ty _)) (.lit (.natVal n)),
      .app (.const inst _) (.lit (.natVal m)) =>
      if ofNat == .mkStr2 "OfNat" "ofNat" && ty == .mkSimple "Nat" &&
          inst == .mkSimple "instOfNatNat" && n == m then .lit (.natVal n)
      else .app f a
    | _, _ =>
      let e := KExpr.app (literals fuse f) (literals fuse a)
      (fuse e).getD e
  | .lam n t b => .lam n t (literals fuse b)
  | .letE n t v b => .letE n t (literals fuse v) (literals fuse b)
  | .proj n i e => .proj n i (literals fuse e)
  | e => e

/-- A sparse list matcher is a recursor with an unused induction
    hypothesis. Remove just that binder, including under the fallback
    continuation. Recursive users still need the full recursor. -/
def listCases? (args : List KExpr) : Option KExpr := do
  let ty :: mot :: nil :: .lam h th (.lam t tt (.lam _ _ body)) :: xs :: extra := args | none
  guard (!uses 0 body)
  let cons := KExpr.lam h th (.lam t tt (substBVar0 0 (.sort .zero) body))
  return KExpr.mkApps (.const (.mkStr2 "List" "casesOn") []) (ty :: mot :: xs :: nil :: cons :: extra)

/-- #tooth. Do not erase a recursive call under another lambda. -/
theorem tooth_list_ih :
    let t := KExpr.sort .zero
    let mk := fun i => KExpr.lam .anonymous t (.lam .anonymous t
      (.lam .anonymous t (.lam .anonymous t (.bvar i))))
    (listCases? [t,t,t,mk 2,t]).isSome = true ∧ listCases? [t,t,t,mk 1,t] = none :=
  ⟨rfl,rfl⟩

private def prepareBy (env : CompileEnv) (fuse : KExpr → Option KExpr) : KExpr → KExpr
  | .lam n t b => .lam n t (prepareBy env fuse b)
  | e => literals fuse ((specialize? env e).getD e)

def prepareWith (env : CompileEnv) (allowed : KName → Bool) := prepareBy env (StateBind.fuse? env allowed)

def prepareIndexed (env : CompileEnv) (allowed : KName → Bool) (cache : StateBind.Table env allowed) :=
  prepareBy env (StateBind.indexed env allowed cache)

theorem prepareIndexed_eq (env : CompileEnv) (allowed : KName → Bool) (cache : StateBind.Table env allowed) :
    prepareIndexed env allowed cache = prepareWith env allowed := by
  rw [prepareIndexed,StateBind.indexed_eq]; rfl

def prepareBody (env : CompileEnv) := prepareWith env (fun _ => false)

/-- Compatibility path for plugin compilation. The standalone compiler
    prepares individual workers on demand. -/
def prepare (env : KEnv) : KEnv :=
  let index := CompileEnv.indexed env
  { env with decls := env.decls.map fun
    | .defn n us t v none => .defn n us t (prepareBody index v) none
    | d => d }

/-- #tooth. A direct projection may pass through a binder. A whole pair,
    the predecessor's history, and a second predecessor must stay boxed. -/
theorem tooth_history :
    stripHistory 1 1 (.proj pprod 0 (.bvar 1)) = some (.bvar 1) ∧
    stripHistory 1 1 (.bvar 1) = none ∧
    stripHistory 1 1 (.proj pprod 1 (.bvar 1)) = none ∧
    stripHistory 1 1 (.proj pprod 0 (.proj pprod 1 (.bvar 1))) = none := by
  decide +kernel

/-- Applying the matcher result to the history before either branch is
    selected agrees with applying the selected branch to that history. -/
theorem cases_apply {β : Nat → Type} {α : Type} (zero : α → β 0)
    (succ : (k : Nat) → α → β (k+1)) (n : Nat) (a : α) :
    Nat.casesOn (motive := fun k => α → β k) n zero succ a =
      Nat.casesOn (motive := β) n (zero a) (fun i => succ i a) := by
  cases n <;> rfl

/-- #tooth A successor arm binds another predecessor before receiving
    the pair. Keep that binder distinct and reject an older result even
    when only one of the arms inspects the history. -/
theorem tooth_match_history :
    let nat := KExpr.const (.mkSimple "Nat") []
    let below := KExpr.const (.mkStr2 "Nat" "below") []
    let mot := KExpr.lam .anonymous nat (.forallE .anonymous below nat)
    let cases := KExpr.const (.mkStr2 "Nat" "casesOn") []
    let zero := KExpr.lit (.natVal 0)
    let test := fun v => stripHistory 1 0 (exposeHistory 0 8 (.lam .anonymous nat
      (KExpr.mkApps cases [mot,.bvar 0,.lam .anonymous below zero,
        .lam .anonymous nat (.lam .anonymous below (.app v (.bvar 1))),.bvar 1])))
    test (.proj pprod 0 (.bvar 0)) = some (.lam .anonymous nat
      (KExpr.mkApps cases [.lam .anonymous nat nat,.bvar 0,zero,
        .lam .anonymous nat (.app (.bvar 2) (.bvar 0))])) ∧
    test (.proj pprod 0 (.proj pprod 1 (.bvar 0))) = none ∧
    test (.bvar 0) = none := by decide +kernel

/-- #tooth. Only the matching, standard dictionary can be eliminated. -/
theorem tooth_literal_dictionary :
    let mk := fun (inst : String) (n : Nat) =>
      KExpr.mkApps (.const (.mkStr2 "OfNat" "ofNat") [])
        [.const (.mkSimple "Nat") [], .lit (.natVal 3),
         .app (.const (.mkSimple inst) []) (.lit (.natVal n))]
    literals (fun _ => none) (mk "instOfNatNat" 3) = .lit (.natVal 3) ∧
    literals (fun _ => none) (mk "custom" 3) = mk "custom" 3 ∧
    literals (fun _ => none) (mk "instOfNatNat" 4) = mk "instOfNatNat" 4 := by
  decide +kernel

end Sinter.Frontend.OleanLower
