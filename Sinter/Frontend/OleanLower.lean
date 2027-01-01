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

/-- The canonical Nat literal dictionary is a single-field wrapper around
    the literal. Custom `OfNat` instances must keep their own behavior. -/
private def literals : KExpr → KExpr
  | .app f a =>
    match f, a with
    | .app (.app (.const ofNat _) (.const ty _)) (.lit (.natVal n)),
      .app (.const inst _) (.lit (.natVal m)) =>
      if ofNat == .mkStr2 "OfNat" "ofNat" && ty == .mkSimple "Nat" &&
          inst == .mkSimple "instOfNatNat" && n == m then .lit (.natVal n)
      else .app f a
    | _, _ => .app (literals f) (literals a)
  | .lam n t b => .lam n t (literals b)
  | .letE n t v b => .letE n t (literals v) (literals b)
  | .proj n i e => .proj n i (literals e)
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

def prepareBody (env : CompileEnv) : KExpr → KExpr
  | .lam n t b => .lam n t (prepareBody env b)
  | e => literals ((specialize? env e).getD e)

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
    literals (mk "instOfNatNat" 3) = .lit (.natVal 3) ∧
    literals (mk "custom" 3) = mk "custom" 3 ∧
    literals (mk "instOfNatNat" 4) = mk "instOfNatNat" 4 := by
  decide +kernel

end Sinter.Frontend.OleanLower
