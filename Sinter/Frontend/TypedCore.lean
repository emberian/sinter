/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.CompileEnv
import Sinter.Perceus.Anf

/-!
# Representation types for exported kernel terms

Keep the source telescope until the call or field boundary. Its declared
type determines storage. Substitution determines the type of a use. These
can differ even inside a single constructor.
-/

set_option autoImplicit false
namespace Sinter.Frontend
open Sinter.Perceus

/-- Strip leading `forallE` quantifiers from a theorem statement. -/
def stripForalls : KExpr → KExpr
  | .forallE _ _ body => stripForalls body
  | e                 => e

/-- Extract the head constant name of `f x_0 ... x_{k-1}` (also looking through η-expanded `.lam`). -/
def extractHeadConst? : KExpr → Option KName
  | .lam _ _ body => extractHeadConst? body
  | e =>
    match e.getAppFnArgs.1 with
    | .const nm _ => some nm
    | _           => none

/-! ## Binder erasure and capture-avoiding substitution -/

/-- True iff the codomain after stripping `forallE` telescopes is `.sort u` where `u.isAlwaysZero`
    (i.e. `ty` is a `Prop`-valued type family such as `Eq`, `Acc`, `And`, `True`, `False`, `Or`). -/
def codomainIsAlwaysSortZero : KExpr → Bool
  | .sort u          => u.isAlwaysZero
  | .forallE _ _ b   => codomainIsAlwaysSortZero b
  | _                => false

/-- True iff `ty`'s codomain after stripping `forallE` telescopes is ANY `.sort u`
    (meaning values of type `ty` are types, propositions, or type families — `.zero`-quantity!). -/
def isTypeOrMotiveFormer : KExpr → Bool
  | .sort _          => true
  | .forallE _ _ b   => isTypeOrMotiveFormer b
  | _                => false

/-- True iff inductive type `indNm` in `env` lives in `Prop` (`Sort 0`). -/
def isPropInductive (env : CompileEnv) (indNm : KName) : Bool :=
  let s := indNm.toString
  if s == "Eq" || s == "Acc" || s == "True" || s == "False" || s == "And" || s == "Or" ||
     s == "Iff" || s == "Exists" || s == "HEq" then true
  else
    match env.findIndType? indNm with
    | some iv => codomainIsAlwaysSortZero iv.type
    | none    => false

/-- A field such as `h : p x` has a bound predicate head. Its declaration
    in the constructor telescope tells us whether it produces proofs. Require
    full application, since a partial application is still a function. -/
private def appliedPredicate : KExpr → List KExpr → Bool
  | .sort u, [] => u.isAlwaysZero
  | .forallE _ _ body, _ :: rest => appliedPredicate body rest
  | _, _ => false

/-- True iff a value of type `ty` is a `Prop` proof (`Sort 0` inhabitant → erases to `.scalar 0`). -/
def isPropProofType (env : CompileEnv) : KExpr → Bool
  | .forallE _ _ body => isPropProofType env body -- `imax u 0 = 0`: Π into Prop is Prop!
  | e =>
    match e.getAppFnArgs with
    | (.const nm _, args) =>
      if isPropInductive env nm then true else
      match env.findDecl? nm with
      | some (.defn _ _ ty ..) | some (.opaqueDecl _ _ ty ..) =>
        appliedPredicate ty args
      | _ => false
    | _ => false

/-- True iff a parameter of declared type `paramTy` has `.zero` runtime quantity
    (either a `Sort u` type/type-family parameter OR a `Sort 0` `Prop` proof parameter!). -/
def isErasedParamType (env : CompileEnv) (paramTy : KExpr) : Bool :=
  isTypeOrMotiveFormer paramTy || isPropProofType env paramTy ||
  extractHeadConst? paramTy == some (.mkStr2 "IO" "RealWorld") ||
  extractHeadConst? paramTy == some (.mkStr3 "ST" "Internal" "Void")

def ctorErasureMask (env : CompileEnv) (ctx : List KExpr) : KExpr → List Bool
  | .forallE _ dom body =>
    let (head, args) := dom.getAppFnArgs
    let proof := match head with
      | .bvar i => ctx[i]?.any fun ty => appliedPredicate ty args
      | _ => false
    (proof || isErasedParamType env dom) :: ctorErasureMask env (dom :: ctx) body
  | _ => []

private theorem appliedPredicate_sort_check (x : KExpr) :
    appliedPredicate (.forallE .anonymous x (.sort .zero)) [x] = true ∧
    appliedPredicate (.forallE .anonymous x (.sort .zero)) [] = false ∧
    appliedPredicate (.forallE .anonymous x (.sort (.succ .zero))) [x] = false :=
  ⟨rfl, rfl, rfl⟩

def binderTypes : KExpr → List KExpr
  | .forallE _ t b => t :: binderTypes b
  | _ => []

def liftBVar (cutoff delta : Nat) : KExpr → KExpr
  | .bvar i => if i >= cutoff then .bvar (i + delta) else .bvar i
  | .fvar n => .fvar n
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (liftBVar cutoff delta f) (liftBVar cutoff delta a)
  | .lam n t b => .lam n (liftBVar cutoff delta t) (liftBVar (cutoff + 1) delta b)
  | .forallE n t b => .forallE n (liftBVar cutoff delta t) (liftBVar (cutoff + 1) delta b)
  | .letE n t v b => .letE n (liftBVar cutoff delta t) (liftBVar cutoff delta v) (liftBVar (cutoff + 1) delta b)
  | .lit l => .lit l
  | .proj s i e => .proj s i (liftBVar cutoff delta e)

def substBVar0 (depth : Nat) (arg : KExpr) : KExpr → KExpr
  | .bvar i =>
    if i == depth then (if depth == 0 then arg else liftBVar 0 depth arg)
    else if i > depth then .bvar (i - 1)
    else .bvar i
  | .fvar n => .fvar n
  | .sort u => .sort u
  | .const c us => .const c us
  | .app f a => .app (substBVar0 depth arg f) (substBVar0 depth arg a)
  | .lam n t b => .lam n (substBVar0 depth arg t) (substBVar0 (depth + 1) arg b)
  | .forallE n t b => .forallE n (substBVar0 depth arg t) (substBVar0 (depth + 1) arg b)
  | .letE n t v b => .letE n (substBVar0 depth arg t) (substBVar0 depth arg v) (substBVar0 (depth + 1) arg b)
  | .lit l => .lit l
  | .proj s i e => .proj s i (substBVar0 depth arg e)

/-- Substitute an entire lambda prefix at once. Arguments are indexed
    from the innermost binder. A reference outside the prefix moves down
    by the number of consumed lambdas. -/
private def substPrefix (args : Array KExpr) (depth : Nat) : KExpr → KExpr
  | .bvar i =>
    if i < depth then .bvar i
    else match args[i-depth]? with
      | some arg => if depth == 0 then arg else liftBVar 0 depth arg
      | none => .bvar (i - args.size)
  | .app f a => .app (substPrefix args depth f) (substPrefix args depth a)
  | .lam n t b => .lam n (substPrefix args depth t) (substPrefix args (depth+1) b)
  | .forallE n t b => .forallE n (substPrefix args depth t) (substPrefix args (depth+1) b)
  | .letE n t v b =>
    .letE n (substPrefix args depth t) (substPrefix args depth v) (substPrefix args (depth+1) b)
  | .proj s i e => .proj s i (substPrefix args depth e)
  | e => e

private theorem lift_zero (e : KExpr) (k : Nat) : liftBVar k 0 e = e := by
  induction e generalizing k with
  | bvar i => simp [liftBVar]
  | _ => simp_all only [liftBVar]

/-- Moving a term past the whole prefix and removing that prefix again
    leaves exactly the lift past the surrounding d binders. -/
private theorem prefix_lift (xs : Array KExpr) (e : KExpr) (d k : Nat) :
    substPrefix xs (d+k) (liftBVar k (d+xs.size) e) = liftBVar k d e := by
  induction e generalizing k with
  | bvar i =>
    by_cases hi : i ≥ k
    · have other : xs[i+(d+xs.size)-(d+k)]? = none := getElem?_neg _ _ (by omega)
      simp only [liftBVar,ite_eq_left hi,substPrefix,ite_eq_right (show ¬ i+(d+xs.size)<d+k by omega),other]
      congr 1; omega
    · simp [liftBVar,hi,substPrefix,show i < d+k by omega]
  | _ => simp_all only [liftBVar,substPrefix,Nat.add_assoc]

/-- Appending the outermost argument agrees with instantiating it
    first, even when the argument itself contains open indices. -/
private theorem prefix_push (xs : Array KExpr) (a e : KExpr) (d : Nat) :
    substPrefix (xs.push a) d e = substPrefix xs d (substBVar0 (d+xs.size) a e) := by
  induction e generalizing d with
  | bvar i =>
    by_cases hi : i < d
    · simp [substPrefix,substBVar0,hi, show i ≠ d + xs.size by omega,
        show ¬ i > d + xs.size by omega]
    by_cases mid : i-d < xs.size
    · simp [substPrefix,substBVar0,hi,mid,Array.getElem?_push,Nat.ne_of_lt mid,
        show i ≠ d+xs.size by omega, show ¬ i > d+xs.size by omega]
    by_cases heq : i = d+xs.size
    · subst i
      have h : (xs.push a)[d+xs.size-d]? = some a := by simp
      have p := prefix_lift xs a d 0
      rw [Nat.add_zero] at p
      simp only [substPrefix,ite_eq_right hi,h,substBVar0,beq_iff_eq,ite_eq_left rfl]
      have q (j : Nat) : (if j = 0 then a else liftBVar 0 j a) = liftBVar 0 j a := by
        split
        · subst j; rw [lift_zero]
        · rfl
      rw [q,q,ite_eq_left True.intro,p]
    · have h₁ : (xs.push a)[i-d]? = none := getElem?_neg _ _ (by simp; omega)
      have h₂ : xs[i-1-d]? = none := getElem?_neg _ _ (by omega)
      simp only [substPrefix,ite_eq_right hi,h₁,substBVar0,beq_iff_eq,ite_eq_right heq,ite_eq_left (show i>d+xs.size by omega),
        ite_eq_right (show ¬ i-1<d by omega),h₂,Array.size_push]
      congr 1; omega
  | _ => simp_all only [substPrefix,substBVar0, Nat.add_right_comm _ xs.size 1]

private theorem prefix_empty (e : KExpr) (k : Nat) :
    substPrefix #[] k e = e := by
  induction e generalizing k with
  | bvar i => simp [substPrefix]
  | _ => simp_all only [substPrefix]

private def applyPrefix (xs : List KExpr) (body : KExpr) : KExpr :=
  match xs with
  | [] => body
  | [x] => substBVar0 0 x body
  | _ => substPrefix xs.toArray 0 body

/-- Consume a maximal consecutive lambda prefix. Substituting the head
    may expose another lambda, so check again before over-application. -/
private def betaAux : List KExpr → KExpr → List KExpr → KExpr
  | [], f, xs => applyPrefix xs f
  | a :: rest, .lam _ _ b, xs => betaAux rest b (a :: xs)
  | a :: rest, f, xs =>
    match applyPrefix xs f with
    | .lam _ _ b => betaAux rest b [a]
    | g => KExpr.mkApps g (a :: rest)

def betaApps (fn : KExpr) (args : List KExpr) : KExpr := betaAux args fn []

/-- Keep a dummy erased binder after substituting a fixed worker argument.
    The other parameters retain their original indices. -/
def fixArgument (actual body : KExpr) := liftBVar 0 1 (substBVar0 0 actual body)

private theorem removeDummy (e value : KExpr) (depth : Nat) :
    substBVar0 depth value (liftBVar depth 1 e) = e := by
  induction e generalizing depth <;> simp only [liftBVar, substBVar0, *]
  case bvar i =>
    by_cases le : depth ≤ i
    · have ne : i+1 ≠ depth := by omega
      have lt : i+1 > depth := by omega
      simp [le, substBVar0, ne, lt]
    · simp [le, substBVar0, show i ≠ depth by omega, show ¬ i > depth by omega]

theorem fixArgument_beta (n : KName) (ty body actual placeholder : KExpr) :
    betaApps (.lam n (.sort .zero) (fixArgument actual body)) [placeholder] =
      betaApps (.lam n ty body) [actual] :=
  removeDummy (substBVar0 0 actual body) placeholder 0

theorem tooth_beta_prefix :
    let l := KExpr.lam .anonymous (.sort .zero)
    let e := l (l (l (.app (.app (.bvar 2) (.bvar 1)) (.bvar 3))))
    betaApps e [.bvar 0,.bvar 1] = l (.app (.app (.bvar 1) (.bvar 2)) (.bvar 1)) ∧
    betaApps (l (l (.bvar 1))) [l (.bvar 0),.bvar 2,.bvar 3] = .bvar 3 := by decide +kernel

inductive RepTy where
  | erased
  | tagged63
  | uint (bits : Nat)
  | word64
  | f64
  | f32
  | v128
  | anyBoxed
  | adt (indName : KName) (args : List RepTy)
  | arrow (dom cod : RepTy)
  deriving Repr, Inhabited

def RepTy.tagged : RepTy → Bool
  | .tagged63 => true
  | _ => false

def RepTy.wide : RepTy → Bool
  | .uint _ | .word64 | .f64 | .f32 => true
  | _ => false

def RepTy.raw : RepTy → Bool
  | .tagged63 | .uint _ | .word64 | .f64 | .f32 => true
  | _ => false

namespace TypedCore

/-- Only complete, unambiguous single-constructor layouts support kernel
projection. Check both directions of the index even on a partial export. -/
def structureCtor? (env : CompileEnv) (owner : KName) : Option KCtorVal := do
  let (iv,cs) ← (env.symbol owner).ind
  let [ctor] := iv.ctors | none
  let [cv] := cs.filter (·.induct == owner) | none
  guard (iv.name == owner && cv.induct == owner && cv.name == ctor &&
    cv.numParams == iv.numParams && cv.cidx == 0)
  return cv

/-- The source index counts proofs and ignores constructor parameters.
Physical reordering and erasure are later, independent operations. -/
def normalizeProj? (env : CompileEnv) (owner : KName) (i : Nat) (obj : KExpr) :
    Option KExpr :=
  match structureCtor? env owner, obj.getAppFnArgs with
  | some cv, (.const c _, args) =>
    if c = cv.name ∧ args.length = cv.numParams + cv.numFields ∧ i < cv.numFields then
      (args.drop cv.numParams)[i]?
    else none
  | _, _ => none

/-- Successful normalization witnesses the constructor and the exact
logical field at the source offset, independently of the runtime layout. -/
theorem normalizeProj_sound {env : CompileEnv} {n : KName} {i : Nat} {obj field : KExpr}
    (h : normalizeProj? env n i obj = some field) :
    ∃ cv us args, structureCtor? env n = some cv ∧
      obj.getAppFnArgs = (.const cv.name us, args) ∧
      args.length = cv.numParams + cv.numFields ∧ i < cv.numFields ∧
      args[cv.numParams + i]? = some field := by
  unfold normalizeProj? at h
  split at h
  · rename_i cv c us args hc ho
    split at h
    · rename_i ok
      obtain ⟨rfl, ha, hi⟩ := ok
      exact ⟨cv, us, args, hc, ho, ha, hi, by simpa only [List.getElem?_drop] using h⟩
    · contradiction
  · contradiction

/-- Bound work *before* instantiating a definition being inspected for
projection reduction. Otherwise a projection of a computed record can
inline a whole interpreter into each use of a monadic accessor. -/
def projectionBudget : KExpr → Nat → Nat
  | _, 0 => 0
  | .app f a, n+1 | .lam _ f a, n+1 | .forallE _ f a, n+1 =>
    projectionBudget a (projectionBudget f n)
  | .letE _ t v b, n+1 => projectionBudget b (projectionBudget v (projectionBudget t n))
  | .proj _ _ e, n+1 => projectionBudget e n
  | _, n+1 => n

/-- A method record can store operations in a parent class as well
    as directly in its constructor. Only inspect one parent layer. -/
def methodRecord (env : CompileEnv) (ctor : KCtorVal) : Bool :=
  let fields := fun (c : KCtorVal) => (binderTypes c.type).drop c.numParams |>.take c.numFields
  let method := fun (e : KExpr) => e matches .forallE ..
  (fields ctor).any fun ty => method ty || (extractHeadConst? ty).any fun n =>
    (structureCtor? env n).any fun parent => (fields parent).any method

private def methodLiteral (env : CompileEnv) : Nat → KExpr → Bool
  | 0, _ => false
  | n+1, .lam _ _ body => methodLiteral env n body
  | _, e => Id.run do
    let (.const name _,xs) := e.getAppFnArgs | return false
    let some c := env.findCtor? name | return false
    return xs.length == c.numParams + c.numFields &&
      (structureCtor? env c.induct).isSome && methodRecord env c

private def transparent? (wide : Bool) (env : CompileEnv) (n : KName) (us : List KLevel) :
    Option (KExpr × KExpr) := do
  let some (.defn _ ps ty body none) := env.findDecl? n | none
  guard (projectionBudget body 2048 != 0 ||
    (wide && projectionBudget body 8192 != 0 && methodLiteral env 16 body))
  if us.isEmpty then return (ty,body)
  let σ := ps.zip us
  return (ty.instLevels σ, body.instLevels σ)

/-- Weak head reduction in type position. Never delta-reduce computational
functions while looking for a representation. -/
def typeHead (env : CompileEnv) : Nat → KExpr → KExpr
  | 0, t => t
  | k+1, t => Id.run do
    let (f, xs) := t.getAppFnArgs
    match f with
    | .lam .. => if !xs.isEmpty then return typeHead env k (betaApps f xs)
    | .letE _ _ v b => return typeHead env k (betaApps (substBVar0 0 v b) xs)
    | .const n us =>
      if let some (.defn _ ps ty v none) := env.findDecl? n then
        if isTypeOrMotiveFormer ty then
          return typeHead env k (betaApps (v.instLevels (ps.zip us)) xs)
    | _ => pure ()
    return t

/-- Keep every domain, including erased ones, in de Bruijn order. A
    variable of type Prop can head a proof domain. A variable of type
    Type cannot, even though the variable itself is erased in both cases. -/
def boundProof (env : CompileEnv) (ctx : List KExpr) : KExpr → Bool
  | .forallE _ a b | .letE _ a _ b => boundProof env (a :: ctx) b
  | e =>
    match e.getAppFnArgs with
    | (.bvar i, args) => ctx[i]?.any fun ty =>
      let ty := match ty with
        | .app .. | .letE .. => typeHead env 4 ty
        | _ => ty
      appliedPredicate ty args
    | _ => false

def paramMaskFrom (env : CompileEnv) (ctx : List KExpr) : KExpr → List Bool
  | .forallE _ dom body =>
    (isErasedParamType env dom || boundProof env ctx dom) :: paramMaskFrom env (dom :: ctx) body
  | _ => []

/-- Apply just the arguments provided, retaining any remaining telescope. -/
def resultType (env : CompileEnv) : KExpr → List KExpr → KExpr
  | ty, [] => typeHead env 12 ty
  | ty, a :: rest =>
    match typeHead env 12 ty with
    | .forallE _ _ b => resultType env (substBVar0 0 a b) rest
    | t => t

/-- Expose only the object demanded by a projection. A method can itself
be a dictionary projection. Do not visit discarded fields or unfold the
selected implementation once the projection is discharged. -/
private def expose? (wide : Bool) (env : CompileEnv) : Nat → KExpr → Option KExpr
  | 0, _ => none
  | k+1, e => do
    let (f,xs) := e.getAppFnArgs
    match f with
    | .lam .. =>
      guard (!xs.isEmpty)
      expose? wide env k (betaApps f xs)
    | .letE _ _ v b => expose? wide env k (betaApps (substBVar0 0 v b) xs)
    | .proj n i obj =>
      let field ← normalizeProj? env n i (← expose? wide env k obj)
      expose? wide env k (betaApps field xs)
    | .const n us =>
      if (env.findCtor? n).isSome then return e
      let (ty,v) ← transparent? wide env n us
      let .const owner _ := (resultType env ty xs).getAppFnArgs.1 | none
      guard (structureCtor? env owner).isSome
      expose? wide env k (betaApps v xs)
    | _ => none

def concreteWith? (wide : Bool) (env : CompileEnv) (owner : KName) (obj : KExpr) : Option KExpr := do
  let cv ← structureCtor? env owner
  let e ← expose? wide env 32 obj
  let (.const c _, xs) := e.getAppFnArgs | none
  guard (c == cv.name && xs.length == cv.numParams + cv.numFields)
  return e

def concrete? (env : CompileEnv) (owner : KName) (obj : KExpr) : Option KExpr :=
  concreteWith? false env owner obj

/-- Recognize projection definitions by their body, independent of the
class name, number of parameters or naming convention for the method. -/
private def accessor : KExpr → Bool
  | .lam _ _ b => accessor b
  | .proj .. => true
  | _ => false

private def projection? (env : CompileEnv) (e : KExpr) :
    Option (KName × Nat × KExpr × List KExpr) := do
  let (head,args) := e.getAppFnArgs
  let (p,extra) ← match head with
    | .proj .. => some (head,args)
    | .const n us => do
      let some (.defn _ ps _ v none) := env.findDecl? n | none
      guard (accessor v)
      let b := if us.isEmpty then v else v.instLevels (ps.zip us)
      pure (betaApps b args).getAppFnArgs
    | _ => none
  let .proj owner i obj := p | none
  return (owner,i,obj,extra)

/-- Charge the constructor spine, without walking each argument. The
    spine is visited once more by normalizeProj? to check saturation. -/
private def spineBudget : KExpr → Nat → Nat
  | _, 0 => 0
  | .app f _, n+1 => spineBudget f n
  | _, n+1 => n

/-- A single projected method need not materialize the whole dictionary.
    Keep this fast path local to closed, monomorphic literal records. Use
    the caller's filtered environment, preserving operational overrides.
    The constructor spine and chosen lambda share the existing wide
    allowance. No argument to a computed record is evaluated here. -/
def literalMethod? (env : CompileEnv) (owner : KName) (i : Nat) (obj : KExpr) : Option KExpr :=
  match obj with
  | .const n [] =>
    match env.findDecl? n with
    | some (.defn _ [] (.const ty []) body none) =>
      let remaining := spineBudget body 8192
      if ty != owner || remaining == 0 then none
      else
        match normalizeProj? env owner i body with
        | some field@(.lam ..) =>
          if projectionBudget field remaining != 0 then some field else none
        | _ => none
    | _ => none
  | _ => none

/-- The fast path returns precisely the projection of the checked
    declaration body. It cannot invent a field from a partial record. -/
theorem literalMethod_projects {env : CompileEnv} {owner : KName} {i : Nat} {obj field : KExpr}
    (h : literalMethod? env owner i obj = some field) :
    ∃ n name body, obj = .const n [] ∧
      env.findDecl? n = some (.defn name [] (.const owner []) body none) ∧
      normalizeProj? env owner i body = some field := by
  unfold literalMethod? at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  simp_all
  exact ⟨_,_,⟨rfl,rfl⟩,by assumption⟩

private def project? (wide : Bool) (env : CompileEnv)
    (owner : KName) (i : Nat) (obj : KExpr) (extra : List KExpr) : Option KExpr := do
  if wide then
    if let some field := literalMethod? env owner i obj then return betaApps field extra
  let field ← normalizeProj? env owner i (← expose? wide env 32 obj)
  return betaApps field extra

def reduceProjectionWith? (wide : Bool) (env : CompileEnv) (e : KExpr) : Option KExpr := do
  let (owner,i,obj,extra) ← projection? env e
  project? wide env owner i obj extra

/-- Named locals introduced by a recursor minor are captures too,
    independent of binder depth. -/
def closedAt (depth : Nat) : KExpr → Bool
  | .bvar i => i < depth
  | .fvar _ => false
  | .app f a => closedAt depth f && closedAt depth a
  | .lam _ t b | .forallE _ t b => closedAt depth t && closedAt (depth+1) b
  | .letE _ t v b => closedAt depth t && closedAt depth v && closedAt (depth+1) b
  | .proj _ _ x => closedAt depth x
  | _ => true

/-- Only expose a method when projection and application leave a function
    for the continuation. A fully applied computation keeps its call boundary. -/
def methodClosure? (env : CompileEnv) (e : KExpr) : Option KExpr := do
  let (owner,i,obj,extra) ← projection? env e
  if closedAt 0 obj && (structureCtor? env owner).any (methodRecord env) then
    match project? true env owner i obj extra with
    | some fn@(.lam ..) => some fn
    | _ => none
  else none

theorem methodClosure_projects {env : CompileEnv} {e fn : KExpr}
    (h : methodClosure? env e = some fn) :
    reduceProjectionWith? true env e = some fn ∧ ∃ n t b, fn = .lam n t b := by
  unfold methodClosure? at h
  unfold reduceProjectionWith?
  cases hp : projection? env e with
  | none => simp [hp] at h
  | some p =>
    obtain ⟨owner,i,obj,extra⟩ := p
    by_cases ok : closedAt 0 obj = true ∧ (structureCtor? env owner).any (methodRecord env) = true
    case neg => simp [hp,ok] at h
    cases hq : project? true env owner i obj extra with
    | none => simp [hp,hq,ok] at h
    | some f =>
      cases f <;> simp [hp,hq,ok] at h
      subst fn
      simp [hq]

def reduceProjection? (env : CompileEnv) (e : KExpr) : Option KExpr :=
  reduceProjectionWith? false env e

/-- Head normalization is demand driven. Lowering re-enters this function
at each use, preserving let sharing in the untouched subexpressions. -/
def normalizeCore (env : CompileEnv) : Nat → KExpr → KExpr
  | 0, e => e
  | k+1, e =>
    match e.getAppFnArgs with
    | (lam@(.lam ..), x::xs) => normalizeCore env k (betaApps lam (x::xs))
    | _ =>
      match reduceProjection? env e with
      | some r => normalizeCore env k r
      | none => e

def enumType (env : CompileEnv) (n : KName) : Bool :=
  (env.findIndType? n).any fun ind =>
    !ind.ctors.isEmpty && ind.ctors.all fun c =>
      (env.findCtor? c).any fun cv => cv.induct == n && cv.numFields == 0

def taggedPrimitives : List String := ["Bool", "Char"]

/-- Classify a normalized head. An incomplete enum table must remain
boxed. A type alias gets its representation from the target head. -/
def namedRep (env : CompileEnv) (n : KName) (args : List RepTy) : RepTy :=
  let s := n.toString
  if taggedPrimitives.contains s then .tagged63
  else if s == "UInt8" then .uint 8
  else if s == "UInt16" then .uint 16
  else if s == "UInt32" then .uint 32
  else if ["UInt64", "USize"].contains s then .word64
  else if s == "Float" then .f64
  else if s == "Float32" then .f32
  else if s == "V128" then .v128
  else if enumType env n then .tagged63
  else .adt n args

/-- Widths in applications of append can be closed sums. Recognize
    only literal Nat and the standard instance, never a user dictionary. -/
def staticNat? : Nat → KExpr → Option Nat
  | 0, _ => none
  | k+1, e => do
    if let .lit (.natVal n) := e then return n
    let (.const n _,args) := e.getAppFnArgs | none
    match n.toString, args with
    | "OfNat.ofNat", [_,.lit (.natVal v),.app (.const inst _) (.lit (.natVal v'))] =>
      guard (inst == .mkSimple "instOfNatNat" && v == v')
      return v
    -- A packed IEEE value crosses a dependent BitVec spec.numBits
    -- parameter in Float.Model.UnpackedFloat.pack and unpack.
    | "Float.Model.Format.numBits", [.const fmt _] =>
      match fmt.toString with
      | "Float.Model.Format.binary32" => some 32
      | "Float.Model.Format.binary64" => some 64
      | _ => none
    | "Nat.add", [x,y] => return (← staticNat? k x) + (← staticNat? k y)
    | "HAdd.hAdd", [_,_,_,.app (.app (.const cls _) _) (.const inst _),x,y] =>
      guard (cls == .mkSimple "instHAdd" && inst == .mkSimple "instAddNat")
      return (← staticNat? k x) + (← staticNat? k y)
    | _, _ => none

private def infer (env : CompileEnv) : Nat → KExpr → RepTy
  | 0, _ => .anyBoxed
  | k+1, ty =>
    let t := typeHead env 12 ty
    if isErasedParamType env ty || isErasedParamType env t then .erased else
    match t with
    | .forallE _ dom cod => .arrow (infer env k dom) (infer env k cod)
    | _ =>
      match t.getAppFnArgs with
      | (.const n _, args) =>
        if n == .mkSimple "BitVec" && args.length == 1 then
          if (staticNat? 16 args[0]!).any (· ≤ 64) then .word64 else .anyBoxed
        else namedRep env n (args.map (infer env k))
      | _ => .anyBoxed

def inferRepTy (env : CompileEnv) (ty : KExpr) : RepTy := infer env 64 ty

/-- Storage and coercion depend only on the outer representation. Avoid
descending into every parameter of a nested type at every projection. -/
def storageRep (env : CompileEnv) (ty : KExpr) : RepTy := infer env 1 ty

/-- A typed binder travels with its variable through lifting and renaming. -/
structure Binding where
  var : AnfVar
  ty : KExpr
  rep : RepTy
  deriving Inhabited, Repr

def bindVar (env : CompileEnv) (v : AnfVar) (ty : KExpr) : Binding :=
  ⟨v, ty, storageRep env ty⟩

/-- Storage is fixed by the original declaration, even when substitution
exposes a raw type at the use site. -/
structure Slot where
  storage : RepTy
  ty : KExpr
  value : RepTy
  deriving Inhabited, Repr

def slot (env : CompileEnv) (decl actual : KExpr) : Slot :=
  ⟨storageRep env decl, actual, storageRep env actual⟩

def scanned (env : CompileEnv) (ty : KExpr) : Slot :=
  ⟨.anyBoxed, ty, storageRep env ty⟩

/-- Instantiate both telescopes in lockstep. Substituting only into the
second one keeps a generic ABI stable across all its instantiations. -/
def callSlots (env : CompileEnv) : KExpr → KExpr → List KExpr → List Slot × Slot
  | d, t, [] => ([], slot env d t)
  | d, t, a :: rest =>
    match typeHead env 12 d, typeHead env 12 t with
    | .forallE _ dd db, .forallE _ td tb =>
      let (ps, r) := callSlots env db (substBVar0 0 a tb) rest
      (slot env dd td :: ps, r)
    | _, _ => ([], slot env d t)

def fieldTypes (cv : KCtorVal) : List KExpr :=
  (binderTypes cv.type).drop cv.numParams |>.take cv.numFields

def fieldSlots (env : CompileEnv) (cv : KCtorVal) (params : List KExpr) : List Slot :=
  let ty := resultType env cv.type (params.take cv.numParams)
  let skipped := cv.numParams - params.length
  ((fieldTypes cv).zip ((binderTypes ty).drop skipped)).map fun (d,t) => slot env d t

private theorem binder_subst {ty field : KExpr} {i : Nat}
    (h : (binderTypes ty)[i]? = some field) (k : Nat) (x : KExpr) :
    (binderTypes (substBVar0 k x ty))[i]? = some (substBVar0 (k+i) x field) := by
  induction i generalizing ty k with
  | zero =>
    cases ty <;> simp [binderTypes] at h
    subst field; rfl
  | succ i ih =>
    cases ty <;> simp [binderTypes] at h
    simpa [substBVar0,binderTypes, Nat.add_right_comm k 1 i, Nat.add_assoc] using ih h (k+1)

/-- Jump directly to the requested domain. The outermost argument
    instantiates its highest de Bruijn index. Earlier fields and
    parameters retain their positions even underneath new binders. -/
private theorem project_domain (env : CompileEnv) (args : List KExpr) (ty field : KExpr)
    (h : (binderTypes ty)[args.length]? = some field) :
    ∃ name rest, resultType env ty args = .forallE name (substPrefix args.reverse.toArray 0 field) rest := by
  induction args generalizing ty field with
  | nil =>
    cases ty <;> simp [binderTypes] at h
    subst field
    rw [List.reverse_nil, show ([] : List KExpr).toArray = #[] by rfl, prefix_empty]
    exact ⟨_, _, rfl⟩
  | cons a args ih =>
    cases ty <;> simp [binderTypes] at h
    obtain ⟨n,b,eq⟩ := ih _ _ (binder_subst h 0 a)
    refine ⟨n,b,?_⟩
    rw [List.reverse_cons, ← List.push_toArray,prefix_push,List.size_toArray,List.length_reverse]
    exact eq

private def domainAt? : KExpr → Nat → Option KExpr
  | .forallE _ d _, 0 => some d
  | .forallE _ _ t, i+1 => domainAt? t i
  | _, _ => none

private theorem domainAt?_eq (ty : KExpr) (i : Nat) :
    domainAt? ty i = (binderTypes ty)[i]? := by
  induction i generalizing ty with
  | zero => cases ty <;> rfl
  | succ i ih => cases ty <;> simp [domainAt?, binderTypes, ih]

/-- Compute just the field being projected. Its storage comes from the
    raw constructor domain, while the use site needs the instantiated
    domain. For partial telescopes retain the original reduction. -/
def projectField? (env : CompileEnv) (ty : KExpr) (i : Nat) (args : List KExpr) : Option Slot := do
  let d ← domainAt? ty i
  if args.length == i then
    return slot env d (substPrefix args.reverse.toArray 0 d)
  let .forallE _ actual _ := resultType env ty args | none
  return slot env d actual

theorem projectField?_eq (env : CompileEnv) (ty : KExpr) (i : Nat) (args : List KExpr) :
    projectField? env ty i args = (do
      let d ← (binderTypes ty)[i]?
      let .forallE _ actual _ := resultType env ty args | none
      return slot env d actual) := by
  unfold projectField?
  rw [domainAt?_eq]
  cases h : (binderTypes ty)[i]? with
  | none => rfl
  | some d =>
    by_cases eq : args.length = i
    · subst i
      obtain ⟨n,b,hb⟩ := project_domain env args ty d h
      simp [hb]
    · simp [eq]

theorem projectField?_constructor (env : CompileEnv) (cv : KCtorVal) (i : Nat)
    (ok : i < cv.numFields) (args : List KExpr) :
    projectField? env cv.type (cv.numParams+i) args = (do
      let .forallE _ actual _ := resultType env cv.type args | none
      return slot env (← (fieldTypes cv)[i]?) actual) := by
  rw [projectField?_eq]
  have h : (fieldTypes cv)[i]? = (binderTypes cv.type)[cv.numParams+i]? := by
    simp [fieldTypes,List.getElem?_take,ok]
  rw [h]
  cases (binderTypes cv.type)[cv.numParams+i]? <;> cases resultType env cv.type args <;> rfl

/-- Project the type telescope too. Later fields may depend on earlier
ones, so substitute projections for those binders before inspecting it. -/
def projectionSlot? (env : CompileEnv) (owner : KName) (i : Nat) (obj objTy : KExpr) :
    Option Slot := do
  let (.const n _, params) := (typeHead env 12 objTy).getAppFnArgs | none
  guard (n == owner)
  let some cv := structureCtor? env owner
    | do
      -- Small kernel fixtures can omit the prelude block.
      guard (n == .mkSimple "Prod" && params.length == 2)
      return scanned env (← params[i]?)
  guard (i < cv.numFields)
  let args := params.take cv.numParams ++ (List.range i).map (KExpr.proj owner · obj)
  projectField? env cv.type (cv.numParams + i) args

private def constType? (env : CompileEnv) (n : KName) (us : List KLevel) : Option KExpr := do
  let info := env.symbol n
  let (ps,t) ← match info.decl with
    | some (.defn _ ps t ..) | some (.opaqueDecl _ ps t ..) | some (.thm _ ps t ..)
    | some (.axiomDecl _ ps t) | some (.quotDecl _ ps t _) => some (ps,t)
    | _ =>
      info.ctor.map (fun c => (c.levelParams,c.type)) <|>
      info.recursor.map (fun r => (r.levelParams,r.type)) <|>
      info.ind.map (fun (i,_) => (i.levelParams,i.type))
  return if us.isEmpty then t else t.instLevels (ps.zip us)

/-- Synthesize source types on demand for a projection or indirect call.
Bound types are stored relative to the scope just outside their binder. -/
def inferType? (env : CompileEnv) (named : List (KName × Binding)) (localTy : Nat → Option KExpr) :
    KExpr → Option KExpr
  | .bvar i => (localTy i).map (liftBVar 0 (i+1))
  | .fvar n => (named.lookup n).map (·.ty)
  | .lit (.natVal _) => some (.const (.mkSimple "Nat") [])
  | .lit (.strVal _) => some (.const (.mkSimple "String") [])
  | .sort u => some (.sort (.succ u))
  | .forallE .. => some (.sort (.succ .zero))
  | .const n us => constType? env n us
  | .app f a => do
    let .forallE _ _ b := typeHead env 12 (← inferType? env named localTy f) | none
    return substBVar0 0 a b
  | .proj n i obj => do
    return (← projectionSlot? env n i obj (← inferType? env named localTy obj)).ty
  | .lam n t b => do
    return .forallE n t (← inferType? env named (fun | 0 => some t | i+1 => localTy i) b)
  | .letE _ t a b => do
    return substBVar0 0 a (← inferType? env named (fun | 0 => some t | i+1 => localTy i) b)

inductive Coercion where
  | identity | boxWord | unboxWord | tagWord | untagWord
  deriving DecidableEq, Repr

def coerceRep (fromTy toTy : RepTy) : Coercion :=
  match fromTy, toTy with
  | .uint _, .anyBoxed | .f32, .anyBoxed => .tagWord
  | .anyBoxed, .uint _ | .anyBoxed, .f32 => .untagWord
  | .word64, .anyBoxed | .f64, .anyBoxed => .boxWord
  | .anyBoxed, .word64 | .anyBoxed, .f64 => .unboxWord
  | _, _ => .identity

def Slot.store (s : Slot) := coerceRep s.value s.storage
def Slot.load (s : Slot) := coerceRep s.storage s.value

/-- These are the RHSs emitted by erasure. The layout records the single
raw field and the wide read alongside the corresponding destinations. -/
def boxRhs (a : AnfAtom) : AnfRhs := .ctorBox 0 [a]
def unboxRhs (b : AnfVar) : AnfRhs := .projField b 0

def Coercion.rhs (op : Coercion) (v : AnfVar) : AnfRhs :=
  match op with
  | .identity => .atom (.var v)
  | .tagWord | .untagWord => .prim .bitOr (.var v) (.scalar 0)
  | .boxWord => boxRhs (.var v)
  | .unboxWord => unboxRhs v

theorem coerce_unbox_box_id (t : RepTy) (w : UInt64) (h : t.wide = true) :
    evalPureExp 6 [] [(0,.scalar w)] []
      (.letVal 1 ((coerceRep t .anyBoxed).rhs 0)
        (.letVal 2 ((coerceRep .anyBoxed t).rhs 1) (.ret (.var 2)))) = some (.scalar w) := by
  cases t <;> first | rfl | contradiction |
    (change some (PureVal.scalar ((w ||| 0) ||| 0)) = some (.scalar w); simp)

end TypedCore
open TypedCore

/-- A true bit drops the corresponding argument of a declared telescope. -/
def paramErasureMask (env : CompileEnv) := paramMaskFrom env []

def rawFieldType (env : CompileEnv) (t : KExpr) : Bool := (storageRep env t).raw

def ctorRawMask (env : CompileEnv) (cv : KCtorVal) : List Bool :=
  let ts := fieldTypes cv
  ts.map (rawFieldType env) ++ List.replicate (cv.numFields - ts.length) false

def taggedScalarType (env : CompileEnv) (ty : KExpr) : Bool := (storageRep env ty).tagged

end Sinter.Frontend

namespace Sinter.Frontend.TypedCore
open Sinter.Perceus

/-- A leaf is one payload word. Internal nodes describe the ordinary
    constructor ABI, in physical field order, for values that escape.
    An instantiated generic wide field has an extra one-word box there. -/
inductive FlatShape where
  | leaf (wide : Bool)
  | node (words raw : Nat) (fields : List FlatShape)
  deriving Inhabited

def FlatShape.words : FlatShape → Nat
  | .leaf _ => 1
  | .node n _ _ => n

def FlatShape.wide : FlatShape → Bool
  | .leaf w => w
  | .node .. => false

/-- In physical order, mark which join arguments need a full word.
    Generic one-word boxes contribute only their payload here. -/
def FlatShape.lanes : FlatShape → List Bool
  | .leaf w => [w]
  | .node _ _ fields => fields.flatMap FlatShape.lanes

/-- A scalar interface cannot import an array or expose one to another
    compilation unit. Keep higher-order and polymorphic exports out. -/
def scalarInterface (env : CompileEnv) (ty : KExpr) : Bool :=
  (stripForalls ty :: binderTypes ty).all fun t =>
    let t := typeHead env 12 t
    t == .const (.mkSimple "Nat") [] || (storageRep env t).raw

/-- An exact natural may be a pointer. Only accept literal words whose
    canonical representation is immediate. -/
def smallNatural : AnfAtom → Bool
  | .scalar n => n < 2^62
  | _ => false

theorem smallNatural_bound {a : AnfAtom} (h : smallNatural a = true) :
    ∃ n : UInt64, a = .scalar n ∧ n < 2^62 := by
  cases a with
  | var => contradiction
  | scalar n => exact ⟨n,rfl,of_decide_eq_true h⟩

private def shape? (env : CompileEnv) : Nat → KExpr → Option FlatShape
  | 0, _ => none
  | fuel+1, t => do
    let ty := typeHead env 12 t
    let (.const name _, args) := ty.getAppFnArgs | none
    let rep := storageRep env ty
    if rep.wide || (args.isEmpty && taggedPrimitives.contains name.toString) then
      return .leaf rep.wide
    let iv ← env.findIndType? name
    let cv ← structureCtor? env name
    guard (!iv.isRec && iv.numIndices == 0 && iv.numNested == 0 &&
      args.length == cv.numParams && cv.numFields >= 2 && cv.numFields <= 8)
    let slots := fieldSlots env cv args
    guard (slots.length == cv.numFields)
    let mask := slots.map (·.storage.raw)
    let children : List FlatShape ← slots.mapM fun slot => do
      let child ← shape? env fuel slot.ty
      if slot.store == .boxWord then
        return FlatShape.node 1 1 [child]
      guard (!slot.storage.raw || child.words == 1)
      return child
    let words : Nat := (children.map FlatShape.words).sum
    guard (words <= 8)
    return .node words (mask.count true) (orderFields mask children)

/-- Every product contributes at least two leaves, hence eight levels
    suffice. Exact Nat and Int can be heap objects and are never leaves. -/
def flatShape? (env : CompileEnv) (t : KExpr) : Option FlatShape := shape? env 8 t

end Sinter.Frontend.TypedCore
