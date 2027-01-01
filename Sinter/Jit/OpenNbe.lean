/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Jit.NbeReadback

/-!
# Demand-driven open evaluation

Each transition returns its value together with an erasable conversion
derivation. Fuel limits depth, including delta and beta steps. Exhaustion
suspends the unvisited term verbatim. No syntactic miss proves inequality.
-/

set_option autoImplicit false
namespace Sinter.Jit
open Frontend Term

namespace OpenNbe

structure Result (env : KEnv) (e : KExpr) where
  val : NbeVal
  sound : CicDefEq env e (reifyNbe val)

variable {env : KEnv} {e e' : KExpr}

def Result.via (h : CicDefEq env e e') (r : Result env e') : Result env e :=
  ⟨r.val, .trans h r.sound⟩

abbrev Eval (env : KEnv) := (e : KExpr) → Result env e

def blocked (env : KEnv) (e : KExpr) : Result env e :=
  ⟨.inr (.head (.blocked e)), .refl⟩

private def delay (v : NbeVal) (frame : Frame)
    (h : CicDefEq env e (frame.plug (reifyNbe v))) : Result env e :=
  ⟨suspend v frame, by rw [reify_suspend]; exact h⟩

private theorem Result.readback (r : Result env e) (h : reifyNbe r.val = e') :
    CicDefEq env e e' := h ▸ r.sound

private theorem Result.scalar {b : Bool} (r : Result env e)
    (h : r.val = .inl (.scalar b)) : CicDefEq env e (bool b) := by
  have hr := r.sound
  rw [h] at hr
  exact hr

/-- Pass the right operand by syntax. In particular its evaluator is never
called when the left operand is false or neutral. -/
private def evalAnd (ev : Eval env) (x y : KExpr) : Result env (andThen x y) :=
  let r := ev x
  match h : r.val with
  | .inl (.scalar false) =>
    ⟨.inl (.scalar false), .trans (.binary (r.scalar h) .refl) .andFalse⟩
  | .inl (.scalar true) =>
    .via (.trans (.binary (r.scalar h) .refl) .andTrue) (ev y)
  | _ => delay r.val (.andThen y) (.binary r.sound .refl)

private def evalPrim (ev : Eval env) (op : Prim) (x y : KExpr) : Result env (bin op x y) :=
  let l := ev x
  let r := ev y
  let step : CicDefEq env (bin op x y) (bin op (reifyNbe l.val) (reifyNbe r.val)) :=
    .binary l.sound r.sound
  match hl : l.val, hr : r.val with
  | .inl (.nat a), .inl (.nat b) =>
    let eq : CicDefEq env (bin op x y) (bin op (nat a) (nat b)) := by
      rw [hl, hr] at step
      exact step
    .via eq (match op with
      | .add => ⟨.inl (.nat (a + b)), .add⟩
      | .sub => ⟨.inl (.nat (a - b)), .sub⟩
      | .mul => ⟨.inl (.nat (a * b)), .mul⟩
      | .div => ⟨.inl (.nat (a / b)), .div⟩
      | .mod => ⟨.inl (.nat (a % b)), .mod⟩
      | .beq => ⟨.inl (.scalar (Nat.beq a b)), .beq⟩
      | .ble => ⟨.inl (.scalar (Nat.ble a b)), .ble⟩)
  | _, .inl (.nat 0) =>
    if ho : op = .add then
      ⟨l.val, by subst op; rw [hr] at step; exact .trans step .addZero⟩
    else delay l.val (.left op (reifyNbe r.val)) step
  | .inl _, _ => delay r.val (.right op (reifyNbe l.val)) step
  | _, _ => delay l.val (.left op (reifyNbe r.val)) step

private def evalSucc (ev : Eval env) (x : KExpr) : Result env (succ x) :=
  let r := ev x
  match h : r.val with
  | .inl (.nat n) =>
    ⟨.inl (.nat (n+1)), by
      have eq := r.sound
      rw [h] at eq
      exact .trans (.app .refl eq) .succLit⟩
  | _ => delay r.val (.recursor (.const (.mkStr2 "Nat" "succ") [])) (.app .refl r.sound)

private theorem natStepLit {u m z s n} :
    CicDefEq env (natElim u m z s (nat (n+1)))
      (.app (.app s (nat n)) (natElim u m z s (nat n))) :=
  .trans (.app .refl (.symm .succLit)) .natStep

-- Keep a scalar accumulator instead of building a tower of suspended
-- recursive calls. A growing neutral or constructor returns to lazy iota.
private def iterNat (ev : Eval env) (u : KLevel) (m z s : KExpr) (i : Nat)
    (r : Result env (natElim u m z s (nat i))) :
    (n : Nat) → Option (Result env (natElim u m z s (nat (i+n))))
  | 0 => some r
  | n+1 =>
    match r.val with
    | .inl (.nat _) | .inl (.scalar _) | .inr (.head (.fvar _)) =>
      let next : Result env (natElim u m z s (nat (i+1))) :=
        .via (.trans natStepLit (.app .refl r.sound)) (ev (.app (.app s (nat i)) (reifyNbe r.val)))
      by
        change Option (Result env (natElim u m z s (nat (i+n).succ)))
        rw [← Nat.succ_add]
        exact iterNat ev u m z s (i+1) next n
    | _ => none

private def evalNatRec (fuel : Nat) (ev : Eval env) (u : KLevel) (m z s x : KExpr) :
    Result env (natElim u m z s x) :=
  let r := ev x
  let step : CicDefEq env (natElim u m z s x) (natElim u m z s (reifyNbe r.val)) :=
    .app .refl r.sound
  match h : reifyNbe r.val with
  | .lit (.natVal 0) => .via (by rw [h] at step; exact .trans step .natBase) (ev z)
  | .lit (.natVal (n+1)) =>
    let loop := if n ≥ 32 && n < 4 * fuel then iterNat ev u m z s 0 (.via .natBase (ev z)) (n+1)
      else none
    match loop with
    | some acc => .via (by rw [h] at step; rw [Nat.zero_add]; exact step) acc
    | none => .via (by rw [h] at step; exact .trans step natStepLit)
        (ev (.app (.app s (nat n)) (natElim u m z s (nat n))))
  | .app (.const (.str (.str .anonymous "Nat") "succ") []) i =>
    .via (by rw [h] at step; exact .trans step .natStep)
      (ev (.app (.app s i) (natElim u m z s i)))
  | _ => delay r.val (.recursor
      (.app (.app (.app (.const (.mkStr2 "Nat" "rec") [u]) m) z) s)) step

-- A view contains just the demanded constructor. Mapping suspends the
-- element and the tail, so length never forces the mapping function.
private inductive ListView (env : KEnv) (u : KLevel) (xs : KExpr) where
  | empty (a : KExpr) (h : CicDefEq env xs (nil u a))
  | cell (a x tail : KExpr) (h : CicDefEq env xs (cons u a x tail))
  | stuck (r : Result env xs)

private def viewList (ev : Eval env) (u : KLevel) (xs : KExpr) : ListView env u xs :=
  let r := ev xs
  match h : reifyNbe r.val with
  | .app (.const (.str (.str .anonymous "List") "nil") [v]) a =>
    if hv : v = u then .empty a (by subst v; exact r.readback h) else .stuck r
  | .app (.app (.app (.const (.str (.str .anonymous "List") "cons") [v]) a) x) tail =>
    if hv : v = u then .cell a x tail (by subst v; exact r.readback h) else .stuck r
  | _ => .stuck r

private def evalLen (ev : Eval env) (u : KLevel) (a xs : KExpr) :
    Result env (listLen u a xs) :=
  match viewList ev u xs with
  | .empty _ h => ⟨.inl (.nat 0), .trans (.app .refl h) .lenNil⟩
  | .cell _ _ tail h => .via (.trans (.app .refl h) .lenCons) (evalSucc ev (listLen u a tail))
  | .stuck r => delay r.val (.recursor (.app (.const (.mkStr2 "List" "length") [u]) a))
      (.app .refl r.sound)

private def evalMap (ev : Eval env) (u v : KLevel) (a b f xs : KExpr) :
    Result env (listMap u v a b f xs) :=
  match viewList ev u xs with
  | .empty _ h =>
    ⟨.inl (.ctor 0 (.mkStr2 "List" "nil") [v] [b]), .trans (.app .refl h) .mapNil⟩
  | .cell _ x tail h =>
    ⟨.inl (.ctor 1 (.mkStr2 "List" "cons") [v] [b,.app f x,listMap u v a b f tail]),
      .trans (.app .refl h) .mapCons⟩
  | .stuck r => delay r.val (.recursor
      (.app (.app (.app (.const (.mkStr2 "List" "map") [u,v]) a) b) f)) (.app .refl r.sound)

private def evalFold (ev : Eval env) (u v : KLevel) (a b f z xs : KExpr) :
    Result env (listFold u v a b f z xs) :=
  match viewList ev v xs with
  | .empty _ h => .via (.trans (.app .refl h) .foldNil) (ev z)
  | .cell _ x tail h => .via (.trans (.app .refl h) .foldCons)
      (ev (listFold u v a b f (.app (.app f z) x) tail))
  | .stuck r => delay r.val (.recursor
      (.app (.app (.app (.app (.const (.mkStr2 "List" "foldl") [u,v]) a) b) f) z))
      (.app .refl r.sound)

private def evalCases (ev : Eval env) (k : Elim) (u : KLevel) (m x f t : KExpr) :
    Result env (cases k u m x f t) :=
  let r := ev x
  let step : CicDefEq env (cases k u m x f t) (cases k u m (reifyNbe r.val) f t) := by
    cases k
    · exact .app .refl r.sound
    · exact .app (.app (.app .refl r.sound) .refl) .refl
  match h : r.val with
  | .inl (.scalar b) =>
    let eq : CicDefEq env (cases k u m x f t) (cases .recBool u m (bool b) f t) := by
      rw [h] at step
      exact .trans step (by cases k; exact .refl; exact .unfoldCases)
    .via eq (match b with
      | false => .via .recFalse (ev f)
      | true => .via .recTrue (ev t))
  | _ => delay r.val (.cases k u m f t) step

private def evalAppend (ev : Eval env) (u : KLevel) (a xs ys : KExpr) :
    Result env (append u a xs ys) :=
  match viewList ev u xs with
  | .empty _ h => .via (.trans (.binary h .refl) .appendNil) (ev ys)
  | .cell b x tail h =>
    ⟨.inl (.ctor 1 (.mkStr2 "List" "cons") [u] [b,x,append u a tail ys]),
      .trans (.binary h .refl) .appendCons⟩
  | .stuck r => delay r.val (.append u a ys) (.binary r.sound .refl)

private def evalAll (ev : Eval env) (u : KLevel) (a xs p : KExpr) :
    Result env (all u a xs p) :=
  match viewList ev u xs with
  | .empty _ h => ⟨.inl (.scalar true), .trans (.binary h .refl) .allNil⟩
  | .cell _ x tail h =>
    .via (.trans (.binary h .refl) .allCons) (evalAnd ev (.app p x) (all u a tail p))
  | .stuck r => delay r.val (.all u a p) (.binary r.sound .refl)

private def evalFn (ev : Eval env) (f x : KExpr) : Result env (.app f x) :=
  let r := ev f
  match h : r.val with
  | .inl (.closure n a body) =>
    .via (by
      have eq := r.sound
      rw [h] at eq
      exact .trans (.app eq .refl) .beta) (ev (substBVar0 0 x body))
  | _ =>
    -- Delta, beta or projection may expose a partially applied recursor.
    let g := reifyNbe r.val
    if g != f then .via (.app r.sound .refl) (ev (.app g x))
    else delay r.val (.app x) (.app r.sound .refl)

private def evalApp (ev : Eval env) (f x : KExpr) : Result env (.app f x) :=
  match h : recHead? env f with
  | none => evalFn ev f x
  | some head =>
    let r := ev x
    match rule : iota? env head (reifyNbe r.val) with
    | some body => .via (.trans (.app .refl r.sound) (.iota h rule)) (ev body)
    | none => delay r.val (.recursor f) (.app .refl r.sound)

private theorem noParams (u : KLevel) : u.substParams [] = u := by
  induction u <;> simp [KLevel.substParams, *]

private theorem noLevels (e : KExpr) : e.instLevels [] = e := by
  have same : KLevel.substParams [] = id := funext noParams
  induction e <;> simp [KExpr.instLevels, same, *]

structure Body (env : KEnv) (c : KName) (us : List KLevel) where
  value : KExpr
  sound : CicDefEq env (.const c us) value

/-- Monomorphic declarations reuse their existing kernel syntax. Walking
    the body for an empty substitution would also rebuild ignored data. -/
def body? (env : KEnv) (c : KName) (us : List KLevel) : Option (Body env c us) := do
  match h : env.findDecl? c with
  | some (.defn d ps ty b none) =>
    if hd : d = c then
      if hu : ps.length = us.length then
        have eq : CicDefEq env (.const c us) (b.instLevels (ps.zip us)) :=
          .delta (ty := ty) (by subst d; exact h) hu
        if hm : ps = [] then return ⟨b,by simpa only [hm, List.zip_nil_left, noLevels] using eq⟩
        return ⟨_,eq⟩
    none
  | _ => none

private def evalConst (ev : Eval env) (c : KName) (us : List KLevel) :
    Result env (.const c us) :=
  match body? env c us with
  | some b => .via b.sound (ev b.value)
  | none => blocked env (.const c us)

private def evalProj (ev : Eval env) (s : KName) (i : Nat) (x : KExpr) :
    Result env (.proj s i x) :=
  let r := ev x
  match h : TypedCore.normalizeProj? env s i (reifyNbe r.val) with
  | some field => .via (.trans (.proj r.sound) (.field h)) (ev field)
  | none => delay r.val (.proj s i) (.proj r.sound)

private theorem rebuild (e : KExpr) (args : List KExpr) :
    KExpr.mkApps (KExpr.getAppFnArgs.go e args).1 (KExpr.getAppFnArgs.go e args).2 =
      KExpr.mkApps e args := by
  induction e generalizing args with
  | app f a ih _ => exact ih (a :: args)
  | _ => rfl

/-- Retain all constructor parameters for projections and readback. The
round-trip proof avoids comparing a reconstructed tree at runtime. -/
private def ctor? (env : KEnv) (e : KExpr) : Option (Result env e) :=
  match h : e.getAppFnArgs with
  | (.const c us, args) => do
    let cv ← env.findCtor? c
    guard (args.length == cv.numParams + cv.numFields && us.length == cv.levelParams.length)
    return ⟨.inl (.ctor cv.cidx c us args), by
      have eq : KExpr.mkApps e.getAppFnArgs.1 e.getAppFnArgs.2 = e := rebuild e []
      rw [h] at eq
      rw [← eq]
      exact .refl⟩
  | _ => none

private def step (fuel : Nat) (ev : Eval env) : Eval env
  | .fvar n => ⟨.inr (.head (.fvar n)), .refl⟩
  | .lit (.natVal x) => ⟨.inl (.nat x), .refl⟩
  | .lam n a b => ⟨.inl (.closure n a b), .refl⟩
  | .letE _ _ x b => .via .zeta (ev (substBVar0 0 x b))
  | .proj s i x => evalProj ev s i x
  | .const (.str (.str .anonymous "Bool") "true") [] => ⟨.inl (.scalar true), .refl⟩
  | .const (.str (.str .anonymous "Bool") "false") [] => ⟨.inl (.scalar false), .refl⟩
  | .app (.app (.const (.str (.str .anonymous "Bool") "and") []) x) y => evalAnd ev x y
  | .const (.str (.str .anonymous "Nat") "zero") [] => ⟨.inl (.nat 0), .zero⟩
  | .app (.const (.str (.str .anonymous "Nat") "succ") []) x => evalSucc ev x
  | .app (.app (.const (.str (.str .anonymous "Nat") "sub") []) x) y => evalPrim ev .sub x y
  | .app (.app (.const (.str (.str .anonymous "Nat") "mul") []) x) y => evalPrim ev .mul x y
  | .app (.app (.const (.str (.str .anonymous "Nat") "div") []) x) y => evalPrim ev .div x y
  | .app (.app (.const (.str (.str .anonymous "Nat") "mod") []) x) y => evalPrim ev .mod x y
  | .app (.app (.app (.app (.const (.str (.str .anonymous "Nat") "rec") [u]) m) z) s) x =>
    evalNatRec fuel ev u m z s x
  | .app (.app (.const (.str (.str .anonymous "List") "length") [u]) a) xs =>
    evalLen ev u a xs
  | .app (.app (.app (.app (.const (.str (.str .anonymous "List") "map") [u,v]) a) b) f) xs =>
    evalMap ev u v a b f xs
  | .app (.app (.app (.app (.app (.const (.str (.str .anonymous "List") "foldl") [u,v])
      a) b) f) z) xs => evalFold ev u v a b f z xs
  | .app (.app (.const (.str (.str .anonymous "Nat") "add") []) x) y => evalPrim ev .add x y
  | .app (.app (.const (.str (.str .anonymous "Nat") "beq") []) x) y => evalPrim ev .beq x y
  | .app (.app (.const (.str (.str .anonymous "Nat") "ble") []) x) y => evalPrim ev .ble x y
  | .app (.app (.app (.app (.const (.str (.str .anonymous "Bool") "rec") [u]) m) f) t) x =>
    evalCases ev .recBool u m x f t
  | .app (.app (.app (.app (.const (.str (.str .anonymous "Bool") "casesOn") [u]) m) x) f) t =>
    evalCases ev .casesBool u m x f t
  | .app (.app (.app (.const (.str (.str .anonymous "List") "all") [u]) a) xs) p =>
    evalAll ev u a xs p
  | .app (.app (.app (.const (.str (.str .anonymous "List") "append") [u]) a) xs) ys =>
    evalAppend ev u a xs ys
  | .app (.app (.app (.const (.str (.str .anonymous "List") "cons") [u]) a) x) xs =>
    ⟨.inl (.ctor 1 (.mkStr2 "List" "cons") [u] [a,x,xs]), .refl⟩
  | .app (.const (.str (.str .anonymous "List") "nil") [u]) a =>
    ⟨.inl (.ctor 0 (.mkStr2 "List" "nil") [u] [a]), .refl⟩
  | .app f x =>
    match ctor? env (.app f x) with
    | some v => v
    | none => evalApp ev f x
  | .const c us =>
    match ctor? env (.const c us) with
    | some v => v
    | none => evalConst ev c us
  | e => blocked env e

/-! ## Specialize a repeatedly used prefix

Decode a closed constructor spine once. The native loop has two dynamic
inputs, the lower bound and the open suffix. It does not construct an
appended list, rebuild applications for each predicate, or traverse the
suffix. The decoding proof is erased before code generation.
-/
namespace NatPrefix

def ty : KExpr := .const (.mkSimple "Nat") []

def quoteList : List Nat → KExpr
  | [] => nil .zero ty
  | x :: xs => cons .zero ty (nat x) (quoteList xs)

def predicate (lo : Nat) : KExpr := .app Prim.ble.head (nat lo)

def source (xs : List Nat) (lo : Nat) (tail : Neutral) : KExpr :=
  all .zero ty (append .zero ty (quoteList xs) tail.read) (predicate lo)

def run (lo : Nat) (tail : Neutral) : List Nat → NbeVal
  | [] => .inr (.push tail (.all .zero ty (predicate lo)))
  | x :: xs => if Nat.ble lo x then run lo tail xs else .inl (.scalar false)

theorem run_sound (env : KEnv) (lo : Nat) (tail : Neutral) (xs : List Nat) :
    CicDefEq env (source xs lo tail) (reifyNbe (run lo tail xs)) := by
  induction xs with
  | nil => exact .binary .appendNil .refl
  | cons x xs ih =>
    have h : CicDefEq env (source (x :: xs) lo tail)
        (andThen (bool (Nat.ble lo x)) (source xs lo tail)) :=
      .trans (.binary .appendCons .refl) (.trans .allCons (.binary .ble .refl))
    cases hb : Nat.ble lo x with
    | false =>
      rw [hb] at h
      rw [run, hb]
      exact .trans h .andFalse
    | true =>
      rw [hb] at h
      rw [run, hb]
      exact .trans h (.trans .andTrue ih)

/-- Independently relate the two possible machine answers to Init.List.all
for every instantiation of the open tail. The success arm specifies the exact
residual spine, including its predicate and free-variable identity. -/
theorem run_all (lo : Nat) (tail : Neutral) (xs : List Nat) :
    (run lo tail xs = .inr (.push tail (.all .zero ty (predicate lo))) ∧
      ∀ ys : List Nat, (xs ++ ys).all (Nat.ble lo) = ys.all (Nat.ble lo)) ∨
    (run lo tail xs = .inl (.scalar false) ∧
      ∀ ys : List Nat, (xs ++ ys).all (Nat.ble lo) = false) := by
  induction xs with
  | nil => exact .inl ⟨rfl, fun _ => rfl⟩
  | cons x xs ih =>
    cases h : Nat.ble lo x with
    | false => exact .inr ⟨by simp [run, h], fun ys => by simp [h]⟩
    | true => simpa only [run, h, ite_true, List.cons_append, List.all_cons, Bool.true_and] using ih

/-- A threshold has not been chosen yet. The empty list has no finite
minimum, so its prefix passes every threshold. The input index and the
certificate erase, leaving only an optional natural. -/
structure Prepared (xs : List Nat) where
  bound : Option Nat
  exactBound : bound = xs.min?

def prepareMany (xs : List Nat) : Prepared xs := ⟨xs.min?, rfl⟩

private def finish (ok : Bool) (lo : Nat) (tail : Neutral) : NbeVal :=
  if ok then .inr (.push tail (.all .zero ty (predicate lo))) else .inl (.scalar false)

theorem staged (lo : Nat) (xs : List Nat) (tail : Neutral) :
    run lo tail xs = if xs.all (Nat.ble lo) then
      .inr (.push tail (.all .zero ty (predicate lo))) else .inl (.scalar false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : Nat.ble lo x <;> simp [run, h, ih]

namespace Prepared

variable {xs ys : List Nat}

def passes (p : Prepared xs) (lo : Nat) : Bool := p.bound.all (Nat.ble lo)

theorem passes_eq (p : Prepared xs) (lo : Nat) :
    p.passes lo = xs.all (Nat.ble lo) := by
  unfold passes
  rw [p.exactBound]
  cases h : xs.min? with
  | none => simp [List.min?_eq_none_iff.mp h]
  | some m =>
    apply Bool.eq_iff_iff.mpr
    simp only [Option.all, Nat.ble_eq, List.all_eq_true]
    exact List.le_min?_iff h

/-- Standard Lean lists, independent of the evaluator or its conversion
judgment. No future tail can affect a rejecting prefix. -/
theorem answers (p : Prepared xs) (lo : Nat) (tail : List Nat) :
    (xs ++ tail).all (Nat.ble lo) = (p.passes lo && tail.all (Nat.ble lo)) := by
  rw [List.all_append, p.passes_eq]

/-- Equal summaries are necessary and sufficient for all future tests.
Even the empty tail distinguishes different bounds. -/
theorem complete (p : Prepared xs) (q : Prepared ys) :
    p.bound = q.bound ↔ ∀ lo tail, (xs ++ tail).all (Nat.ble lo) =
      (ys ++ tail).all (Nat.ble lo) := by
  constructor
  · intro eq lo tail
    rw [p.answers, q.answers, passes, passes, eq]
  · intro h
    have same (lo : Nat) : p.bound.all (Nat.ble lo) = q.bound.all (Nat.ble lo) := by
      simpa only [p.answers, q.answers, passes, List.all_nil, Bool.and_true] using h lo []
    cases hp : p.bound <;> cases hq : q.bound
    · rfl
    · rename_i b
      have le := same (b+1)
      simp [hp, hq, Option.all, Nat.ble_eq, Nat.not_succ_le_self] at le
    · rename_i a
      have le := same (a+1)
      simp [hp, hq, Option.all, Nat.ble_eq, Nat.not_succ_le_self] at le
    · rename_i a b
      have ab := same a
      have ba := same b
      simp [hp, hq, Option.all, Nat.ble_self_eq_true, Nat.ble_eq] at ab ba
      exact congrArg some (Nat.le_antisymm ab ba)

def result (p : Prepared xs) (lo : Nat) (tail : Neutral) : NbeVal :=
  finish (p.passes lo) lo tail

theorem result_eq (p : Prepared xs) (lo : Nat) (tail : Neutral) :
    p.result lo tail = run lo tail xs := by
  rw [result, p.passes_eq, staged]
  rfl

theorem sound (p : Prepared xs) (env : KEnv) (lo : Nat) (tail : Neutral) :
    CicDefEq env (source xs lo tail) (reifyNbe (p.result lo tail)) := by
  rw [p.result_eq]
  exact run_sound env lo tail xs

end Prepared

/-- Pair the reusable predicate loop input with its source expression. -/
structure Plan (e : KExpr) where
  data : List Nat
  quoted : quoteList data = e

def compile? : (e : KExpr) → Option (Plan e)
  | .app (.const (.str (.str .anonymous "List") "nil") [.zero]) (.const (.str .anonymous "Nat") []) =>
    some ⟨[], rfl⟩
  | .app (.app (.app (.const (.str (.str .anonymous "List") "cons") [.zero])
        (.const (.str .anonymous "Nat") [])) (.lit (.natVal x))) xs =>
    match compile? xs with
    | some p => some ⟨x :: p.data, by rw [quoteList, p.quoted]; rfl⟩
    | none => none
  | _ => none

def specialize? (env : KEnv) : (e : KExpr) → Option (Result env e)
  | .app (.app (.app (.const (.str (.str .anonymous "List") "all") [.zero])
      (.const (.str .anonymous "Nat") []))
      (.app (.app (.app (.const (.str (.str .anonymous "List") "append") [.zero])
        (.const (.str .anonymous "Nat") [])) xs) (.fvar n)))
      (.app (.const (.str (.str .anonymous "Nat") "ble") []) (.lit (.natVal lo))) =>
    match compile? xs with
    | none => none
    | some p =>
      some ⟨run lo (.head (.fvar n)) p.data, by
        have h := run_sound env lo (.head (.fvar n)) p.data
        unfold source at h
        rw [p.quoted] at h
        exact h⟩
  | _ => none

end NatPrefix

def evalCore (env : KEnv) : Nat → Eval env
  | 0 => blocked env
  | k+1 => step k (evalCore env k)

namespace NatPrefix

/-- Stop at the actual List.append application. In particular, seeing
HAppend.hAppend alone says nothing about the selected instance. -/
def exposeAppend (env : KEnv) : Nat → Eval env
  | 0 => blocked env
  | k+1 => fun e =>
    match e.getAppFnArgs.1 with
    | .const (.str (.str .anonymous "List") "append") _ => blocked env e
    | _ => step k (exposeAppend env k) e

structure Values (env : KEnv) (e : KExpr) where
  data : List Nat
  sound : CicDefEq env e (quoteList data)

/-- The spine can be a transparent constant. List notation can contain
OfNat projections instead of raw literals. Require a derivation for every
element that is not already a literal. -/
private def values? (ev : Eval env) : (e : KExpr) → Option (Values env e)
  | .app (.const (.str (.str .anonymous "List") "nil") [.zero]) (.const (.str .anonymous "Nat") []) =>
    some ⟨[], .refl⟩
  | .app (.app (.app (.const (.str (.str .anonymous "List") "cons") [.zero])
        (.const (.str .anonymous "Nat") [])) x) xs => do
    let v := ev x
    match h : reifyNbe v.val with
    | .lit (.natVal n) =>
      let rest ← values? ev xs
      have hx : CicDefEq env x (nat n) := v.readback h
      return ⟨n :: rest.data, .binary hx rest.sound⟩
    | _ => none
  | _ => none

private def decode? (ev : Eval env) (xs : KExpr) : Option (Values env xs) := do
  let r := ev xs
  match compile? (reifyNbe r.val) with
  | some p => return ⟨p.data, by rw [p.quoted]; exact r.sound⟩
  | none =>
    let p ← values? ev (reifyNbe r.val)
    return ⟨p.data, .trans r.sound p.sound⟩

/-- One named prefix in this comparison. Retain the quoted expression and
the minimum only. The decoded list is existential in the erased proof. -/
structure Memo (env : KEnv) where
  key : KExpr
  bound : Option Nat
  checked : ∃ ns, CicDefEq env key (quoteList ns) ∧ bound = ns.min?

private def Memo.answer (m : Memo env) (lo : Nat) (tail : Neutral) :
    Result env (all .zero ty (append .zero ty m.key tail.read) (predicate lo)) :=
  ⟨finish (m.bound.all (Nat.ble lo)) lo tail, by
    obtain ⟨ns, h, eq⟩ := m.checked
    exact .trans (.binary (.binary h .refl) .refl) ((Prepared.mk m.bound eq).sound env lo tail)⟩

private def staged? (ev : Eval env) (fuel : Nat) (list : KExpr) (lo : Nat)
    (retain : Bool) (memo : Option (Memo env)) :
    Option (Result env (all .zero ty list (predicate lo)) × Option (Memo env)) := do
  let r := exposeAppend env fuel list
  match h : reifyNbe r.val with
  | .app (.app (.app (.const (.str (.str .anonymous "List") "append") [.zero])
      (.const (.str .anonymous "Nat") [])) xs) (.fvar n) =>
    have he : CicDefEq env list (append .zero ty xs (.fvar n)) := r.readback h
    let tail := Neutral.head (.fvar n)
    if let some m := memo then
      if same : xs = m.key then
        return (.via (.binary (he.trans (.binary (same ▸ .refl) .refl)) .refl)
          (m.answer lo tail), memo)
    let p ← decode? ev xs
    -- Only name lookups can avoid a structural walk over the prefix.
    if retain && (xs matches .const ..) then
      let a := prepareMany p.data
      let m : Memo env := ⟨xs,a.bound,p.data,p.sound,a.exactBound⟩
      return (.via (.binary he .refl) (m.answer lo tail),some m)
    have hs : CicDefEq env list (append .zero ty (quoteList p.data) tail.read) :=
      .trans he (.binary p.sound .refl)
    return (⟨run lo tail p.data, .trans (.binary hs .refl) (run_sound env lo tail p.data)⟩,memo)
  | _ => none

/-- Normalize the bound on both sides, including the residual predicate
on a rigid suffix. No change to the predicate is inferred from its type. -/
private def withMemo? (env : KEnv) (fuel : Nat) (retain : Bool) (memo : Option (Memo env)) :
    (e : KExpr) → Option (Result env e × Option (Memo env))
  | .app (.app (.app (.const (.str (.str .anonymous "List") "all") [.zero])
      (.const (.str .anonymous "Nat") [])) xs)
      (.app (.const (.str (.str .anonymous "Nat") "ble") []) bound) => do
    let ev := evalCore env fuel
    let r := ev bound
    match h : reifyNbe r.val with
    | .lit (.natVal lo) =>
      have hb : CicDefEq env bound (nat lo) := r.readback h
      -- Preserve the demand when the compact prefix result is reopened.
      -- Treating the entire application as blocked loses its rigid head.
      let (q,m) ← match hx : xs with
        | .fvar n => some (⟨.inr (.push (.head (.fvar n)) (.all .zero ty (predicate lo))),
            by rw [hx]; exact .refl⟩,memo)
        | _ => staged? ev fuel xs lo retain memo
      return (.via (.binary .refl (.app .refl hb)) q,m)
    | _ => none
  | _ => none

def elaborated? (env : KEnv) (fuel : Nat) (e : KExpr) : Option (Result env e) :=
  (withMemo? env fuel false none e).map Prod.fst

end NatPrefix

/-- The pair worker threads a single preparation along one spine. The
one-shot evaluator retains nothing and uses the short-circuit loop. -/
@[inline] def evalWithMemo (env : KEnv) (fuel : Nat) (retain : Bool)
    (memo : Option (NatPrefix.Memo env)) (e : KExpr) :
    Result env e × Option (NatPrefix.Memo env) :=
  if fuel == 0 then (blocked env e, memo) else
  match NatPrefix.specialize? env e with
  | some r => (r,memo)
  | none =>
    match NatPrefix.withMemo? env fuel retain memo e with
    | some r => r
    | none => (evalCore env fuel e,memo)

/-- Try staging once per query. Retrying a failed decode on every recursive
tail would scan a prefix with one non-literal at its end quadratically. -/
def eval (env : KEnv) (fuel : Nat) (e : KExpr) : Result env e :=
  (evalWithMemo env fuel false none e).1

end OpenNbe

def openNbe (env : KEnv) (fuel : Nat) (e : KExpr) : NbeVal :=
  (OpenNbe.eval env fuel e).val

theorem openNbe_defEq_sound (env : KEnv) (fuel : Nat) (e : KExpr) :
    CicDefEq env e (reifyNbe (openNbe env fuel e)) :=
  (OpenNbe.eval env fuel e).sound

/-- One structural comparison. False means the caller should fall back. -/
def openNbeEq (env : KEnv) (fuel : Nat) (x y : KExpr) : Bool :=
  decide (reifyNbe (openNbe env fuel x) = reifyNbe (openNbe env fuel y))

theorem openNbeEq_sound (env : KEnv) (fuel : Nat) (x y : KExpr)
    (h : openNbeEq env fuel x y = true) : CicDefEq env x y := by
  have hx := openNbe_defEq_sound env fuel x
  rw [of_decide_eq_true h] at hx
  exact .trans hx (.symm (openNbe_defEq_sound env fuel y))

/-- The worker can only produce a witness for a positive comparison.
The proof erases during native compilation. A miss is inconclusive. -/
def OpenNbe.checkDefEq (env : KEnv) (fuel : Nat) (x y : KExpr) :
    Option (PLift (CicDefEq env x y)) :=
  if h : openNbeEq env fuel x y then some ⟨openNbeEq_sound env fuel x y h⟩ else none

end Sinter.Jit
