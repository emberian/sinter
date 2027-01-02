-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenNbe

/-!
# Open list observations without intermediate lists

A known segment exposes its cell count and the first unobserved suffix.
Map discards the payload of every known cell. On an unknown suffix the
mapping function is still part of the term. Similarly, an append can
start observing its right input only after reaching nil on the left.

Counted successors are a proof representation. The decision worker
compares counts and remainders without constructing successor syntax.
-/
set_option autoImplicit false
namespace Sinter.Jit.OpenNbe.Spine
open Frontend Term

inductive Segment (env : KEnv) (u : KLevel) : KExpr → Nat → Option KExpr → Prop where
  | stop (xs) : Segment env u xs 0 (some xs)
  | empty {a} : Segment env u (nil u a) 0 none
  | cell {a x xs n r} : Segment env u xs n r → Segment env u (cons u a x xs) (n+1) r
  | via {xs ys n r} : CicDefEq env xs ys → Segment env u ys n r → Segment env u xs n r

variable {env : KEnv} {u : KLevel} {xs ys : KExpr} {n m : Nat} {r t : Option KExpr}

/-- Peel another segment when constructor syntax reaches a fresh alias
    or producer. The exact unobserved term is the next input. -/
theorem Segment.more (s : Segment env u xs n r) {zs : KExpr} (eq : r = some zs)
    (q : Segment env u zs m t) : Segment env u xs (n+m) t := by
  induction s with
  | stop =>
    cases eq
    rw [Nat.zero_add]
    exact q
  | empty => contradiction
  | cell _ ih =>
    rw [Nat.succ_add]
    exact .cell (ih eq)
  | via h _ ih => exact .via h (ih eq)

theorem Segment.map (s : Segment env u xs n r) (v : KLevel) (a b f : KExpr) :
    Segment env v (listMap u v a b f xs) n (r.map (listMap u v a b f)) := by
  induction s with
  | stop => exact .stop _
  | empty => exact .via .mapNil .empty
  | cell _ ih => exact .via .mapCons (.cell ih)
  | via h _ ih => exact .via (.app .refl h) ih

theorem Segment.join (s : Segment env u xs n r) (right : Segment env u ys m t) (a : KExpr) :
    Segment env u (append u a xs ys) (n + if r.isNone then m else 0)
      (r.elim t (fun zs => some (append u a zs ys))) := by
  induction s with
  | stop => exact .stop _
  | empty => simpa using (Segment.via (.appendNil (a := a)) right)
  | cell _ ih =>
    rw [Nat.succ_add]
    exact .via .appendCons (.cell ih)
  | via h _ ih => exact .via (.binary h .refl) ih

private def tower (x : KExpr) : Nat → KExpr
  | 0 => x
  | n+1 => succ (tower x n)

/-- A closed observation is a numeral. An open one remains n successors
    of the exact neutral expression, with no appeal to arithmetic laws. -/
def render (n : Nat) (rest : Option KExpr) : KExpr :=
  rest.elim (nat n) (fun x => tower x n)

theorem Segment.length (s : Segment env u xs n r) (a : KExpr) :
    CicDefEq env (listLen u a xs) (render n (r.map (listLen u a))) := by
  induction s with
  | stop => exact .refl
  | empty => exact .lenNil
  | cell _ ih =>
    refine .trans .lenCons (.trans (.app .refl ih) ?_)
    cases ‹Option KExpr› <;> first | exact .refl | exact .succLit
  | via h _ ih => exact .trans (.app .refl h) ih

structure View (env : KEnv) (u : KLevel) (xs : KExpr) where
  count : Nat
  rest : Option KExpr
  sound : Segment env u xs count rest

private def hold (env : KEnv) (u : KLevel) (xs : KExpr) : View env u xs :=
  ⟨0, some xs, .stop _⟩

-- Tail recursion keeps only the current constructor and count at run
-- time. The relation with the original term is proof-only.
private def peel {env : KEnv} {u : KLevel} {xs : KExpr} :
    (zs : KExpr) → (i : Nat) → Segment env u xs i (some zs) → View env u xs
  | .app (.const (.str (.str .anonymous "List") "nil") [v]) _, i, p =>
    if h : u = v then ⟨i,none,by subst v; exact p.more rfl .empty⟩ else ⟨i,_,p⟩
  | .app (.app (.app (.const (.str (.str .anonymous "List") "cons") [v]) _) _) tail, i, p =>
    if h : u = v then
      peel tail (i+1) (by subst v; exact p.more rfl (.cell (.stop tail)))
    else ⟨i,_,p⟩
  | _, i, p => ⟨i,_,p⟩

/-- Budget for exposure of producers. A maximal syntactic constructor
    run costs one visit, as before. Constructor payloads remain untouched.
    This bounds visits, not the size of any term or its reduction cost. -/
structure Visit (env : KEnv) (u : KLevel) (xs : KExpr) (budget : Nat)
    extends View env u xs where
  left : Nat
  bound : left ≤ budget

def Visit.spent (p : Visit env u xs n) := n - p.left

/-- Only the remainder of the first traversal may fund the second. -/
def Visit.join {v : KLevel} (p : Visit env u xs n) (q : Visit env u ys p.left)
    (a : KExpr) (h : u = v) : Visit env u (append v a xs ys) (n+1) :=
  ⟨⟨p.count + if p.rest.isNone then q.count else 0,
     p.rest.elim q.rest (fun zs => some (append u a zs ys)),
     by subst v; exact p.sound.join q.sound a⟩,
   q.left,Nat.le_succ_of_le (Nat.le_trans q.bound p.bound)⟩

theorem Visit.join_spent {v : KLevel} (p : Visit env u xs n) (q : Visit env u ys p.left)
    (a : KExpr) (h : u = v) :
    (p.join q a h).spent = 1 + p.spent + q.spent ∧ 1 + p.spent + q.spent ≤ n+1 := by
  have := p.bound
  have := q.bound
  dsimp only [spent, join]
  omega

/-- Charge one visit to expose a node. At append the second branch may
    use only what the first returned, and only when the first reached nil. -/
def visit (env : KEnv) (u : KLevel) : (n : Nat) → (xs : KExpr) → Visit env u xs n
  | 0, e => ⟨hold env u e,0,.refl⟩
  | k+1, .const c us =>
    match body? env c us with
    | none => ⟨hold env u _,k,Nat.le_succ k⟩
    | some b =>
      let q := visit env u k b.value
      ⟨⟨q.count,q.rest,.via b.sound q.sound⟩,q.left,Nat.le_succ_of_le q.bound⟩
  | k+1, (.app (.app (.app (.app
      (.const (.str (.str .anonymous "List") "map") [w,v]) a) b) f) zs) =>
    if h : u = v then
      let q := visit env w k zs
      ⟨⟨q.count, q.rest.map (listMap w v a b f),by subst v; exact q.sound.map u a b f⟩,
       q.left,Nat.le_succ_of_le q.bound⟩
    else ⟨hold env u _,k,Nat.le_succ k⟩
  | k+1, (.app (.app (.app (.const (.str (.str .anonymous "List") "append") [v]) a) l) r) =>
    if h : u = v then
      let p := visit env u k l
      let q := if p.rest.isNone then visit env u p.left r else
        (⟨hold env u r,p.left,.refl⟩ : Visit env u r p.left)
      p.join q a h
    else ⟨hold env u _,k,Nat.le_succ k⟩
  | k+1, e =>
    match e.getAppFnArgs.1 with
    | .const (.str (.str .anonymous "HAppend") "hAppend") _ =>
      -- This inner depth bound is independent of the number of visits.
      -- A custom HAppend instance need not expose a List.append.
      let r := NatPrefix.exposeAppend env (min k 32) e
      match (reifyNbe r.val).getAppFnArgs.1 with
      | .const (.str (.str .anonymous "List") "append") _ =>
        let q := visit env u k (reifyNbe r.val)
        ⟨⟨q.count,q.rest,.via r.sound q.sound⟩,q.left,Nat.le_succ_of_le q.bound⟩
      | _ => ⟨hold env u e,k,Nat.le_succ k⟩
    | _ =>
      let p := peel (env := env) (u := u) e 0 (.stop e)
      match h : p.rest with
      | some zs =>
        if p.count == 0 then ⟨p,k,Nat.le_succ k⟩ else
        let q := visit env u k zs
        ⟨⟨p.count+q.count,q.rest,p.sound.more h q.sound⟩,q.left,Nat.le_succ_of_le q.bound⟩
      | none => ⟨p,k,Nat.le_succ k⟩
termination_by k _ => k
decreasing_by all_goals first | omega | exact Nat.lt_succ_of_le (Visit.bound _)

def inspect (env : KEnv) (u : KLevel) (n : Nat) (xs : KExpr) : View env u xs :=
  (visit env u n xs).toView

/-- The count and its residual are the entire conversion key. At an
    open tail the residual includes the complete observer, including
    element type and universe. -/
structure Count (env : KEnv) (e : KExpr) where
  cells : Nat
  remainder : Option KExpr
  sound : CicDefEq env e (render cells remainder)

def length (p : View env u xs) (a : KExpr) : Count env (listLen u a xs) :=
  ⟨p.count,p.rest.map (listLen u a),p.sound.length a⟩

/-- A second observer can consume the same segment. The step rule must
    hold for every possible element and every accumulator. An unknown
    suffix still performs the original fold, starting at the new seed. -/
def afterFold (v u : KLevel) (a b f : KExpr) (seed : Nat) (rest : Option KExpr) : KExpr :=
  rest.elim (nat seed) (listFold v u a b f (nat seed))

theorem Segment.fold (s : Segment env u xs n r) (v : KLevel) (a b f : KExpr)
    (step : ∀ i x, CicDefEq env (.app (.app f (nat i)) x) (nat (i+1))) (seed : Nat) :
    CicDefEq env (listFold v u a b f (nat seed) xs)
      (afterFold v u a b f (seed+n) r) := by
  induction s generalizing seed with
  | stop => exact .refl
  | empty => exact .foldNil
  | cell _ ih =>
    refine .trans .foldCons (.trans (.binary (step seed _) .refl) ?_)
    rw [← Nat.add_assoc, Nat.add_right_comm]
    exact ih (seed+1)
  | via h _ ih => exact .trans (.app .refl h) (ih seed)

private theorem increment (p q : KName) (a b : KExpr) (i : Nat) (x : KExpr) :
    CicDefEq env (.app (.app (.lam p a (.lam q b (succ (.bvar 1)))) (nat i)) x)
      (nat (i+1)) :=
  .trans (.app .beta .refl) (.trans .beta .succLit)

def fold (p : View env u xs) (v : KLevel) (a b f : KExpr)
    (step : ∀ i x, CicDefEq env (.app (.app f (nat i)) x) (nat (i+1))) (seed : Nat) :
    Count env (listFold v u a b f (nat seed) xs) :=
  let h := p.sound.fold v a b f step seed
  match eq : p.rest with
  | none => ⟨seed+p.count,none,by rw [eq] at h; exact h⟩
  | some tail =>
    ⟨0,some (listFold v u a b f (nat (seed+p.count)) tail),by rw [eq] at h; exact h⟩

private def count? (env : KEnv) (fuel : Nat) : (e : KExpr) → Option (Count env e)
  | .app (.app (.const (.str (.str .anonymous "List") "length") [u]) a) xs =>
    some (length (inspect env u fuel xs) a)
  | .app (.app (.app (.app (.app (.const (.str (.str .anonymous "List") "foldl") [v,u]) a) b)
      (.lam p s (.lam q t (.app (.const (.str (.str .anonymous "Nat") "succ") []) (.bvar 1)))))
      (.lit (.natVal z))) xs =>
    some (fold (inspect env u fuel xs) v a b _ (increment p q s t) z)
  | .lit (.natVal k) => some ⟨k,none,.refl⟩
  | _ => none

/-- A differing pair of summaries is inconclusive. In particular the
    unknown suffix can contribute any number of further constructors. -/
def prove? (env : KEnv) (fuel : Nat) (x y : KExpr) : Option (PLift (CicDefEq env x y)) := do
  guard (fuel != 0)
  if x matches .lit .. then
    guard (y matches .app ..)
  let a ← count? env fuel x
  let b ← count? env fuel y
  if h : a.cells = b.cells then
    if r : a.remainder = b.remainder then
      return ⟨.trans a.sound (by rw [h,r]; exact .symm b.sound)⟩
  none

end Sinter.Jit.OpenNbe.Spine
