/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.TypedCore

/-!
The file decoder memoizes expression nodes by checked address. A reference
in a proof can also occur in a later computational argument at the *same*
address. Keep a small dependency DAG alongside the expression and mark a
node visited only when a live edge actually reaches it.
-/
set_option autoImplicit false
namespace Sinter.Frontend.ConePrune

/-- A slot waits for its callee. A named domain may then have to wait for
the declaration of the predicate itself, possibly in another library file. -/
inductive Gate where
  | live
  | erased
  | cold (target : KName)
  | slot (callee : KName) (index : Nat)
  | predicate (head : KName) (arity : Nat)
  deriving Inhabited, Repr, BEq

/-- Only drop propositions and proofs here. Keep Type arguments for the
representation, projection and specialization queries in the eraser. -/
def domain (ty : KExpr) : Gate :=
  if codomainIsAlwaysSortZero ty || isPropProofType {} ty then .erased else
  match (stripForalls ty).getAppFnArgs with
  | (.const n _,args) => .predicate n args.length
  | _ => .live

structure Header where
  mask : Array Gate := #[]
  predicateArity : Option Nat := none
  proof : Bool := false
  cold : Bool := false
  deriving Inhabited

def header (ty : KExpr) (ctor := false) (predicate := false) : Header :=
  let ds := binderTypes ty
  let mask := if ctor then
      (ds.zip (ctorErasureMask {} [] ty)).map fun (d,z) =>
        if z && !isTypeOrMotiveFormer d then Gate.erased else domain d
    else ds.map domain
  { mask := mask.toArray
    predicateArity := if predicate && codomainIsAlwaysSortZero ty then some ds.length else none }

def Header.argument (h : Header) (i : Nat) : Gate :=
  if h.proof then .erased else h.mask[i]?.getD .live

/-- Both operands can be shared. The gate applies only to the right child.
A let also has a body, live regardless of the binding's relevance. -/
inductive Plan where
  | nil
  | ref (n : KName)
  | fork (key : UInt64) (left : Plan) (gate : Gate) (right body : Plan)
  deriving Inhabited

def fork (key : UInt64) (left right : Plan) (gate := Gate.live) (body := Plan.nil) : Plan :=
  match left, right, body with
  | .nil, .nil, _ => body
  | _, .nil, .nil => left
  | .nil, _, .nil => if gate == .live then right else .fork key left gate right body
  | _, _, _ => .fork key left gate right body

/-- Cache the head and the next slot so a long spine takes linear time. -/
structure Expr where
  term : KExpr
  deps : Plan := .nil
  head : Option (KName × Nat) := none
  deriving Inhabited

def atom (t : KExpr) : Expr :=
  match t with
  | .const n _ => ⟨t,.ref n,some (n,0)⟩
  | _ => {term := t}

def app (p : UInt64) (f a : Expr) : Expr :=
  let t := KExpr.app f.term a.term
  match f.head with
  | none => ⟨t,fork p f.deps a.deps,none⟩
  | some (n,i) => ⟨t,fork p f.deps a.deps (.slot n i),some (n,i+1)⟩

def binder (p : UInt64) (mk : KExpr → KExpr → KExpr) (t b : Expr) : Expr :=
  {term := mk t.term b.term, deps := fork p t.deps b.deps}

def binding (p : UInt64) (n : KName) (t v b : Expr) : Expr :=
  {term := .letE n t.term v.term b.term, deps := fork p t.deps v.deps (domain t.term) b.deps}

def projection (p : UInt64) (n : KName) (i : Nat) (e : Expr) : Expr :=
  {term := .proj n i e.term, deps := fork p (.ref n) e.deps}

/-- Unknown, ambiguous and over-applied slots are conservatively live.
The file number scopes addresses, including across private companions. -/
structure Walk where
  headers : Std.HashMap KName Header := {}
  waiting : Std.HashMap KName (List (Nat × Gate × Plan)) := {}
  visited : Std.HashMap (Nat × UInt64) Unit := {}
  refs : List KName := []
  fastPanic : Bool := false
  -- A delayed use belongs to the caller, even if a different file
  -- supplied the header that just allowed the walk to continue.
  owner : Option Nat := none
  resumed : List (Nat × KName) := []

private def decideGate (w : Walk) (g : Gate) : Gate :=
  let g := match g with
    | .slot n i => match w.headers[n]? with
      | some h => h.argument i
      | none => g
    | _ => g
  let g := match g with
    | .cold (.str .anonymous "panic") =>
      match w.headers[KName.mkSimple "panic"]? with
      | none => g
      | some h => if h.cold then .cold (.mkSimple "panicCore") else .live
    | _ => g
  match g with
  | .cold (.str .anonymous "panicCore") =>
    match w.headers[KName.mkSimple "panicCore"]? with
    | none => g
    | some h => if h.cold then .erased else .live
  | .predicate n ar => match w.headers[n]? with
    | some h => if h.predicateArity == some ar then .erased else .live
    | none => g
  | _ => g

/-- The first use of a gate always has a corresponding live reference
to the callee or domain head. A missing declaration opens the gate. -/
def visit (mayLoad : KName → Bool) (file : Nat) : Plan → Gate → Walk → Walk
  | .nil, _, w => w
  | plan, gate, w => Id.run do
    match decideGate w gate with
    | .erased => return w
    | .slot n _ | .predicate n _ | .cold n =>
      let waiting := w.waiting.getD n []
      if !waiting.isEmpty || mayLoad n then
        let more := (file,gate,plan) :: waiting
        return {w with waiting := w.waiting.insert n more}
    | .live => pure ()
    match plan with
    | .nil => return w
    | .ref n =>
      if w.owner.any (· != file) then return {w with resumed := (file,n)::w.resumed}
      return {w with refs := n :: w.refs}
    | .fork key l g r b =>
      if w.visited.contains (file,key) then return w
      let w := {w with visited := w.visited.insert (file,key) ()}
      let w := visit mayLoad file l .live w
      let w := visit mayLoad file r g w
      return visit mayLoad file b .live w

def register (mayLoad : KName → Bool) (w : Walk) (n : KName) (h : Header) : Walk :=
  let tasks := w.waiting.getD n []
  let w := {w with headers := w.headers.insert n h, waiting := w.waiting.erase n}
  tasks.foldl (fun w (file,g,p) => visit mayLoad file p g w) w

/-- Audit traversal ignores every gate and uses its own visited table.
It must see nodes previously reached in a computational context too. -/
def audit (file : Nat) : Plan → Walk → Walk
  | .nil, w => w
  | .ref n, w => {w with refs := n :: w.refs}
  | .fork key l _ r b, w =>
    if w.visited.contains (file,key) then w else
    let w := {w with visited := w.visited.insert (file,key) ()}
    audit file b (audit file r (audit file l w))

end Sinter.Frontend.ConePrune

namespace Sinter.Frontend.ColdPanic

/-- Match the complete universe-polymorphic Init telescope, including the
result index. A local name ending in "panic" or a partial call is insufficient. -/
def arity? (n : KName) : Option Nat :=
  match n with
  | .str .anonymous "panicCore" | .str .anonymous "panic" => some 3
  | .str .anonymous "panicWithPos" => some 6
  | .str .anonymous "panicWithPosWithDecl" => some 7
  | _ => none

def signature (n : KName) (ps : List KName) (ty : KExpr) : Bool := Id.run do
  let some ar := arity? n | return false
  let [u] := ps | return false
  let str := KExpr.const (.mkSimple "String") []
  let nat := KExpr.const (.mkSimple "Nat") []
  let tail := if ar == 3 then [str] else List.replicate (ar-5) str ++ [nat,nat,str]
  return binderTypes ty == .sort (.param u) ::
    .app (.const (.mkSimple "Inhabited") [.param u]) (.bvar 0) :: tail &&
    stripForalls ty == .bvar (ar-1)

private def peel : Nat → KExpr → Option KExpr
  | 0, e => some e
  | i+1, .lam _ _ b => peel i b
  | _, _ => none

/-- The ordinary native backend uses the Lean body of panicCore, which
returns the supplied default. Only the exact Init forwarding wrapper may
lose its formatting call. Kernel expressions and proof audits stay intact. -/
def unformatted? (n : KName) (ps : List KName) (ty val : KExpr) : Option KExpr := do
  let some ar := arity? n | none
  guard (ar > 3 && signature n ps ty)
  let [u] := ps | none
  let body ← peel ar val
  let fn := KExpr.const (.mkSimple "panic") [.param u]
  let fmt := if ar == 6 then "mkPanicMessage" else "mkPanicMessageWithDecl"
  let args := ((List.range (ar-2)).reverse.map KExpr.bvar)
  let call := KExpr.mkApps fn [.bvar (ar-1),.bvar (ar-2)]
  guard (body == .app call (KExpr.mkApps (.const (.mkSimple fmt) []) args))
  return .app call (.bvar 0)

def trap (x : Nat) : Sinter.Perceus.AnfExp :=
  .letVal x (.atom (.scalar 0)) (.cases x [] none)


def recognized (n : KName) (ps : List KName) (ty val : KExpr) : Bool := Id.run do
  if !signature n ps ty then return false
  if n == .mkSimple "panic" || n == .mkSimple "panicCore" then
    let [u] := ps | return false
    let some body := peel 3 val | return false
    if n == .mkSimple "panicCore" then
      return body == KExpr.mkApps (.const (.mkStr2 "Inhabited" "default") [.param u]) [.bvar 2,.bvar 1] ||
        body == .proj (.mkSimple "Inhabited") 0 (.bvar 1)
    return body == KExpr.mkApps (.const (.mkSimple "panicCore") [.param u]) [.bvar 2,.bvar 1,.bvar 0]
  return (unformatted? n ps ty val).isSome

/-- Refuse the shortcut if an input shadows the Init implementation. -/
def available (env : CompileEnv) (n : KName) (redirected : KName → Bool := fun _ => false) : Bool := Id.run do
  let some ar := arity? n | return false
  if redirected n || redirected (.mkSimple "panicCore") then return false
  let some (.defn _ ps ty v ext) := env.findDecl? (.mkSimple "panicCore") | return false
  unless ext == some "lean_panic_fn_borrowed" && recognized (.mkSimple "panicCore") ps ty v do
    return false
  if n == .mkSimple "panicCore" then return true
  if redirected (.mkSimple "panic") then return false
  let some (.defn _ ps ty v none) := env.findDecl? (.mkSimple "panic") | return false
  unless recognized (.mkSimple "panic") ps ty v do return false
  if ar == 3 then return true
  let some (.defn _ ps ty v none) := env.findDecl? n | return false
  return recognized n ps ty v

end Sinter.Frontend.ColdPanic
