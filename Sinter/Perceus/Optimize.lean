/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Scalar
import Sinter.Perceus.Inline

/-!
Pre-RC call-pattern specialization. Symbolic execution records a strict trace of
the remaining computations. Both versions must produce the same trace, including
the operands of every recursive edge. No executable comparison of test results
is used to accept a rewrite.
-/

set_option autoImplicit false
namespace Sinter.Perceus.Specialize

inductive Sym where
  | ref (i : Nat)
  | lit (n : UInt64)
  | box (tag : UInt16) (fields : List Sym)
  | pap (fn arity : Nat) (caps : List Sym)
  deriving Repr, Inhabited

mutual
private def symEq (x y : Sym) : Decidable (x = y) := by
  cases x <;> cases y <;> try (apply isFalse; intro h; solve | cases h)
  · rename_i i j
    exact decidable_of_iff (i = j) ⟨congrArg Sym.ref, Sym.ref.inj⟩
  · rename_i i j
    exact decidable_of_iff (i = j) ⟨congrArg Sym.lit, Sym.lit.inj⟩
  · rename_i t xs u ys
    letI := symsEq xs ys
    exact decidable_of_iff (t = u ∧ xs = ys) (by simp)
  · rename_i f n xs g m ys
    letI := symsEq xs ys
    exact decidable_of_iff (f = g ∧ n = m ∧ xs = ys) (by simp)

private def symsEq (xs ys : List Sym) : Decidable (xs = ys) := by
  cases xs <;> cases ys <;> try (apply isFalse; intro h; solve | cases h)
  · exact isTrue rfl
  · rename_i x xs y ys
    letI := symEq x y
    letI := symsEq xs ys
    exact decidable_of_iff (x = y ∧ xs = ys) (by simp)
end
instance : DecidableEq Sym := symEq

abbrev Store := Nat → PureVal

mutual
def Sym.val (ρ : Store) : Sym → PureVal
  | .ref i => ρ i
  | .lit n => .scalar n
  | .box t fs => .ctor t (symVals ρ fs)
  | .pap f a cs => .pap f a (symVals ρ cs)

def symVals (ρ : Store) : List Sym → List PureVal
  | [] => []
  | x :: xs => x.val ρ :: symVals ρ xs
end

private theorem symVals_map (ρ : Store) (xs : List Sym) :
    symVals ρ xs = xs.map (Sym.val ρ) := by
  induction xs <;> simp_all [symVals]

mutual
def Sym.subst (xs : List Sym) : Sym → Sym
  | .ref i => xs[i]?.getD (.lit 0)
  | .lit n => .lit n
  | .box t fs => .box t (symSubsts xs fs)
  | .pap f a cs => .pap f a (symSubsts xs cs)

def symSubsts (xs : List Sym) : List Sym → List Sym
  | [] => []
  | x :: ys => x.subst xs :: symSubsts xs ys
end

private theorem symSubsts_map (vs xs : List Sym) :
    symSubsts vs xs = xs.map (Sym.subst vs) := by
  induction xs <;> simp_all [symSubsts]

structure Key where
  fn : Nat
  pattern : List Sym
  arity : Nat
  deriving DecidableEq, Repr, Inhabited

mutual
inductive Trace where
  | ret (v : Sym)
  | prim (op : AnfPrimOp) (a b : Sym) (next : Trace)
  | call (key : Key) (args : List Sym) (next : Trace)
  | branch (c : Sym) (yes no : Trace)
  | casesRef (scrutSlot : Nat) (arms : TraceArms)
  | numeric (op : NumOp) (args : List Sym) (next : Trace)
  deriving DecidableEq, Repr, Inhabited

/-- Ordered alternatives with an optional default at the end. Keep field
    counts but abstract over the source and worker's choice of binder names. -/
inductive TraceArms where
  | miss
  | otherwise (body : Trace)
  | arm (tag : UInt16) (scalar : Bool) (arity : Nat) (body : Trace) (rest : TraceArms)
  deriving DecidableEq, Repr, Inhabited
end

def inputs (arity : Nat) := (List.range arity).map Sym.ref
def plain (fn arity : Nat) : Key := ⟨fn, inputs arity, arity⟩

def store (xs : List PureVal) : Store := fun i => xs[i]?.getD (.scalar 0)
def put (ρ : Store) (n : Nat) (v : PureVal) : Store := fun i => if i = n then v else ρ i

abbrev Env := List (AnfVar × Sym)
def Env.val (ρ : Store) (s : Env) : PureEnv := s.map fun p => (p.1, p.2.val ρ)
def bind (s : Env) (ps : List Nat) (xs : List Sym) : Env :=
  (ps.zip xs).foldl (fun e p => p :: e) s

def atom (s : Env) : AnfAtom → Option Sym
  | .scalar n => some (.lit n)
  | .var i => (s.find? (fun p => p.1 == i)).map Prod.snd

def atoms (s : Env) : List AnfAtom → Option (List Sym)
  | [] => some []
  | a :: as => do return (← atom s a) :: (← atoms s as)

inductive Action where
  | pure (v : Sym)
  | prim (op : AnfPrimOp) (a b : Sym)
  | call (cost fn : Nat) (args : List Sym)
  | numeric (op : NumOp) (args : List Sym)

def Action.cost : Action → Nat
  | .call cost _ _ => cost
  | _ => 0

/-- Avoid moving a high-bit literal through an ABI truncation point. -/
def foldPrim (op : AnfPrimOp) : Sym → Sym → Action
  | .lit a, .lit b =>
    if a < 0x8000000000000000 && b < 0x8000000000000000 then
      .pure (.lit (evalAnfPrim op a b))
    else .prim op (.lit a) (.lit b)
  | a, b => .prim op a b

/-- A pair of literal operands can disappear only when the exact numeric
    evaluator returns an immediate. A carry keeps the original runtime call. -/
def foldNumeric (op : NumOp) (xs : List Sym) : Action :=
  match xs with
  | [.lit a, .lit b] =>
    if a < 2^62 && b < 2^62 then
      match (RuntimeOp.numeric op).evalPure (some [.scalar a, .scalar b]) with
      | some (.scalar z) => if z < 2^62 then .pure (.lit z) else .numeric op xs
      | _ => .numeric op xs
    else .numeric op xs
  | _ => .numeric op xs

/-- Accept only exact saturation, including the declaration's actual arity. -/
def action (ds : List AnfFunDecl) (s : Env) : AnfRhs → Option Action
  | .runtimeCall kind xs => do
    let .numeric op := kind | none
    return foldNumeric op (← atoms s xs)
  | .atom a => (atom s a).map .pure
  | .prim op a b => do return foldPrim op (← atom s a) (← atom s b)
  | .ctorBox t xs => do return .pure (.box t (← atoms s xs))
  | .mkPap f ar xs => do return .pure (.pap f ar (← atoms s xs))
  | .projField i j => do
    let .box _ fields ← atom s (.var i) | none
    return .pure (← fields[j]?)
  | .directCall f xs => do return .call 1 f (← atoms s xs)
  | .applyN a xs => do
    let .pap f ar cs ← atom s a | none
    let vs := cs ++ (← atoms s xs)
    let d ← ds[f]?
    if vs.length == ar && d.params.length == ar then return .call 2 f vs
    else none
  | _ => none

/-- Statically known scrutinees visit only the first matching arm or the
    default. A dynamic scrutinee goes through `driveArms` instead. -/
private def selectStatic (s : Env) (v : Sym) (d : Option AnfExp) : List AnfAlt → Option (Env × AnfExp)
  | [] => d.map (s, ·)
  | .mk tag sc ps e :: rest =>
    match sc, v with
    | true, .lit u =>
      if u == tag.toUInt64 && ps.isEmpty then some (s,e) else selectStatic s v d rest
    | false, .box t xs =>
      if t == tag && ps.length == xs.length then some (bind s ps xs, e)
      else selectStatic s v d rest
    | _, _ => selectStatic s v d rest

def knownArm (s : Env) (t : UInt16) (xs : List Sym) : List AnfAlt → Option (Env × AnfExp) :=
  selectStatic s (.box t xs) none

/-- Derive a bounded static spine and the actual arguments for its holes.
    Flattening is untrusted. The replay checks the reconstruction equation. -/
def splitArgs : Nat → Nat → List Sym → List Sym × List Sym
  | 0, n, xs => ((List.range xs.length).map (fun i => .ref (n+i)), xs)
  | k+1, n, xs =>
    let (rev, args) := xs.foldl (init := (([] : List Sym), ([] : List Sym))) fun (ps, vs) x =>
      let i := n + vs.length
      match x with
      | .box t fs =>
        let (p, v) := splitArgs k i fs
        (.box t p :: ps, vs ++ v)
      | .pap f ar cs =>
        let (p, v) := splitArgs k i cs
        (.pap f ar p :: ps, vs ++ v)
      | _ => (.ref i :: ps, vs ++ [x])
    (rev.reverse, args)

structure Config where
  ds : List AnfFunDecl
  /-- Source uses original indices. Target uses the worker table. -/
  workers : Option (List Key) := none
  allowed : Key → Bool := fun _ => true
  depth : Nat := 3
  inlineDepth : Nat := 4

def Config.index (c : Config) (w : Key) : Nat :=
  match c.workers with
  | none => w.fn
  | some ws => ws.idxOf w

def Config.formals (c : Config) (w : Key) : List Sym :=
  match c.workers with
  | none => w.pattern
  | some _ => inputs w.arity

def propose (c : Config) (f : Nat) (xs : List Sym) : Option (Key × List Sym) :=
  match c.workers with
    | none =>
      let (ps, vs) := splitArgs c.depth 0 xs
      some (Key.mk f ps vs.length, vs)
    | some ws => ws[f]?.map (·, xs)

def edge (c : Config) (f : Nat) (xs : List Sym) : Option (Key × List Sym) := do
  let (w, vs) ← propose c f xs
  if c.allowed w && c.index w == f && vs.length == w.arity &&
     (c.formals w).map (Sym.subst vs) == xs then return (w, vs)
  else none

private def short : Nat → AnfExp → Bool
  -- CIC delta wrappers forward to a closed declaration. Expose the
  -- returned PAP to the caller under the same depth and cycle checks.
  | _, .ret _ | _, .tailCall _ [] => true
  | k+1, .letVal _ _ b => short k b
  | _, _ => false

def inlineCall (c : Config) (path : List Nat) (f : Nat) (d : AnfFunDecl) (xs : List Sym) : Bool :=
  d.layout.isEmpty && c.workers.isNone && path.length ≤ c.inlineDepth && !path.contains f &&
    (short 6 d.body || (short 18 d.body && xs.any fun
      | .box .. | .pap .. => true
      | _ => false))

mutual
def inScope (n : Nat) : Sym → Bool
  | .ref i => i < n
  | .lit _ => true
  | .box _ fs | .pap _ _ fs => inScopeArgs n fs

def inScopeArgs (n : Nat) : List Sym → Bool
  | [] => true
  | x :: xs => inScope n x && inScopeArgs n xs
end

abbrev K := Nat → Sym → Option Trace

def emitAction (c : Config) (recur : List Nat → Env → AnfExp → Nat → K → Option Trace)
    (path : List Nat) (n : Nat) (k : K) : Action → Option Trace
  | .numeric op xs => (k (n+1) (.ref n)).map (.numeric op xs)
  | .pure v => k n v
  | .prim op a b => (k (n+1) (.ref n)).map (.prim op a b)
  | .call _ f xs => do
    let d ← c.ds[f]?
    if d.params.length != xs.length then none else
    if inlineCall c path f d xs && inScopeArgs n xs then
      recur (f :: path) (bind [] (d.params.map Prod.fst) xs) d.body n k
    else
      let (w, vs) ← edge c f xs
      return .call w vs (← k (n+1) (.ref n))

private def bindFields : Env → Nat → List Nat → Env
  | s, _, [] => s
  | s, n, x :: xs => bindFields ((x,.ref n)::s) (n+1) xs

private def driveArms (visit : Env → AnfExp → Nat → Option Trace) (s : Env) (n : Nat)
    (d : Option AnfExp) : List AnfAlt → Option TraceArms
  | [] => match d with
    | none => some .miss
    | some e => (visit s e n).map .otherwise
  | .mk tag sc ps e :: rest => do
    let body ← visit (bindFields s n ps) e (n + ps.length)
    return .arm tag sc ps.length body (← driveArms visit s n d rest)

def drive (c : Config) : Nat → List Nat → Env → AnfExp → Nat → K → Option Trace
  | 0, _, _, _, _, _ => none
  | b+1, path, s, e, n, k =>
    match e with
    | .ret a => (atom s a).bind (k n)
    | .letVal x rhs body => do
      let r ← action c.ds s rhs
      emitAction c (drive c b) path n (fun m v => drive c b path ((x,v)::s) body m k) r
    | .tailCall f args => do
      let xs ← atoms s args
      emitAction c (drive c b) path n k (.call 0 f xs)
    | .cases x alts d => do
      match ← atom s (.var x) with
      | .ref i =>
        let arms ← driveArms (fun s e n => drive c b path s e n k) s n d alts
        return .casesRef i arms
      | v =>
        let (s', body) ← selectStatic s v d alts
        drive c b path s' body n k
    | .ifScalar a yes no => do
      let v ← atom s a
      return .branch v (← drive c b path s yes n k) (← drive c b path s no n k)
    | _ => none

def summarize (c : Config) (budget : Nat) (w : Key) : Option Trace := do
  let i := c.index w
  let d ← c.ds[i]?
  let args := c.formals w
  if args.length != d.params.length || !inScopeArgs w.arity args then none else
    drive c budget [i] (bind [] (d.params.map Prod.fst) args) d.body w.arity
      (fun _ v => some (.ret v))

/-! Replay invariants. -/

private theorem bind_val (ρ : Store) (s : Env) (ps : List Nat) (xs : List Sym) :
    Env.val ρ (bind s ps xs) =
      PureEnv.bindMany (Env.val ρ s) ps (xs.map (Sym.val ρ)) := by
  induction ps generalizing xs s with
  | nil => simp [bind, PureEnv.bindMany]
  | cons p ps ih =>
    cases xs with
    | nil => simp [bind, PureEnv.bindMany]
    | cons x xs =>
      simpa only [bind, PureEnv.bindMany, PureEnv.bind, List.zip_cons_cons,
        List.map_cons, List.foldl_cons, Env.val] using ih ((p,x)::s) xs

private theorem atom_val (ρ : Store) (s : Env) (a : AnfAtom) :
    evalPureAtom (Env.val ρ s) a = (atom s a).map (Sym.val ρ) := by
  cases a with
  | scalar => rfl
  | var i =>
    induction s with
    | nil => rfl
    | cons p s ih =>
      by_cases h : p.1 == i
      · simp [atom, evalPureAtom, Env.val, PureEnv.lookup?, h]
      · simpa [atom, evalPureAtom, Env.val, PureEnv.lookup?, List.find?_cons, h] using ih

private theorem atoms_val (ρ : Store) (s : Env) (as : List AnfAtom) :
    evalPureAtoms (Env.val ρ s) as = (atoms s as).map (List.map (Sym.val ρ)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [evalPureAtoms, atom_val, ih, atoms]
    cases atom s a <;> cases atoms s as <;> rfl

private theorem subst_val (ρ : Store) (vs : List Sym) (x : Sym) :
    (x.subst vs).val ρ = x.val (store (vs.map (Sym.val ρ))) := by
  induction x using Sym.rec
    (motive_2 := fun xs => (xs.map (Sym.subst vs)).map (Sym.val ρ) =
      xs.map (Sym.val (store (vs.map (Sym.val ρ))))) with
  | ref i =>
    simp only [Sym.subst, Sym.val, store, List.getElem?_map]
    cases vs[i]? <;> rfl
  | lit => rfl
  | box _ _ ih | pap _ _ _ ih => simp only [Sym.subst, Sym.val, symVals_map, symSubsts_map, ih]
  | nil => rfl
  | cons _ _ ih it => simp only [List.map_cons, ih, it]

private def selectPure (env : PureEnv) (v : PureVal) (alts : List AnfAlt) (d : Option AnfExp) :=
  match findMatchingPureAlt v alts with
  | some (ps,vs,e) => some (env.bindMany ps vs,e)
  | none => d.map (env, ·)

private theorem arm_val (ρ : Store) {s s' : Env} {v : Sym} {d : Option AnfExp}
    {alts : List AnfAlt} {body : AnfExp} (hv : ∀ i, v ≠ .ref i)
    (h : selectStatic s v d alts = some (s',body)) :
    selectPure (Env.val ρ s) (v.val ρ) alts d = some (Env.val ρ s',body) := by
  induction alts with
  | nil => cases d <;> cases h; rfl
  | cons alt alts ih =>
    obtain ⟨tag,sc,ps,e⟩ := alt
    rw [selectStatic.eq_def] at h
    cases v with
    | ref i => exact False.elim (hv i rfl)
    | lit u =>
      cases sc
      · exact ih h
      · simp only [selectPure, Sym.val, findMatchingPureAlt] at ih ⊢
        dsimp only at h
        split at h
        · next he => cases h; rw [ite_eq_left he]; rfl
        · next he => rw [ite_eq_right he]; exact ih h
    | box t xs =>
      cases sc
      · simp only [selectPure, Sym.val, symVals_map, findMatchingPureAlt, List.length_map] at ih ⊢
        dsimp only at h
        split at h
        · next he => cases h; rw [ite_eq_left he, bind_val]
        · next he => rw [ite_eq_right he]; exact ih h
      · exact ih h
    | pap => cases sc <;> exact ih h

private def primVal (op : AnfPrimOp) : PureVal → PureVal → Option PureVal
  | .scalar a, .scalar b => some (.scalar (evalAnfPrim op a b))
  | _, _ => none

private def invoke (ds : List AnfFunDecl) (f fuel : Nat) (vs : List PureVal) :=
  evalPureModule fuel ⟨ds,f⟩ vs

private def Action.run (ρ : Store) (ds : List AnfFunDecl) (fuel : Nat) : Action → Option PureVal
  | .numeric op xs => (RuntimeOp.numeric op).evalPure (some (xs.map (Sym.val ρ)))
  | .pure x => some (x.val ρ)
  | .prim op x y => primVal op (x.val ρ) (y.val ρ)
  | .call cost f xs => invoke ds f (fuel - cost) (xs.map (Sym.val ρ))

private theorem foldPrim_val (ρ : Store) (ds : List AnfFunDecl) (fuel : Nat)
    (op : AnfPrimOp) (x y : Sym) :
    Action.run ρ ds fuel (foldPrim op x y) = primVal op (x.val ρ) (y.val ρ) := by
  cases x <;> cases y <;> try rfl
  rw [foldPrim]; split <;> rfl

private theorem foldNumeric_val (ρ : Store) (ds : List AnfFunDecl) (fuel : Nat)
    (op : NumOp) (xs : List Sym) :
    (RuntimeOp.numeric op).evalPure (some (xs.map (Sym.val ρ))) =
      (foldNumeric op xs).run ρ ds fuel ∧ (foldNumeric op xs).cost ≤ 2 := by
  unfold foldNumeric Action.run
  generalize hE : (RuntimeOp.numeric op).evalPure = E
  cases xs with
  | nil => simp [hE, Action.cost]
  | cons x tl =>
    cases tl with
    | nil => simp [hE, Action.cost]
    | cons y tl2 =>
      cases tl2 with
      | cons _ _ => simp [hE, Action.cost]
      | nil =>
        cases x <;> try (simp [hE, Action.cost]; done)
        cases y <;> try (simp [hE, Action.cost]; done)
        rename_i a b
        by_cases hab : (a < 2^62 && b < 2^62) = true
        · simp only [hab, ↓reduceIte, List.map, Sym.val]
          cases hz : E (some [.scalar a, .scalar b]) with
          | none => simp [hE, hz, Sym.val, Action.cost]
          | some v =>
            cases v with
            | scalar z =>
              by_cases hzb : z < 2^62
              · simp [hzb, Sym.val, Action.cost]
              · simp [hzb, hE, hz, Sym.val, Action.cost]
            | ctor _ _ | pap _ _ _ | array _ =>
              simp [hE, hz, Sym.val, Action.cost]
        · simp [hab, hE, Action.cost]

private theorem apply_exact (ds : List AnfFunDecl) (f ar : Nat)
    (cs vs : List PureVal) (d : AnfFunDecl)
    (hd : ds[f]? = some d) (hl : (cs ++ vs).length = ar) (hp : d.params.length = ar)
    (fuel : Nat) :
    evalPureApply fuel ds (.pap f ar cs) vs =
      invoke ds f (fuel - 1) (cs ++ vs) := by
  cases fuel with
  | zero => simp [invoke, evalPureModule, hd, evalPureExp, evalPureApply]
  | succ fuel =>
    subst ar
    simp only [evalPureApply, Nat.lt_irrefl, ite_false, hd, hp, bne_self_eq_false,
      Bool.false_eq_true, List.take_length, List.drop_length, List.isEmpty_nil,
      invoke, evalPureModule, beq_self_eq_true, ite_true, Nat.add_sub_cancel]
    cases evalPureExp fuel ds (PureEnv.bindMany [] (d.params.map Prod.fst) (cs ++ vs)) [] d.body <;> rfl

private theorem action_val (ρ : Store) (ds : List AnfFunDecl) (s : Env)
    (rhs : AnfRhs) (r : Action) (fuel : Nat) (h : action ds s rhs = some r) :
    evalPureRhs (fuel+1) ds (Env.val ρ s) rhs = r.run ρ ds (fuel+1) ∧
    r.cost ≤ 2 := by
  cases rhs <;> simp only [action, Bind.bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    pure, Option.some.injEq] at h
  all_goals try contradiction
  case runtimeCall kind args =>
    cases kind <;> try contradiction
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨xs,hx,rfl⟩ := h
    simp only [evalPureRhs, atoms_val, hx, Option.map_some]
    exact foldNumeric_val ρ ds (fuel+1) _ xs
  case atom =>
    obtain ⟨x,hx,rfl⟩ := h
    simp [evalPureRhs, atom_val, hx, Action.run, Action.cost]
  case prim op a b =>
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    simp only [evalPureRhs, atom_val, hx, hy, Option.map_some, foldPrim_val]
    constructor
    · cases x.val ρ <;> cases y.val ρ <;> rfl
    · cases x <;> cases y <;> try exact Nat.zero_le 2
      rw [foldPrim]; split <;> exact Nat.zero_le 2
  case ctorBox | mkPap =>
    obtain ⟨xs,hx,rfl⟩ := h
    simp [evalPureRhs, atoms_val, hx, Action.run, Action.cost, Sym.val, symVals_map]
  case directCall f args =>
    obtain ⟨xs,hx,rfl⟩ := h
    simp only [evalPureRhs, atoms_val, hx, Option.map_some, Action.run, invoke,
      evalPureModule, Action.cost, Nat.add_sub_cancel]
    cases ds[f]? <;> exact ⟨rfl, by decide⟩
  case projField i j =>
    obtain ⟨x,hx,h⟩ := h
    cases x <;> try contradiction
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨y,hy,rfl⟩ := h
    have eq := atom_val ρ s (.var i)
    rw [evalPureAtom, hx] at eq
    rw [evalPureRhs, eq]
    simp [Sym.val, symVals_map, List.getElem?_map, hy, Action.run, Action.cost]
  case applyN a args =>
    obtain ⟨x,hx,h⟩ := h
    cases x <;> try contradiction
    rename_i f ar cs
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨vs,hv,d,hd,h⟩ := h
    split at h <;> try contradiction
    next ht =>
      cases h
      simp only [Bool.and_eq_true, beq_iff_eq] at ht
      simp only [evalPureRhs, atom_val, atoms_val, hx, hv, Option.map_some, Sym.val,
        symVals_map, Action.run, List.map_append]
      exact ⟨apply_exact ds f ar _ _ d hd (by simpa only [List.length_append,
        List.length_map] using ht.1) ht.2 fuel, by simp [Action.cost]⟩

private def Ext (ρ : Store) (n : Nat) (σ : Store) := ∀ i, i < n → σ i = ρ i
private def Stable (ρ : Store) (n : Nat) (s : Env) :=
  ∀ σ, Ext ρ n σ → Env.val σ s = Env.val ρ s

private theorem stable_args {ρ σ : Store} {n : Nat} (h : Ext ρ n σ) (xs : List Sym)
    (hs : inScopeArgs n xs = true) : xs.map (Sym.val σ) = xs.map (Sym.val ρ) := by
  induction xs using Sym.rec_1
    (motive_1 := fun x => inScope n x = true → x.val σ = x.val ρ) with
  | ref i => rename_i hi; exact h i (by simpa [inScope] using hi)
  | lit => rfl
  | box _ _ ih | pap _ _ _ ih =>
    rename_i hi
    simp only [Sym.val, symVals_map, ih hi]
  | nil => rfl
  | cons x xs ih it =>
    simp only [inScopeArgs, Bool.and_eq_true] at hs
    simp only [List.map_cons, ih hs.1, it hs.2]

private theorem stable_params {ρ : Store} {n : Nat} (ps : List Nat) (xs : List Sym)
    (hs : inScopeArgs n xs = true) : Stable ρ n (bind [] ps xs) := by
  intro σ he
  rw [bind_val, bind_val, stable_args he xs hs]
  rfl

private theorem edge_ok {c : Config} {f : Nat} {xs vs : List Sym} {w : Key}
    (h : edge c f xs = some (w,vs)) (ρ : Store) :
    c.allowed w = true ∧ c.index w = f ∧ (vs.map (Sym.val ρ)).length = w.arity ∧
    (c.formals w).map (Sym.val (store (vs.map (Sym.val ρ)))) = xs.map (Sym.val ρ) := by
  simp only [edge, Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨u,as⟩,_,h⟩ := h
  dsimp only at h
  split at h <;> try contradiction
  next hv =>
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hv
    refine ⟨hv.1.1.1, hv.1.1.2, by simpa using hv.1.2, ?_⟩
    rw [← hv.2, List.map_map]
    exact List.map_congr_left fun x _ => (subst_val ρ vs x).symm

/-! A trace can be interpreted under an arbitrary relation for residual calls.
The two directions have different fuel bounds. One source step suffices to
descend a call edge. Three units per replay step cover even saturated applyN. -/

abbrev Oracle := Key → List PureVal → PureVal → Prop
private def thenVal (o : Option PureVal) (k : PureVal → Prop) : Prop :=
  match o with | none => False | some v => k v

private def putFields : Store → Nat → List PureVal → Store
  | ρ, _, [] => ρ
  | ρ, n, v :: vs => putFields (put ρ n v) (n+1) vs

mutual
private def Trace.run (calls : Oracle) (result : PureVal) :
    Trace → Nat → Store → Prop
  | .ret x, _, ρ => x.val ρ = result
  | .numeric op xs t, n, ρ => thenVal ((RuntimeOp.numeric op).evalPure (some (xs.map (Sym.val ρ))))
      (fun v => t.run calls result (n+1) (put ρ n v))
  | .prim op a b t, n, ρ => thenVal (primVal op (a.val ρ) (b.val ρ))
      (fun v => t.run calls result (n+1) (put ρ n v))
  | .call w xs t, n, ρ => ∃ v, calls w (xs.map (Sym.val ρ)) v ∧
      t.run calls result (n+1) (put ρ n v)
  | .branch x yes no, n, ρ =>
    match x.val ρ with
    | .scalar u => if u != 0 then yes.run calls result n ρ else no.run calls result n ρ
    | _ => False
  | .casesRef i arms, n, ρ => arms.run calls result (ρ i) n ρ

private def TraceArms.run (calls : Oracle) (result : PureVal) (v : PureVal) (n : Nat)
    (ρ : Store) : TraceArms → Prop
  | .miss => False
  | .otherwise t => t.run calls result n ρ
  | .arm tag sc arity t rest =>
    match sc, v with
    | true, .scalar u =>
      if u == tag.toUInt64 && arity == 0 then t.run calls result n ρ
      else rest.run calls result v n ρ
    | false, .ctor c vs =>
      if c == tag && arity == vs.length then
        t.run calls result (n + arity) (putFields ρ n vs)
      else rest.run calls result v n ρ
    | _, _ => rest.run calls result v n ρ
end

private def Dir (fw : Bool) (p q : Prop) : Prop := if fw then p → q else q → p
private def Enough (fw : Bool) (base b fuel : Nat) : Prop :=
  if fw then fuel ≤ base else base + 3*b ≤ fuel

private def Config.exec (c : Config) (w : Key) (args : List PureVal) (fuel : Nat) :=
  invoke c.ds (c.index w) fuel ((c.formals w).map (Sym.val (store args)))

private def CallsOk (c : Config) (fw : Bool) (base : Nat) (calls : Oracle) : Prop :=
  ∀ w xs f v, c.allowed w = true → xs.length = w.arity →
    (if fw then f < base else base ≤ f) →
    Dir fw (c.exec w xs f = some v) (calls w xs v)

private def KontOk (fw : Bool) (calls : Oracle) (result : PureVal)
    (n : Nat) (ρ : Store) (k : K) (p : PureVal → Prop) :=
  ∀ m σ x t, n ≤ m → Ext ρ n σ →
    (∀ τ, Ext σ m τ → Sym.val τ x = Sym.val σ x) →
    k m x = some t → Dir fw (p (x.val σ)) (t.run calls result m σ)

private def Sim (c : Config) (fw : Bool) (base : Nat) (calls : Oracle)
    (result : PureVal) (b : Nat) :=
  ∀ path s e n k t fuel ρ p, drive c b path s e n k = some t →
    Enough fw base b fuel → Stable ρ n s → KontOk fw calls result n ρ k p →
    Dir fw (thenVal (evalPureExp fuel c.ds (Env.val ρ s) [] e) p)
      (t.run calls result n ρ)

private theorem kont_push {fw : Bool} {calls : Oracle} {result : PureVal}
    {n : Nat} {ρ : Store} {k : K} {p : PureVal → Prop} {t : Trace}
    (hk : KontOk fw calls result n ρ k p)
    (ht : k (n+1) (.ref n) = some t) (v : PureVal) :
    Dir fw (p v) (t.run calls result (n+1) (put ρ n v)) := by
  have e : Ext ρ n (put ρ n v) := fun i hi => by simp [put, Nat.ne_of_lt hi]
  have h := hk _ _ (.ref n) _ (Nat.le_succ n) e (fun τ he => he n (Nat.lt_succ_self n)) ht
  simpa [Sym.val, put] using h

private theorem action_sim {c : Config} {fw : Bool} {base b : Nat} {calls : Oracle}
    {result : PureVal} (hc : CallsOk c fw base calls) (ih : Sim c fw base calls result b)
    (path : List Nat) (n : Nat) (k : K) (r : Action) (t : Trace)
    (fuel : Nat) (ρ : Store) (p : PureVal → Prop)
    (h : emitAction c (drive c b) path n k r = some t)
    (hf : if fw then fuel < base else base + 3*b + r.cost ≤ fuel)
    (hs : ∀ σ, Ext ρ n σ → r.run σ c.ds fuel = r.run ρ c.ds fuel)
    (hk : KontOk fw calls result n ρ k p) :
    Dir fw (thenVal (r.run ρ c.ds fuel) p) (t.run calls result n ρ) := by
  cases r with
  | pure v =>
    exact hk n ρ v t (Nat.le_refl _) (fun _ _ => rfl)
      (fun σ he => Option.some.inj (hs σ he)) h
  | numeric op xs =>
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Action.run, Trace.run]
    cases (RuntimeOp.numeric op).evalPure (some (xs.map (Sym.val ρ))) with
    | none => cases fw <;> simp [thenVal, Dir]
    | some x => exact kont_push hk hu x
  | prim op a v =>
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Action.run, Trace.run]
    cases primVal op (a.val ρ) (v.val ρ) with
    | none => cases fw <;> simp [thenVal, Dir]
    | some x => exact kont_push hk hu x
  | call cost f xs =>
    simp only [emitAction, Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨d,hd,h⟩ := h
    split at h <;> try contradiction
    next hl =>
      have heq : d.params.length = xs.length := by simpa using hl
      split at h
      · next hin =>
        simp only [Bool.and_eq_true] at hin
        have hsc := hin.2
        have hh := ih _ _ _ _ _ _ (fuel-cost) ρ p h
          (by cases fw <;> simp [Enough, Action.cost] at hf ⊢ <;> omega)
          (stable_params _ _ hsc) hk
        rw [bind_val] at hh
        simpa only [Action.run, invoke, evalPureModule, hd, List.length_map,
          heq, beq_self_eq_true, ite_true, Env.val, List.map_nil] using hh
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨⟨w,vs⟩, hw, u, hu, ht⟩ := h
        cases ht
        obtain ⟨ok,hi,ha,hx⟩ := edge_ok hw ρ
        have step (v : PureVal) := hc w _ (fuel-cost) v ok ha
          (by cases fw <;> simp [Action.cost] at hf ⊢ <;> omega)
        simp only [Config.exec, hi, hx] at step
        have cont := kont_push hk hu
        rw [Action.run, Trace.run]
        cases fw
        · rintro ⟨v,hv,hk'⟩
          rw [show invoke c.ds f (fuel-cost) (xs.map (Sym.val ρ)) = some v from step v hv]
          exact cont v hk'
        · intro hp
          cases eq : invoke c.ds f (fuel-cost) (xs.map (Sym.val ρ)) with
          | none => rw [eq] at hp; exact False.elim hp
          | some v =>
            rw [eq] at hp
            exact ⟨v, step v eq, cont v hp⟩

private theorem atom_stable {ρ : Store} {n : Nat} {s : Env} {a : AnfAtom} {v : Sym}
    (hs : Stable ρ n s) (ha : atom s a = some v) (σ : Store) (he : Ext ρ n σ) :
    Sym.val σ v = Sym.val ρ v := by
  have h := atom_val σ s a
  rw [hs σ he, atom_val, ha] at h
  exact Option.some.inj h.symm

private theorem extend_k {n m : Nat} {ρ σ : Store} {fw : Bool} {calls : Oracle}
    {result : PureVal} {k : K} {p : PureVal → Prop} (hm : n ≤ m) (he : Ext ρ n σ)
    (hk : KontOk fw calls result n ρ k p) : KontOk fw calls result m σ k p := by
  intro l τ v t hl ht
  exact hk _ _ v t (Nat.le_trans hm hl)
    (fun i hi => (ht i (Nat.lt_of_lt_of_le hi hm)).trans (he i hi))

/-- Each field occupies the next trace slot. Older bindings and the
    continuation remain valid even when an arm shadows a source variable. -/
private theorem fields_ok {ρ : Store} {n : Nat} {s : Env} (hs : Stable ρ n s)
    (ps : List Nat) (vs : List PureVal) (hl : ps.length = vs.length) :
    Ext ρ n (putFields ρ n vs) ∧
    Stable (putFields ρ n vs) (n + ps.length) (bindFields s n ps) ∧
    Env.val (putFields ρ n vs) (bindFields s n ps) = (Env.val ρ s).bindMany ps vs := by
  induction ps generalizing ρ n s vs with
  | nil =>
    cases vs <;> try contradiction
    exact ⟨fun _ _ => rfl, hs, rfl⟩
  | cons x ps ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      let σ := put ρ n v
      have he : Ext ρ n σ := fun i hi => by simp [σ, put, Nat.ne_of_lt hi]
      have hσ : Stable σ (n+1) ((x,.ref n)::s) := by
        intro τ ht
        have he' : Ext ρ n τ := fun i hi => (ht i (by omega)).trans (he i hi)
        change (x,τ n) :: Env.val τ s = (x,σ n) :: Env.val σ s
        rw [ht n (by omega), hs τ he', hs σ he]
      obtain ⟨he',hst,hval⟩ := ih hσ vs (Nat.succ.inj hl)
      have henv : Env.val σ ((x,.ref n)::s) = (Env.val ρ s).bind x v := by
        change (x,σ n) :: Env.val σ s = _
        rw [hs σ he]
        simp [σ, put, PureEnv.bind]
      rw [henv] at hval
      rw [List.length_cons, show n + (ps.length + 1) = n + 1 + ps.length by omega]
      exact ⟨fun i hi => (he' i (by omega)).trans (he i hi), hst, hval⟩

private def evalArms (fuel : Nat) (ds : List AnfFunDecl) (env : PureEnv) (v : PureVal)
    (alts : List AnfAlt) (d : Option AnfExp) : Option PureVal :=
  match findMatchingPureAlt v alts with
  | some (ps,vs,e) => evalPureExp fuel ds (env.bindMany ps vs) [] e
  | none => match d with
    | some e => evalPureExp fuel ds env [] e
    | none => none

private theorem arms_sim {c : Config} {fw : Bool} {base b fuel : Nat} {calls : Oracle}
    {result : PureVal} (ih : Sim c fw base calls result b) (hf : Enough fw base b fuel)
    {ρ : Store} {n : Nat} {s : Env} (hs : Stable ρ n s)
    {k : K} {p : PureVal → Prop} (hk : KontOk fw calls result n ρ k p)
    (v : PureVal) {path : List Nat} {alts : List AnfAlt} {d : Option AnfExp} {ts : TraceArms}
    (ha : driveArms (fun s e n => drive c b path s e n k) s n d alts = some ts) :
    Dir fw (thenVal (evalArms fuel c.ds (Env.val ρ s) v alts d) p)
      (ts.run calls result v n ρ) := by
  induction alts generalizing ts with
  | nil =>
    cases d with
    | none =>
      cases ha
      cases fw <;> simp [Dir, evalArms, findMatchingPureAlt, thenVal, TraceArms.run]
    | some e =>
      obtain ⟨t,ht,rfl⟩ := Option.map_eq_some_iff.mp ha
      exact ih _ _ _ _ _ _ _ _ _ ht hf hs hk
  | cons a alts tail =>
    obtain ⟨tag,sc,ps,e⟩ := a
    simp only [driveArms, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at ha
    obtain ⟨body,hb,rest,hr,rfl⟩ := ha
    have ht := tail hr
    unfold evalArms at ht ⊢
    rw [TraceArms.run.eq_def]
    cases sc <;> cases v <;> try exact ht
    · rename_i t vs
      by_cases h : (t == tag && ps.length == vs.length) = true
      · simp only [findMatchingPureAlt, h, ite_true]
        obtain ⟨he,hst,hval⟩ := fields_ok hs ps vs (beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp h).2)
        have step := ih _ _ _ _ _ _ _ _ _ hb hf hst (extend_k (Nat.le_add_right ..) he hk)
        rw [hval] at step
        exact step
      · simpa only [findMatchingPureAlt, h, Bool.false_eq_true, ite_false] using ht
    · rename_i u
      have hempty : (ps.length == 0) = ps.isEmpty := by cases ps <;> rfl
      by_cases h : (u == tag.toUInt64 && ps.isEmpty) = true
      · simp only [findMatchingPureAlt, hempty, h, ite_true]
        have he := List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp h).2
        subst ps
        exact ih _ _ _ _ _ _ _ _ _ hb hf hs hk
      · simpa only [findMatchingPureAlt, hempty, h, Bool.false_eq_true, ite_false] using ht

private theorem drive_sim {c : Config} {fw : Bool} {base : Nat} {calls : Oracle}
    (hc : CallsOk c fw base calls) (result : PureVal) (b : Nat) :
    Sim c fw base calls result b := by
  induction b with
  | zero => intro _ _ _ _ _ _ _ _ _ h; cases h
  | succ b ih =>
    intro path s e n k t fuel ρ p h hf hs hk
    cases fuel with
    | zero =>
      cases fw
      · simp [Enough] at hf
      · simp [Dir, evalPureExp, thenVal]
    | succ fuel =>
      have hf' : Enough fw base b fuel := by
        cases fw <;> simp [Enough] at hf ⊢ <;> omega
      cases e <;> rw [drive] at h <;> try contradiction
      case ret a =>
        obtain ⟨v,ha,ht⟩ := Option.bind_eq_some_iff.mp h
        rw [evalPureExp, atom_val, ha]
        exact hk n ρ v t (Nat.le_refl _) (fun _ _ => rfl) (atom_stable hs ha) ht
      case letVal x rhs body =>
        cases fuel with
        | zero =>
          cases fw
          · simp [Enough] at hf; omega
          · simp [Dir, evalPureExp, evalPureRhs, thenVal]
        | succ fuel =>
          simp only [Bind.bind, Option.bind_eq_some_iff] at h
          obtain ⟨r,hr,ht⟩ := h
          obtain ⟨ha,hcost⟩ := action_val ρ _ _ _ _ fuel hr
          rw [evalPureExp, ha]
          let q := fun v => thenVal (evalPureExp (fuel+1) c.ds
            ((Env.val ρ s).bind x v) [] body) p
          suffices Dir fw (thenVal (r.run ρ c.ds (fuel+1)) q) (t.run calls result n ρ) by
            cases hrun : r.run ρ c.ds (fuel+1) <;> rw [hrun] at this <;> exact this
          apply action_sim hc ih _ _ _ r _ _ _ q ht
          · cases fw <;> simp [Enough] at hf ⊢ <;> omega
          · intro σ he
            rw [← (action_val σ _ _ _ _ fuel hr).1, hs σ he, ha]
          · intro m σ v u hm he hv hu
            have hs' : Stable σ m ((x,v)::s) := by
              intro τ hτ
              have hσ : Ext ρ n τ := fun i hi =>
                (hτ i (Nat.lt_of_lt_of_le hi hm)).trans (he i hi)
              change (x,Sym.val τ v) :: Env.val τ s = (x,Sym.val σ v) :: Env.val σ s
              rw [hs τ hσ, hs σ he, hv τ hτ]
            have hd := ih path _ body _ _ _ _ _ _ hu hf' hs' (extend_k hm he hk)
            rw [show Env.val σ ((x,v)::s) = (Env.val ρ s).bind x (Sym.val σ v)
              by rw [← hs σ he]; rfl] at hd
            exact hd
      case tailCall f args =>
        simp only [Bind.bind, Option.bind_eq_some_iff] at h
        obtain ⟨xs,hx,ht⟩ := h
        have he (σ : Store) :
            evalPureExp (fuel+1) c.ds (Env.val σ s) [] (.tailCall f args) =
              Action.run σ c.ds fuel (.call 0 f xs) := by
          simp only [evalPureExp, atoms_val, hx, Option.map_some, Action.run, Nat.sub_zero,
            invoke, evalPureModule]
          cases c.ds[f]? <;> rfl
        rw [he]
        apply action_sim hc ih _ _ _ _ _ _ _ _ ht _ _ hk
        · cases fw <;> simp [Enough, Action.cost] at hf ⊢ <;> omega
        · intro σ hσ
          rw [← he, hs σ hσ, he]
      case ifScalar a yes no =>
        simp only [Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
        obtain ⟨v,ha,y,hy,z,hz,rfl⟩ := h
        rw [evalPureExp, atom_val, ha, Option.map_some, Trace.run]
        cases v.val ρ <;> try (solve | cases fw <;> simp [thenVal, Dir])
        dsimp only
        split
        · exact ih _ _ _ _ _ _ _ _ _ hy hf' hs hk
        · exact ih _ _ _ _ _ _ _ _ _ hz hf' hs hk
      case cases x alts d =>
        simp only [Bind.bind, Option.bind_eq_some_iff] at h
        obtain ⟨v,hv,h⟩ := h
        have eq := atom_val ρ s (.var x)
        rw [evalPureAtom, hv, Option.map_some] at eq
        split at h
        · next i =>
          simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨ts,ha,rfl⟩ := h
          simp only [evalPureExp.eq_def (fuel+1), eq, Sym.val, Trace.run]
          exact arms_sim ih hf' hs hk (ρ i) ha
        · next hknown =>
          obtain ⟨⟨s',body⟩,ha,ht⟩ := Option.bind_eq_some_iff.mp h
          have he := arm_val ρ hknown ha
          have hs' : Stable ρ n s' := by
            intro σ hσ
            have he' := arm_val σ hknown ha
            rw [hs σ hσ, atom_stable hs hv σ hσ, he] at he'
            exact (Prod.mk.inj (Option.some.inj he')).1.symm
          have hev : evalPureExp (fuel+1) c.ds (Env.val ρ s) [] (.cases x alts d) =
              (selectPure (Env.val ρ s) (v.val ρ) alts d).bind
                (fun (env,e) => evalPureExp fuel c.ds env [] e) := by
            simp only [evalPureExp.eq_def (fuel+1), eq, selectPure]
            cases findMatchingPureAlt (v.val ρ) alts <;> cases d <;> rfl
          rw [hev, he]
          exact ih _ _ _ _ _ _ _ _ _ ht hf' hs' hk

private theorem summary_sim {c : Config} {fw : Bool} {base b : Nat} {calls : Oracle}
    {w : Key} {t : Trace} (hc : CallsOk c fw base calls) (ht : summarize c b w = some t)
    (fuel : Nat) (args : List PureVal) (result : PureVal) (hf : Enough fw base b fuel) :
    Dir fw (c.exec w args fuel = some result) (t.run calls result w.arity (store args)) := by
  simp only [summarize, Bind.bind, Option.bind_eq_some_iff] at ht
  obtain ⟨d,hd,h⟩ := ht
  split at h <;> try contradiction
  next ok =>
    simp at ok
    have hk : KontOk fw calls result w.arity (store args) (fun _ v => some (.ret v))
        (· = result) := by
      intro m σ x t _ _ _ he
      cases he
      cases fw <;> simp [Dir, Trace.run]
    have hh := drive_sim hc result b _ _ _ _ _ _ _ _ _ h hf
      (stable_params _ _ ok.2) hk
    rw [bind_val] at hh
    simp only [Config.exec, invoke, evalPureModule, hd, List.length_map, ok.1,
      beq_self_eq_true, ite_true]
    rw [show Env.val (store args) [] = [] from rfl] at hh
    cases hv : evalPureExp fuel c.ds _ [] d.body <;>
      rw [hv] at hh <;> simpa only [thenVal, Option.some.injEq, reduceCtorEq] using hh

private def Paired (c d : Config) (b : Nat) : Prop :=
  (∀ w, c.allowed w = d.allowed w) ∧
  ∀ w, c.allowed w = true → ∃ t, summarize c b w = some t ∧ summarize d b w = some t

private theorem transfer {c d : Config} {b : Nat} (hp : Paired c d b)
    (fuel : Nat) (w : Key) (xs : List PureVal) (v : PureVal) (hw : c.allowed w = true)
    (hr : c.exec w xs fuel = some v) :
    ∀ f, 3*b*fuel ≤ f → d.exec w xs f = some v := by
  induction fuel using Nat.strongRecOn generalizing w xs v with
  | ind fuel ih =>
    cases fuel with
    | zero =>
      simp only [Config.exec, invoke, evalPureModule] at hr
      split at hr <;> try contradiction
      split at hr <;> simp [evalPureExp] at hr
    | succ fuel =>
      let oracle : Oracle := fun key args val =>
        ∀ f, 3*b*fuel ≤ f → d.exec key args f = some val
      have left : CallsOk c true (fuel+1) oracle := by
        intro k args g val ha _ hg h
        exact fun f hf => ih g hg k args val ha h f
          (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ hg)) hf)
      have right : CallsOk d false (3*b*fuel) oracle := by
        intro k args g val _ _ hg h
        exact h g hg
      obtain ⟨t,ht,hu⟩ := hp.2 w hw
      have runs := summary_sim left ht _ xs v (Nat.le_refl _) hr
      intro f hf
      rw [Nat.mul_succ] at hf
      exact summary_sim right hu f xs v hf runs

structure Limits where
  budget : Nat := 32
  depth : Nat := 3
  inlineDepth : Nat := 4
  maxWorkers : Nat := 64
  deriving Inhabited

def source (m : AnfModule) (l : Limits) (ws : List Key) : Config :=
  { ds := m.funcs, allowed := ws.contains, depth := l.depth, inlineDepth := l.inlineDepth }
/-- Slots also include untouched declarations in a partially optimized
    module. Only workers in the replayed set may be called from its traces. -/
private def targetAt (m : AnfModule) (slots ws : List Key) : Config :=
  { ds := m.funcs, workers := some slots, allowed := ws.contains }

def target (m : AnfModule) (ws : List Key) : Config := targetAt m ws ws

def matchesTrace (a b : Option Trace) : Bool :=
  match a, b with
  | some x, some y => x == y
  | _, _ => false

private def checkWorkers (m out : AnfModule) (slots ws : List Key) (l : Limits) : Bool :=
  out.funcs.length == slots.length &&
  ws.all fun w => matchesTrace (summarize (source m l ws) l.budget w)
    (summarize (targetAt out slots ws) l.budget w)

/-- Replay the closed set of workers at their actual positions, including
    every outgoing call. Both the entry and its arity must be accounted for. -/
def checkAnfSpecializeAt (m out : AnfModule) (slots ws : List Key) (l : Limits := {}) : Bool :=
  match m.funcs[m.entryFunc]? with
  | none => false
  | some d =>
    let root := plain m.entryFunc d.params.length
    ws.contains root && out.entryFunc == slots.idxOf root && checkWorkers m out slots ws l

def checkAnfSpecialize (m out : AnfModule) (ws : List Key) (l : Limits := {}) : Bool :=
  checkAnfSpecializeAt m out ws ws l

/-! Worker discovery and ANF reconstruction. Even names are trace registers.
Odd names are fresh heap temporaries. A PAP which escapes the specialization
would require preserving its external function index, so decline that case. -/

private def enqueue (todo : List Key) (k : Key) :=
  if todo.contains k then todo else todo ++ [k]

mutual
private def discover : Trace → List Key → List Key
  | .ret _, ws => ws
  | .prim _ _ _ t, ws | .numeric _ _ t, ws => discover t ws
  | .call w _ t, ws => discover t (enqueue ws w)
  | .branch _ y n, ws => discover n (discover y ws)
  | .casesRef _ arms, ws => discoverArms arms ws

private def discoverArms : TraceArms → List Key → List Key
  | .miss, ws => ws
  | .otherwise t, ws => discover t ws
  | .arm _ _ _ t rest, ws => discoverArms rest (discover t ws)
end

private def collect (c : Config) (b : Nat) :
    Nat → List Key → List Trace → Option (List Key × List Trace)
  | steps, ws, ts =>
    match ws[ts.length]? with
    | none => some (ws,ts.reverse)
    | some w =>
      match steps with
      | 0 => none
      | k+1 => do
        -- Reification renumbers binders. Keep the original declaration when
        -- a trace would discard a field layout or change the wide-word ABI.
        guard (← c.ds[w.fn]?).layout.isEmpty
        let t ← summarize c b w
        collect c b k (discover t ws) (t :: ts)

private structure Emit (α : Type) where
  value : α
  next : Nat
  wrap : AnfExp → AnfExp := id

mutual
private def materialize (j : Nat) : Sym → Option (Emit AnfAtom)
  | .ref i => some ⟨.var (2*i),j,id⟩
  | .lit x => some ⟨.scalar x,j,id⟩
  | .pap .. => none
  | .box tag fs => do
    let a ← materializeArgs j fs
    return ⟨.var a.next, a.next + 2, fun e => a.wrap (.letVal a.next (.ctorBox tag a.value) e)⟩

private def materializeArgs (j : Nat) : List Sym → Option (Emit (List AnfAtom))
  | [] => some ⟨[],j,id⟩
  | x :: xs => do
    let a ← materialize j x
    let b ← materializeArgs a.next xs
    return ⟨a.value :: b.value,b.next,a.wrap ∘ b.wrap⟩
end

mutual
private def reify (ws : List Key) : Trace → Nat → Nat → Option (AnfExp × Nat)
  | .ret x, n, j => do
    let a ← materialize j x
    return (a.wrap (.ret a.value), max (2*n) a.next)
  | .numeric op xs t, n, j => do
    let a ← materializeArgs j xs
    let (body,limit) ← reify ws t (n+1) a.next
    return (a.wrap (.letVal (2*n) (.runtimeCall (.numeric op) a.value) body),limit)
  | .prim op x y t, n, j => do
    let a ← materialize j x
    let b ← materialize a.next y
    let (body,limit) ← reify ws t (n+1) b.next
    return (a.wrap (b.wrap (.letVal (2*n) (.prim op a.value b.value) body)),limit)
  | .call w xs t, n, j => do
    let a ← materializeArgs j xs
    let f := ws.idxOf w
    if let .ret (.ref i) := t then
      if i == n then return (a.wrap (.tailCall f a.value), max (2*n) a.next)
    let (body,limit) ← reify ws t (n+1) a.next
    return (a.wrap (.letVal (2*n) (.directCall f a.value) body),limit)
  | .casesRef i arms, n, j => do
    let (alts,d,limit) ← reifyArms ws arms n j
    return (.cases (2*i) alts d, limit)
  | .branch x y z, n, j => do
    let a ← materialize j x
    let (yes,p) ← reify ws y n a.next
    let (no,q) ← reify ws z n a.next
    return (a.wrap (.ifScalar a.value yes no), max p q)

private def reifyArms (ws : List Key) : TraceArms → Nat → Nat →
    Option (List AnfAlt × Option AnfExp × Nat)
  | .miss, n, j => some ([], none, max (2*n) j)
  | .otherwise t, n, j => do
    let (body,limit) ← reify ws t n j
    return ([], some body, limit)
  | .arm tag sc arity t rest, n, j => do
    let (body,p) ← reify ws t (n+arity) j
    let (alts,d,q) ← reifyArms ws rest n j
    let ps := (List.range arity).map fun i => 2*(n+i)
    return (.mk tag sc ps body :: alts, d, max p q)
end

private def worker (m : AnfModule) (ws : List Key) (w : Key) (t : Trace) :
    Option AnfFunDecl := do
  let d ← m.funcs[w.fn]?
  let (body, fresh) ← reify ws t w.arity 1
  let name := if w == plain w.fn w.arity then d.name else d.name ++ "_spec_" ++ toString (ws.idxOf w)
  if w.arity > 255 then none else
  -- Only a direct formal keeps its original parameter type. A reference
  -- nested in a box or PAP is a field or a capture with its own type.
  let scalarParams := (d.params.zip w.pattern).filterMap fun
    | ((v,_), .ref i) => if d.layout.scalarParams.contains v then some (2*i) else none
    | _ => none
  return { name, params := (List.range w.arity).map (fun i => (2*i,.owned)), body,
           layout := { scalarParams, scalarResult := d.layout.scalarResult }
           nextFreshId := fresh + 1 }

def specializeRoots? (m : AnfModule) (roots : List Nat) (l : Limits := {}) :
    Option (AnfModule × List Key) := do
  let ws ← roots.foldlM (init := []) fun ws i => do
    let d ← m.funcs[i]?
    return enqueue ws (plain i d.params.length)
  let c : Config := { ds := m.funcs, depth := l.depth, inlineDepth := l.inlineDepth }
  let (ws,ts) ← collect c l.budget l.maxWorkers ws []
  let ds ← (ws.zip ts).mapM fun (w,t) => worker m ws w t
  return (⟨ds,0⟩,ws)

def specialize? (m : AnfModule) (l : Limits := {}) : Option (AnfModule × List Key) :=
  specializeRoots? m [m.entryFunc] l

/-- Discover each root with its own limits. Reject a cone independently
    if reconstruction or replay fails, even if discovery succeeded. -/
private def cone (m : AnfModule) (l : Limits) (i : Nat) : List Key :=
  let root := {m with entryFunc := i}
  match specialize? root l with
  | some (out,ws) => if checkAnfSpecialize root out ws l then ws else []
  | none => []

private def originalSlots (m : AnfModule) :=
  m.funcs.zipIdx.map fun (d,i) => plain i d.params.length

private def rebuild (m : AnfModule) (l : Limits) (slots ws : List Key) :
    Option (List AnfFunDecl) :=
  slots.mapM fun w => do
    if ws.contains w then
      let t ← summarize (source m l ws) l.budget w
      worker m slots w t
    else m.funcs[w.fn]?

/-- Keep the original ABI slots for direct calls, tail calls and PAPs in
    skipped code. Rebuild the accepted cones together to share workers and
    resolve calls at their final indices, then replay the combined table. -/
def specializeIndependently (m : AnfModule) (roots : List Nat) (l : Limits := {}) :
    AnfModule :=
  let ws := (roots.eraseDups.flatMap (cone m l)).eraseDups
  if ws.isEmpty || !roots.all (· < m.funcs.length) then m else
  let originals := originalSlots m
  let slots := originals ++ ws.filter fun w => !originals.contains w
  match rebuild m l slots ws with
  | none => m
  | some ds =>
    let out := {m with funcs := ds}
    if checkWorkers m out slots ws l then out else m

/-- Unsupported operations and exhausted budgets leave the whole module intact. -/
def optimizeAnf (m : AnfModule) (l : Limits := {}) : AnfModule :=
  match specialize? m l with
  | some (out,ws) => if checkAnfSpecialize m out ws l then out else m
  | none => m

/-! Measurements count syntax over the whole worker table, not a selected entry. -/

structure Count where
  pap : Nat := 0
  apply : Nat := 0
  box : Nat := 0
  calls : Nat := 0
  deriving Repr, DecidableEq, Inhabited

mutual
private def countExp : AnfExp → Count → Count
  | .letVal _ r b, s => countExp b (match r with
    | .mkPap .. => { s with pap := s.pap+1 }
    | .applyN .. => { s with apply := s.apply+1 }
    | .ctorBox .. => { s with box := s.box+1 }
    | .directCall .. => { s with calls := s.calls+1 }
    | _ => s)
  | .ifScalar _ t f, s | .jp _ _ t f, s => countExp f (countExp t s)
  | .cases _ alts d, s =>
    countAlts alts
      (match d with | some b => countExp b s | none => s)
  | .tailCall .., s => { s with calls := s.calls+1 }
  | .dup _ b, s | .drop _ b, s | .dropReuse _ b, s | .reset _ _ _ _ b, s => countExp b s
  | _, s => s

private def countAlts : List AnfAlt → Count → Count
  | [], s => s
  | .mk _ _ _ b :: rest, s => countAlts rest (countExp b s)
end

def count (m : AnfModule) : Count :=
  m.funcs.foldl (fun acc d => countExp d.body acc) {}

/-- A captured add method, dictionary projection, two calls and destructuring.
The second use of the dictionary keeps the borrowed method alive in the RC run. -/
def dictBench : AnfModule :=
  let main : AnfFunDecl := {
    name := "twice", params := [(0,.owned)]
    body := .letVal 1 (.mkPap 2 2 [.var 0]) (
    .letVal 2 (.ctorBox 7 [.var 1]) (
    .letVal 3 (.directCall 1 [.var 2,.scalar 12]) (
    .ret (.var 3)))) }
  let twice : AnfFunDecl := {
    name := "useDict", params := [(0,.owned),(1,.owned)]
    body := .letVal 2 (.projField 0 0) (
    .letVal 3 (.applyN (.var 2) [.var 1]) (
    .cases 0 [.mk 7 false [4] (
      .letVal 5 (.applyN (.var 4) [.var 3]) (.ret (.var 5)))] none)) }
  let add : AnfFunDecl := {
    name := "method", params := [(0,.owned),(1,.owned)]
    body := .letVal 2 (.prim .add (.var 0) (.var 1)) (.ret (.var 2)) }
  ⟨[main,twice,add],0⟩

def rcMeasure (m : AnfModule) (x : UInt64) : Option (UInt64 × Nat) := do
  let rc := perceusCompileModule m
  let d ← rc.funcs[rc.entryFunc]?
  let [(p,_)] := d.params | none
  match evalRcExp 80 rc.funcs {} {owned := [(p,.scalar x)]} [] d.body with
  | .ok (.scalar n,h) => some (n,h.freshAllocs)
  | _ => none

example : evalPureModule 32 dictBench [.scalar 15] = some (.scalar 42) := rfl

set_option maxRecDepth 8192 in
theorem dictionary_accepted : (match specialize? dictBench with
    | some (out,ws) => checkAnfSpecialize dictBench out ws
    | _ => false) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem dictionary_allocations : evalPureModule 32 dictBench [.scalar 15] = some (.scalar 42) ∧
    evalPureModule 32 (optimizeAnf dictBench) [.scalar 15] = some (.scalar 42) ∧
    count dictBench = ⟨1,2,1,1⟩ ∧ count (optimizeAnf dictBench) = ⟨0,0,0,1⟩ ∧
    rcMeasure dictBench 15 = some (42,2) ∧
    rcMeasure (optimizeAnf dictBench) 15 = some (42,0) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms dictionary_accepted
#trjitt_verify_axioms dictionary_allocations

/-- #tooth. Change only the actual capture. The same worker and calling
convention would now add 16 twice, returning 44 on the witness input. -/
def corruptCapture (m : AnfModule) : AnfModule :=
  match m.funcs with
  | [] => m
  | d :: ds => { m with funcs := { d with body := .tailCall 1 [.scalar 16,.scalar 12] } :: ds }

set_option maxRecDepth 8192 in
theorem tooth_capture_refused :
    (match specialize? dictBench with
    | some (out,ws) => checkAnfSpecialize dictBench (corruptCapture out) ws
    | none => true) = false ∧
    evalPureModule 32 (corruptCapture (optimizeAnf dictBench)) [.scalar 15] =
      some (.scalar 44) := ⟨rfl,rfl⟩

#trjitt_verify_axioms tooth_capture_refused

private theorem inputs_val (xs : List PureVal) :
    (inputs xs.length).map (Sym.val (store xs)) = xs := by
  apply List.ext_getElem
  · simp [inputs]
  · intro i hi hj
    simp [inputs, Sym.val, store, hj]

private theorem checked_pair {m out : AnfModule} {slots ws : List Key} {l : Limits}
    (h : ws.all (fun w => matchesTrace (summarize (source m l ws) l.budget w)
      (summarize (targetAt out slots ws) l.budget w)) = true) :
    Paired (source m l ws) (targetAt out slots ws) l.budget := by
  refine ⟨fun _ => rfl, ?_⟩
  intro w hw
  have hp := List.all_eq_true.mp h w (List.contains_iff_mem.mp hw)
  unfold matchesTrace at hp
  split at hp <;> try contradiction
  next x y hx hy =>
    rw [← beq_iff_eq.mp hp] at hy
    exact ⟨x,hx,hy⟩

private theorem entry_arity {m : AnfModule} {xs : List PureVal} {v : PureVal} {f : Nat}
    (hr : evalPureModule f m xs = some v) (d : AnfFunDecl)
    (hd : m.funcs[m.entryFunc]? = some d) : d.params.length = xs.length := by
  simp only [evalPureModule,hd] at hr
  split at hr
  · exact beq_iff_eq.mp (by assumption)
  · contradiction

/-- Both directions quantify over arbitrary PureVal inputs, including non-scalars.
Fuel is an interpreter depth bound. The trace can charge different depths on the two sides. -/
theorem checkAnfSpecializeAt_sound (m out : AnfModule) (slots ws : List Key) (l : Limits)
    (h : checkAnfSpecializeAt m out slots ws l = true) (args : List PureVal) (v : PureVal) :
    (∃ f, evalPureModule f m args = some v) ↔ (∃ g, evalPureModule g out args = some v) := by
  unfold checkAnfSpecializeAt checkWorkers at h
  cases hd : m.funcs[m.entryFunc]? with
  | none => rw [hd] at h; contradiction
  | some d =>
    rw [hd] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hw,ho⟩,_,hall⟩ := h
    let w := plain m.entryFunc d.params.length
    have hp := checked_pair hall
    have hw' : (source m l ws).allowed w = true := hw
    have hrev : Paired (targetAt out slots ws) (source m l ws) l.budget :=
      ⟨fun _ => rfl, fun k hk => by
        obtain ⟨t,a,b⟩ := hp.2 k hk
        exact ⟨t,b,a⟩⟩
    have left (ha : d.params.length = args.length) (f : Nat) :
        (source m l ws).exec w args f = evalPureModule f m args := by
      change invoke m.funcs m.entryFunc f ((inputs d.params.length).map _) = _
      rw [ha, inputs_val]
      rfl
    have right (ha : d.params.length = args.length) (f : Nat) :
        (targetAt out slots ws).exec w args f = evalPureModule f out args := by
      change invoke out.funcs (slots.idxOf w) f ((inputs d.params.length).map _) = _
      change out.entryFunc = slots.idxOf w at ho
      rw [ha, inputs_val, ← ho]
      rfl
    constructor
    · rintro ⟨f,hf⟩
      have ha := entry_arity hf d hd
      rw [← left ha] at hf
      exact ⟨_, (right ha _).symm.trans (transfer hp f w args v hw' hf _ (Nat.le_refl _))⟩
    · rintro ⟨g,hg⟩
      obtain ⟨t,_,ht⟩ := hp.2 w hw'
      simp only [summarize, Bind.bind, Option.bind_eq_some_iff] at ht
      obtain ⟨d',hd',ht⟩ := ht
      split at ht <;> try contradiction
      next ok =>
        change out.funcs[slots.idxOf w]? = some d' at hd'
        change out.entryFunc = slots.idxOf w at ho
        rw [← ho] at hd'
        have ha : d.params.length = args.length := by
          simp [Config.formals, targetAt, inputs, w, plain] at ok
          exact ok.1.trans (entry_arity hg d' hd')
        rw [← right ha] at hg
        exact ⟨_, (left ha _).symm.trans (transfer hrev g w args v hw' hg _ (Nat.le_refl _))⟩

#trjitt_verify_axioms checkAnfSpecializeAt_sound

theorem checkAnfSpecialize_sound (m out : AnfModule) (ws : List Key) (l : Limits)
    (h : checkAnfSpecialize m out ws l = true) (args : List PureVal) (v : PureVal) :
    (∃ f, evalPureModule f m args = some v) ↔ (∃ g, evalPureModule g out args = some v) :=
  checkAnfSpecializeAt_sound m out ws ws l h args v

#trjitt_verify_axioms checkAnfSpecialize_sound

private theorem original_index {m : AnfModule} {i : Nat} {d : AnfFunDecl}
    (hd : m.funcs[i]? = some d) (extra : List Key) :
    (originalSlots m ++ extra).idxOf (plain i d.params.length) = i := by
  have hi : (originalSlots m)[i]? = some (plain i d.params.length) := by
    simp [originalSlots, List.getElem?_zipIdx, hd]
  have hm := List.mem_of_getElem? hi
  rw [List.idxOf_append, ite_eq_left hm]
  have he := congrArg Key.fn (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hm))
  simpa only [originalSlots, List.getElem_map, List.getElem_zipIdx, Nat.zero_add, plain] using he

/-- Every independently accepted export retains its semantics in the
    merged module at its original index, even when the main entry failed. -/
theorem specializeIndependently_sound (m : AnfModule) (roots : List Nat) (l : Limits)
    (i : Nat) (hi : i ∈ roots) (out : AnfModule) (keys : List Key)
    (hs : specialize? {m with entryFunc := i} l = some (out,keys))
    (hc : checkAnfSpecialize {m with entryFunc := i} out keys l = true)
    (args : List PureVal) (v : PureVal) :
    (∃ f, evalPureModule f {m with entryFunc := i} args = some v) ↔
    (∃ g, evalPureModule g {specializeIndependently m roots l with entryFunc := i}
      args = some v) := by
  have hk : cone m l i = keys := by simp only [cone, hs, hc, ite_true]
  unfold checkAnfSpecialize checkAnfSpecializeAt at hc
  dsimp only at hc
  cases hd : m.funcs[i]? with
  | none => rw [hd] at hc; contradiction
  | some d =>
    rw [hd] at hc
    simp only [Bool.and_eq_true] at hc
    let ws := (roots.eraseDups.flatMap (cone m l)).eraseDups
    have hm : plain i d.params.length ∈ ws := by
      apply List.mem_eraseDups.mpr
      apply List.mem_flatMap.mpr
      exact ⟨i, List.mem_eraseDups.mpr hi, hk.symm ▸ List.contains_iff_mem.mp hc.1.1⟩
    unfold specializeIndependently
    dsimp only
    split
    · rfl
    split
    · rfl
    split
    · next h =>
      let slots := originalSlots m ++ ws.filter fun w => !(originalSlots m).contains w
      apply checkAnfSpecializeAt_sound _ _ slots ws l _ args v
      unfold checkAnfSpecializeAt
      dsimp only
      rw [hd]
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨List.contains_iff_mem.mpr hm, (original_index hd _).symm⟩, h⟩
    · rfl

#trjitt_verify_axioms specializeIndependently_sound

set_option maxRecDepth 8192 in
example : evalPureModule 5 (optimizeAnf dictBench) [.scalar 7] = some (.scalar 26) := rfl

theorem optimizeAnf_sound (m : AnfModule) (l : Limits) (args : List PureVal) (v : PureVal) :
    (∃ f, evalPureModule f m args = some v) ↔
    (∃ g, evalPureModule g (optimizeAnf m l) args = some v) := by
  unfold optimizeAnf
  split
  · split
    · exact checkAnfSpecialize_sound _ _ _ _ (by assumption) _ _
    · rfl
  · rfl

#trjitt_verify_axioms optimizeAnf_sound

/-- Nat.fold with a captured step, a strict state pair and a genuine tail
back-edge. Each iteration eliminates both the apply and the pair. -/
def foldBench : AnfModule :=
  let main : AnfFunDecl := {
    name := "foldMain", params := [(0,.owned)]
    body := .letVal 1 (.mkPap 2 2 [.var 0])
      (.tailCall 1 [.var 1, .scalar 4, .scalar 2]) }
  let loop : AnfFunDecl := {
    name := "fold", params := [(0,.owned),(1,.owned),(2,.owned)]
    body := .ifScalar (.var 1)
      (.letVal 3 (.applyN (.var 0) [.var 2])
        (.letVal 4 (.prim .sub (.var 1) (.scalar 1))
          (.letVal 5 (.ctorBox 0 [.var 4, .var 3])
            (.cases 5 [.mk 0 false [6,7] (.tailCall 1 [.var 0,.var 6,.var 7])] none))))
      (.ret (.var 2)) }
  ⟨[main,loop,dictBench.funcs[2]!],0⟩

set_option maxRecDepth 16384 in
example : evalPureModule 64 foldBench [.scalar 10] = some (.scalar 42) := rfl

set_option maxRecDepth 16384 in
theorem fold_allocations :
    evalPureModule 64 (optimizeAnf foldBench) [.scalar 10] = some (.scalar 42) ∧
    count foldBench = ⟨1,1,1,2⟩ ∧ count (optimizeAnf foldBench) = ⟨0,0,0,2⟩ ∧
    rcMeasure foldBench 10 = some (42,5) ∧
    rcMeasure (optimizeAnf foldBench) 10 = some (42,0) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms fold_allocations


/-- Dynamic list input. Both paths are replayed, and the worker gets only
    the accumulator and list after specializing away the binary closure. -/
def listBench : AnfModule :=
  let driver : AnfFunDecl := {
    name := "sum", params := [(0,.owned)]
    body := .letVal 1 (.mkPap 2 2 []) (.tailCall 1 [.var 1,.scalar 0,.var 0]) }
  let fold : AnfFunDecl := {
    name := "foldl", params := [(0,.owned),(1,.owned),(2,.owned)]
    body := .cases 2 [.mk 0 true [] (.ret (.var 1)),
      .mk 1 false [3,4] (.letVal 5 (.applyN (.var 0) [.var 1,.var 3])
        (.tailCall 1 [.var 0,.var 5,.var 4]))] none }
  ⟨[driver,fold,dictBench.funcs[2]!],0⟩

def listInput : List PureVal :=
  [.ctor 1 [.scalar 7,.ctor 1 [.scalar 15,.ctor 1 [.scalar 20,.scalar 0]]]]

set_option maxRecDepth 8192 in
example : evalPureModule 64 listBench listInput = some (.scalar 42) := rfl

set_option maxRecDepth 8192 in
theorem list_worker :
    evalPureModule 64 (optimizeAnf listBench) listInput = some (.scalar 42) ∧
    evalPureModule 64 (optimizeAnf listBench) [.scalar 0] = some (.scalar 0) ∧
    ((optimizeAnf listBench).funcs.map (·.params.length)) = [1,2] ∧
    count (optimizeAnf listBench) = ⟨0,0,0,2⟩ :=
  ⟨rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms list_worker

/-- A runtime search tree with empty, leaf and five-field colored node
    constructors. Pass the comparison method in a one-field dictionary. -/
def rbtreeBench : AnfModule :=
  let driver : AnfFunDecl := {
    name := "lookup", params := [(0,.owned),(1,.owned)]
    body := .letVal 2 (.mkPap 2 2 []) (
      .letVal 3 (.ctorBox 0 [.var 2]) (.tailCall 1 [.var 3,.var 0,.var 1])) }
  let leaf := AnfExp.letVal 5 (.prim .eq (.var 1) (.var 3))
    (.ifScalar (.var 5) (.ret (.var 4)) (.ret (.scalar 0)))
  -- color, left, key, value, right
  let node := AnfExp.letVal 8 (.projField 0 0) (
    .letVal 9 (.applyN (.var 8) [.var 1,.var 5]) (
    .ifScalar (.var 9) (.tailCall 1 [.var 0,.var 1,.var 4]) (
      .letVal 10 (.applyN (.var 8) [.var 5,.var 1]) (
      .ifScalar (.var 10) (.tailCall 1 [.var 0,.var 1,.var 7]) (.ret (.var 6))))))
  let search : AnfFunDecl := {
    name := "search", params := [(0,.owned),(1,.owned),(2,.owned)]
    body := .cases 2 [.mk 0 true [] (.ret (.scalar 0)), .mk 1 false [3,4] leaf,
      .mk 2 false [3,4,5,6,7] node] (some (.ret (.scalar 99))) }
  let lt : AnfFunDecl := {
    name := "lt", params := [(0,.owned),(1,.owned)]
    body := .letVal 2 (.prim .lt (.var 0) (.var 1)) (.ret (.var 2)) }
  ⟨[driver,search,lt],0⟩

private def tree : PureVal :=
  .ctor 2 [.scalar 0, .ctor 1 [.scalar 3,.scalar 42], .scalar 5, .scalar 17,
    .ctor 1 [.scalar 8,.scalar 23]]

set_option maxRecDepth 32768 in
theorem rbtree_dictionary_specialized :
    count rbtreeBench = ⟨1,2,1,3⟩ ∧
    count (optimizeAnf rbtreeBench) = ⟨0,0,0,3⟩ ∧
    evalPureModule 48 rbtreeBench [.scalar 3,tree] = some (.scalar 42) ∧
    evalPureModule 48 (optimizeAnf rbtreeBench) [.scalar 3,tree] = some (.scalar 42) ∧
    evalPureModule 48 (optimizeAnf rbtreeBench) [.scalar 5,tree] = some (.scalar 17) ∧
    evalPureModule 48 (optimizeAnf rbtreeBench) [.scalar 8,tree] = some (.scalar 23) ∧
    evalPureModule 48 (optimizeAnf rbtreeBench) [.scalar 3,.scalar 0] = some (.scalar 0) ∧
    evalPureModule 48 (optimizeAnf rbtreeBench) [.scalar 3,.ctor 2 []] = some (.scalar 99) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms rbtree_dictionary_specialized

/-- A direct call remains visible when inlining is disabled. Both captures
    and actual arguments still have to agree with the worker signature. -/
def noInline : Limits := { inlineDepth := 0 }

set_option maxRecDepth 8192 in
example : evalPureModule 64 (optimizeAnf dictBench noInline) [.scalar 15] = some (.scalar 42) := rfl

set_option maxRecDepth 8192 in
theorem direct_saturation :
    count (optimizeAnf dictBench noInline) = ⟨0,0,0,3⟩ ∧
    rcMeasure (optimizeAnf dictBench noInline) 15 = some (42,0) := ⟨rfl,rfl⟩

#trjitt_verify_axioms direct_saturation

/-- The only call lives in the default. Replaying a different default
    must fail even when every explicit alternative still agrees. -/
private def defaultBench (n : UInt64) : AnfModule :=
  let d : AnfFunDecl := {
    name := "fallback", params := [(0,.owned)]
    body := .cases 0 [.mk 0 true [] (.ret (.scalar 0)),
      .mk 1 false [1] (.ret (.var 1)), .mk 2 false [] (.ret (.scalar 2))]
      (some (.tailCall 1 [.scalar 40,.scalar n])) }
  ⟨[d,dictBench.funcs[2]!],0⟩

set_option maxRecDepth 16384 in
theorem tooth_default_refused :
    (match specialize? (defaultBench 2) noInline with
    | none => false
    | some (out,ws) => checkAnfSpecialize (defaultBench 2) out ws noInline &&
        !checkAnfSpecialize (defaultBench 3) out ws noInline) = true ∧
    evalPureModule 16 (optimizeAnf (defaultBench 2) noInline) [.array []] = some (.scalar 42) ∧
    evalPureModule 16 (optimizeAnf (defaultBench 2) noInline) [.ctor 2 []] = some (.scalar 2) :=
  ⟨rfl,rfl,rfl⟩

#trjitt_verify_axioms tooth_default_refused

/-- #tooth. A one-argument call to a binary PAP must not become a direct call.
The pure program returns a function. A forged worker drops the capture. -/
def unsaturated : AnfModule :=
  let d : AnfFunDecl := {
    name := "partialMethod", params := [(0,.owned)]
    body := .letVal 1 (.mkPap 1 2 []) (.letVal 2 (.applyN (.var 1) [.var 0]) (.ret (.var 2))) }
  ⟨[d,dictBench.funcs[2]!],0⟩

example : evalPureModule 8 unsaturated [.scalar 7] = some (.pap 1 2 [.scalar 7]) := rfl

theorem tooth_unsaturated_refused :
    checkAnfSpecialize unsaturated
      ⟨[{ name := "bad", params := [(0,.owned)], body := .ret (.var 0) }],0⟩
      [plain 0 1] = false ∧ specialize? unsaturated = none := ⟨rfl,rfl⟩

#trjitt_verify_axioms tooth_unsaturated_refused

end Sinter.Perceus.Specialize


namespace Sinter.Perceus.Inline
open TailModMonoid

mutual
def edges : AnfExp → List Nat
  | .letVal _ r e => match r with
    | .directCall f _ | .mkPap f .. => f :: edges e
    | _ => edges e
  | .tailCall f _ => [f]
  | .ifScalar _ l r | .jp _ _ l r => edges l ++ edges r
  | .cases _ as d => altEdges as ++ (match d with | some e => edges e | none => [])
  | .dup _ e | .drop _ e | .dropReuse _ e | .reset _ _ _ _ e => edges e
  | _ => []
def altEdges : List AnfAlt → List Nat
  | [] => []
  | .mk _ _ _ e :: es => edges e ++ altEdges es
end

abbrev Graph := Array (List Nat)
structure Walk where
  seen : Array Bool
  order : List Nat := []

-- Kosaraju. A path has at most |V| first visits.
def dfs (g : Graph) : Nat → Walk → Nat → Walk
  | 0, s, _ => s
  | k+1, s, x =>
    if s.seen[x]?.getD true then s else
    let z := (g[x]?.getD []).foldl (dfs g k) {s with seen := s.seen.set! x true}
    {z with order := x :: z.order}

def components (g : Graph) : List (List Nat) :=
  let vs := List.range g.size
  let init : Walk := ⟨Array.replicate g.size false,[]⟩
  let order := (vs.foldl (dfs g g.size) init).order
  let rev := vs.foldl (init := (Array.replicate g.size [] : Graph)) fun a x =>
    g[x]!.foldl (init := a) fun b y =>
      if y < g.size then b.set! y (x :: b[y]!) else b
  (order.foldl (init := (init.seen, ([] : List (List Nat)))) fun (seen,cs) x =>
    if seen[x]! then (seen,cs) else
    let z := dfs rev g.size ⟨seen,[]⟩ x
    (z.seen,z.order :: cs)).2

def schedule (ds : Table) : List (Nat × Plan) :=
  let g := (ds.map (edges ·.body)).toArray
  let cs := components g
  let recs := cs.flatMap fun
    | [f] => if g[f]!.contains f then [f] else []
    | xs => xs
  let uses := g.toList.foldl (init := Array.replicate g.size 0) fun acc es =>
    es.foldl (init := acc) fun a f => if f < a.size then a.set! f (a[f]!+1) else a
  let cost := fun (hot : Bool) (f : Nat) =>
    if recs.contains f then 0 else if hot then 96 else if uses[f]? == some 1 then 64 else 24
  cs.flatten.filterMap fun f =>
    if g[f]!.any (fun k => !recs.contains k) then some (f,⟨cost,recs.contains f⟩) else none

def sweep (ds : Table) (todo : List (Nat × Plan)) :=
  todo.foldl (fun fs p => one fs p.1 p.2) ds

theorem sweep_sound (todo : List (Nat × Plan)) (ds : Table) (g : Nat) (vs : List PureVal) (v : PureVal) :
    (∃ i, invoke ds i g vs = some v) ↔ (∃ j, invoke (sweep ds todo) j g vs = some v) := by
  induction todo generalizing ds with
  | nil => rfl
  | cons a as ih => exact (one_sound ds a.1 a.2 g vs v).trans (ih _)

#trjitt_verify_axioms sweep_sound
def signature (d : AnfFunDecl) :=
  (d.name,d.params,d.layout.scalarParams,d.layout.scalarResult,d.layout.wideResult)

theorem sweep_signature (todo : List (Nat × Plan)) (ds : Table) (g : Nat) :
    ((sweep ds todo)[g]?).map signature = ds[g]?.map signature := by
  induction todo generalizing ds with
  | nil => rfl
  | cons p ps ih =>
    change ((sweep (one ds p.1 p.2) ps)[g]?).map signature = _
    rw [ih,one_at]
    cases ds[g]? with
    | none => rfl
    | some d =>
      simp only [Option.map_some]
      split <;> rfl

#trjitt_verify_axioms sweep_signature
end Sinter.Perceus.Inline

namespace Sinter.Perceus

def inlineSmallFuncs (m : AnfModule) : AnfModule :=
  {m with funcs := Inline.sweep m.funcs (Inline.schedule m.funcs)}

theorem inlineSmallFuncs_sound (m : AnfModule) (args : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m args = some v) ↔
    (∃ j, evalPureModule j (inlineSmallFuncs m) args = some v) :=
  Inline.sweep_sound _ _ _ _ _

#trjitt_verify_axioms inlineSmallFuncs_sound

theorem inlineSmallFuncs_signatures (m : AnfModule) (i : Nat) :
    (inlineSmallFuncs m).funcs[i]?.map Inline.signature = m.funcs[i]?.map Inline.signature :=
  Inline.sweep_signature _ _ _

#trjitt_verify_axioms inlineSmallFuncs_signatures

end Sinter.Perceus
