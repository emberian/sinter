/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Scalar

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

inductive Trace where
  | ret (v : Sym)
  | prim (op : AnfPrimOp) (a b : Sym) (next : Trace)
  | call (key : Key) (args : List Sym) (next : Trace)
  | branch (c : Sym) (yes no : Trace)
  | listCase (i : Nat) (nilTag consTag : UInt16) (nil cons : Trace)
  deriving DecidableEq, Repr, Inhabited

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

/-- Accept only exact saturation, including the declaration's actual arity. -/
def action (ds : List AnfFunDecl) (s : Env) : AnfRhs → Option Action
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

def knownArm (s : Env) (t : UInt16) (xs : List Sym) : List AnfAlt → Option (Env × AnfExp)
  | [] => none
  | .mk tag sc ps e :: rest =>
    if !sc && t == tag && ps.length == xs.length then some (bind s ps xs, e)
    else knownArm s t xs rest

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
  | _, .ret _ => true
  | k+1, .letVal _ _ b => short k b
  | _, _ => false

def inlineCall (c : Config) (path : List Nat) (f : Nat) (d : AnfFunDecl) (xs : List Sym) : Bool :=
  c.workers.isNone && path.length ≤ c.inlineDepth && !path.contains f &&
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

private structure ListForm where
  nilTag : UInt16
  consTag : UInt16
  x : Nat
  y : Nat
  nil : AnfExp
  cons : AnfExp

private def listForm : List AnfAlt → Option AnfExp → Option ListForm
  | [.mk a true [] e, .mk b false [x,y] f], none => some ⟨a,b,x,y,e,f⟩
  | _, _ => none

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
      | .box t xs =>
        let (s', body) ← knownArm s t xs alts
        drive c b path s' body n k
      | .ref i =>
        let a ← listForm alts d
        let s' := (a.y,Sym.ref (n+1)) :: (a.x,Sym.ref n) :: s
        return .listCase i a.nilTag a.consTag (← drive c b path s a.nil n k)
          (← drive c b path s' a.cons (n+2) k)
      | _ => none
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

private theorem arm_val (ρ : Store) (s : Env) (t : UInt16) (xs : List Sym)
    (alts : List AnfAlt) (s' : Env) (body : AnfExp)
    (h : knownArm s t xs alts = some (s',body)) :
    ∃ ps, findMatchingPureAlt (.ctor t (xs.map (Sym.val ρ))) alts =
          some (ps, xs.map (Sym.val ρ), body) ∧
       Env.val ρ s' = PureEnv.bindMany (Env.val ρ s) ps (xs.map (Sym.val ρ)) := by
  induction alts with
  | nil => cases h
  | cons alt alts ih =>
    obtain ⟨tag,sc,ps,e⟩ := alt
    cases sc
    · simp only [knownArm, Bool.not_false, Bool.true_and] at h
      simp only [findMatchingPureAlt, List.length_map]
      split at h
      · next he =>
          cases h
          rw [ite_eq_left he]
          exact ⟨_, rfl, bind_val ..⟩
      · next he => rw [ite_eq_right he]; exact ih h
    · exact ih h

private def primVal (op : AnfPrimOp) : PureVal → PureVal → Option PureVal
  | .scalar a, .scalar b => some (.scalar (evalAnfPrim op a b))
  | _, _ => none

private def invoke (ds : List AnfFunDecl) (f fuel : Nat) (vs : List PureVal) :=
  evalPureModule fuel ⟨ds,f⟩ vs

private def Action.run (ρ : Store) (ds : List AnfFunDecl) (fuel : Nat) : Action → Option PureVal
  | .pure x => some (x.val ρ)
  | .prim op x y => primVal op (x.val ρ) (y.val ρ)
  | .call cost f xs => invoke ds f (fuel - cost) (xs.map (Sym.val ρ))

private theorem foldPrim_val (ρ : Store) (ds : List AnfFunDecl) (fuel : Nat)
    (op : AnfPrimOp) (x y : Sym) :
    Action.run ρ ds fuel (foldPrim op x y) = primVal op (x.val ρ) (y.val ρ) := by
  cases x <;> cases y <;> try rfl
  rw [foldPrim]; split <;> rfl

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

private def Trace.run (calls : Oracle) (result : PureVal) :
    Trace → Nat → Store → Prop
  | .ret x, _, ρ => x.val ρ = result
  | .prim op a b t, n, ρ => thenVal (primVal op (a.val ρ) (b.val ρ))
      (fun v => t.run calls result (n+1) (put ρ n v))
  | .call w xs t, n, ρ => ∃ v, calls w (xs.map (Sym.val ρ)) v ∧
      t.run calls result (n+1) (put ρ n v)
  | .branch x yes no, n, ρ =>
    match x.val ρ with
    | .scalar u => if u != 0 then yes.run calls result n ρ else no.run calls result n ρ
    | _ => False

  | .listCase i a b nil cons, n, ρ =>
    match ρ i with
    | .scalar u => if u == a.toUInt64 then nil.run calls result n ρ else False
    | .ctor t [hd,tl] => if t == b then
        cons.run calls result (n+2) (put (put ρ n hd) (n+1) tl) else False
    | _ => False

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

private theorem list_form_eq (alts : List AnfAlt) (d : Option AnfExp) (a : ListForm)
    (h : listForm alts d = some a) :
    alts = [.mk a.nilTag true [] a.nil, .mk a.consTag false [a.x,a.y] a.cons] ∧ d = none := by
  unfold listForm at h
  split at h <;> cases h
  exact ⟨rfl,rfl⟩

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
        cases v <;> try contradiction
        case ref i =>
          simp only [Option.bind_eq_some_iff, pure, Option.some.injEq] at h
          obtain ⟨a,ha,y,hy,z,hz,rfl⟩ := h
          obtain ⟨rfl,rfl⟩ := list_form_eq alts d a ha
          have eq := atom_val ρ s (.var x)
          rw [evalPureAtom, hv, Option.map_some, Sym.val] at eq
          have hn := ih _ _ _ _ _ _ _ _ _ hy hf' hs hk
          have hcons (hd tl : PureVal) :
              Dir fw (thenVal (evalPureExp fuel c.ds
                ((a.y,tl)::(a.x,hd)::Env.val ρ s) [] a.cons) p)
                (z.run calls result (n+2) (put (put ρ n hd) (n+1) tl)) := by
            let σ := put (put ρ n hd) (n+1) tl
            have he : Ext ρ n σ := by
              intro j hj
              simp [σ, put, show j ≠ n+1 by omega, Nat.ne_of_lt hj]
            have hs' : Stable σ (n+2) ((a.y,.ref (n+1))::(a.x,.ref n)::s) := by
              intro τ hτ
              have he' : Ext ρ n τ := fun j hj => (hτ j (by omega)).trans (he j hj)
              change (a.y,τ (n+1)) :: (a.x,τ n) :: Env.val τ s =
                (a.y,σ (n+1)) :: (a.x,σ n) :: Env.val σ s
              rw [hτ _ (by omega), hτ n (by omega), hs τ he', hs σ he]
            have hu := ih _ _ _ _ _ _ _ _ _ hz hf' hs' (extend_k (by omega) he hk)
            have hev : Env.val σ ((a.y,.ref (n+1))::(a.x,.ref n)::s) =
                (a.y,tl)::(a.x,hd)::Env.val ρ s := by
              change (a.y,σ (n+1)) :: (a.x,σ n) :: Env.val σ s = _
              rw [hs σ he]
              simp [σ,put]
            rw [hev] at hu
            exact hu
          simp only [evalPureExp.eq_def (fuel+1), eq, Trace.run]
          cases ρ i with
          | scalar u =>
            by_cases ht : u == a.nilTag.toUInt64
            · simpa [findMatchingPureAlt, ht, PureEnv.bindMany] using hn
            · cases fw <;> simp [findMatchingPureAlt, ht, Dir, thenVal]
          | ctor tag fs =>
            match fs with
            | [hd,tl] =>
              by_cases ht : tag == a.consTag
              · simpa [findMatchingPureAlt, ht, PureEnv.bindMany, PureEnv.bind] using hcons hd tl
              · cases fw <;> simp [findMatchingPureAlt, ht, Dir, thenVal]
            | [] | [_] | _::_::_::_ =>
              cases fw <;> simp [findMatchingPureAlt, Dir, thenVal]
          | pap | array => cases fw <;> simp [findMatchingPureAlt, Dir, thenVal]
        case box tag xs =>
          simp only [Option.bind_eq_some_iff] at h
          obtain ⟨⟨s',body⟩,ha,ht⟩ := h
          have eq := atom_val ρ s (.var x)
          rw [evalPureAtom, hv, Option.map_some, Sym.val, symVals_map] at eq
          obtain ⟨ps,hps,he⟩ := arm_val ρ s tag xs alts s' body ha
          have hs' : Stable ρ n s' := by
            intro σ hσ
            obtain ⟨qs,hqs,he'⟩ := arm_val σ s tag xs alts s' body ha
            have hx := atom_stable hs hv σ hσ
            simp only [Sym.val, symVals_map, PureVal.ctor.injEq] at hx
            rw [hx.2, hps] at hqs
            cases hqs
            rw [he', hs σ hσ, hx.2, he]
          simp only [evalPureExp.eq_def (fuel+1), eq, hps, ← he]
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
def target (m : AnfModule) (ws : List Key) : Config :=
  { ds := m.funcs, workers := some ws, allowed := ws.contains }

def matchesTrace (a b : Option Trace) : Bool :=
  match a, b with
  | some x, some y => x == y
  | _, _ => false

/-- No user-provided proof terms or test vectors. Replay every worker, including
    its outgoing calls. A failed replay on either side always refuses. -/
def checkAnfSpecialize (m out : AnfModule) (ws : List Key) (l : Limits := {}) : Bool :=
  match m.funcs[m.entryFunc]? with
  | none => false
  | some d =>
    let root := plain m.entryFunc d.params.length
    ws.contains root && out.entryFunc == ws.idxOf root &&
    out.funcs.length == ws.length &&
    ws.all fun w => matchesTrace (summarize (source m l ws) l.budget w)
      (summarize (target out ws) l.budget w)

/-! Worker discovery and ANF reconstruction. Even names are trace registers.
Odd names are fresh heap temporaries. A PAP which escapes the specialization
would require preserving its external function index, so decline that case. -/

private def enqueue (todo : List Key) (k : Key) :=
  if todo.contains k then todo else todo ++ [k]

private def discover : Trace → List Key → List Key
  | .ret _, ws => ws
  | .prim _ _ _ t, ws => discover t ws
  | .call w _ t, ws => discover t (enqueue ws w)
  | .branch _ y n, ws | .listCase _ _ _ y n, ws => discover n (discover y ws)

private def collect (c : Config) (b : Nat) :
    Nat → List Key → List Trace → Option (List Key × List Trace)
  | steps, ws, ts =>
    match ws[ts.length]? with
    | none => some (ws,ts.reverse)
    | some w =>
      match steps with
      | 0 => none
      | k+1 => do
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

private def reify (ws : List Key) : Trace → Nat → Nat → Option (AnfExp × Nat)
  | .ret x, n, j => do
    let a ← materialize j x
    return (a.wrap (.ret a.value), max (2*n) a.next)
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
  | .listCase i a b y z, n, j => do
    let (nil,p) ← reify ws y n j
    let (cons,q) ← reify ws z (n+2) j
    return (.cases (2*i) [.mk a true [] nil, .mk b false [2*n,2*(n+1)] cons] none, max p q)
  | .branch x y z, n, j => do
    let a ← materialize j x
    let (yes,p) ← reify ws y n a.next
    let (no,q) ← reify ws z n a.next
    return (a.wrap (.ifScalar a.value yes no), max p q)

private def worker (m : AnfModule) (ws : List Key) (w : Key) (t : Trace) :
    Option AnfFunDecl := do
  let d ← m.funcs[w.fn]?
  let (body, fresh) ← reify ws t w.arity 1
  let name := if w == plain w.fn w.arity then d.name else d.name ++ "_spec_" ++ toString (ws.idxOf w)
  if w.arity > 255 then none else
  return { name, params := (List.range w.arity).map (fun i => (2*i,.owned)), body,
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

private theorem checked_pair {m out : AnfModule} {ws : List Key} {l : Limits}
    (h : ws.all (fun w => matchesTrace (summarize (source m l ws) l.budget w)
      (summarize (target out ws) l.budget w)) = true) :
    Paired (source m l ws) (target out ws) l.budget := by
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
theorem checkAnfSpecialize_sound (m out : AnfModule) (ws : List Key) (l : Limits)
    (h : checkAnfSpecialize m out ws l = true) (args : List PureVal) (v : PureVal) :
    (∃ f, evalPureModule f m args = some v) ↔ (∃ g, evalPureModule g out args = some v) := by
  unfold checkAnfSpecialize at h
  cases hd : m.funcs[m.entryFunc]? with
  | none => rw [hd] at h; contradiction
  | some d =>
    rw [hd] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hw,ho⟩,_⟩,hall⟩ := h
    let w := plain m.entryFunc d.params.length
    have hp := checked_pair hall
    have hw' : (source m l ws).allowed w = true := hw
    have hrev : Paired (target out ws) (source m l ws) l.budget :=
      ⟨fun _ => rfl, fun k hk => by
        obtain ⟨t,a,b⟩ := hp.2 k hk
        exact ⟨t,b,a⟩⟩
    have left (ha : d.params.length = args.length) (f : Nat) :
        (source m l ws).exec w args f = evalPureModule f m args := by
      change invoke m.funcs m.entryFunc f ((inputs d.params.length).map _) = _
      rw [ha, inputs_val]
      rfl
    have right (ha : d.params.length = args.length) (f : Nat) :
        (target out ws).exec w args f = evalPureModule f out args := by
      change invoke out.funcs (ws.idxOf w) f ((inputs d.params.length).map _) = _
      change out.entryFunc = ws.idxOf w at ho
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
        change out.funcs[ws.idxOf w]? = some d' at hd'
        change out.entryFunc = ws.idxOf w at ho
        rw [← ho] at hd'
        have ha : d.params.length = args.length := by
          simp [Config.formals, target, inputs, w, plain] at ok
          exact ok.1.trans (entry_arity hg d' hd')
        rw [← right ha] at hg
        exact ⟨_, (left ha _).symm.trans (transfer hrev g w args v hw' hg _ (Nat.le_refl _))⟩

#trjitt_verify_axioms checkAnfSpecialize_sound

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

