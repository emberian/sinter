/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.DemandUnpack
import Sinter.Perceus.Inline
import Sinter.Perceus.PrivateSlots

/-! Symbolic execution with a constructive ANF emitter. A trace contains
the residual code, its unresolved call edges and an erased simulation.
An open call graph retains every original ABI slot since an input can itself
be a PAP containing any function index. -/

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

/-- A loop index can change while constants inside a captured environment
    stay fixed. Decide separately which of these to put in a worker key. -/
private def splitAtDepth (literals fields boxed : Bool) : Nat → Nat → List Sym → List Sym × List Sym
  | 0, n, xs => ((List.range xs.length).map (fun i => .ref (n+i)), xs)
  | k+1, n, xs =>
    let (rev, args) := xs.foldl (init := (([] : List Sym), ([] : List Sym))) fun (ps, vs) x =>
      let i := n + vs.length
      match x with
      | .box t fs =>
        -- A loop can pack a changing index into a product. Preserve
        -- the literal policy until entering a captured environment.
        let (p, v) := splitAtDepth boxed fields boxed k i fs
        (.box t p :: ps, vs ++ v)
      | .pap f ar cs =>
        let (p, v) := splitAtDepth fields fields fields k i cs
        (.pap f ar p :: ps, vs ++ v)
      | .lit z => if literals && z < 2^62 then (x :: ps, vs) else (.ref i :: ps, vs ++ [x])
      | _ => (.ref i :: ps, vs ++ [x])
    (rev.reverse, args)

def splitArgs (literals : Bool) := splitAtDepth literals literals literals

mutual
def inScope (n : Nat) : Sym → Bool
  | .ref i => i < n
  | .lit _ => true
  | .box _ fs | .pap _ _ fs => inScopeArgs n fs

def inScopeArgs (n : Nat) : List Sym → Bool
  | [] => true
  | x :: xs => inScope n x && inScopeArgs n xs
end

private def bindFields : Env → Nat → List Nat → Env
  | s, _, [] => s
  | s, n, x :: xs => bindFields ((x,.ref n)::s) (n+1) xs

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

private def putFields : Store → Nat → List PureVal → Store
  | ρ, _, [] => ρ
  | ρ, n, v :: vs => putFields (put ρ n v) (n+1) vs

private theorem atom_stable {ρ : Store} {n : Nat} {s : Env} {a : AnfAtom} {v : Sym}
    (hs : Stable ρ n s) (ha : atom s a = some v) (σ : Store) (he : Ext ρ n σ) :
    Sym.val σ v = Sym.val ρ v := by
  have h := atom_val σ s a
  rw [hs σ he, atom_val, ha] at h
  exact Option.some.inj h.symm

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

private theorem inputs_val (xs : List PureVal) :
    (inputs xs.length).map (Sym.val (store xs)) = xs := by
  apply List.ext_getElem
  · simp [inputs]
  · intro i hi hj
    simp [inputs, Sym.val, store, hj]

structure Limits where
  budget : Nat := 256
  depth : Nat := 3
  inlineDepth : Nat := 4
  maxWorkers : Nat := 384
  fuseCases : Bool := false
  /-- Late specialization should not resimplify unrelated procedures. -/
  onlyRedirects : Bool := false
  deriving Inhabited

open CallArity
open Inline (World)

variable {n m i : Nat} {ρ : Store} {σ τ : PureEnv} {ds os : Table} {js ks : Stack}
  {s : Env} {slots : Vars}

def Below (n : Nat) (σ τ : PureEnv) := ∀ i, i < n → τ.lookup? i = σ.lookup? i
def Live (slots : Vars) (n : Nat) (ρ : Store) (σ : PureEnv) :=
  ∀ i ∈ slots, i < n ∧ σ.lookup? i = some (ρ i)

theorem Live.extend (h : Live slots n ρ σ) (le : n ≤ m) (he : Below n σ τ) :
    Live slots m ρ τ := by
  intro i hi
  obtain ⟨lt,eq⟩ := h i hi
  exact ⟨Nat.lt_of_lt_of_le lt le,(he i lt).trans eq⟩

theorem Live.add (h : Live slots n ρ σ) (v : PureVal) :
    Live (n::slots) (n+1) (put ρ n v) (σ.bind n v) := by
  intro i hi
  by_cases he : i = n
  · subst i; simp [lookup,put]
  · obtain ⟨lt,eq⟩ := h i (by simpa [he] using hi)
    simp [lookup,put,eq,he,Ne.symm he]; omega

theorem Below.trans {υ : PureEnv} (h : Below n σ τ) (k : Below m τ υ) (le : n ≤ m) :
    Below n σ υ := fun i hi => (k i (Nat.lt_of_lt_of_le hi le)).trans (h i hi)

theorem Below.add (h : Below n σ τ) (le : n ≤ m) (v : PureVal) :
    Below n σ (τ.bind m v) := by
  intro i hi
  rw [lookup,ite_eq_right (by omega),h i hi]

abbrev Wrap := AnfExp → AnfExp

def Wraps (w : Wrap) (σ τ : PureEnv) :=
  ∀ (ds : Table) (ks : Stack) (e : AnfExp) (i : Nat) (a : Run),
    Rel i a (E ds τ ks e) → Rel i a (E ds σ ks (w e))

theorem wrapLet {w : Wrap} {r : AnfRhs} {v : PureVal}
    (h : Wraps w σ τ) (x : Nat) (hv : ∀ ds i, evalPureRhs (i+1) ds τ r = some v) :
    Wraps (fun e => w (.letVal x r e)) σ (τ.bind x v) := by
  intro ds ks e i a run
  apply h
  rw [eLet,show R ds τ r = later (now (some v)) by funext k; cases k; rfl; exact hv _ _]
  apply Rel.right
  exact (Inline.gated (v := v) (p := fun z => E ds (τ.bind x z) ks e) run.symm rfl).symm

/-- Reify only at a physical use. Intermediate symbolic objects need no
    slot, including a PAP immediately followed by further arguments. -/
structure Emit (slots : Vars) (n : Nat) (xs : List Sym) where
  args : List AnfAtom
  next : Nat
  wrap : Wrap
  le : n ≤ next
  ok : ∀ {ρ σ}, Live slots n ρ σ → ∃ τ, Below n σ τ ∧ Wraps wrap σ τ ∧
    ∀ υ, Below next τ υ → evalPureAtoms υ args = some (xs.map (Sym.val ρ))

variable {xs ys : List Sym} {x : Sym}

def emitOne (a : AnfAtom) (ha : ∀ {ρ σ}, Live slots n ρ σ → evalPureAtom σ a = some (x.val ρ)) :
    Emit slots n [x] :=
  ⟨[a],n,id,Nat.le_refl _,by
    intro ρ σ h
    refine ⟨σ,fun _ _ => rfl,fun _ _ _ _ _ r => r,?_⟩
    intro υ he; rw [evalPureAtoms,ha (h.extend (Nat.le_refl _) he),evalPureAtoms]; rfl⟩

def emitObj (a : Emit slots n xs) (r : AnfRhs)
    (hr : ∀ {ρ τ}, evalPureAtoms τ a.args = some (xs.map (Sym.val ρ)) →
      ∀ ds i, evalPureRhs (i+1) ds τ r = some (x.val ρ)) : Emit slots n [x] :=
  ⟨[.var a.next],a.next+1,fun e => a.wrap (.letVal a.next r e),by have := a.le; omega,by
    intro ρ σ h
    obtain ⟨τ,ht,hw,ha⟩ := a.ok h
    refine ⟨_,ht.add a.le _,wrapLet hw a.next (hr (ha _ (fun _ _ => rfl))),?_⟩
    intro υ he
    simp only [evalPureAtoms,evalPureAtom,he a.next (by omega),lookup,ite_true]; rfl⟩

def emitCons (a : Emit slots n [x]) (b : Emit slots a.next xs) : Emit slots n (x::xs) :=
  ⟨a.args ++ b.args,b.next,a.wrap ∘ b.wrap,Nat.le_trans a.le b.le,by
    intro ρ σ h
    obtain ⟨τ,ht,hw,ha⟩ := a.ok h
    obtain ⟨υ,hu,hv,hb⟩ := b.ok (h.extend a.le ht)
    refine ⟨υ,ht.trans hu a.le,fun ds ks e i u r => hw ds ks _ i u (hv ds ks e i u r),?_⟩
    intro z hz
    have h1 := ha z (hu.trans hz b.le)
    have h2 := hb z hz
    have app {as bs : List AnfAtom} {vs ws : List PureVal}
        (h : evalPureAtoms z as = some vs) (g : evalPureAtoms z bs = some ws) :
        evalPureAtoms z (as ++ bs) = some (vs ++ ws) := by
      induction as generalizing vs with
      | nil => cases h; exact g
      | cons a as ih =>
        rw [evalPureAtoms] at h
        split at h <;> try contradiction
        next hx hy => cases h; rw [List.cons_append,evalPureAtoms,hx,ih hy]; rfl
    exact app h1 h2⟩

mutual
def materialize (openABI : Bool) (slots : Vars) (n : Nat) (x : Sym) :
    Option (Emit slots n [x]) :=
  match x with
  | .ref i =>
    if hi : i ∈ slots then some (emitOne (.var i) (fun h => (h i hi).2)) else none
  | .lit v => some (emitOne (.scalar v) (fun _ => rfl))
  | .box t fs => do
    let a ← materializeArgs openABI slots n fs
    return emitObj a (.ctorBox t a.args) (by
      intro ρ τ h ds i; simp [evalPureRhs,h,Sym.val,symVals_map])
  | .pap f ar cs => do
    guard openABI
    let a ← materializeArgs openABI slots n cs
    return emitObj a (.mkPap f ar a.args) (by
      intro ρ τ h ds i; simp [evalPureRhs,h,Sym.val,symVals_map])

def materializeArgs (openABI : Bool) (slots : Vars) (n : Nat) (xs : List Sym) :
    Option (Emit slots n xs) :=
  match xs with
  | [] => some ⟨[],n,id,Nat.le_refl _,fun {_ σ} _ =>
      ⟨σ,fun _ _ => rfl,fun _ _ _ _ _ h => h,fun _ _ => rfl⟩⟩
  | x::xs => do
    let a ← materialize openABI slots n x
    return emitCons a (← materializeArgs openABI slots a.next xs)
end

structure Names (s : Env) (slots : Vars) (n : Nat) (ps : Vars) where
  name : Nat → Nat
  next : Nat
  wrap : Wrap
  le : n ≤ next
  ok : ∀ {ρ σ}, Live slots n ρ σ → ∃ τ, Below n σ τ ∧ Wraps wrap σ τ ∧
    ∀ x ∈ ps, name x < next ∧ (Env.val ρ s).lookup? x = τ.lookup? (name x)

def materializeVar (abi : Bool) (slots : Vars) (n : Nat) (v : Sym) :
    Option (Emit slots n [v]) :=
  match v with
  | .lit z => some ⟨[.var n],n+1,.letVal n (.atom (.scalar z)),Nat.le_succ _,by
      intro ρ σ _
      refine ⟨σ.bind n (.scalar z),Below.add (fun _ _ => rfl) (Nat.le_refl _) _,
        wrapLet (w := id) (r := .atom (.scalar z)) (fun _ _ _ _ _ h => h) n (fun _ _ => rfl),?_⟩
      intro τ ht
      simp only [evalPureAtoms,evalPureAtom,ht n (by omega),lookup,ite_true]; rfl⟩
  | x => materialize abi slots n x

def named (abi : Bool) (s : Env) (slots : Vars) (n : Nat) (ps : Vars) :
    Option (Names s slots n ps) :=
  match ps with
  | [] => some ⟨id,n,id,Nat.le_refl _,by
    intro ρ σ _
    exact ⟨σ,fun _ _ => rfl,fun _ _ _ _ _ h => h,by simp⟩⟩
  | x::ps => do
    match hx : atom s (.var x) with
    | none => none
    | some v =>
      let a ← materializeVar abi slots n v
      let .var y :: _ := a.args | none
      if hy : a.args = [.var y] ∧ y < a.next then
        let b ← named abi s slots a.next ps
        return ⟨fun z => if z = x then y else b.name z,b.next,a.wrap ∘ b.wrap,
          Nat.le_trans a.le b.le,by
          intro ρ σ h
          obtain ⟨τ,ht,hw,ha⟩ := a.ok h
          obtain ⟨υ,hu,hv,hb⟩ := b.ok (h.extend a.le ht)
          refine ⟨υ,ht.trans hu a.le,fun ds ks e i u r => hw ds ks _ i u (hv ds ks e i u r),?_⟩
          intro z hz
          by_cases eq : z = x
          · subst z
            simp only [ite_true]
            have he := atom_val ρ s (.var x)
            rw [evalPureAtom,hx] at he
            refine ⟨Nat.lt_of_lt_of_le hy.2 b.le,he.trans ?_⟩
            have hi := ha υ hu
            rw [hy.1,evalPureAtoms,evalPureAtom,evalPureAtoms] at hi
            cases hlookup : υ.lookup? y <;> rw [hlookup] at hi <;> cases hi <;> rfl
          · simp only [eq,ite_false]; exact hb z (by simpa [eq] using hz)⟩
      else none

/-- Source slots never change while a worker is specialized. Preserve the
first binding and the independent existential wide and read flags. -/
structure SourceLayout where
  slots : VarCells (Option (SlotRep × Bool)) := {}
  wide : VarBits := {}
  rawReads : VarBits := {}

def SourceLayout.ofLayout (l : FieldLayout) : SourceLayout :=
  let table := l.slots.reverse.foldl (init := ({} : VarCells (Option (SlotRep × Bool))))
    fun s (x,info) => s.put x (some info) none
  ⟨table,.ofList l.wide,.ofList l.rawReads⟩

def SourceLayout.rep (l : SourceLayout) (x : AnfVar) : SlotRep :=
  ((l.slots.get x none).map Prod.fst).getD (.scannedPtr 0)

def SourceLayout.rawCount (l : SourceLayout) (x : AnfVar) :=
  ((l.slots.get x none).map fun p => p.1.rawCount).getD 0

/-- A worker can return its argument directly on a guard and take apart
that same record on the recursive edge. If it updates a contained array
and feeds the rebuilt record straight back, splitting the edge would
discard an available reuse token and allocate the record on loop exit.
Recognize that boundary from the caller alone, including in sparse
modular requests where the callee table is deliberately incomplete. -/
private def recycles (f arg owner : Nat) : Nat → Vars → Option Nat → AnfExp → Bool
  | 0,_,_,_ => false
  | n+1,fields,slot,e =>
    let go := recycles f arg owner n
    match e with
    | .cases x [.mk 0 false ps b] none =>
      if x == owner && ps.length ≥ 2 then go ps none b else go fields slot b
    | .cases _ as d =>
      as.any (fun (.mk _ _ _ b) => go fields slot b) || d.any (go fields slot)
    | .letVal v (.arraySetCow a ..) b _ =>
      go fields (if fields.contains a then some v else slot) b
    | .letVal v (.ctorBox 0 fs) (.tailCall g args) _ =>
      f == g && args[arg]? == some (.var v) && fs.length == fields.length &&
        slot.any (fun x => fs.contains (.var x))
    | .letVal _ _ b _ => go fields slot b
    | .ifScalar _ l r | .jp _ _ l r => go fields slot l || go fields slot r
    | _ => false

private def recycleAt (f : Nat) (d : AnfFunDecl) : Option (Nat × Nat) := do
  -- Only a direct guard returning the incoming state. Other flows may
  -- have observers that can take the fields without rebuilding a record.
  let rec exit : Nat → AnfExp → Option Nat
    | 0,_ => none
    | n+1, .letVal _ _ b _ => exit n b
    | n+1, .ifScalar _ l r | n+1, .jp _ _ l r => exit n l <|> exit n r
    | _, .ret (.var x) => some x
    | _, _ => none
  let x ← exit 32 d.body
  let i := (d.params.map Prod.fst).idxOf x
  guard (i < d.params.length && recycles f i x 64 [] none d.body)
  return (f,i)

structure Config where
  ds : Table
  abi : Bool
  depth : Nat
  layout : SourceLayout
  choose : Key → Bool
  recursive : Option Nat := none
  callerArity : Nat := 0
  -- Target and argument whose updated record can reuse the incoming shell.
  recycle : Option (Nat × Nat) := none

structure Frame where
  id : Nat
  ps : Vars
  env : Env
  body : AnfExp

structure Cursor where
  slots : Vars
  next : Nat
  labels : List Key := []
  layout : FieldLayout := {}
  frame : Option Frame := none
  -- Removed joins still determine the source stack at nested back edges.
  pinned : Vars := []

def Cursor.bump (t : Cursor) (n : Nat) : Cursor := {t with next := n}

def mark (out : FieldLayout) (src : SourceLayout) (x y : Nat) : FieldLayout :=
  match src.slots.get x none with
  | some (rep,read) => out.bind y rep read
  | none => out

def Cursor.add (t : Cursor) (l : SourceLayout) (x : Nat) : Cursor :=
  ⟨t.next::t.slots,t.next+1,t.labels,mark t.layout l x t.next,t.frame,t.pinned⟩

/-- Erasure uses a word OR with zero to move a raw word into a tagged
    slot before generic application. Keep that fact for the direct call
    check. An arbitrary scanned argument could instead be a heap box. -/
private def Cursor.addResult (t : Cursor) (l : SourceLayout) (x : Nat) (r : AnfRhs) : Cursor :=
  let u := t.add l x
  let layout := match r with
    | .prim .bitOr (.var y) (.scalar 0) =>
      if l.wide.contains y && l.rep x == .scannedPtr 0 && !l.wide.contains x then
        t.layout.bind t.next .tagged63
      else u.layout
    | _ => u.layout
  {u with layout}

def Cursor.many (t : Cursor) (l : SourceLayout) : Vars → Cursor
  | [] => t
  | x::xs => (t.add l x).many l xs

def Cursor.push (t : Cursor) (j : Key) :=
  {t with labels := j::t.labels,frame := t.frame.filter fun f => t.pinned.contains f.id}
def Cursor.after (t u : Cursor) := {t with next := u.next,layout := u.layout}


abbrev Index := Key → Nat
def Key.actual (w : Key) (vs : List PureVal) := w.pattern.map (Sym.val (store vs))

def Present (ds src : Table) :=
  ∀ (f : Nat) (d : AnfFunDecl), ds[f]? = some d → src[f]? = some d

def Oracle (c : Config) (src os : Table) (idx : Index) (i : Nat) (keys : List Key) :=
  (c.abi = true → World src os i) ∧ Present c.ds src ∧
  ∀ w ∈ keys, ∀ vs, w.arity = vs.length →
    Rel i (later (C src w.fn (w.actual vs))) (later (C os (idx w) vs))

variable {src : Table} {c : Config} {t : Cursor} {idx : Index} {keys more : List Key}
theorem Oracle.down (h : Oracle c src os idx i keys) (le : m ≤ i) :
    Oracle c src os idx m keys :=
  ⟨fun a => (h.1 a).down le, h.2.1, fun w hw vs hv => (h.2.2 w hw vs hv).weaken le⟩
theorem Oracle.left (h : Oracle c src os idx i (keys ++ more)) : Oracle c src os idx i keys :=
  ⟨h.1,h.2.1,fun w hw => h.2.2 w (List.mem_append_left _ hw)⟩
theorem Oracle.right (h : Oracle c src os idx i (keys ++ more)) : Oracle c src os idx i more :=
  ⟨h.1,h.2.1,fun w hw => h.2.2 w (List.mem_append_right _ hw)⟩

def Frames (t : Cursor) (ρ : Store) (js : Stack) :=
  ∀ f, t.frame = some f → ∀ τ, Ext ρ t.next τ →
    findJ js f.id = some ⟨f.id,f.ps,Env.val τ f.env,f.body⟩

theorem Frames.extend {t' : Cursor} {τ : Store} (h : Frames t ρ js) (eq : t'.frame = t.frame)
    (le : t.next ≤ t'.next) (he : Ext ρ t.next τ) : Frames t' τ js :=
  fun f hf υ hv => h f (eq.symm.trans hf) _ (fun i hi => (hv i (by omega)).trans (he i hi))

@[simp] theorem many_frame (t : Cursor) (l : SourceLayout) (ps : Vars) :
    (t.many l ps).frame = t.frame := by
  induction ps generalizing t with
  | nil => rfl
  | cons x ps ih => rw [Cursor.many,ih]; rfl

@[simp] theorem many_pinned (t : Cursor) (l : SourceLayout) (ps : Vars) :
    (t.many l ps).pinned = t.pinned := by
  induction ps generalizing t with
  | nil => rfl
  | cons x ps ih => rw [Cursor.many,ih]; rfl

theorem Frames.under {w : Key} {p : PureJp} {us : Stack}
    (frame : Frames t ρ js) (hj : w.fn ∉ t.labels.map Key.fn ++ t.pinned)
    (he : p.jpId = w.fn)
    (hp : Inline.Pin (w.fn :: (t.labels.map Key.fn ++ t.pinned)) (p::js) us) :
    Frames (t.push w) ρ us := by
  intro f hf τ ht
  obtain ⟨eq,mem⟩ := Option.filter_eq_some_iff.mp hf
  have m : f.id ∈ t.pinned := by simpa using mem
  have ne : w.fn ≠ f.id := by
    intro h
    exact hj (List.mem_append_right _ (h.symm ▸ m))
  rw [hp f.id (by simp [m])]
  simp only [findJ,List.find?_cons,he,beq_eq_false_iff_ne.mpr ne,Bool.false_eq_true,ite_false]
  exact frame f eq τ ht

def Jumps (_c : Config) (t : Cursor) (src os : Table) (i : Nat) (js ks : Stack) :=
  ∀ us ws, Inline.Pin (t.labels.map Key.fn ++ t.pinned) js us → Inline.Pin (t.labels.map Key.fn) ks ws →
    ∀ w ∈ t.labels, ∀ vs, w.arity = vs.length →
      Rel i (later (J src us w.fn (w.actual vs))) (later (J os ws w.fn vs))

structure Trace (c : Config) (t : Cursor) (s : Env) (e : AnfExp) where
  out : Index → AnfExp
  state : Cursor
  keys : List Key
  le : t.next ≤ state.next
  ok : ∀ {src os idx i ρ σ js ks}, Oracle c src os idx i keys →
    Live t.slots t.next ρ σ → Stable ρ t.next s → Frames t ρ js → Jumps c t src os i js ks →
    Rel i (E src (Env.val ρ s) js e) (E os σ ks (out idx))

def localRhs : AnfRhs → Bool
  | .dispatch .. | .applyN .. | .directCall .. => false
  | _ => true

theorem sameRhs {r : AnfRhs} (h : localRhs r = true) :
    Rel i (R ds σ r) (R os σ r) := by
  cases r <;> try contradiction
  all_goals
    rw [peelR,peelR]
    simp only [evalPureRhs.eq_def (_+1)]
    exact (Rel.const _ _).both

/-- A strict prefix can have several lets, e.g. the two parts of an
    overapplication. Its continuation sees only the final result. -/
structure Action (c : Config) (t : Cursor) (s : Env) (r : AnfRhs) where
  next : Nat
  keys : List Key
  emit : Index → AnfExp → AnfExp
  le : t.next ≤ next
  ok : ∀ {src os idx i ρ σ ks} {p : Inline.Post} {body : AnfExp},
    Oracle c src os idx i keys → Live t.slots t.next ρ σ →
    (∀ v τ, Live (next::t.slots) (next+1) (put ρ next v) τ →
      Rel i (p v) (E os τ ks body)) →
    Rel i (seqR (R src (Env.val ρ s) r) p) (E os σ ks (emit idx body))

def residual (c : Config) (t : Cursor) (s : Env) (r : AnfRhs) :
    Option (Action c t s r) := do
  let a ← named c.abi s t.slots t.next (reads r)
  if h : localRhs r = true ∨ c.abi = true then
    return ⟨a.next,[],fun _ e => a.wrap (.letVal a.next (Inline.renameRhs a.name r) e),
      a.le,by
      intro src os idx i ρ σ ks p body calls live k
      obtain ⟨τ,ht,hw,ha⟩ := a.ok live
      rw [Inline.renameEq a.name r (fun x hx => (ha x hx).2)]
      apply hw
      rw [eLet]
      apply Rel.right
      apply Rel.seq _ (fun v => k v _ ((live.extend a.le ht).add v))
      rcases h with h | h
      · exact sameRhs (by cases r <;> first | contradiction | rfl)
      · exact (calls.1 h).1 _ _⟩
  else none

structure Edge (c : Config) (t : Cursor) (f : Nat) (xs : List Sym) where
  next : Nat
  wrap : Wrap
  target : Index → Nat
  args : List AnfAtom
  keys : List Key
  le : t.next ≤ next
  ok : ∀ {src os idx i ρ σ}, Oracle c src os idx i keys → Live t.slots t.next ρ σ →
    ∃ τ, Below t.next σ τ ∧ Wraps wrap σ τ ∧ ∀ υ, Below next τ υ →
      Rel i (later (C src f (xs.map (Sym.val ρ))))
        (R os υ (.directCall (target idx) args))

/-- Give a flattened product argument the same scanned prefix and raw
    suffix as a physical unpacked object. The call passes those words
    separately. The pattern is the wrapper that recovers the logical order.
    Raw constructor payloads stay opaque in 'known'. -/
private def workerArgs (tail : Bool) (depth : Nat) (layout : FieldLayout) (xs : List Sym) :
    List Sym × List Sym := Id.run do
  -- A short constructor spine can fit entirely in registers once its
  -- literal fields disappear. Look through a captured spine too. Leave
  -- mixed single products to the physical field ordering below.
  if depth > 0 && xs.any (fun x => match x with
      | .box _ fs | .pap _ _ fs => fs.any (fun y => y matches .box ..)
      | _ => false) then
    let (ps,vs) := splitArgs true (4 * depth) 0 xs
    if vs.length ≤ 5 && !vs.any (fun a => a matches .box .. | .pap ..) then
      return (ps,vs)
  -- Retain as many layers as fit the five user argument registers. A
  -- growing tail edge beyond these registers would require a real call.
  let (ps,vs) := ((List.range depth).reverse.findSome? fun k =>
    let (ps,vs) := splitArgs false (k+1) 0 xs
    if !tail || vs.length ≤ max 5 xs.length then some (ps,vs) else none).getD (inputs xs.length,xs)
  let unchanged := (ps,vs)
  if !ps.any (fun x => x matches .box ..) then return unchanged
  let word := fun (i : Nat) =>
    let k : Unpack.Kind := match vs[i]? with
      | some (.lit _) => .tagged
      | some (.ref x) => if layout.wide.contains x then .wide
        else if layout.scalarParams.contains x then .tagged else .scanned
      | _ => .scanned
    (k, AnfAtom.var i)
  let mut fields := []
  for p in ps do
    match p with
    | .ref i =>
      let (k,a) := word i
      fields := Unpack.Field.leaf k a :: fields
    | .box t fs =>
      let mut words := []
      for x in fs do
        let .ref i := x | return unchanged
        words := word i :: words
      fields := Unpack.Field.product t words.reverse :: fields
    | _ => return unchanged
  let .ctorBox _ ord := unpackNestedProducts 0 fields.reverse | return unchanged
  let ids := ord.filterMap fun a => match a with | .var i => some i | _ => none
  let perm := (List.range vs.length).map fun i => Sym.ref (ids.idxOf i)
  return (ps.map (Sym.subst perm),ids.filterMap fun i => vs[i]?)

/-- A closure and its continuation often capture the same environment.
Share identical dynamic words between them. The substitution equation at
the call site checks that every repeated occurrence is reconstructed. -/
private def openArgs (literals fields boxed : Bool) (depth : Nat) (xs : List Sym) :=
  let (ps,vs) := splitAtDepth literals fields boxed depth 0 xs
  if vs.length ≤ 1 || !(ps.any (fun x => x matches .pap .. | .box ..)) then (ps,vs) else
  let words := vs.eraseDups
  if words.length == vs.length then (ps,vs) else
  let perm := vs.map fun x => Sym.ref (words.idxOf x)
  (ps.map (Sym.subst perm),words)

/-- A callback with one capture can be replaced by that capture in the
    same argument position. Keep all other arguments, including erased
    arguments, in place. This also works for a wide tail loop whose ordinary
    ABI would no longer fit if specialization removed its constant slots. -/
private def captureArgs (xs : List Sym) : List Sym × List Sym :=
  (xs.zipIdx.map fun (x,i) => match x with
    | .pap g ar [_] => .pap g ar [.ref i]
    | _ => .ref i,
   xs.map fun x => match x with
    | .pap _ _ [v] => v
    | _ => x)

/-- A continuation can re-enter a loop through a different declaration.
    Keep counters dynamic on higher-order edges too, or each index consumes
    another worker until the loop falls back to the generic ABI. -/
private def callbackArgs (c : Config) (f : Nat) (xs : List Sym) :=
  let callback := xs.any (fun x => x matches .pap ..)
  -- A fully static spine includes its nullary terminator. Stop
  -- unfolding as soon as a leaf is dynamic or exceeds the depth.
  let literals := !callback && (c.recursive != some f ||
    (!xs.any (fun x => x matches .ref ..) &&
     (xs.any (fun x => x matches .box ..) || c.ds[f]?.any (fun d => d.body matches .cases ..)) &&
     (splitArgs true c.depth 0 xs).2.isEmpty))
  -- Try the precise representation first. If the policy declines a
  -- boxed key, widen fields without forgetting closure discriminators.
  let precise := literals || callback
  let (ps,vs) := openArgs literals precise precise c.depth xs
  let (ps,vs) := if callback && xs.any (fun x => x matches .box ..) &&
      !c.choose ⟨f,ps,vs.length⟩ then
      openArgs false true false c.depth xs
    else (ps,vs)
  if xs.length > 5 && xs.any (fun x => x matches .pap _ _ [_]) &&
      !c.choose ⟨f,ps,vs.length⟩ then captureArgs xs
  else (ps,vs)

-- The index changes between trips through a continuation. The worker
-- must keep taking the current index, even when the first one is known.
example :
    let c : Config := ⟨[],true,3,{},fun _ => true,some 0,2,none⟩
    let key := fun i => callbackArgs c 1 [.pap 2 2 [.ref 0],.lit i]
    (key 7).1 = (key 8).1 ∧ (key 8).2 = [.ref 0,.lit 8] := by decide +kernel

-- The captured discriminator must survive even when it initially
-- equals the changing index. Only the environment word is shared.
example :
    let c : Config := ⟨[],true,3,{},fun _ => true,some 0,2,none⟩
    let key := fun i => callbackArgs c 1 [.pap 2 3 [.lit 7,.ref 3],.lit i,.ref 3]
    (key 7).1 = [.pap 2 3 [.lit 7,.ref 0],.ref 1,.ref 0] ∧
    (key 7).1 = (key 8).1 ∧ (key 8).2 = [.ref 3,.lit 8] := by decide +kernel

-- Boxing a changing counter must not generate a worker per iteration.
example :
    let c : Config := ⟨[],true,3,{},fun w => w.arity == 2,some 0,2,none⟩
    let key := fun i => callbackArgs c 1 [.pap 2 3 [.lit 7,.ref 3],.box 0 [.lit i,.ref 3]]
    (key 7).1 = [.pap 2 3 [.lit 7,.ref 0],.box 0 [.ref 1,.ref 0]] ∧
    (key 7).1 = (key 8).1 ∧ (key 8).2 = [.ref 3,.lit 8] := by decide +kernel

-- A six-argument loop with two equal actuals cannot shrink to five
-- arguments and then tail-call its generic entry. Keep the slots distinct.
example :
    let c : Config := ⟨[],true,3,{},fun w => w.arity == 6,some 0,6,none⟩
    let xs : List Sym := [.pap 2 2 [.ref 0],.ref 1,.ref 2,.ref 3,.ref 4,.ref 4]
    let (ps,vs) := callbackArgs c 1 xs
    ps = [.pap 2 2 [.ref 0],.ref 1,.ref 2,.ref 3,.ref 4,.ref 5] ∧
      ps.map (Sym.subst vs) = xs := by decide +kernel

def edge (c : Config) (t : Cursor) (f : Nat) (xs : List Sym)
    (tail : Bool := false) : Option (Edge c t f xs) := do
  -- Preserve only a single dynamic product. A static or higher-order
  -- argument can unlock substantially more specialization downstream.
  let keep := tail && c.recycle.any fun (g,i) => g == f &&
    xs[i]?.any (fun x => x matches .box 0 (_::_::_)) &&
    xs.zipIdx.all fun (x,j) => match x with
      | .ref _ => true
      | .box _ fs => i == j && fs.all (· matches .ref _)
      | _ => false
  let (ps,vs) := if keep then (inputs xs.length,xs)
    else if c.abi then callbackArgs c f xs else workerArgs tail c.depth t.layout xs
  let w : Key := ⟨f,ps,vs.length⟩
  -- A tail call may only reuse stack arguments already supplied by its caller.
  let fitsStack := !tail || vs.length ≤ max 5 c.callerArity
  if ha : c.abi = true ∧ (w = plain f xs.length ∨ fitsStack = false ∨ c.choose w = false) then
    let a ← materializeArgs true t.slots t.next xs
    return ⟨a.next,a.wrap,fun _ => f,a.args,[],a.le,by
      intro src os idx i ρ σ calls h
      obtain ⟨τ,ht,hw,hv⟩ := a.ok h
      refine ⟨τ,ht,hw,?_⟩
      intro υ hu; rw [rDirect,eTail,hv υ hu]
      exact (calls.1 ha.1).2 _ _⟩
  if he : ps.map (Sym.subst vs) = xs then
    let a ← materializeArgs c.abi t.slots t.next vs
    return ⟨a.next,a.wrap,fun idx => idx w,a.args,[w],a.le,by
      intro src os idx i ρ σ calls h
      obtain ⟨τ,ht,hw,hv⟩ := a.ok h
      refine ⟨τ,ht,hw,?_⟩
      intro υ hu; rw [rDirect,eTail,hv υ hu]
      have eq : w.actual (vs.map (Sym.val ρ)) = xs.map (Sym.val ρ) := by
        rw [← he,List.map_map]
        exact List.map_congr_left fun x _ => (subst_val ρ vs x).symm
      rw [← eq]
      exact calls.2.2 w (by simp) _ (by simp [w])⟩
  else none

def callAction {f : Nat} {r : AnfRhs} (a : Edge c t f xs)
    (eq : ∀ src, Present c.ds src → ∀ ρ i z, Rel i (later (C src f (xs.map (Sym.val ρ)))) z →
      Rel i (R src (Env.val ρ s) r) z) : Action c t s r :=
  ⟨a.next,a.keys,fun idx e => a.wrap (.letVal a.next (.directCall (a.target idx) a.args) e),
    a.le,by
    intro src os idx i ρ σ ks p body calls live k
    obtain ⟨τ,ht,hw,hv⟩ := a.ok calls live
    apply hw
    rw [eLet]
    exact ((eq src calls.2.1 ρ i _ (hv τ (fun _ _ => rfl))).seq (fun v => k v _ ((live.extend a.le ht).add v))).right⟩

theorem laterBoth (a : Run) (p : Inline.Post) :
    later (seqR a p) = seqR (later a) (fun v => later (p v)) := by
  funext i; cases i <;> rfl

def overAction {f : Nat} {r : AnfRhs} (abi : c.abi = true)
    (a : Edge c t f xs) (b : Emit t.slots a.next ys)
    (eq : ∀ src ρ, R src (Env.val ρ s) r =
      later (seqR (later (C src f (xs.map (Sym.val ρ))))
        (fun v => later (A src v (ys.map (Sym.val ρ)))))) : Action c t s r :=
  ⟨b.next+1,a.keys,fun idx e => a.wrap (b.wrap
    (.letVal b.next (.directCall (a.target idx) a.args)
      (.letVal (b.next+1) (.applyN (.var b.next) b.args) e))),
    by have := a.le; have := b.le; omega,by
    intro src os idx i ρ σ ks p body calls live k
    obtain ⟨τ,ht,hw,ha⟩ := a.ok calls live
    obtain ⟨υ,hu,hz,hb⟩ := b.ok (live.extend a.le ht)
    rw [eq,laterBoth,Inline.assoc]
    apply hw
    apply hz
    rw [eLet]
    apply Rel.right
    apply (ha υ hu).left.seq
    intro v
    rw [eLet]
    apply Rel.right
    have app := (calls.1 abi).1 (υ.bind b.next v) (.applyN (.var b.next) b.args)
    have hev := hb _ (Below.add (fun _ _ => rfl) (Nat.le_refl _) v)
    rw [rApply src,evalPureAtom,lookup,ite_eq_left rfl,hev] at app
    apply app.left.seq
    intro z
    apply k z
    exact ((live.extend a.le ht).extend (Nat.le_succ_of_le b.le) (hu.add b.le v)).add z⟩

structure Known (s : Env) (r : AnfRhs) where
  value : Sym
  ok : ∀ ds ρ, let a := now (some (value.val ρ))
               R ds (Env.val ρ s) r = later a ∨ R ds (Env.val ρ s) r = later (later a)

def valueOf (s : Env) (r : AnfRhs) (x : Sym)
    (h : ∀ ds ρ k, evalPureRhs (k+1) ds (Env.val ρ s) r = some (x.val ρ)) : Known s r :=
  ⟨x,fun ds ρ => .inl (by funext k; cases k; rfl; exact h ds ρ _)⟩

def known (c : Config) (s : Env) (x : Nat) (r : AnfRhs) : Option (Known s r) :=
  -- A wide atom can be an explicit conversion. Forward only aliases
  -- of an existing slot with the same representation, never literals.
  if c.layout.rawReads.contains x || (c.layout.wide.contains x && !(match r with
      | .atom (.var y) => c.abi && c.layout.rep x == c.layout.rep y &&
        (match atom s (.var y) with | some (.ref _) => true | _ => false)
      | _ => false)) then none else
  match r with
  | .atom a => match h : atom s a with
    | none => none
    | some v => some (valueOf _ _ v (by intro ds ρ k; rw [evalPureRhs,atom_val,h]; rfl))
  | .mkPap f ar as => match h : atoms s as with
    | none => none
    | some xs => some (valueOf _ _ (.pap f ar xs) (by
      intro ds ρ k; simp [evalPureRhs,atoms_val,h,Sym.val,symVals_map]))
  | .ctorBox t as =>
    if c.layout.rawCount x != 0 then none else
    match h : atoms s as with
    | none => none
    | some xs => some (valueOf _ _ (.box t xs) (by
      intro ds ρ k; simp [evalPureRhs,atoms_val,h,Sym.val,symVals_map]))
  | .projField y j =>
    match h : atom s (.var y) with
    | some (.box _ fs) => match hj : fs[j]? with
      | none => none
      | some v => some (valueOf _ _ v (by
        intro ds ρ k
        have eq := atom_val ρ s (.var y)
        rw [evalPureAtom,h] at eq
        simp [evalPureRhs,eq,Sym.val,symVals_map,List.getElem?_map,hj]))
    | _ => none
  | .prim op a b =>
    match ha : atom s a, hb : atom s b with
    | some (.lit l),some (.lit m) =>
      if l < 0x8000000000000000 && m < 0x8000000000000000 then
        some (valueOf _ _ (.lit (evalAnfPrim op l m)) (by
          intro ds ρ k; simp [evalPureRhs,atom_val,ha,hb,Sym.val]))
      else none
    | _,_ => none
  | .runtimeCall (.numeric op) as =>
    match h : atoms s as with
    | some [.lit a,.lit b] =>
      if a < 2^62 && b < 2^62 then
        match hv : (RuntimeOp.numeric op).evalPure (some [.scalar a,.scalar b]) with
        | some (.scalar z) =>
          if z < 2^62 then some (valueOf _ _ (.lit z) (by
            intro ds ρ k; simp only [evalPureRhs,atoms_val,h,Option.map_some,List.map_cons,
              List.map_nil,Sym.val,hv]))
          else none
        | _ => none
      else none
    | _ => none
  | .applyN a as =>
    match ha : atom s a, hv : atoms s as with
    | some (.pap f ar cs),some vs =>
      if h : (cs ++ vs).length < ar then
        some ⟨.pap f ar (cs ++ vs),by
          intro ds ρ
          right
          rw [rApply,atom_val,atoms_val,ha,hv]
          have lt : ((cs.map (Sym.val ρ)) ++ vs.map (Sym.val ρ)).length < ar := by simpa using h
          funext i
          cases i with
          | zero => rfl
          | succ i =>
            cases i <;> simp only [later,A,now,Sym.val,symVals_map,evalPureApply,lt,ite_true,Option.map_some,List.map_append]⟩
      else none
    | _,_ => none
  | _ => none

/-- A PAP factory returns in two expression steps. Its captures can
include earlier arguments, or discard them entirely. -/
private theorem factory {rep : SlotRep} {d : AnfFunDecl} {f g ar x : Nat} {cs xs : List Sym} {as : List AnfAtom}
    (hd : src[f]? = some d) (hl : d.params.length = xs.length)
    (hb : d.body = .letVal x (.mkPap g ar as) (.ret (.var x)) rep)
    (ha : atoms (bind [] (d.params.map Prod.fst) xs) as = some cs) (ρ : Store) :
    C src f (xs.map (Sym.val ρ)) = later (later (now (some (.pap g ar (cs.map (Sym.val ρ)))))) := by
  have eq := atoms_val ρ (bind [] (d.params.map Prod.fst) xs) as
  rw [ha,Option.map_some,bind_val] at eq
  change evalPureAtoms (PureEnv.bindMany [] _ _) _ = _ at eq
  rw [Inline.callBody _ _ _ hd _ (by simpa using hl),hb,eLet]
  funext i
  rcases i with _|_|k
  · rfl
  · rfl
  · simp [later,seqR,R,evalPureRhs,eq,eRet,evalPureAtom,lookup,now]

private theorem gatedTwo {v : PureVal} {p : Inline.Post} {z : Run}
    (h : Rel i (p v) z) : Rel i (seqR (later (later (now (some v)))) p) z := by
  constructor
  · rintro (_|_|j) hj y hy
    · contradiction
    · contradiction
    · exact h.1 _ hj _ hy
  · intro j hj y hy
    obtain ⟨k,hk⟩ := h.2 j hj y hy
    refine ⟨k+2,?_⟩
    rintro (_|_|l) hl
    · omega
    · omega
    · exact hk (l+1+1) (by omega)

private structure Saturation (ds : Table) (f ar : Nat) (cs vs : List Sym) where
  target : Nat
  args : List Sym
  ok : ∀ src, Present ds src → ∀ ρ i z, Rel i (later (C src target (args.map (Sym.val ρ)))) z →
    Rel i (A src (.pap f ar (cs.map (Sym.val ρ))) (vs.map (Sym.val ρ))) z

/-- Resolve curried dictionaries while the captures are still symbolic.
Otherwise an overapplication would materialize the dictionary before
the next discovery step and lose the recursive worker edge. -/
private def saturate (ds : Table) : Nat → ∀ (f ar : Nat) (cs vs : List Sym),
    Option (Saturation ds f ar cs vs)
  | 0,_,_,_,_ => none
  | k+1,f,ar,cs,vs => do
    let xs := cs ++ vs
    if h : ar = xs.length then
      return ⟨f,xs,by
        intro src _ ρ i z run
        have len : ar = (cs.map (Sym.val ρ) ++ vs.map (Sym.val ρ)).length := by simpa [xs] using h
        rw [aFull _ _ _ _ _ (Nat.le_of_eq len)]
        simp only [len,List.take_length,List.drop_length,List.isEmpty_nil,ite_true]
        simp only [xs,List.map_append] at run
        rw [show (fun w => now (some w)) = Inline.done from rfl,Inline.seqDone]
        exact run⟩
    else if ho : ar < xs.length then
      match hd : ds[f]? with
      | none => none
      | some d =>
        match hb : d.body with
        | .letVal x (.mkPap g br as) (.ret (.var y)) rep =>
          if hl : d.params.length = (xs.take ar).length ∧ x = y then
            match ha : atoms (bind [] (d.params.map Prod.fst) (xs.take ar)) as with
            | none => none
            | some us =>
              let a ← saturate ds k g br us (xs.drop ar)
              return ⟨a.target,a.args,by
                intro src hp ρ i z run
                have lt : ar < (cs.map (Sym.val ρ) ++ vs.map (Sym.val ρ)).length := by simpa [xs] using ho
                have ne : ((cs.map (Sym.val ρ) ++ vs.map (Sym.val ρ)).drop ar).isEmpty = false := by
                  rw [List.isEmpty_eq_false_iff]; intro he
                  have := congrArg List.length he
                  rw [List.length_drop,List.length_nil] at this; omega
                have body := factory (hp _ _ hd) hl.1 (hl.2.symm ▸ hb) ha ρ
                have step := a.ok src hp ρ _ _ run
                simp only [xs,List.map_take,List.map_drop,List.map_append] at body step
                rw [aFull _ _ _ _ _ (Nat.le_of_lt lt),body]
                simp only [ne,Bool.false_eq_true,ite_false]
                exact (gatedTwo (p := fun w => A src w _) step).left⟩
          else none
        | _ => none
    else none

/-- The generic PAP dispatcher boxes full-width arguments and unboxes
    its result. -/
private def wideWord (l : FieldLayout) : Sym → Bool
  | .ref x => l.wide.contains x
  | .lit z => z ≥ 0x8000000000000000
  | _ => false

/-- For a known immediate, direct argument lowering and the scalar
    branch of the generic word decoder perform the same shift. Preserve
    the boxed path for unknown inputs and the full-width result check. -/
private def narrowArg (l : FieldLayout) (rep : SlotRep) (a : Sym) : Bool :=
  match rep with
  | .rawWord bits => bits ≤ 32 && match a with
    | .ref x => l.scalarParams.contains x
    | .lit z => z < 0x8000000000000000
    | _ => false
  | _ => false

private def sameABI (ds : Table) (l : FieldLayout) (dstWide : Bool) (f : Nat)
    (xs : List Sym) : Bool :=
  ds[f]?.any fun d =>
    let layout := d.layout
    layout.wideResult == dstWide && d.params.length == xs.length &&
      (d.params.zip xs).all fun ((x,_),a) =>
        layout.wide.contains x == wideWord l a || narrowArg l (layout.rep x) a

def action (c : Config) (t : Cursor) (s : Env) (dst : Nat) (r : AnfRhs) : Option (Action c t s r) :=
  match r with
  | .directCall f as => match ha : atoms s as with
    | none => none
    | some xs => do
      return callAction (← edge c t f xs) (by
        intro src _ ρ i z h; rw [rDirect,eTail,atoms_val,ha]; exact h)
  | .applyN a as =>
    match ha : atom s a, hv : atoms s as with
    | some (.pap f ar cs),some vs => do
      let xs := cs ++ vs
      let wide := c.layout.wide.contains dst
      if let some chain := saturate c.ds (c.depth+1) f ar cs vs then
        if !sameABI c.ds t.layout wide chain.target chain.args then
          return ← residual c t s (.applyN a as)
        return callAction (← edge c t chain.target chain.args) (by
          intro src hp ρ i z run
          rw [rApply,atom_val,atoms_val,ha,hv]
          simp only [Option.map_some,Sym.val,symVals_map]
          exact (chain.ok src hp ρ i z run).left)
      else if ho : ar < xs.length ∧ c.abi = true then
        if !sameABI c.ds t.layout false f (xs.take ar) then
          return ← residual c t s (.applyN a as)
        let u ← edge c t f (xs.take ar)
        let v ← materializeArgs true t.slots u.next (xs.drop ar)
        return overAction ho.2 u v (by
          intro src ρ
          have lt : ar < (cs.map (Sym.val ρ) ++ vs.map (Sym.val ρ)).length := by
            simpa [xs] using ho.1
          have ne : ((cs.map (Sym.val ρ) ++ vs.map (Sym.val ρ)).drop ar).isEmpty = false := by
            rw [List.isEmpty_eq_false_iff]; intro he
            have := congrArg List.length he
            rw [List.length_drop,List.length_nil] at this; omega
          rw [rApply,atom_val,atoms_val,ha,hv]
          simp only [Option.map_some,Sym.val,symVals_map,aFull _ _ _ _ _ (Nat.le_of_lt lt),ne,
            Bool.false_eq_true,ite_false,xs,List.map_take,List.map_drop,List.map_append,laterBoth])
      else residual c t s (.applyN a as)
    | _,_ => residual c t s (.applyN a as)
  | r => residual c t s r

variable {e u : AnfExp} {r : AnfRhs} {y : Nat}

theorem liveStable (h : Stable ρ n s) (le : n ≤ m) (v : PureVal) :
    Stable (put ρ m v) (m+1) ((y,.ref m)::s) ∧
    Env.val (put ρ m v) ((y,.ref m)::s) = (Env.val ρ s).bind y v := by
  have he : Ext ρ n (put ρ m v) := fun i hi => by simp [put,show i ≠ m by omega]
  have eq : Env.val (put ρ m v) ((y,.ref m)::s) = (Env.val ρ s).bind y v := by
    change (y,put ρ m v m) :: Env.val (put ρ m v) s = _
    rw [h _ he]; simp [put,PureEnv.bind]
  refine ⟨?_,eq⟩
  intro τ ht
  change (y,τ m) :: Env.val τ s = (y,put ρ m v m) :: Env.val (put ρ m v) s
  rw [ht m (by omega),h _ he,h τ (fun i hi => (ht i (by omega)).trans (he i hi))]

def emitAction {rep : SlotRep} (x : Nat) (a : Action c t s r)
    (child : Trace c ((t.bump a.next).addResult c.layout x r) ((x,.ref a.next)::s) e) :
    Trace c t s (.letVal x r e rep) :=
  ⟨fun idx => a.emit idx (child.out idx),child.state,a.keys ++ child.keys,
    Nat.le_trans a.le (Nat.le_trans (Nat.le_succ _) child.le),by
    intro src os idx i ρ σ js ks calls live hs frame hj
    rw [eLet]
    apply Rel.left
    apply a.ok calls.left live
    intro v τ ht
    obtain ⟨hst,he⟩ := liveStable (y := x) hs a.le v
    rw [← he]
    exact child.ok calls.right ht hst (frame.extend rfl
      (Nat.le_succ_of_le a.le) (fun z hz => by simp [put, Nat.ne_of_lt (Nat.lt_of_lt_of_le hz a.le)])) hj⟩

def emitKnown {rep : SlotRep} (x : Nat) (a : Known s r) (h : inScope t.next a.value)
    (child : Trace c t ((x,a.value)::s) e) : Trace c t s (.letVal x r e rep) :=
  ⟨child.out,child.state,child.keys,child.le,by
    intro src os idx i ρ σ js ks calls live hs frame hj
    have st : Stable ρ t.next ((x,a.value)::s) := by
      intro τ ht
      have eq := stable_args ht [a.value] (by simp [inScopeArgs,h])
      change (x,a.value.val τ) :: Env.val τ s = (x,a.value.val ρ) :: Env.val ρ s
      rw [hs τ ht,(List.cons.inj eq).1]
    have run := child.ok calls live st frame hj
    rw [eLet]
    apply Rel.left
    rcases a.ok src ρ with he | he
    · rw [he]; exact Inline.gated (v := a.value.val ρ) run rfl
    · rw [he]; exact gatedTwo (v := a.value.val ρ) run⟩

def freshVars : Nat → Vars → Vars
  | _,[] => []
  | n,_::ps => n :: freshVars (n+1) ps

@[simp] theorem fresh_len (n : Nat) (ps : Vars) : (freshVars n ps).length = ps.length := by
  induction ps generalizing n <;> simp_all [freshVars]

@[simp] theorem many_next (t : Cursor) (l : SourceLayout) (ps : Vars) :
    (t.many l ps).next = t.next + ps.length := by
  induction ps generalizing t with
  | nil => rfl
  | cons x ps ih => rw [Cursor.many,ih,Cursor.add,List.length_cons]; dsimp only; omega

@[simp] theorem many_labels (t : Cursor) (l : SourceLayout) (ps : Vars) :
    (t.many l ps).labels = t.labels := by
  induction ps generalizing t with
  | nil => rfl
  | cons x ps ih => rw [Cursor.many,ih]; rfl

theorem many_live (h : Live t.slots t.next ρ σ) (l : SourceLayout) (ps : Vars)
    (vs : List PureVal) (hl : ps.length = vs.length) :
    Live (t.many l ps).slots (t.many l ps).next (putFields ρ t.next vs)
      (σ.bindMany (freshVars t.next ps) vs) := by
  induction ps generalizing t σ ρ vs with
  | nil => cases vs <;> first | exact h | contradiction
  | cons x ps ih =>
    cases vs with
    | nil => contradiction
    | cons v vs => exact ih (t := t.add l x) (h.add v) vs (Nat.succ.inj hl)

theorem enter {ps : Vars} (a : Trace c (t.many c.layout ps) (bindFields s t.next ps) e)
    (calls : Oracle c src os idx i a.keys) (live : Live t.slots t.next ρ σ)
    (hs : Stable ρ t.next s) (frame : Frames t ρ js) (hj : Jumps c t src os i js ks)
    (vs : List PureVal) (hl : ps.length = vs.length) :
    Rel i (E src ((Env.val ρ s).bindMany ps vs) js e)
      (E os (σ.bindMany (freshVars t.next ps) vs) ks (a.out idx)) := by
  obtain ⟨ext,hst,he⟩ := fields_ok hs ps vs hl
  rw [← he]
  apply a.ok calls (many_live live _ _ _ hl)
  · rw [many_next]; exact hst
  · exact frame.extend (many_frame ..) (by simp) ext
  · simpa only [Jumps,many_labels,many_pinned] using hj

theorem stableUp (h : Stable ρ n s) (hl : n ≤ m) : Stable ρ m s :=
  fun τ he => h τ (fun i hi => he i (Nat.lt_of_lt_of_le hi hl))

def branch {a : AnfAtom} (ha : atom s a = some (.ref n)) (hn : n ∈ t.slots)
    (l : Trace c t s u) (r : Trace c (t.after l.state) s e) : Trace c t s (.ifScalar a u e) :=
  ⟨fun idx => .ifScalar (.var n) (l.out idx) (r.out idx),r.state,l.keys ++ r.keys,
    Nat.le_trans l.le r.le,by
    intro src os idx i ρ σ js ks calls live hs frame hj
    rw [eIf,eIf,atom_val,ha,evalPureAtom,(live _ hn).2]
    apply Rel.both
    simp only [Option.map_some,Sym.val]
    cases ρ n <;> try exact Rel.const _ _
    dsimp only
    split
    · exact l.ok calls.left live hs frame hj
    · exact r.ok calls.right (live.extend l.le (fun _ _ => rfl)) (stableUp hs l.le) (frame.extend rfl l.le (fun _ _ => rfl)) hj⟩

/-- The join binder is shared by all incoming edges. Only the holes get
slots. A jump supplies those slots iff substituting them reconstructs the
actual arguments, including every capture and every literal. -/
def joinEnv (s : Env) (n : Nat) (ps qs : Vars) (w : Key) :=
  bind s ps (w.pattern.map (Sym.subst ((freshVars n qs).map Sym.ref)))

private theorem fresh_read (ρ τ : Store) (n : Nat) (ps : Vars) (vs : List PureVal)
    (hl : ps.length = vs.length) (ht : Ext (putFields ρ n vs) (n+ps.length) τ) :
    ((freshVars n ps).map Sym.ref).map (Sym.val τ) = vs := by
  induction ps generalizing n ρ vs with
  | nil => cases vs <;> first | rfl | contradiction
  | cons x ps ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      have le := Nat.succ.inj hl
      have ok := (fields_ok (ρ := put ρ n v) (n := n+1) (s := [])
        (fun _ _ => rfl) ps vs le).1
      have eq := (ht n (by simp)).trans (ok n (by omega))
      simp only [freshVars,List.map_cons,Sym.val,eq,put,ite_true,List.cons.injEq,true_and]
      exact ih (put ρ n v) (n+1) vs le (by simpa [putFields,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ht)

private theorem enterJoin (w : Key) (ps qs : Vars) (vs : List PureVal)
    (hl : qs.length = vs.length) (hs : Stable ρ n s) :
    Stable (putFields ρ n vs) (n+qs.length) (joinEnv s n ps qs w) ∧
    Env.val (putFields ρ n vs) (joinEnv s n ps qs w) =
      (Env.val ρ s).bindMany ps (w.actual vs) := by
  have ext := (fields_ok hs qs vs hl).1
  have read (τ : Store) (he : Ext (putFields ρ n vs) (n+qs.length) τ) :
      Env.val τ (joinEnv s n ps qs w) = (Env.val ρ s).bindMany ps (w.actual vs) := by
    rw [joinEnv,bind_val,hs τ (fun i hi => (he i (by omega)).trans (ext i hi))]
    simp only [Key.actual,List.map_map,Function.comp_def,subst_val]
    have hv := fresh_read ρ τ n qs vs hl he
    simp only [List.map_map,Function.comp_def] at hv
    rw [hv]
  have eq := read _ (fun _ _ => rfl)
  exact ⟨fun τ he => (read τ he).trans eq.symm,eq⟩

def joinCode (w : Key) (ps qs : Vars) (layout : SourceLayout)
    (hj : w.fn ∉ t.labels.map Key.fn ++ t.pinned) (hl : w.pattern.length = ps.length)
    (hq : qs.length = w.arity)
    (l : Trace c ((t.push w).many layout qs) (joinEnv s t.next ps qs w) u)
    (r : Trace c ((t.push w).after l.state) s e) : Trace c t s (.jp w.fn ps u e) :=
  have le : t.next ≤ l.state.next := by have := l.le; simp [Cursor.push] at this; omega
  ⟨fun idx => .jp w.fn (freshVars t.next qs) (l.out idx) (r.out idx),r.state,l.keys ++ r.keys,
    Nat.le_trans le r.le,by
    intro src os idx i ρ σ js ks calls live hs frame jumps
    rw [eJp,eJp]
    apply Rel.both
    apply r.ok calls.right (live.extend le (fun _ _ => rfl)) (stableUp hs le)
    · exact (frame.under hj rfl Inline.pin).extend rfl le (fun _ _ => rfl)
    let left : PureJp := ⟨w.fn,ps,Env.val ρ s,u⟩
    let right : PureJp := ⟨w.fn,freshVars t.next qs,σ,l.out idx⟩
    suffices aux : ∀ m, m ≤ i → ∀ us ws,
        Inline.Pin (w.fn :: (t.labels.map Key.fn ++ t.pinned)) (left::js) us →
        Inline.Pin (w.fn :: t.labels.map Key.fn) (right::ks) ws →
        ∀ v ∈ w :: t.labels, ∀ vs, v.arity = vs.length →
          Rel m (later (J src us v.fn (v.actual vs))) (later (J os ws v.fn vs)) from
      aux i (Nat.le_refl _)
    intro m
    induction m with
    | zero => exact fun _ _ _ _ _ _ _ _ _ => Rel.zero ..
    | succ m ih =>
      intro hi us ws hp hp' v hv vs len
      rcases List.mem_cons.mp hv with rfl|hv
      · have eu := hp v.fn (by simp)
        have ew := hp' v.fn (by simp)
        simp only [left,right,findJ,List.find?_cons,beq_self_eq_true] at eu ew
        simp only [J,findJ,eu,ew,Key.actual,List.length_map,hl,fresh_len,hq,len,beq_self_eq_true,ite_true]
        apply Rel.step
        obtain ⟨hst,he⟩ := enterJoin v ps qs vs (hq.trans len) hs
        unfold Key.actual at he
        rw [← he]
        apply l.ok (calls.left.down (by omega)) (many_live (t := t.push v) live layout _ _ (hq.trans len))
        · rw [many_next]; exact hst
        · exact (frame.under hj rfl hp).extend (many_frame ..) (by simp) (fields_ok hs qs vs (hq.trans len)).1
        · simp only [Jumps,many_labels,many_pinned,Cursor.push,List.map_cons,List.cons_append]
          intro us' ws' h1 h2
          exact ih (by omega) us' ws' (fun z hz => (h1 z hz).trans (hp z hz))
            (fun z hz => (h2 z hz).trans (hp' z hz))
      · exact (jumps us ws (Inline.unpin hp hj) (Inline.unpin hp' (fun h => hj (List.mem_append_left _ h))) v hv vs len).weaken hi⟩

def jumpCode (w : Key) (as : List AnfAtom) (hj : w ∈ t.labels)
    (ha : atoms s as = some xs) (he : w.pattern.map (Sym.subst ys) = xs)
    (hl : w.arity = ys.length) (a : Emit t.slots t.next ys) : Trace c t s (.jmp w.fn as) :=
  ⟨fun _ => a.wrap (.jmp w.fn a.args),t.bump a.next,[],a.le,by
    intro src os idx i ρ σ js ks _ live _ _ jumps
    obtain ⟨τ,_,hw,hv⟩ := a.ok live
    apply hw
    rw [eJmp,eJmp,atoms_val,ha,hv τ (fun _ _ => rfl)]
    have eq : w.actual (ys.map (Sym.val ρ)) = xs.map (Sym.val ρ) := by
      rw [← he,List.map_map]
      exact List.map_congr_left fun x _ => (subst_val ρ ys x).symm
    rw [Option.map_some,← eq]
    exact jumps js ks Inline.pin Inline.pin w hj _ (by simpa using hl)⟩

/-- For a non-recursive result join we may also resume directly in each
arm. This allows different constructor tags (or different PAP targets)
at different exits. Discharge the frame before visiting the continuation,
so a back edge cannot accidentally use this rule. -/
def deferJoin (j : Nat) (ps : Vars) (hj : j ∉ t.labels.map Key.fn ++ t.pinned)
    (a : Trace c {t with frame := some ⟨j,ps,s,u⟩, pinned := j::t.pinned} s e) : Trace c t s (.jp j ps u e) :=
  ⟨a.out,a.state,a.keys,a.le,by
    intro src os idx i ρ σ js ks calls live hs _ jumps
    rw [eJp]
    apply Rel.left
    apply a.ok calls live hs
    · intro f hf τ ht
      cases hf
      simp [findJ,hs τ ht]
    · intro us ws hu hw
      apply jumps us ws _ hw
      intro z hz
      have mem : z ∈ t.labels.map Key.fn ++ j::t.pinned := by
        simp only [List.mem_append,List.mem_cons] at *
        exact hz.imp_right Or.inr
      rw [hu _ mem]
      have ne : j ≠ z := by grind
      simp [findJ,ne]⟩

def resumeJoin (f : Frame) (as : List AnfAtom) (hf : t.frame = some f)
    (ha : atoms s as = some xs) (hl : f.ps.length = xs.length)
    (a : Trace c {t with frame := none} (bind f.env f.ps xs) f.body) :
    Trace c t s (.jmp f.id as) :=
  ⟨a.out,a.state,a.keys,a.le,by
    intro src os idx i ρ σ js ks calls live hs frame jumps
    have eq := frame f hf ρ (fun _ _ => rfl)
    have st : Stable ρ t.next (bind f.env f.ps xs) := by
      intro τ ht
      have cap := (frame f hf τ ht).symm.trans eq
      have vs := atoms_val τ s as
      rw [hs τ ht,atoms_val,ha,Option.map_some,Option.map_some] at vs
      rw [bind_val,bind_val,Option.some.inj vs]
      exact congrArg (fun p : PureJp => p.declEnv.bindMany f.ps (xs.map (Sym.val τ)))
        (Option.some.inj cap)
    have run := a.ok calls live st (by simp [Frames]) jumps
    rw [bind_val] at run
    rw [eJmp,atoms_val,ha]
    simp only [Option.map_some,Option.elim,J,eq,List.length_map,hl,beq_self_eq_true,ite_true]
    exact run.left⟩

mutual
private def hasJoin : AnfExp → Bool
  | .jp .. => true
  | .ifScalar _ a b => hasJoin a || hasJoin b
  | .letVal _ _ e _ => hasJoin e
  | .cases _ as d => hasJoinArms as || (match d with | none => false | some e => hasJoin e)
  | _ => false
private def hasJoinArms : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ e :: es => hasJoin e || hasJoinArms es
end

private def consumer (x : Nat) : AnfExp → Bool
  | .cases y .. | .letVal _ (.applyN (.var y) _) _ _ | .letVal _ (.projField y _) _ _
  | .ifScalar (.var y) .. | .ret (.var y) => x == y
  | .letVal _ _ e _ | .jp _ _ _ e => consumer x e
  | _ => false

private def straight : AnfExp → Bool
  | .letVal _ _ b _ => straight b
  -- Opening a record adds field binders but no second path to the
  -- result join. Its continuation can still be resumed exactly once.
  | .cases _ [.mk _ false _ b] none => straight b
  | .jmp .. => true
  | _ => false

/-- A cheap forward analysis proposes the common spine. It need not
establish scope or liveness. The emitter checks the proposal at each
edge, including jumps through nested lexical blocks. -/
private def agree : Nat → Sym → Sym → Sym
  | 0,_,_ => .ref 0
  | k+1,x,y => match x,y with
    | .box t us,.box t' vs =>
      if t == t' && us.length == vs.length then .box t (us.zipWith (agree k) vs) else .ref 0
    | .pap f ar us,.pap g br vs =>
      if f == g && ar == br && us.length == vs.length then
        .pap f ar (us.zipWith (agree k) vs) else .ref 0
    | .lit a,.lit b => if a == b then x else .ref 0
    | _,_ => .ref 0

private def incoming (c : Config) (j : Nat) : Nat → Env → AnfExp → List (List Sym)
  | 0,_,_ => []
  | k+1,s,e =>
    let go := incoming c j k
    match e with
    | .jmp id as => if id == j then (atoms s as).toList else []
    | .letVal x r b _ => go ((x,((known c s x r).map Known.value).getD (.ref 0))::s) b
    | .ifScalar _ l r => go s l ++ go s r
    | .jp id ps u b => if id == j then [] else go (bindFields s 0 ps) u ++ go s b
    | .cases _ as d => as.flatMap (fun (.mk _ _ ps e) => go (bindFields s 0 ps) e) ++
        (d.toList.flatMap (go s))
    | _ => []

private def spine (c : Config) (j : Nat) (ps : Vars) (s : Env) (u e : AnfExp) (k : Nat) : Key :=
  let generic := plain j ps.length
  if ps.any c.layout.wide.contains then generic else
  match incoming c j k s e with
  | [] => generic
  | xs::rest =>
    let meet := fun (l r : List Sym) => l.zipWith (agree c.depth) r
    let start := rest.foldl meet xs
    -- Most lexical joins have no back edge. Stop as soon as a round
    -- produces the same arguments that were used to compute its edges.
    let rec refineArgs : Nat → List Sym → List Sym
      | 0,p => p
      | n+1,p =>
        let next := (incoming c j k (bind s ps p) u).foldl meet p
        if next == p then p else refineArgs n next
    let final := refineArgs c.depth start
    let (pattern,vs) := splitArgs true c.depth 0 final
    if pattern.length == ps.length && vs.length ≤ 255 then ⟨j,pattern,vs.length⟩ else generic

private def holes : Nat → List Sym → List Sym → Option (List Sym)
  | _,[],[] => some []
  | k+1,p::ps,x::xs => do
    let head ← match p,x with
      | .ref _,_ => some [x]
      | .lit _,_ => some []
      | .box _ us,.box _ vs | .pap _ _ us,.pap _ _ vs => holes k us vs
      | _,_ => none
    return head ++ (← holes k ps xs)
  | _,_,_ => none

structure TraceArms (c : Config) (t : Cursor) (s : Env) (as : List AnfAlt) (d : Option AnfExp) where
  out : Index → List AnfAlt
  other : Index → Option AnfExp
  state : Cursor
  keys : List Key
  le : t.next ≤ state.next
  ok : ∀ {src os idx i ρ σ js ks}, Oracle c src os idx i keys →
    Live t.slots t.next ρ σ → Stable ρ t.next s → Frames t ρ js → Jumps c t src os i js ks → ∀ v,
    Rel i (branches src (Env.val ρ s) js v as d) (branches os σ ks v (out idx) (other idx))

variable {as : List AnfAlt} {d : Option AnfExp}
def armCode (tag : UInt16) (sc : Bool) (ps : Vars)
    (l : Trace c (t.many c.layout ps) (bindFields s t.next ps) e)
    (r : TraceArms c (t.after l.state) s as d) : TraceArms c t s (.mk tag sc ps e :: as) d :=
  have le : t.next ≤ l.state.next := by have := l.le; rw [many_next] at this; omega
  ⟨fun idx => .mk tag sc (freshVars t.next ps) (l.out idx) :: r.out idx,r.other,
    r.state,l.keys ++ r.keys,Nat.le_trans le r.le,by
    intro src os idx i ρ σ js ks calls live hs frame hj v
    have rest := r.ok calls.right (live.extend le (fun _ _ => rfl)) (stableUp hs le) (frame.extend rfl le (fun _ _ => rfl)) hj v
    have arm := enter l calls.left live hs frame hj
    have he : (freshVars t.next ps).isEmpty = ps.isEmpty := by cases ps <;> rfl
    unfold branches at rest ⊢
    cases sc <;> cases v <;> simp only [findMatchingPureAlt,fresh_len,he] <;> try exact rest
    · rename_i u fields
      by_cases hb : (u == tag && ps.length == fields.length) = true <;> simp only [hb,↓reduceIte]
      · exact arm _ (eq_of_beq (Bool.and_eq_true_iff.mp hb).2)
      · exact rest
    · rename_i z
      by_cases hb : (z == tag.toUInt64 && ps.isEmpty) = true <;> simp only [hb,↓reduceIte]
      · have hn := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp hb).2
        subst ps
        exact arm [] rfl
      · exact rest⟩

def staticCase {x : Nat} {v : Sym} {s' : Env} (hx : atom s (.var x) = some v)
    (hn : ∀ i, v ≠ .ref i) (h : selectStatic s v d as = some (s',e))
    (a : Trace c t s' e) : Trace c t s (.cases x as d) :=
  ⟨a.out,a.state,a.keys,a.le,by
    intro src os idx i ρ σ js ks calls live hs frame hj
    have he := arm_val ρ hn h
    have st : Stable ρ t.next s' := by
      intro τ ht
      have ht' := arm_val τ hn h
      rw [hs τ ht,atom_stable hs hx τ ht,he] at ht'
      exact (Prod.mk.inj (Option.some.inj ht')).1.symm
    have eq := atom_val ρ s (.var x)
    rw [evalPureAtom,hx] at eq
    rw [eCases,eq]
    apply Rel.left
    simp only [Option.map_some,Option.elim,branches]
    unfold selectPure at he
    cases hf : findMatchingPureAlt (v.val ρ) as with
    | none =>
      rw [hf] at he
      cases d <;> simp only [Option.map_none,Option.map_some,reduceCtorEq,
        Option.some.injEq,Prod.mk.injEq] at he
      obtain ⟨hv,rfl⟩ := he
      simp only [hv]
      exact a.ok calls live st frame hj
    | some hit =>
      obtain ⟨ps,vs,b⟩ := hit
      rw [hf] at he
      obtain ⟨hv,rfl⟩ := Prod.mk.inj (Option.some.inj he)
      simp only [hv]
      exact a.ok calls live st frame hj⟩

abbrev Visit (c : Config) := ∀ (t : Cursor) (s : Env) (e : AnfExp), Option (Trace c t s e)

def driveArms (go : Visit c) (t : Cursor) (s : Env) (as : List AnfAlt) (d : Option AnfExp) :
    Option (TraceArms c t s as d) :=
  match as with
  | [] => match d with
    | none => some ⟨fun _ => [],fun _ => none,t,[],Nat.le_refl _,by
        intro _ _ _ _ _ _ _ _ _ _ _ _ _ _; exact Rel.const _ _⟩
    | some e => do
      let a ← go t s e
      return ⟨fun _ => [],fun i => some (a.out i),a.state,a.keys,a.le,by
        intro _ _ _ _ _ _ _ _ calls h hs frame hj _; exact a.ok calls h hs frame hj⟩
  | .mk tag sc ps e :: rest => do
    let a ← go (t.many c.layout ps) (bindFields s t.next ps) e
    return armCode tag sc ps a (← driveArms go (t.after a.state) s rest d)

def driveCase (go : Visit c) (t : Cursor) (s : Env) (x : Nat) (as : List AnfAlt)
    (d : Option AnfExp) : Option (Trace c t s (.cases x as d)) := do
  match hx : atom s (.var x) with
  | none => none
  | some v =>
    if hn : (match v with | .ref _ => false | _ => true) = true then
      match he : selectStatic s v d as with
      | none => none
      | some (s',e) => return staticCase hx (by intro i eq; subst v; contradiction) he (← go t s' e)
    else
      match hv : v with
      | .ref i =>
        if hi : i ∈ t.slots then
          let a ← driveArms go t s as d
          return ⟨fun idx => .cases i (a.out idx) (a.other idx),a.state,a.keys,a.le,by
            intro src os idx n ρ σ js ks calls live hs frame hj
            have eq := atom_val ρ s (.var x)
            rw [evalPureAtom,hx,hv] at eq
            rw [eCases,eCases,eq,(live i hi).2]
            exact (a.ok calls live hs frame hj (ρ i)).both⟩
        else none
      | _ => none

def redirect (w : Key) (j : Nat) (as : List AnfAtom) (t : Cursor) (s : Env) (c : Config) :
    Option (Trace c t s (.jmp j as)) := do
  if hj : w ∈ t.labels ∧ w.fn = j then
    match ha : atoms s as with
    | none => none
    | some xs =>
      let ys ← holes 512 w.pattern xs
      if he : w.pattern.map (Sym.subst ys) = xs ∧ w.arity = ys.length then
        let a ← materializeArgs c.abi t.slots t.next ys
        return hj.2 ▸ jumpCode w as hj.1 ha he.1 he.2 a
      else none
  else none

/-- A speculative join can retry its entire continuation in the ordinary
ABI. Limit nesting of those choices independently of expression depth.
Each path still needs its own successful Trace. -/
def drive (c : Config) (fuseCases : Bool) (tries : Nat) : Nat → Visit c
  | 0,_,_,_ => none
  | k+1,t,s,e =>
    let go := drive c fuseCases tries k
    match e with
    | .ret x => do
      match hx : atom s x with
      | none => none
      | some v =>
        let a ← materialize c.abi t.slots t.next v
        let [y] := a.args | none
        if he : a.args = [y] then
          return ⟨fun _ => a.wrap (.ret y),t.bump a.next,[],a.le,by
            intro src os idx n ρ σ js ks _ live _ _ _
            obtain ⟨τ,_,hw,ha⟩ := a.ok live
            apply hw
            have hh := ha τ (fun _ _ => rfl)
            rw [he,evalPureAtoms,evalPureAtoms] at hh
            rw [eRet,eRet,atom_val,hx]
            cases hy : evalPureAtom τ y <;> rw [hy] at hh <;> cases hh
            exact (Rel.const _ _).both⟩
        else none
    | .letVal x r e rep => do
      match known c s x r with
      | some v =>
        if h : inScope t.next v.value then
          return emitKnown x v h (← go t ((x,v.value)::s) e)
        else none
      | none =>
        let a ← action c t s x r
        return emitAction x a (← go ((t.bump a.next).addResult c.layout x r) ((x,.ref a.next)::s) e)
    | .tailCall f args => do
      match ha : atoms s args with
      | none => none
      | some xs =>
        let a ← edge c t f xs true
        return ⟨fun idx => a.wrap (.tailCall (a.target idx) a.args),t.bump a.next,a.keys,a.le,by
          intro src os idx n ρ σ js ks calls live _ _ _
          obtain ⟨τ,ht,hw,hv⟩ := a.ok calls live
          apply hw
          have run := hv τ (fun _ _ => rfl)
          rw [rDirect,eTail] at run
          rw [eTail,eTail,atoms_val,ha]
          exact run⟩
    | .jmp j as => do
      match hf : t.frame with
      | some f =>
        if hj : f.id = j then
          match ha : atoms s as with
          | none => none
          | some xs =>
            if hl : f.ps.length = xs.length then
              let a ← go {t with frame := none} (bind f.env f.ps xs) f.body
              return hj ▸ resumeJoin f as hf ha hl a
            else none
        else
          let some w := t.labels.find? (·.fn == j) | none
          redirect w j as t s c
      | none =>
        let some w := t.labels.find? (·.fn == j) | none
        redirect w j as t s c
    | .jp j ps u e =>
      let go := drive c fuseCases (tries - 1) k
      let attempt : Key → Vars → SourceLayout → Option (Trace c t s (.jp j ps u e)) := fun (w : Key) (qs : Vars) (layout : SourceLayout) => do
        if hj : w.fn ∉ t.labels.map Key.fn ++ t.pinned ∧ w.fn = j ∧ w.pattern.length = ps.length ∧
            qs.length = w.arity then
          let a ← go ((t.push w).many layout qs) (joinEnv s t.next ps qs w) u
          let b ← go ((t.push w).after a.state) s e
          return (hj.2.1 ▸ joinCode w ps qs layout hj.1 hj.2.2.1 hj.2.2.2 a b : Trace c t s (.jp j ps u e))
        else none
      let w := if tries == 0 then plain j ps.length else spine c j ps s u e k
      let normal := plain j ps.length
      let shared := fun _ : Unit =>
        if w == normal then attempt normal ps c.layout else
        attempt w (List.range w.arity) {} <|> attempt normal ps c.layout
      if hj : j ∉ t.labels.map Key.fn ++ t.pinned then
        -- A nested producer can feed a case directly. The frame proof
        -- also covers jumps under other labels. Charge only residual
        -- syntax after the known branches have disappeared.
        let useCase := fuseCases && (match ps,u with
          | [x],.cases y .. | [x],.letVal _ (.applyN (.var y) _) _ _ =>
            x == y && Inline.size u ≤ 120
          | _,_ => false)
        if tries > 0 && t.frame.isNone && !(ps.any c.layout.wide.contains) &&
            (useCase || (!hasJoin e && (straight e ||
              (ps.any (consumer · u) && Inline.size u ≤ (if hasJoin u then 52 else 28))))) &&
            (incoming c j k (bindFields s 0 ps) u).isEmpty then
          (do
            let a ← go {t with frame := some ⟨j,ps,s,u⟩, pinned := j::t.pinned} s e
            -- Resuming a join once per arm can multiply its entire
            -- continuation. Keep the shared join when the residual
            -- tree no longer fits, even outside case fusion.
            let residual := Inline.size (a.out Key.fn)
            guard (residual ≤ Inline.bodyLimit &&
              (!useCase || residual ≤ Inline.size u + Inline.size e + 4))
            return deferJoin j ps hj a) <|> shared ()
        else shared ()
      else none
    | .cases x as d => driveCase go t s x as d
    | .ifScalar a u e => do
      match ha : atom s a with
      | some (.ref i) =>
        if hn : i ∈ t.slots then
          let l ← go t s u
          return branch ha hn l (← go (t.after l.state) s e)
        else none
      | some (.lit z) =>
        let l ← go t s (if z != 0 then u else e)
        return ⟨l.out,l.state,l.keys,l.le,by
          intro src os idx n ρ σ js ks calls live hs frame hj
          rw [eIf,atom_val,ha]
          exact (l.ok calls live hs frame hj).left⟩
      | _ => none
    | _ => none

theorem initLive (vs : List PureVal) (len : n = vs.length) :
    Live (List.range n) n (store vs) (PureEnv.bindMany [] (List.range n) vs) := by
  intro j hj
  have lt := List.mem_range.mp hj
  refine ⟨lt,?_⟩
  have h := readParams [] (List.nodup_range (n := n)) (vs := vs) (by simp [len])
  have atIdx {as : List AnfAtom} {ws : List PureVal} {τ : PureEnv}
      (h : evalPureAtoms τ as = some ws) (i : Nat) (hi : i < as.length) :
      evalPureAtom τ as[i] = ws[i]? := by
    induction as generalizing ws i with
    | nil => contradiction
    | cons a as ih =>
      rw [evalPureAtoms] at h
      split at h <;> try contradiction
      next ha hb =>
        cases h
        cases i with
        | zero => exact ha
        | succ i => exact ih hb i (by simpa using hi)
  have he := atIdx h j (by simpa using lt)
  have hv : j < vs.length := by omega
  simpa [evalPureAtom,store,hv] using he

-- Preserve the complete representation of each residual argument.
-- A PAP capture uses its callee's formal, not its parent's ABI.
mutual
private def captureSlots (ds : Table) : Sym → List (AnfVar × SlotRep × Bool)
  | .pap f _ cs =>
    match ds[f]? with
    | none => []
    | some d => remapSlots ds (d.params.map Prod.fst) d.signature cs
  | .box _ xs => remapSlots ds [] {} xs
  | _ => []

private def remapSlots (ds : Table) (ps : Vars) (l : FieldLayout) :
    List Sym → List (AnfVar × SlotRep × Bool)
  | [] => []
  | x::xs =>
    let rest := remapSlots ds ps.tail l xs
    match x with
    | .ref y =>
      match ps.head?.bind (fun i => l.slots.lookup i) with
      | some slot => (y,slot)::rest
      | none => rest
    | other => captureSlots ds other ++ rest
end

def initLayout (ds : Table) (d : AnfFunDecl) (w : Key) : FieldLayout :=
  {d.signature with slots := remapSlots ds (d.params.map Prod.fst) d.signature w.pattern}

def initial (ds : Table) (d : AnfFunDecl) (w : Key) : Cursor :=
  ⟨List.range w.arity,w.arity,[],initLayout ds d w,none,[]⟩

def formals (w : Key) := (List.range w.arity).map (fun i => (i,BorrowMode.owned))

structure Worker (ds : Table) (abi : Bool) (d : AnfFunDecl) (w : Key) where
  out : Index → AnfFunDecl
  keys : List Key
  arity : ∀ idx, (out idx).params.length = w.arity
  ok : ∀ {src os idx i}, Oracle ⟨ds,abi,0,{},fun _ => false,none,0,none⟩ src os idx i keys → ∀ vs, w.arity = vs.length →
    Rel i (E src (PureEnv.bindMany [] (d.params.map Prod.fst) (w.actual vs)) [] d.body)
      (E os (PureEnv.bindMany [] ((out idx).params.map Prod.fst) vs) [] (out idx).body)

-- Symbols refer to residual arguments by position. A closure in a
-- specialization pattern refers to its source, never to a module slot.
mutual
private def symKey (ds : Table) : Sym → Option UInt64
  | .ref i => some (mixHash 1 (hash i))
  | .lit n => some (mixHash 2 n)
  | .box t xs => do return mixHash (mixHash 3 (hash t)) (← patternKey ds xs)
  | .pap f a xs => do
    let o ← (← ds[f]?).origin
    return mixHash (mixHash 4 (hash (o,a))) (← patternKey ds xs)

private def patternKey (ds : Table) : List Sym → Option UInt64
  | [] => some 0
  | x :: xs => do return mixHash (← symKey ds x) (← patternKey ds xs)
end

private def workerOrigin (ds : Table) (d : AnfFunDecl) (w : Key) : Option WorkerOrigin := do
  let o ← d.origin
  if w = plain w.fn w.arity then return o
  return o.specialize "spec" (mixHash (hash w.arity) (← patternKey ds w.pattern))

/-- A closure and its enclosing worker may both move. The callback's
    source identity and the order of its captures are unchanged. -/
theorem workerOrigin_reindex (d callback other : AnfFunDecl) :
    workerOrigin [callback,d] d ⟨1,[.pap 0 2 [.ref 0]],1⟩ =
    workerOrigin [other,callback,d] d ⟨2,[.pap 1 2 [.ref 0]],1⟩ := by
  rfl

def worker (ds : Table) (abi : Bool) (l : Limits) (d : AnfFunDecl) (w : Key)
    (choose : Key → Bool := fun _ => false) : Option (Worker ds abi d w) := do
  guard (d.signature.returns.isNone && w.arity ≤ 255)
  -- A returned allocation with no consumer is already in residual form.
  if abi && w = plain w.fn w.arity then
    match d.body with
    | .letVal _ (.mkPap ..) (.ret _) _ | .letVal _ (.ctorBox ..) (.ret _) _ => none
    | _ => pure ()
  if hs : inScopeArgs w.arity w.pattern then
    let c : Config := ⟨ds,abi,l.depth,.ofLayout d.layout,choose,
      (if w = plain w.fn w.arity then none else some w.fn),w.arity,recycleAt w.fn d⟩
    -- A speculative join may have to replay its continuation. Scale
    -- the nesting allowance with the local driver and residual budgets.
    let tries := (min l.budget Inline.bodyLimit).log2
    -- Depth fuel restarts at sibling arms. Bound their combined
    -- expansion, retrying with shared joins before declining a worker.
    -- Large source bodies may still shrink or retain their original size.
    let run := fun n => drive c l.fuseCases n l.budget (initial ds d w)
      (bind [] (d.params.map Prod.fst) w.pattern) d.body
    let a ← run tries
    let fits := fun cost => cost ≤ Inline.bodyLimit || cost ≤ Inline.size d.body
    let a ← if fits (Inline.size (a.out Key.fn)) then some a else do
      let shared ← run 0
      guard (fits (Inline.size (shared.out Key.fn)))
      pure shared
    let out := fun idx => {d with
      name := if w = plain w.fn w.arity then d.name else d.name ++ "_spec_" ++ toString (idx w)
      origin := workerOrigin ds d w
      body := a.out idx
      params := formals w
      nextFreshId := a.state.next
      signature := a.state.layout}
    return ⟨out,a.keys,by simp [out,formals],by
      intro src os idx i calls vs hl
      have run := a.ok (src := src) (os := os) (idx := idx) (i := i) (js := []) (ks := []) calls
        (initLive vs hl) (stable_params _ _ hs) (by simp [Frames,initial]) (by simp [Jumps,initial])
      rw [bind_val] at run
      have eq : (formals w).map Prod.fst = List.range w.arity := by simp [formals,Function.comp_def]
      simp only [out,eq]
      exact run⟩
  else none

/-- ABI-preserving emission is also the post-inline simplifier. It works
    independently on each body, including functions supplied by input PAPs. -/
-- This ABI-only use never accepts an outgoing specialization key. Its
-- placeholder ordinal cannot select a self edge. Hybrid discovery and
-- emission instead pass the real caller ordinal to both worker runs.
def simplifyDecl (ds : Table) (l : Limits) (d : AnfFunDecl) : AnfFunDecl :=
  match worker ds true l d (plain 0 d.params.length) with
  | some a => if a.keys.isEmpty then a.out Key.fn else d
  | none => d

def simplify (m : AnfModule) (l : Limits := {}) : AnfModule :=
  {m with funcs := m.funcs.map (simplifyDecl m.funcs l)}

/-- Revisit only affected callers after a sparse transformation. The mask
selects function ordinals. Skipped declarations keep their original bodies. -/
def simplifyAt (ds : Table) (l : Limits) (selected : Nat → Bool) : Table :=
  ds.mapIdx fun f d => if selected f then simplifyDecl ds l d else d

theorem simplifyAtCorrect (ds : Table) (l : Limits) (selected : Nat → Bool) :
    Inline.Correct ds (simplifyAt ds l selected) := by
  intro n h b f vs
  unfold C evalPureModule
  have atf : (simplifyAt ds l selected)[f]? =
      ds[f]?.map (fun d => if selected f then simplifyDecl ds l d else d) :=
    List.getElem?_mapIdx
  rw [atf]
  cases ds[f]? with
  | none => exact Rel.const _ _
  | some d =>
    by_cases hs : selected f = true
    case neg =>
      by_cases hl : d.params.length = vs.length
      · simp [hs,hl]; exact b _ _ _
      · simp [hs,hl]; exact Rel.const _ _
    simp only [Option.map_some,hs,ite_true,simplifyDecl]
    cases worker ds true l d (plain 0 d.params.length) with
    | none =>
      by_cases hl : d.params.length = vs.length
      · simp [hl]; exact b _ _ _
      · simp [hl]; exact Rel.const _ _
    | some a =>
      by_cases hk : a.keys.isEmpty = true
      · have ar : (a.out Key.fn).params.length = d.params.length := a.arity _
        by_cases hl : d.params.length = vs.length
        · simp only [hk,ite_true,ar,hl,beq_self_eq_true]
          have run := a.ok (src := ds) (idx := Key.fn) (os := simplifyAt ds l selected) (i := n)
            ⟨fun _ => h,fun _ _ h => h,by rw [List.isEmpty_iff.mp hk]; simp⟩ vs hl
          have he : (plain 0 d.params.length).actual vs = vs := by
            change (inputs d.params.length).map _ = _
            rw [hl,inputs_val]
          rw [he] at run
          exact run
        · simp [hk,ar,hl]; exact Rel.const _ _
      · by_cases hl : d.params.length = vs.length
        · simp [hk,hl]; exact b _ _ _
        · simp [hk,hl]; exact Rel.const _ _

theorem simplifyCorrect (ds : Table) (l : Limits) :
    Inline.Correct ds (ds.map (simplifyDecl ds l)) := by
  have all : simplifyAt ds l (fun _ => true) = ds.map (simplifyDecl ds l) := by
    apply List.ext_getElem?
    intro i
    simp [simplifyAt]
  rw [← all]
  exact simplifyAtCorrect ds l _

theorem simplify_sound (m : AnfModule) (l : Limits) (args : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m args = some v) ↔
      (∃ j, evalPureModule j (simplify m l) args = some v) :=
  Inline.equivalent (fun n => (Inline.simulation (simplifyCorrect m.funcs l) n).2.1 m.entryFunc args) v

structure Item (ds : Table) where
  key : Key
  decl : AnfFunDecl
  lookup : ds[key.fn]? = some decl
  len : decl.params.length = key.pattern.length
  code : Worker ds false decl key

def position (ws : List (Item ds)) : Index := (ws.map Item.key).idxOf
def table (ws : List (Item ds)) : Table := ws.map fun a => a.code.out (position ws)

def Closed (ws : List (Item ds)) :=
  ∀ a ∈ ws, ∀ w ∈ a.code.keys, w ∈ ws.map Item.key

theorem placed (ws : List (Item ds)) {w : Key} (hw : w ∈ ws.map Item.key) :
    ∃ a ∈ ws, a.key = w ∧ (table ws)[position ws w]? = some (a.code.out (position ws)) := by
  have lt : position ws w < ws.length := by
    have h := List.idxOf_lt_length_iff.mpr hw
    simpa [position] using h
  refine ⟨ws[position ws w],List.getElem_mem _,?_,?_⟩
  · simpa only [position,List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hw)
  · simp [table,lt]

theorem linked {ws : List (Item ds)} (closed : Closed ws) (i : Nat) :
    ∀ w ∈ ws.map Item.key, ∀ vs, w.arity = vs.length →
      Rel i (C ds w.fn (w.actual vs)) (C (table ws) (position ws w) vs) := by
  induction i with
  | zero => exact fun _ _ _ _ => Rel.zero ..
  | succ i ih =>
    intro w hw vs len
    obtain ⟨a,ha,rfl,ho⟩ := placed ws hw
    rw [Inline.callBody ds _ _ a.lookup _ (by simp [Key.actual,a.len]),
      Inline.callBody _ _ _ ho _ ((a.code.arity _).trans len)]
    exact a.code.ok (src := ds) ⟨by simp,fun _ _ h => h,fun k hk xs h => (ih k (closed a ha k hk) xs h).step⟩ vs len

theorem entry_sound {ws : List (Item ds)} (closed : Closed ws) (f : Nat) (d : AnfFunDecl)
    (hd : ds[f]? = some d) (hw : plain f d.params.length ∈ ws.map Item.key)
    (args : List PureVal) (v : PureVal) :
    (∃ i, C ds f args i = some v) ↔
    (∃ j, C (table ws) (position ws (plain f d.params.length)) args j = some v) := by
  apply Inline.equivalent
  intro i
  by_cases len : d.params.length = args.length
  · have t := linked closed i _ hw args len
    have he : (plain f d.params.length).actual args = args := by
      change (inputs d.params.length).map _ = _
      rw [len,inputs_val]
    rw [he] at t
    exact t
  · obtain ⟨a,_,hk,ho⟩ := placed ws hw
    have ar : (a.code.out (position ws)).params.length = d.params.length :=
      (a.code.arity _).trans (congrArg Key.arity hk)
    unfold C evalPureModule
    simp [hd,ho,ar,len]
    exact Rel.const _ _

/-- The pending queue and the reversed output partition the discovered
    worker keys. Extending the queue establishes closure by construction. -/
def pending (todo : List Key) (acc : List (Item ds)) (w : Key) :=
  w ∈ todo ∨ w ∈ acc.map Item.key

def extend (done : List Key) (todo : List Key) (w : Key) :=
  if done.contains w || todo.contains w then todo else todo ++ [w]

theorem extend_mem (todo done ks : List Key) (w : Key)
    (h : w ∈ todo ∨ w ∈ done ∨ w ∈ ks) :
    w ∈ ks.foldl (extend done) todo ∨ w ∈ done := by
  induction ks generalizing todo with
  | nil => simpa using h
  | cons x ks ih =>
    apply ih
    simp only [List.mem_cons] at h
    unfold extend
    split
    · next hx =>
      simp only [Bool.or_eq_true,List.contains_iff_mem] at hx
      grind
    · simp only [List.mem_append,List.mem_singleton]; grind

structure Collected (ds : Table) (todo : List Key) (acc : List (Item ds)) where
  items : List (Item ds)
  closed : Closed items
  covers : ∀ w, pending todo acc w → w ∈ items.map Item.key

def ready (todo : List Key) (acc : List (Item ds)) :=
  ∀ a ∈ acc, ∀ w ∈ a.code.keys, pending todo acc w

/-- A trace without table reads can be transported to any caller. The
    equation covers the complete symbolic driver, including failure. -/
abbrev Direct (l : Limits) (d : AnfFunDecl) (w : Key) :=
  {a // worker [] false l d w = some a}

structure DirectRow (l : Limits) where
  decl : AnfFunDecl
  key : Key
  trace : Direct l decl key

abbrev Resolve (l : Limits) := (d : AnfFunDecl) → (w : Key) → Option (Direct l d w)

def traceDirect (l : Limits) : Resolve l := fun d w => (worker [] false l d w).attach

private def importDirect (ds : Table) {l : Limits} {d : AnfFunDecl} {w : Key}
    (a : Direct l d w) : Worker ds false d w :=
  ⟨a.val.out,a.val.keys,a.val.arity,fun h => a.val.ok ⟨h.1,by simp [Present],h.2.2⟩⟩

private def collectWith (ds : Table) (l : Limits) (resolve : Resolve l) (small : Bool) :
    Nat → (todo : List Key) → (acc : List (Item ds)) →
    ready todo acc → Option (Collected ds todo acc × List (DirectRow l))
  | _,[],acc,h => some (⟨acc.reverse,by
      intro a ha w hw
      simpa [pending] using h a (by simpa using ha) w hw,
      by intro w hw; simpa [pending] using hw⟩,[])
  | 0,_::_,_,_ => none
  | k+1,w::todo,acc,h =>
    match hd : ds[w.fn]? with
    | none => none
    | some d => do
      if hl : d.params.length = w.pattern.length then
        -- Keep the original search depth and the full table for PAP
        -- layouts, saturation and curried factories.
        let (code,row) ← if small && !LowerM.expHasApplyN d.body &&
            w.pattern.all (fun x => x matches .ref .. | .lit ..) then do
          let t ← resolve d w
          pure (importDirect ds t, some (DirectRow.mk d w t))
        else do pure (← worker ds false l d w, none)
        let a : Item ds := ⟨w,d,hd,hl,code⟩
        let next := code.keys.foldl (extend (w :: acc.map Item.key)) todo
        have keep : ∀ x, pending (w::todo) acc x ∨ x ∈ code.keys → pending next (a::acc) x := by
          intro x hx
          simp only [pending,List.map_cons,show a.key = w from rfl,next]
          apply extend_mem
          simp only [pending,List.mem_cons] at hx
          simp only [List.mem_cons]
          grind
        let (r,rows) ← collectWith ds l resolve small k next (a::acc) (by
          intro b hb x hx
          apply keep
          rcases List.mem_cons.mp hb with rfl|hb
          · exact .inr hx
          · exact .inl (h _ hb _ hx))
        return (⟨r.items,r.closed,fun x hx => r.covers _ (keep x (.inl hx))⟩,
          match row with | some t => t :: rows | none => rows)
      else none

def collect (ds : Table) (l : Limits) (k : Nat) (todo : List Key) (acc : List (Item ds))
    (h : ready todo acc) : Option (Collected ds todo acc) :=
  (collectWith ds l (traceDirect l) (ds.length ≤ l.maxWorkers) k todo acc h).map Prod.fst

structure Bundle (m : AnfModule) where
  out : AnfModule
  keys : List Key
  sound : ∀ args v, (∃ i, evalPureModule i m args = some v) ↔
    (∃ j, evalPureModule j out args = some v)

mutual
private def returnsBox : AnfExp → Bool
  | .letVal x (.ctorBox ..) (.ret (.var y)) _ => x == y
  | .letVal _ _ b _ => returnsBox b
  | .jp _ _ a b | .ifScalar _ a b => returnsBox a || returnsBox b
  | .cases _ as d => returnsBoxes as || (match d with | none => false | some b => returnsBox b)
  | _ => false
private def returnsBoxes : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: as => returnsBox b || returnsBoxes as
end

/-- Expose a returned constructor to an immediate case split. The
    consumer may recurse on one of its fields. Look up the scrutinee's
    actual argument, since a different parameter can carry the result. -/
private def producerConsumer (ds : Array AnfFunDecl) : AnfExp → Option (Nat × Nat)
  | .letVal x (.directCall f _) b _ =>
    (do
      let .letVal _ (.directCall g args) .. := b | none
      let p ← ds[f]?
      let c ← ds[g]?
      let .cases y .. := c.body | none
      guard (args[(c.params.map Prod.fst).idxOf y]? == some (.var x))
      guard (returnsBox p.body && f != g)
      return (f,g)) <|> producerConsumer ds b
  | .letVal _ _ e _ => producerConsumer ds e
  | _ => none

/-- Copy both sides together, then allow one more layer for a nested
    product. Each copy uses the normal body and growth bounds. Worker
    indices and export signatures are unchanged. -/
private def fuseProducts {m : AnfModule} (l : Limits) (b : Bundle m) : Bundle m :=
  if l.inlineDepth == 0 then b else
  let ds := b.out.funcs.toArray
  let plan := b.out.funcs.zipIdx.filterMap fun (d,i) => do
    let (f,g) ← producerConsumer ds d.body
    guard (i != f && i != g)
    return (i, ({cost := fun _ j => if j == f || j == g then 36 else 0, hot := false} : Inline.Plan))
  if plan.isEmpty then b else
  let plan := if l.inlineDepth > 1 then plan ++ plan else plan
  let out : AnfModule := ⟨Inline.sweep b.out.funcs plan,b.out.entryFunc⟩
  let l := {l with fuseCases := true}
  ⟨simplify out l,b.keys,fun args v => (b.sound args v).trans
    (Iff.trans (b := ∃ i, evalPureModule i out args = some v)
      (by exact Inline.sweep_sound plan b.out.funcs b.out.entryFunc args v)
      (simplify_sound out l args v))⟩

def buildWith (m : AnfModule) (roots : List Nat) (l : Limits) (resolve : Resolve l) :
    Option (Bundle m × List (DirectRow l)) := do
  match hd : m.funcs[m.entryFunc]? with
  | none => none
  | some d =>
    let root := plain m.entryFunc d.params.length
    let seeds ← roots.mapM fun i => do
      let a ← m.funcs[i]?
      return plain i a.params.length
    let todo := (root :: seeds).eraseDups
    let (r,rows) ← collectWith m.funcs l resolve (m.funcs.length ≤ l.maxWorkers)
      l.maxWorkers todo [] (by simp [ready])
    have hw := r.covers root (.inl (by simp [todo]))
    let b : Bundle m := ⟨⟨table r.items,position r.items root⟩,r.items.map Item.key,entry_sound r.closed _ _ hd hw⟩
    return (fuseProducts l b,rows)

def build (m : AnfModule) (roots : List Nat) (l : Limits) : Option (Bundle m) :=
  (buildWith m roots l (traceDirect l)).map Prod.fst

/-! Hybrid linking. Discovery may stop at any depth or worker budget. Final
emission only redirects edges to keys that were actually admitted. All
unselected edges retain their public calling convention. -/
namespace Hybrid

structure Slot (ds : Table) where
  key : Key
  decl : AnfFunDecl
  lookup : ds[key.fn]? = some decl
  len : decl.params.length = key.pattern.length
  code : Worker ds true decl key

def index (n : Nat) (ws : List Key) : Index := fun w => n + ws.idxOf w

/- Stop specializing a continuation stack when the same closure
recurs inside one of its own captures. Sibling methods may still share
a target. -/
mutual
private def finitePattern (path : List Nat) : Sym → Bool
  | .pap f _ cs => !path.contains f && finitePatterns (f::path) cs
  | .box _ fs => finitePatterns path fs
  | _ => true
private def finitePatterns (path : List Nat) : List Sym → Bool
  | [] => true
  | x::xs => finitePattern path x && finitePatterns path xs
end

def fits (limit : Nat) (ds : Table) (w : Key) : Bool :=
  w.arity ≤ limit && finitePatterns [] w.pattern && ds[w.fn]?.any fun d =>
    d.params.length == w.pattern.length && d.signature.returns.isNone &&
    -- A narrower worker can jump back to the original ABI only if its
    -- arguments fit in registers. Otherwise each trip through a specialized
    -- self edge would add a stack frame even for a source tail loop.
    (w.pattern.length ≤ max 5 w.arity || !LowerM.hasSelfTail w.fn d.body)

def allowed := fits 5

def specialize (ds : Table) (l : Limits) (pick : Key → Bool) (w : Key) :
    Option (Slot ds) := do
  match hd : ds[w.fn]? with
  | none => none
  | some d =>
    if hl : d.params.length = w.pattern.length then
      return ⟨w,d,hd,hl,← worker ds true l d w pick⟩
    else none

def explore (ds : Table) (l : Limits) (pick : Key → Bool) : Nat → List Key → List Key → List Key
  | 0,_,seen | _,[],seen => seen.reverse
  | k+1,w::todo,seen =>
    if seen.countP (·.fn == w.fn) ≥ 24 then explore ds l pick k todo seen else
    match specialize ds l pick w with
    | none => explore ds l pick k todo seen
    | some a =>
      let done := w::seen
      explore ds l pick k (a.code.keys.foldl (extend done) todo) done

mutual
/-- Only call sites can request additional keys during discovery. A
    partial application can appear in the result of a leaf, so the
    presence of a capture alone does not justify running the driver.
    An indirect application may saturate through a chain of factories. -/
def hasRequestSite : AnfExp → Bool
  | .letVal _ (.directCall ..) .. | .letVal _ (.applyN ..) .. | .tailCall .. => true
  | .letVal _ _ b _ | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b =>
    hasRequestSite b
  | .ifScalar _ l r | .jp _ _ l r => hasRequestSite l || hasRequestSite r
  | .cases _ as fb => armRequestSite as || (match fb with | some e => hasRequestSite e | none => false)
  | .ret _ | .jmp .. => false
private def armRequestSite : List AnfAlt → Bool
  | [] => false
  | .mk _ _ _ b :: as => hasRequestSite b || armRequestSite as
end

private def discoverWith (ds : Table) (l : Limits) (pick : Key → Bool) : List Key :=
  let todo := ds.zipIdx.foldl (init := []) fun keys (d,f) =>
    if !hasRequestSite d.body then keys else
    match worker ds true l d (plain f d.params.length) pick with
    | some a => a.keys.foldl (extend []) keys
    | none => keys
  explore ds l pick l.maxWorkers todo []

/-- Erase literals in product state and retain literals in closure
    environments. Re-index dynamic references just as the emitter does. -/
private def family? (depth : Nat) (w : Key) : Option Key := do
  guard (w.pattern.any (· matches .pap ..) && w.pattern.any (· matches .box ..))
  let (ps,vs) := openArgs false true false depth w.pattern
  let general : Key := ⟨w.fn,ps,vs.length⟩
  guard (w != general)
  return general

/-- Rediscover from the roots when a family consumes a third of the
    per-target budget. Retaining the first few concrete workers as a
    prelude would duplicate the loop on the path to its general version. -/
private def crowded (depth : Nat) (keys : List Key) : List Key :=
  let families := keys.filterMap (family? depth)
  families.eraseDups.filter fun k => families.count k ≥ 8

def discover (ds : Table) (l : Limits) (select : Key → Bool) (limit := 5) : List Key :=
  let pick := fun w => fits limit ds w && select w
  let keys := discoverWith ds l pick
  let wide := crowded l.depth keys
  if wide.isEmpty then keys else
    discoverWith ds l fun w => pick w && !((family? l.depth w).any wide.contains)

-- A stable boxed discriminator and a changing counter induce different
-- decisions. Varying the captured constant splits the family.
example :
    let key := fun n => Key.mk 0 [.pap 1 2 [.lit 7,.ref 0],.box 0 [.lit n,.ref 0]] 1
    let ks := (List.range 8).map fun i => key i.toUInt64
    crowded 3 ks == [⟨0,[.pap 1 2 [.lit 7,.ref 0],.box 0 [.ref 1,.ref 0]],2⟩] &&
    (crowded 3 (ks.take 7)).isEmpty := by decide +kernel

def original (ds : Table) (l : Limits) (ws : List Key) (f : Nat) (d : AnfFunDecl) : AnfFunDecl :=
  match worker ds true l d (plain f d.params.length) ws.contains with
  | some code =>
    if code.keys.all ws.contains && !(l.onlyRedirects && code.keys.isEmpty) then
      code.out (index ds.length ws)
    else d
  | none => d

def suffix (slots : List (Slot ds)) : Table :=
  slots.map fun a => a.code.out (index ds.length (slots.map Slot.key))

def emit (l : Limits) (slots : List (Slot ds)) : Table :=
  ds.mapIdx (original ds l (slots.map Slot.key)) ++ suffix slots

def Closed (slots : List (Slot ds)) :=
  ∀ a ∈ slots, ∀ w ∈ a.code.keys, w ∈ slots.map Slot.key

def Works (src os : Table) (n : Nat) (idx : Index) (ws : List Key) :=
  ∀ w ∈ ws, ∀ vs, w.arity = vs.length →
    Rel n (C src w.fn (w.actual vs)) (C os (idx w) vs)

theorem original_ok (l : Limits) (ws : List Key) (h : World src os i)
    (b : Bodies src os i) (hp : Present ds src) (calls : Works src os n (index ds.length ws) ws) (hi : i = n+1)
    (f : Nat) (d : AnfFunDecl) (vs : List PureVal) :
    let run := fun (ts : Table) (a : AnfFunDecl) =>
      if a.params.length == vs.length then E ts (PureEnv.bindMany [] (a.params.map Prod.fst) vs) [] a.body
      else now none
    Rel i (run src d) (run os (original ds l ws f d)) := by
  subst i
  have unchanged : Rel (n+1)
      (if d.params.length == vs.length then E src (PureEnv.bindMany [] (d.params.map Prod.fst) vs) [] d.body else now none)
      (if d.params.length == vs.length then E os (PureEnv.bindMany [] (d.params.map Prod.fst) vs) [] d.body else now none) := by
    split
    · exact b _ _ _
    · exact Rel.const _ _
  unfold original
  cases worker ds true l d (plain f d.params.length) ws.contains with
  | none => exact unchanged
  | some code =>
    by_cases hc : (code.keys.all ws.contains && !(l.onlyRedirects && code.keys.isEmpty)) = true
    · have ar : (code.out (index ds.length ws)).params.length = d.params.length := code.arity _
      have selected := ((Bool.and_eq_true _ _).mp hc).1
      simp only [hc,ite_true,ar]
      split
      · next hl =>
        have len := eq_of_beq hl
        have run := code.ok (src := src) (os := os) (i := n+1) (idx := index ds.length ws)
          ⟨fun _ => h,hp,fun k hk xs he =>
            (calls _ (List.contains_iff_mem.mp (List.all_eq_true.mp selected _ hk)) xs he).step⟩ vs len
        have eq : (plain f d.params.length).actual vs = vs := by
          change (inputs d.params.length).map _ = _
          rw [len,inputs_val]
        rwa [eq] at run
      · exact Rel.const _ _
    · simp only [hc]; exact unchanged

theorem placed (l : Limits) (slots : List (Slot ds)) {w : Key} (hw : w ∈ slots.map Slot.key) :
    ∃ a ∈ slots, a.key = w ∧
      (emit l slots)[index ds.length (slots.map Slot.key) w]? =
        some (a.code.out (index ds.length (slots.map Slot.key))) := by
  have lt : (slots.map Slot.key).idxOf w < slots.length := by
    simpa using List.idxOf_lt_length_iff.mpr hw
  refine ⟨slots[(slots.map Slot.key).idxOf w],List.getElem_mem _,?_,?_⟩
  · simpa only [List.getElem_map] using List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hw)
  · unfold emit index
    rw [List.getElem?_append_right (by simp),List.length_mapIdx,Nat.add_sub_cancel_left]
    simp [suffix,lt]
    rfl

/-- Prove ordinary and split calls together. The intermediate source table
has the same suffix as the target. This makes the world hypothesis valid
for *all* PAP indices, including nested overapplications. -/
theorem linked (l : Limits) {slots : List (Slot ds)} (closed : Closed slots) (n : Nat) :
    let ts := ds ++ suffix slots
    let out := emit l slots
    let ws := slots.map Slot.key
    Bodies ts out n ∧ Calls ts out n ∧ World ts out n ∧
    (∀ v vs, Rel n (A ts v vs) (A out v vs)) ∧
    Works ts out n (index ds.length ws) ws := by
  let ts := ds ++ suffix slots
  let out := emit l slots
  let ws := slots.map Slot.key
  induction n with
  | zero =>
    exact ⟨fun _ _ _ => Rel.zero ..,fun _ _ => Rel.zero ..,
      ⟨fun _ _ => Rel.zero ..,fun _ _ => Rel.zero ..⟩,fun _ _ => Rel.zero ..,fun _ _ _ _ => Rel.zero ..⟩
  | succ n ih =>
    obtain ⟨exp,call,world,ap,splitCalls⟩ := ih
    have h : World ts out (n+1) := ⟨rhsStep call ap,fun f vs => (call f vs).step⟩
    have b := identical exp call world.1
    refine ⟨b,?_,h,applyStep call ap,?_⟩
    · intro f vs
      by_cases hf : f < ds.length
      · have hd := List.getElem?_eq_getElem hf
        have ht := PrivateSlots.prefixLookup hd (suffix slots)
        have ho : out[f]? = some (original ds l ws f ds[f]) := by
          unfold out emit ws
          rw [List.getElem?_append_left (by simpa using hf),List.getElem?_mapIdx,hd]; rfl
        change Rel _ (C ts f vs) (C out f vs)
        unfold C evalPureModule
        change ts[f]? = _ at ht
        simp only [ht,ho]
        have run := original_ok (ds := ds) l ws h b (fun _ _ hy => PrivateSlots.prefixLookup hy _) splitCalls rfl f ds[f] vs
        dsimp only at run
        by_cases e : ds[f].params.length = vs.length <;>
          by_cases g : (original ds l ws f ds[f]).params.length = vs.length <;>
          simp [e,g] at run ⊢ <;> exact run
      · have eq : out[f]? = ts[f]? := by
          unfold out emit ts
          rw [List.getElem?_append_right (by simp; omega),List.getElem?_append_right (by omega),List.length_mapIdx]
        change Rel _ (C ts _ _) (C out _ _)
        unfold C evalPureModule
        rw [eq]
        cases ts[f]? with
        | none => exact Rel.const _ _
        | some d =>
          by_cases len : d.params.length = vs.length
          · simp [len]; exact b _ _ _
          · simp [len]; exact Rel.const _ _
    · intro w hw vs len
      obtain ⟨a,ha,rfl,ho⟩ := placed l slots hw
      rw [Inline.callBody _ _ _ (PrivateSlots.prefixLookup a.lookup (suffix slots)) _
        (by simp [Key.actual,a.len]),Inline.callBody _ _ _ ho _ ((a.code.arity _).trans len)]
      exact a.code.ok (src := ts)
        ⟨fun _ => h,fun _ _ hy => PrivateSlots.prefixLookup hy _,fun k hk xs he => (splitCalls k (closed a ha k hk) xs he).step⟩ vs len

/-- A process may admit just data, while a library needs the full open ABI.
    Both use the same proof of all worker calls and their closure. -/
structure ScopedBundle (m : AnfModule) (admit : List PureVal → Prop) where
  out : AnfModule
  keys : List Key
  sound : ∀ args, admit args → ∀ v, (∃ i, evalPureModule i m args = some v) ↔
    (∃ j, evalPureModule j out args = some v)

def buildFor? (m : AnfModule) (l : Limits) (select : Key → Bool)
    (admit : List PureVal → Prop)
    (safe : ∀ extra xs, admit xs → ∀ k, C m.funcs m.entryFunc xs k =
      C (m.funcs ++ extra) m.entryFunc xs k) (limit := 5) : Option (ScopedBundle m admit) := do
  let ds := m.funcs
  let ws := discover ds l select limit
  guard (!ws.isEmpty)
  let slots ← ws.mapM (specialize ds l ws.contains)
  let keys := slots.map Slot.key
  if hc : slots.all (fun slot => slot.code.keys.all keys.contains) then
    have closed : Closed slots := by
      intro t ht w hw
      exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp hc _ ht) _ hw)
    let originals := ds.zipIdx.map fun (d,i) => plain i d.params.length
    return ⟨⟨emit l slots,m.entryFunc⟩,originals ++ keys,by
      intro xs hx v
      have eq : C ds m.entryFunc xs = C (ds ++ suffix slots) m.entryFunc xs :=
        funext (safe _ xs hx)
      change (∃ i, C ds m.entryFunc xs i = some v) ↔ _
      rw [eq]
      exact Inline.equivalent (fun n => (linked l closed n).2.1 m.entryFunc xs) v⟩
  else none

def Independent (m : AnfModule) : Prop := ∀ extra xs,
  C m.funcs m.entryFunc xs = C (m.funcs ++ extra) m.entryFunc xs

def buildUsing? (m : AnfModule) (l : Limits) (select : Key → Bool) (limit : Nat)
    (safe : Independent m) : Option (Bundle m) := do
  let b ← buildFor? m l select (fun _ => True)
    (fun extra xs _ => congrFun (safe extra xs)) limit
  return ⟨b.out,b.keys,fun xs => b.sound xs trivial⟩

def build? (m : AnfModule) (l : Limits) (select : Key → Bool := fun _ => true) (limit := 5) :
    Option (Bundle m) := do
  let ds := m.funcs
  let ⟨a,safe⟩ ← PrivateSlots.infer id ds m.entryFunc 32 (Array.replicate ds.length [])
  buildUsing? m l select limit (fun _ _ =>
    funext (PrivateSlots.independent (a := a) (root := m.entryFunc) safe _ _))

end Hybrid

/-- Inline small adapters before discovering keys. A dictionary constructor
is often a closed nullary procedure, larger than a primitive leaf. -/
private def exposePlan (ds : Table) :=
  let builders := (ds.map fun d => d.params.isEmpty && d.layout.isEmpty).toArray
  (Inline.schedule ds).map fun (f,p) =>
    (f,{p with cost := fun hot g =>
      if p.cost hot g > 0 && builders[g]?.getD false then 40 else p.cost hot g})

/-- PAP factories can form cycles through capture edges without calling
one another. Expanding a constructor-only body is safe even in that SCC.
Alternate substitution with expansion to see the next stage of a
curried method, and expose the caller's case to returned products. -/
private def wrapper : AnfExp → Bool
  | .letVal _ (.mkPap ..) b _ | .letVal _ (.ctorBox ..) b _ | .letVal _ (.atom ..) b _ => wrapper b
  | .ret _ => true
  | _ => false

/- For several large factories in a single caller the aggregate
growth guard may reject the whole sweep. Fuse one immediately applied
result at a time so each small expansion can stand on its own. -/
mutual
private def applied : AnfExp → List (Nat × Nat)
  | .letVal x (.directCall f _) (.letVal _ (.applyN (.var y) as) b _) _ =>
    if x == y then (f,as.length)::applied b else applied b
  | .letVal _ _ b _ => applied b
  | .jp _ _ a b | .ifScalar _ a b => applied a ++ applied b
  | .cases _ as d => appliedArms as ++ (match d with | none => [] | some b => applied b)
  | _ => []
private def appliedArms : List AnfAlt → List (Nat × Nat)
  | [] => []
  | .mk _ _ _ b :: as => applied b ++ appliedArms as
end

private def expandPlan (ds : Table) (products : Bool) :=
  let g := (ds.map (Inline.edges ·.body)).toArray
  let recs := VarBits.ofList <| (Inline.components g).flatMap fun
    | [f] => if g[f]!.contains f then [f] else []
    | xs => xs
  let costs := (ds.zipIdx.map fun (d,f) =>
    if wrapper d.body then 32
    else if recs.contains f then 0
    else if products && returnsBox d.body then 54
    else if Inline.size d.body ≤ 14 then 18
    else 0).toArray
  let cost := fun (_ : Bool) (i : Nat) => costs[i]?.getD 0
  ds.zipIdx.flatMap fun (d,f) =>
    let fuse := (applied d.body).eraseDups.filterMap fun (i,arity) => do
      guard (f != i)
      let target ← ds[i]?
      guard (Inline.returnsPap arity target.body && Inline.size target.body ≥ 12)
      return (f,({cost := fun _ j => if i == j then 1 else 0, hot := false} : Inline.Plan))
    if g[f]!.any (fun i => i != f && cost false i != 0) then
      fuse ++ [(f, ({cost := fun hot i => if i == f then 0 else cost hot i, hot := false} : Inline.Plan))]
    else fuse

def reduceAdapters (products : Bool) (m : AnfModule) (l : Limits) : Nat → AnfModule
  | 0 => m
  | k+1 =>
    let plan := expandPlan m.funcs products
    if plan.isEmpty then m else
    let next := simplify {m with funcs := Inline.sweep m.funcs plan} l
    reduceAdapters products next l k

theorem reduceAdapters_sound (products : Bool) (l : Limits) (xs : List PureVal) (v : PureVal) (k : Nat) (m : AnfModule) :
    (∃ i, evalPureModule i m xs = some v) ↔
    (∃ i, evalPureModule i (reduceAdapters products m l k) xs = some v) := by
  induction k generalizing m with
  | zero => rfl
  | succ k ih =>
    rw [reduceAdapters]
    dsimp only
    split
    · rfl
    · refine Iff.trans ?_ (ih _)
      refine Iff.trans ?_ (simplify_sound _ _ _ _)
      exact Inline.sweep_sound _ _ _ _ _

/-- Permit a small stack argument area when removing a closure dispatch.
    Data-only workers retain the usual register limit. -/
private def callbackLimit := 12

private def callbackKey (w : Key) : Bool :=
  w.arity ≤ 5 || w.pattern.any (fun x => x matches .pap ..)

/-- Inlining can expose a method inside a dictionary or a product on
    the next iteration. Spend the remaining budget on original targets.
    Revisit a generated case worker only when its input is now entirely
    static, including the final nullary constructor of a spine. -/
private def closeAdapters {m : AnfModule} (b : Bundle m) (l : Limits) : Bundle m :=
  let rounds := 2 * l.inlineDepth
  let out := reduceAdapters true b.out l rounds
  have ok := fun xs v => (b.sound xs v).trans (reduceAdapters_sound true l xs v rounds b.out)
  let available := l.maxWorkers - (b.keys.length - m.funcs.length)
  let pick := fun (w : Key) =>
    if w.fn ≥ m.funcs.length then
      w.arity == 0 && out.funcs[w.fn]?.any fun d => match d.body with
        | .cases x .. => match w.pattern[(d.params.map Prod.fst).idxOf x]? with
          | some (.box ..) | some (.lit _) => true
          | _ => false
        | _ => false
    else callbackKey w && !b.keys.contains w &&
      (w.pattern.any (fun x => match x with
        | .pap .. => true
        | .box _ fs => fs.any (fun a => a matches .pap ..)
        | _ => false) ||
        (w.pattern.any (fun x => x matches .box ..) &&
         out.funcs[w.fn]?.any fun d => (Inline.edges d.body).contains w.fn))
  if available == 0 || rounds == 0 then ⟨out,b.keys,ok⟩ else
  match Hybrid.build? out {l with maxWorkers := available} pick callbackLimit with
  | none => ⟨out,b.keys,ok⟩
  | some next =>
    let added := next.keys.drop out.funcs.length
    let steps := if added.any (·.fn ≥ m.funcs.length) then min 2 l.inlineDepth else 0
    -- For a short recursive constructor copy, expose one more cell
    -- before reducing the new adapters. A second expansion keeps too
    -- many fields live across the recursive call.
    let copies := if steps == 0 then [] else next.out.funcs.zipIdx.filterMap fun (d,i) => do
      let .cases .. := d.body | none
      guard (Inline.size d.body ≤ 9 && returnsBox d.body && Inline.edges d.body == [i])
      return (i, ({cost := fun _ j => if j == i then 18 else 0, hot := true} : Inline.Plan))
    let exposed : AnfModule := ⟨Inline.sweep next.out.funcs copies,next.out.entryFunc⟩
    -- Keep the public worker table indexed by the original declarations.
    let source := fun (w : Key) =>
      if w.fn < m.funcs.length then w else
      match b.keys[w.fn]? with
      | some parent => ⟨parent.fn,parent.pattern.map (Sym.subst w.pattern),w.arity⟩
      | none => w
    ⟨reduceAdapters true exposed l steps,b.keys ++ added.map source,
      fun xs v => (ok xs v).trans ((next.sound xs v).trans
        (Iff.trans (b := ∃ i, evalPureModule i exposed xs = some v)
          (by exact Inline.sweep_sound copies next.out.funcs next.out.entryFunc xs v)
          (reduceAdapters_sound true l xs v steps exposed)))⟩

def openBundle (m : AnfModule) (l : Limits) : Bundle m :=
  let plan := if l.inlineDepth == 0 then [] else exposePlan m.funcs
  let exposed : AnfModule := ⟨Inline.sweep m.funcs plan,m.entryFunc⟩
  let ready := reduceAdapters false (simplify exposed l) l l.inlineDepth
  have before : ∀ xs v, (∃ i, evalPureModule i m xs = some v) ↔
      (∃ j, evalPureModule j ready xs = some v) := fun xs v =>
    Iff.trans (b := ∃ i, evalPureModule i exposed xs = some v)
      (by exact Inline.sweep_sound plan m.funcs m.entryFunc xs v)
      ((simplify_sound exposed l xs v).trans (reduceAdapters_sound false l xs v l.inlineDepth _))
  let deep := {l with depth := l.depth * 3, fuseCases := true}
  match Hybrid.build? ready deep callbackKey callbackLimit with
  | some b =>
    let final := closeAdapters b deep
    ⟨final.out,final.keys,fun xs v => (before xs v).trans (final.sound xs v)⟩
  | none => ⟨ready,m.funcs.zipIdx.map (fun (d,i) => plain i d.params.length),before⟩

/-- Multiple public names for one slot have one plain worker key. Keep
    the open fallback's root charge consistent with the closed worklist. -/
def rootsFit (roots : List Nat) (l : Limits) : Bool :=
  roots.length < l.maxWorkers || roots.eraseDups.length < l.maxWorkers

/-- Dynamic calls keep every original slot. A PAP supplied by an external
    caller may refer to any one of them, even a previously unreachable one. -/
def bundle? (m : AnfModule) (roots : List Nat) (l : Limits) : Option (Bundle m) :=
  match build m roots l with
  | some b => some b
  | none => do
    guard ((m.funcs.length ≤ l.maxWorkers || rootsFit roots l) && m.entryFunc < m.funcs.length &&
      roots.all (· < m.funcs.length))
    return openBundle m l

def specializeRoots? (m : AnfModule) (roots : List Nat) (l : Limits := {}) :
    Option (AnfModule × List Key) :=
  (bundle? m roots l).map fun b => (b.out,b.keys)

def specialize? (m : AnfModule) (l : Limits := {}) := specializeRoots? m [m.entryFunc] l

theorem specializeRoots_sound {m out : AnfModule} {roots : List Nat} {l : Limits} {ws : List Key}
    (h : specializeRoots? m roots l = some (out,ws)) (args : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m args = some v) ↔
      (∃ j, evalPureModule j out args = some v) := by
  obtain ⟨b,_,he⟩ := Option.map_eq_some_iff.mp h
  cases he
  exact b.sound args v

def compact (m : AnfModule) (l : Limits) : AnfModule :=
  match build m [m.entryFunc] l with
  | some b => b.out
  | none => (openBundle m l).out

theorem compact_sound (m : AnfModule) (l : Limits) (args : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m args = some v) ↔
      (∃ j, evalPureModule j (compact m l) args = some v) := by
  unfold compact
  split
  · next b _ => exact b.sound args v
  · exact (openBundle m l).sound args v

/-- Expose small primitive methods after specializing dictionary slots.
    A later sweep handles branching callers once their ABI is fixed. -/
def methods (m : AnfModule) (l : Limits) : AnfModule :=
  if l.inlineDepth == 0 then m else
  let plan := (Inline.schedule m.funcs).map fun (f,p) =>
    (f,{p with cost := fun hot g => min (p.cost hot g) 4})
  {m with funcs := Inline.sweep m.funcs plan}

theorem methods_sound (m : AnfModule) (l : Limits) (args : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m args = some v) ↔
      (∃ j, evalPureModule j (methods m l) args = some v) := by
  unfold methods
  split
  · rfl
  · exact Inline.sweep_sound _ _ _ _ _

def optimizeAnf (m : AnfModule) (l : Limits := {}) : AnfModule :=
  compact (methods (compact m l) l) l

theorem optimizeAnf_sound (m : AnfModule) (l : Limits) (args : List PureVal) (v : PureVal) :
    (∃ f, evalPureModule f m args = some v) ↔
    (∃ g, evalPureModule g (optimizeAnf m l) args = some v) :=
  (compact_sound m l args v).trans ((methods_sound _ l args v).trans (compact_sound _ l args v))

/-! Measurements count syntax over the whole worker table, not a selected entry. -/

structure Count where
  pap : Nat := 0
  apply : Nat := 0
  box : Nat := 0
  calls : Nat := 0
  deriving Repr, DecidableEq, Inhabited

mutual
private def countExp : AnfExp → Count → Count
  | .letVal _ r b _, s => countExp b (match r with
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

local instance (x : Option PureVal) (z : UInt64) : Decidable (x = some (.scalar z)) := by
  cases x with
  | none => exact isFalse (by simp)
  | some v =>
    cases v with
    | scalar y => exact decidable_of_iff (y = z) (by simp)
    | _ => exact isFalse (by simp)

/-- A curried step consumes a narrow word via a polymorphic caller.
    An unknown scanned argument still needs the generic decoder. -/
private def byteStep (tag : Bool) : AnfModule :=
  let call := AnfExp.letVal 2 (.mkPap 1 1 [])
    (.letVal 3 (.applyN (.var 2) [.scalar 2,.var (if tag then 1 else 0)]) (.ret (.var 3)))
  ⟨[{name := "step", params := [(0,.owned)]
     signature := if tag then .words [0] else {}
     body := if tag then .letVal 1 (.prim .bitOr (.var 0) (.scalar 0)) call else call},
    {name := "partial", params := [(0,.owned)]
     body := .letVal 1 (.mkPap 2 2 [.var 0]) (.ret (.var 1))},
    {name := "add", params := [(0,.owned),(1,.owned)]
     signature := {slots := [(1,.rawWord 8,false)]}
     body := .letVal 2 (.prim .add (.var 0) (.var 1)) (.ret (.var 2))}],0⟩

set_option maxRecDepth 8192 in
example :
    let out := simplify (byteStep true)
    countExp out.funcs[0]!.body {} = ⟨0,0,0,1⟩ ∧
    (count (simplify (byteStep false))).apply = 1 ∧
    evalPureModule 32 out [.scalar 40] = some (.scalar 42) := by decide +kernel

example : evalPureModule 32 dictBench [.scalar 15] = some (.scalar 42) := by decide +kernel

set_option maxRecDepth 8192 in
theorem dictionary_allocations : evalPureModule 32 dictBench [.scalar 15] = some (.scalar 42) ∧
    evalPureModule 32 (optimizeAnf dictBench) [.scalar 15] = some (.scalar 42) ∧
    count dictBench = ⟨1,2,1,1⟩ ∧ count (optimizeAnf dictBench) = ⟨0,0,0,1⟩ ∧
    rcMeasure dictBench 15 = some (42,2) ∧
    rcMeasure (optimizeAnf dictBench) 15 = some (42,0) :=
  by decide +kernel

/-- #tooth. Change only the actual capture. The same worker and calling
convention would now add 16 twice, returning 44 on the witness input. -/
def corruptCapture (m : AnfModule) : AnfModule :=
  match m.funcs with
  | [] => m
  | d :: ds => { m with funcs := { d with body := .tailCall 1 [.scalar 16,.scalar 12] } :: ds }

set_option maxRecDepth 32768 in
theorem tooth_capture_refused :
    evalPureModule 32 (optimizeAnf dictBench) [.scalar 15] = some (.scalar 42) ∧
    evalPureModule 32 (corruptCapture (optimizeAnf dictBench)) [.scalar 15] =
      some (.scalar 44) := by decide +kernel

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
example : evalPureModule 64 foldBench [.scalar 10] = some (.scalar 42) := by decide +kernel

set_option maxRecDepth 16384 in
theorem fold_allocations :
    evalPureModule 64 (optimizeAnf foldBench) [.scalar 10] = some (.scalar 42) ∧
    count foldBench = ⟨1,1,1,2⟩ ∧ count (optimizeAnf foldBench) = ⟨0,0,0,2⟩ ∧
    rcMeasure foldBench 10 = some (42,5) ∧
    rcMeasure (optimizeAnf foldBench) 10 = some (42,0) :=
  by decide +kernel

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
example : evalPureModule 64 listBench listInput = some (.scalar 42) := by decide +kernel

set_option maxRecDepth 8192 in
theorem list_worker :
    evalPureModule 64 (optimizeAnf listBench) listInput = some (.scalar 42) ∧
    evalPureModule 64 (optimizeAnf listBench) [.scalar 0] = some (.scalar 0) ∧
    ((optimizeAnf listBench).funcs.map (·.params.length)) = [1,2] ∧
    count (optimizeAnf listBench) = ⟨0,0,0,2⟩ :=
  by decide +kernel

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
  by decide +kernel

/-- A direct call remains visible when inlining is disabled. Both captures
    and actual arguments still have to agree with the worker signature. -/
def noInline : Limits := { inlineDepth := 0 }

set_option maxRecDepth 8192 in
example : evalPureModule 64 (optimizeAnf dictBench noInline) [.scalar 15] = some (.scalar 42) := by decide +kernel

set_option maxRecDepth 8192 in
theorem direct_saturation :
    count (optimizeAnf dictBench noInline) = ⟨0,0,0,3⟩ ∧
    rcMeasure (optimizeAnf dictBench noInline) 15 = some (42,0) := by decide +kernel

/-- The only call lives in the default. Replaying a different default
    must fail even when every explicit alternative still agrees. -/
private def defaultBench (n : UInt64) : AnfModule :=
  let d : AnfFunDecl := {
    name := "fallback", params := [(0,.owned)]
    body := .cases 0 [.mk 0 true [] (.ret (.scalar 0)),
      .mk 1 false [1] (.ret (.var 1)), .mk 2 false [] (.ret (.scalar 2))]
      (some (.tailCall 1 [.scalar 40,.scalar n])) }
  ⟨[d,dictBench.funcs[2]!],0⟩

set_option maxRecDepth 32768 in
theorem tooth_default_refused :
    evalPureModule 16 (optimizeAnf (defaultBench 3) noInline) [.array []] = some (.scalar 43) ∧
    evalPureModule 16 (optimizeAnf (defaultBench 2) noInline) [.array []] = some (.scalar 42) ∧
    evalPureModule 16 (optimizeAnf (defaultBench 2) noInline) [.ctor 2 []] = some (.scalar 2) :=
  by decide +kernel

/-- #tooth. A one-argument call to a binary PAP must not become a direct call.
The pure program returns a function. A forged worker drops the capture. -/
def unsaturated : AnfModule :=
  let d : AnfFunDecl := {
    name := "partialMethod", params := [(0,.owned)]
    body := .letVal 1 (.mkPap 1 2 []) (.letVal 2 (.applyN (.var 1) [.var 0]) (.ret (.var 2))) }
  ⟨[d,dictBench.funcs[2]!],0⟩

example : evalPureModule 8 unsaturated [.scalar 7] = some (.pap 1 2 [.scalar 7]) := rfl

theorem under_applied :
    (count (optimizeAnf unsaturated)).apply = 0 ∧
    evalPureModule 8 (optimizeAnf unsaturated) [.scalar 7] = some (.pap 1 2 [.scalar 7]) :=
  ⟨rfl,rfl⟩

end Sinter.Perceus.Specialize
