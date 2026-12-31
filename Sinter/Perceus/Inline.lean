-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.TailModMonoid
import Sinter.Perceus.AnfRegion

/-! Pre-ownership inlining. A copied block has a single return convention,
either return directly or jump to the caller's result binder. The semantic
fields of blocks are erased. Jump hypotheses quantify over stack extensions
because the evaluator keeps the current stack on a backwards edge. -/

set_option autoImplicit false
namespace Sinter.Perceus.Inline
open CallArity

theorem letEq (ds : Table) (ρ : PureEnv) (js : List PureJp) (i x : Nat)
    (r : AnfRhs) (e : AnfExp) (rep : SlotRep) :
    evalPureExp (i+1) ds ρ js (.letVal x r e rep) =
      (evalPureRhs i ds ρ r).bind fun v => evalPureExp i ds (ρ.bind x v) js e := by
  rw [evalPureExp]
  cases evalPureRhs i ds ρ r <;> rfl

def aMax : AnfAtom → Nat
  | .scalar _ => 0
  | .var x => x

def asMax : List AnfAtom → Nat
  | [] => 0
  | x :: xs => max (aMax x) (asMax xs)

def rMax : AnfRhs → Nat
  | .atom a | .arrayReserve a => aMax a
  | .prim _ a d | .arrayReplicate a d => max (aMax a) (aMax d)
  | .returnFields _ as | .papData _ _ _ as
  | .ctorBox _ as | .reuseCtor _ _ as | .directCall _ as | .mkPap _ _ as
  | .mkArray as | .runtimeCall _ as => asMax as
  | .dispatch _ a as | .applyN a as => max (aMax a) (asMax as)
  | .readResult x .. | .projField x _ | .arrayLen x => x
  | .arrayGet x a _ | .arrayPushCow x a => max x (aMax a)
  | .arraySwapCow x a d | .arraySetCow x a d => max (max x (aMax a)) (aMax d)

mutual
def ceiling : AnfExp → Nat
  | .ret a => aMax a
  | .letVal x r e rep => max (max x (rMax r)) (ceiling e)
  | .ifScalar a l r => max (aMax a) (max (ceiling l) (ceiling r))
  | .jp j ps l r => max (ps.foldr max j) (max (ceiling l) (ceiling r))
  | .cases x as d => max x (max (armsMax as) (match d with | none => 0 | some e => ceiling e))
  | .jmp _ as | .tailCall _ as => asMax as
  | .dup x e | .drop x e | .dropReuse x e => max x (ceiling e)
  | .reset y x _ ps e => max (max y (ps.foldr max 0)) (max x (ceiling e))
def armsMax : List AnfAlt → Nat
  | [] => 0
  | .mk _ _ ps e :: es => max (ps.foldr max 0) (max (ceiling e) (armsMax es))
end
def ceilingDecl (d : AnfFunDecl) :=
  max (ceiling d.body + 1) (max d.nextFreshId ((d.params.map Prod.fst).foldr max 0 + 1))

-- Perceus descends at most 256 levels. Charge the
-- newly inserted formals and lets against one shared growth budget.
mutual
def depth : AnfExp → Nat
  | .letVal _ _ e _ | .dup _ e | .drop _ e | .dropReuse _ e | .reset _ _ _ _ e => depth e + 1
  | .ifScalar _ l r | .jp _ _ l r => max (depth l) (depth r) + 1
  | .cases _ as d => max (armsDepth as) (match d with | some e => depth e | none => 0) + 1
  | _ => 1
def armsDepth : List AnfAlt → Nat
  | [] => 0
  | .mk _ _ _ e :: es => max (depth e) (armsDepth es) + 1
end

abbrev Post := PureVal → Run
def done : Post := fun v => now (some v)
def skip (p : Post) (i : Nat) : Post := fun v j => p v (i+j)

theorem laterSeq (x : Run) (p : Post) :
    seqR (later x) p = later (seqR x (skip p 1)) := by
  funext i
  cases i <;> simp [seqR,later,skip,Nat.add_comm]

theorem assoc (x : Run) (q p : Post) :
    seqR (seqR x q) p = seqR x (fun v => seqR (q v) p) := by
  funext i; simp [seqR,Option.bind_assoc]

@[simp] theorem seqDone (x : Run) : seqR x done = x := by
  funext i; simp [seqR,done,now]
@[simp] theorem seqNone (p : Post) : seqR (now none) p = now none := rfl
@[simp] theorem seqSome (v : PureVal) (p : Post) : seqR (now (some v)) p = p v := rfl

variable {n m : Nat} {ds os : Table} {js ks : Stack} {p : Post} {ρ σ : PureEnv}

theorem shiftRel {a b : Run} (h : Rel n a b) {i : Nat} (hi : i + m ≤ n) :
    Rel m (fun j => a (i+j)) b := by
  constructor
  · intro j hj v hv; exact h.1 (i+j) (by omega) v hv
  · intro j hj v hv
    obtain ⟨k,hk⟩ := h.2 j (by omega) v hv
    exact ⟨k,fun l hl => hk _ (by omega)⟩

def Pin (ids : Vars) (js js' : Stack) := ∀ j ∈ ids, findJ js' j = findJ js j
theorem pin {ids : Vars} : Pin ids js js := fun _ _ => rfl

theorem unpin {ids : Vars} {j : Nat} {ps : Vars} {e : AnfExp} {js' : Stack}
    (h : Pin (j::ids) (⟨j,ps,ρ,e⟩::js) js') (fresh : j ∉ ids) : Pin ids js js' := by
  intro i hi
  rw [h i (List.mem_cons_of_mem _ hi)]
  have ne : j ≠ i := by grind
  simp [findJ,ne]

abbrev Labels := List (Nat × Nat)
def Links (ds os : Table) (n : Nat) (p : Post) (ls : Labels) (zs : Vars) (js ks : Stack) :=
  ∀ us ws, Pin (ls.map Prod.fst) js us → Pin zs ks ws →
    ∀ i m, i+m ≤ n → ∀ j k, (j,k) ∈ ls → ∀ vs,
      Rel m (seqR (later (J ds us j vs)) (skip p i)) (later (J os ws k vs))

variable {ls : Labels} {zs : Vars}
theorem Links.shift (h : Links ds os n p ls zs js ks) {i : Nat} (hi : i+m ≤ n) :
    Links ds os m (skip p i) ls zs js ks := by
  intro us ws hu hw a b hab
  rw [show skip (skip p i) a = skip p (i+a) by funext v x; simp [skip,Nat.add_assoc]]
  exact h us ws hu hw _ _ (by omega)

theorem Links.get (h : Links ds os n p ls zs js ks) {j k : Nat}
    (he : (j,k) ∈ ls) (vs : List PureVal) :
    Rel n (seqR (later (J ds js j vs)) p) (later (J os ks k vs)) := by
  simpa only [show skip p 0 = p by funext v i; simp [skip]] using h js ks pin pin 0 n (by omega) j k he vs

def Low (b : Nat) (σ τ : PureEnv) := ∀ x, x < b → τ.lookup? x = σ.lookup? x

def Exit (os : Table) (ks : Stack) (dest : Option Nat) (extra : List AnfAtom)
    (σ : PureEnv) (v : PureVal) : Run :=
  match dest,extra with
  | none,_ => now (some v)
  | some k,[] => later (J os ks k [v])
  | some k,_::_ =>
    seqR (later ((evalPureAtoms σ extra).elim (now none) (A os v)))
      (fun w => later (J os ks k [w]))

def Returns (os : Table) (n : Nat) (p : Post) (dest : Option Nat) (zs : Vars) (ks : Stack)
    (extra : List AnfAtom) (b : Nat) (σ : PureEnv) :=
  (dest = none → p = done) ∧ ∀ ws, Pin zs ks ws → ∀ τ, Low b σ τ →
    ∀ v, Rel n (p v) (Exit os ws dest extra τ v)

variable {dest : Option Nat} {extra : List AnfAtom} {base : Nat} {τ : PureEnv}
theorem Returns.shift (h : Returns os n p dest zs ks extra base σ) {i : Nat} (hi : i+m ≤ n) :
    Returns os m (skip p i) dest zs ks extra base σ :=
  ⟨fun hd => by rw [h.1 hd]; rfl,fun ws hw τ ht v => shiftRel (h.2 ws hw τ ht v) hi⟩

theorem Returns.more (h : Returns os n p dest zs ks extra base σ)
    (xs : Vars) (vs : List PureVal) :
    Returns os n p dest zs ks extra base (σ.bindMany (xs.map (base+·)) vs) :=
  ⟨h.1,fun ws hw υ hu => h.2 ws hw υ (fun x hx => (hu x hx).trans
    (outside _ _ _ _ (by simp; omega)))⟩

def World (ds os : Table) (n : Nat) :=
  (∀ ρ r, Rel n (R ds ρ r) (R os ρ r)) ∧
  (∀ f vs, Rel n (later (C ds f vs)) (later (C os f vs)))

theorem World.down (h : World ds os n) (le : m ≤ n) : World ds os m :=
  ⟨fun ρ r => (h.1 ρ r).weaken le,fun f vs => (h.2 f vs).weaken le⟩

/-- Install a recursive lexical block. The step index decreases at every
    back edge, independent of the syntactic distance to the declaration. -/
theorem Links.push (h : Links ds os n p ls zs js ks) {j k : Nat} {xs ys : Vars}
    {u w : AnfExp} (fresh : j ∉ ls.map Prod.fst) (free : k ∉ zs)
    (hl : ys.length = xs.length)
    (body : ∀ i m, i+m ≤ n → ∀ us ws,
      Pin (j::ls.map Prod.fst) (⟨j,xs,ρ,u⟩::js) us →
      Pin (k::zs) (⟨k,ys,σ,w⟩::ks) ws →
      Links ds os m (skip p i) ((j,k)::ls) (k::zs) us ws →
      ∀ vs, xs.length = vs.length →
        Rel m (seqR (E ds (ρ.bindMany xs vs) us u) (skip p i))
          (E os (σ.bindMany ys vs) ws w)) :
    Links ds os n p ((j,k)::ls) (k::zs) (⟨j,xs,ρ,u⟩::js) (⟨k,ys,σ,w⟩::ks) := by
  suffices aux : ∀ a, ∀ us ws, Pin (j::ls.map Prod.fst) (⟨j,xs,ρ,u⟩::js) us →
      Pin (k::zs) (⟨k,ys,σ,w⟩::ks) ws → ∀ i m, m ≤ a → i+m ≤ n →
      ∀ x y, (x,y) ∈ (j,k)::ls → ∀ vs,
        Rel m (seqR (later (J ds us x vs)) (skip p i)) (later (J os ws y vs)) from
    fun us ws hu hw i m hi => aux m us ws hu hw i m (Nat.le_refl _) hi
  intro a
  induction a with
  | zero =>
    intro us ws hu hw i m hm
    have : m = 0 := by omega
    subst m
    exact fun _ _ _ _ _ => Rel.zero ..
  | succ a ih =>
    intro us ws hu hw i m hm hi x y hxy vs
    rcases List.mem_cons.mp hxy with eq | mem
    · cases eq
      cases m with
      | zero => exact Rel.zero ..
      | succ m =>
        have eu := hu j (by simp)
        have ew := hw k (by simp)
        simp only [findJ,List.find?_cons,beq_self_eq_true] at eu ew
        simp only [J,findJ,eu,ew,hl,laterSeq]
        apply Rel.step
        split
        · next he =>
          rw [show skip (skip p i) 1 = skip p (i+1) by funext v x; simp [skip,Nat.add_assoc]]
          apply body (i+1) m (by omega) us ws hu hw _ vs (eq_of_beq he)
          intro us' ws' hu' hw' b c hc
          rw [show skip (skip p (i+1)) b = skip p (i+1+b) by funext v x; simp [skip,Nat.add_assoc]]
          exact ih us' ws' (fun z hz => (hu' z hz).trans (hu z hz))
            (fun z hz => (hw' z hz).trans (hw z hz)) _ _ (by omega) (by omega)
        · exact Rel.const _ _
    · exact h us ws (unpin hu fresh) (unpin hw free) i m hi x y mem vs

def renameAtom (f : Nat → Nat) : AnfAtom → AnfAtom
  | .scalar n => .scalar n
  | .var x => .var (f x)

def renameRhs (f : Nat → Nat) : AnfRhs → AnfRhs
  | .atom a => .atom (renameAtom f a)
  | .prim op a d => .prim op (renameAtom f a) (renameAtom f d)
  | .arrayLen x => .arrayLen (f x)
  | .arrayGet x i d => .arrayGet (f x) (renameAtom f i) d
  | .projField x i => .projField (f x) i
  | .arrayPushCow x a => .arrayPushCow (f x) (renameAtom f a)
  | .arraySetCow x a d => .arraySetCow (f x) (renameAtom f a) (renameAtom f d)
  | .arraySwapCow x a d => .arraySwapCow (f x) (renameAtom f a) (renameAtom f d)
  | .arrayReserve a => .arrayReserve (renameAtom f a)
  | .arrayReplicate a d => .arrayReplicate (renameAtom f a) (renameAtom f d)
  | .returnFields t as => .returnFields t (as.map (renameAtom f))
  | .readResult x i r => .readResult (f x) i r
  | .papData l ts k as => .papData l ts k (as.map (renameAtom f))
  | .dispatch ts a as => .dispatch ts (renameAtom f a) (as.map (renameAtom f))
  | .ctorBox t as => .ctorBox t (as.map (renameAtom f))
  | .reuseCtor x t as => .reuseCtor (f x) t (as.map (renameAtom f))
  | .mkPap g k as => .mkPap g k (as.map (renameAtom f))
  | .applyN a as => .applyN (renameAtom f a) (as.map (renameAtom f))
  | .directCall g as => .directCall g (as.map (renameAtom f))
  | .mkArray as => .mkArray (as.map (renameAtom f))
  | .runtimeCall op as => .runtimeCall op (as.map (renameAtom f))

abbrev atom (b : Nat) := renameAtom (b+·)
abbrev rhs (b : Nat) := renameRhs (b+·)

theorem renameEq (f : Nat → Nat) (r : AnfRhs)
    (h : ∀ x ∈ reads r, ρ.lookup? x = σ.lookup? (f x)) (ts : Table) :
    R ts ρ r = R ts σ (renameRhs f r) := by
  have one (a : AnfAtom) (ha : ∀ x ∈ av a, x ∈ reads r) :
      evalPureAtom ρ a = evalPureAtom σ (renameAtom f a) := by
    cases a with
    | scalar => rfl
    | var x => exact h x (ha _ (by simp [av]))
  have many (as : List AnfAtom) (ha : ∀ x ∈ fv as, x ∈ reads r) :
      evalPureAtoms ρ as = evalPureAtoms σ (as.map (renameAtom f)) := by
    induction as with
    | nil => rfl
    | cons a as ih =>
      simp only [fv,List.flatMap_cons,List.mem_append] at ha
      rw [evalPureAtoms,List.map_cons,evalPureAtoms,one a (fun x hx => ha x (.inl hx)),
        ih (fun x hx => ha x (.inr hx))]
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases r <;> simp only [reads] at one many h <;>
      simp (disch := grind) only [R,renameRhs,evalPureRhs,h,one,many,List.length_map]

def Renamed (b : Nat) (s : Vars) (ρ σ : PureEnv) :=
  ∀ x ∈ s, ∃ v, ρ.lookup? x = some v ∧ σ.lookup? (b+x) = some v

variable {b : Nat} {s ps : Vars} {vs : List PureVal}
theorem Renamed.add (h : Renamed b s ρ σ) (x : Nat) (v : PureVal) :
    Renamed b (x::s) (ρ.bind x v) (σ.bind (b+x) v) := by
  intro y hy
  by_cases eq : x = y
  · subst y; simp [lookup]
  · simpa [lookup,eq] using h y (by simpa [Ne.symm eq] using hy)

theorem Renamed.more (h : Renamed b s ρ σ) (hl : ps.length = vs.length) :
    Renamed b (ps++s) (ρ.bindMany ps vs) (σ.bindMany (ps.map (b+·)) vs) := by
  induction ps generalizing s ρ σ vs with
  | nil => exact h
  | cons x xs ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      have t := ih (h.add x v) (Nat.succ.inj hl)
      exact fun y hy => t y (by simp at hy ⊢; grind)

theorem Renamed.read (h : Renamed b s ρ σ) {a : AnfAtom} (hs : ∀ x ∈ av a, x ∈ s) :
    evalPureAtom ρ a = evalPureAtom σ (atom b a) := by
  cases a with
  | scalar => rfl
  | var x =>
    obtain ⟨_,hx,hy⟩ := h x (hs _ (by simp [av]))
    exact hx.trans hy.symm

theorem Renamed.args (h : Renamed b s ρ σ) {as : List AnfAtom} (hs : ∀ x ∈ fv as, x ∈ s) :
    evalPureAtoms ρ as = evalPureAtoms σ (as.map (atom b)) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [fv,List.flatMap_cons,List.mem_append] at hs
    rw [evalPureAtoms,List.map_cons,evalPureAtoms,h.read (fun x hx => hs x (.inl hx)),
      ih (fun x hx => hs x (.inr hx))]

theorem Renamed.rhsEq (h : Renamed b s ρ σ) {r : AnfRhs}
    (hs : ∀ x ∈ reads r, x ∈ s) (ts : Table) : R ts ρ r = R ts σ (rhs b r) := by
  apply renameEq
  intro x hx
  obtain ⟨_,l,r⟩ := h _ (hs x hx)
  exact l.trans r.symm

structure Site where
  base : Nat
  dest : Option Nat
  labels : Labels
  pins : Vars
  extra : List AnfAtom := []

def Site.push (c : Site) (j : Nat) : Site :=
  {c with labels := (j,c.base+j)::c.labels, pins := (c.base+j)::c.pins}

def At (c : Site) (s : Vars) (ds os : Table) (n : Nat) (ρ σ : PureEnv)
    (js ks : Stack) (p : Post) :=
  World ds os n ∧ Renamed c.base s ρ σ ∧
  Links ds os n p c.labels c.pins js ks ∧ Returns os n p c.dest c.pins ks c.extra c.base σ

structure Meta where
  next : Nat
  layout : FieldLayout := {}

structure Code (ds : Table) (c : Site) (s : Vars) (e : AnfExp) where
  exp : AnfExp
  state : Meta
  ok : ∀ {os n ρ σ js ks p}, At c s ds os n ρ σ js ks p →
    Rel n (seqR (E ds ρ js e) p) (E os σ ks exp)

variable {c : Site} {e u : AnfExp}
theorem At.shift (h : At c s ds os (n+1) ρ σ js ks p) :
    At c s ds os n ρ σ js ks (skip p 1) :=
  ⟨h.1.down (by omega),h.2.1,h.2.2.1.shift (by omega),h.2.2.2.shift (by omega)⟩

def finish (a : AnfAtom) (tmp : Nat) : Option Nat → List AnfAtom → AnfExp
  | none,_ => .ret a
  | some j,[] => .jmp j [a]
  | some j,as@(_::_) => .letVal tmp (.applyN a as) (.jmp j [.var tmp])

theorem gated {x y : Run} {v : PureVal} (h : Rel n (p v) y) (eq : x = later (now (some v))) :
    Rel n (seqR x p) y := by
  subst x
  constructor
  · rintro (_|i) hi z hz
    · contradiction
    exact h.1 _ hi z hz
  · intro i hi z hz
    obtain ⟨k,hk⟩ := h.2 i hi z hz
    refine ⟨k+1,?_⟩
    rintro (_|j) hj
    · omega
    exact hk (j+1) (by omega)

def retCode (ds : Table) (c : Site) (s : Vars) (st : Meta) (a : AnfAtom)
    (ha : ∀ x ∈ av a, x ∈ s) : Code ds c s (.ret a) :=
  ⟨finish (atom c.base a) st.next c.dest c.extra,
    if c.extra.isEmpty then st else {st with next := st.next+1}, by
    intro os n ρ σ js ks p h
    obtain ⟨v,hv⟩ : ∃ v, evalPureAtom ρ a = some v := by
      cases a with
      | scalar => exact ⟨_,rfl⟩
      | var x =>
        obtain ⟨v,hv,_⟩ := h.2.1 x (ha x (by simp [av]))
        exact ⟨v,hv⟩
    have he := (h.2.1.read ha).symm.trans hv
    rw [eRet,hv]
    have hr := h.2.2.2.2 _ pin σ (fun _ _ => rfl) v
    cases hd : c.dest <;> rw [hd] at hr
    · rw [finish,eRet,he]
      cases n with
      | zero => exact Rel.zero ..
      | succ n =>
        rw [laterSeq,seqSome]
        exact (shiftRel hr (i := 1) (m := n) (by omega)).step
    · cases hx : c.extra <;> rw [hx] at hr
      · rw [finish,eJmp,evalPureAtoms,he,evalPureAtoms]
        exact gated hr rfl
      · rw [finish,eLet,rApply,he]
        apply Rel.right
        apply gated (v := v) _ rfl
        rename_i a as
        have hj (w : PureVal) (j : Nat) :
            E os (σ.bind st.next w) ks (.jmp j [.var st.next]) = later (J os ks j [w]) := by
          simp [eJmp,evalPureAtoms,evalPureAtom,lookup,Option.elim]
        simp only [Exit,hj] at hr ⊢
        cases hargs : evalPureAtoms σ (a::as) <;> rw [hargs] at hr <;> exact hr⟩

def jumpCode (ds : Table) (c : Site) (s : Vars) (st : Meta) (j : Nat) (as : List AnfAtom)
    (ha : ∀ x ∈ fv as, x ∈ s) (hj : (j,c.base+j) ∈ c.labels) : Code ds c s (.jmp j as) :=
  ⟨.jmp (c.base+j) (as.map (atom c.base)),st,by
    intro os n ρ σ js ks p h
    rw [eJmp,eJmp,← h.2.1.args ha]
    cases evalPureAtoms ρ as with
    | none => cases n <;> simp only [Option.elim,laterSeq,seqNone]; exact Rel.zero ..; exact (Rel.const _ _).step
    | some vs => exact h.2.2.1.get hj vs⟩

def letCode {rep : SlotRep} (x : Nat) (r : AnfRhs) (hr : ∀ y ∈ reads r, y ∈ s)
    (child : Code ds c (x::s) e) : Code ds c s (.letVal x r e rep) :=
  ⟨.letVal (c.base+x) (rhs c.base r) child.exp rep,child.state,by
    intro os n ρ σ js ks p h
    cases n with
    | zero => exact Rel.zero ..
    | succ n =>
      rw [eLet,eLet,laterSeq,assoc,h.2.1.rhsEq hr ds]
      exact ((h.shift.1.1 _ _).seq fun v =>
        child.ok ⟨h.shift.1,h.2.1.add x v,h.shift.2.2.1,h.shift.2.2.2.more [x] [v]⟩).step⟩

def ifCode (a : AnfAtom) (ha : ∀ x ∈ av a, x ∈ s) (l : Code ds c s u) (r : Code ds c s e) :
    Code ds c s (.ifScalar a u e) :=
  ⟨.ifScalar (atom c.base a) l.exp r.exp,r.state,by
    intro os n ρ σ js ks p h
    cases n with
    | zero => exact Rel.zero ..
    | succ n =>
      rw [eIf,eIf,laterSeq,← h.2.1.read ha]
      apply Rel.step
      split
      · split
        · exact l.ok h.shift
        · exact r.ok h.shift
      · exact Rel.const _ _⟩

def joinCode (j : Nat) (ps : Vars) (hj : j ∉ c.labels.map Prod.fst)
    (hk : c.base+j ∉ c.pins) (l : Code ds (c.push j) (ps++s) u) (r : Code ds (c.push j) s e) :
    Code ds c s (.jp j ps u e) :=
  ⟨.jp (c.base+j) (ps.map (c.base+·)) l.exp r.exp,r.state,by
    intro os n ρ σ js ks p h
    cases n with
    | zero => exact Rel.zero ..
    | succ n =>
      rw [eJp,eJp,laterSeq]
      apply Rel.step
      refine r.ok ⟨h.shift.1,h.2.1,?_,⟨h.shift.2.2.2.1,fun ws hw => h.shift.2.2.2.2 ws (unpin hw hk)⟩⟩
      apply h.shift.2.2.1.push hj hk (List.length_map ..)
      intro i m hi us ws _ hw edges vs hl
      refine l.ok ⟨h.1.down (by omega), h.2.1.more hl,edges,?_⟩
      have ret := (h.shift.2.2.2.shift hi).more ps vs
      refine ⟨ret.1,?_⟩
      intro ws' hw'
      exact ret.2 ws' (unpin (fun z hz => (hw' z hz).trans (hw z hz)) hk)⟩

structure Arms (ds : Table) (c : Site) (s : Vars) (as : List AnfAlt) (d : Option AnfExp) where
  alts : List AnfAlt
  other : Option AnfExp
  state : Meta
  ok : ∀ {os n ρ σ js ks p}, At c s ds os n ρ σ js ks p → ∀ v,
    Rel n (seqR (branches ds ρ js v as d) p) (branches os σ ks v alts other)

def armCode {as : List AnfAlt} {d : Option AnfExp} (t : UInt16) (sc : Bool) (ps : Vars)
    (l : Code ds c (ps++s) e) (r : Arms ds c s as d) : Arms ds c s (.mk t sc ps e :: as) d :=
  ⟨.mk t sc (ps.map (c.base+·)) l.exp :: r.alts,r.other,r.state,by
    intro os n ρ σ js ks p h v
    have rest := r.ok h v
    have arm (vs : List PureVal) (hl : ps.length = vs.length) :=
      l.ok (ρ := ρ.bindMany ps vs) (σ := σ.bindMany (ps.map (c.base+·)) vs)
        ⟨h.1,h.2.1.more hl,h.2.2.1,h.2.2.2.more ps vs⟩
    unfold branches at rest ⊢
    cases sc <;> cases v <;> simp only [findMatchingPureAlt,List.length_map,List.isEmpty_map] <;>
      try exact rest
    · rename_i tag fields
      by_cases he : (tag == t && ps.length == fields.length) = true <;> simp only [he,↓reduceIte]
      · exact arm _ (eq_of_beq (Bool.and_eq_true_iff.mp he).2)
      · exact rest
    · rename_i z
      by_cases he : (z == t.toUInt64 && ps.isEmpty) = true <;> simp only [he,↓reduceIte]
      · have hn := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp he).2
        subst ps
        exact arm [] rfl
      · exact rest⟩

def caseCode {as : List AnfAlt} {d : Option AnfExp} (x : Nat) (hx : x ∈ s)
    (t : Arms ds c s as d) : Code ds c s (.cases x as d) :=
  ⟨.cases (c.base+x) t.alts t.other,t.state,by
    intro os n ρ σ js ks p h
    obtain ⟨v,hv,hw⟩ := h.2.1 x hx
    cases n with
    | zero => exact Rel.zero ..
    | succ n =>
      rw [eCases,eCases,hv,hw,laterSeq]
      exact (t.ok h.shift v).step⟩

theorem Renamed.inputs (h : Renamed b s ρ σ) {as : List AnfAtom} (hs : ∀ x ∈ fv as, x ∈ s) :
    ∃ vs, evalPureAtoms ρ as = some vs ∧ as.length = vs.length :=
  available (fun x hx => by obtain ⟨v,hv,_⟩ := h x hx; exact ⟨v,hv⟩) hs

def tailCode (ds : Table) (c : Site) (s : Vars) (st : Meta) (f : Nat) (as : List AnfAtom)
    (ha : ∀ x ∈ fv as, x ∈ s) (wide : Bool) (plain : c.extra = []) : Code ds c s (.tailCall f as) :=
  let args := as.map (atom c.base)
  let tmp := st.next
  match hd : c.dest with
  | none => ⟨.tailCall f args,st,by
    intro os n ρ σ js ks p h
    obtain ⟨vs,hv,_⟩ := h.2.1.inputs ha
    rw [eTail,eTail,show evalPureAtoms σ args = some vs from (h.2.1.args ha).symm.trans hv,hv]
    have ok : ∀ v, Rel n (p v) (done v) := by
      intro v; have t := h.2.2.2.2 _ pin σ (fun _ _ => rfl) v; rw [hd] at t; exact t
    simpa only [seqDone,Option.elim] using (h.1.2 f vs).seq ok⟩
  | some j =>
    let l := st.layout
    ⟨.letVal tmp (.directCall f args) (.jmp j [.var tmp]),
      ⟨tmp+1,if wide then l.bind tmp (.rawWord 64) else l⟩,by
      intro os n ρ σ js ks p h
      obtain ⟨vs,hv,_⟩ := h.2.1.inputs ha
      rw [eTail,eLet,rDirect,eTail,show evalPureAtoms σ args = some vs from (h.2.1.args ha).symm.trans hv,hv]
      apply Rel.right
      apply (h.1.2 f vs).seq
      intro v
      have t := h.2.2.2.2 _ pin σ (fun _ _ => rfl) v
      rw [hd,plain] at t
      simp only [eJmp,evalPureAtoms,evalPureAtom,lookup,ite_true,Option.elim]
      exact t⟩

/-- Strict argument moves precede the copied body. -/
def prepare (base : Nat) : Vars → List AnfAtom → AnfExp → AnfExp
  | x::xs,a::as,e => .letVal (base+x) (.atom a) (prepare base xs as e)
  | _,_,e => e

theorem prepare_ok {x : Run} {as : List AnfAtom} (hl : ps.length = vs.length)
    (hv : evalPureAtoms σ as = some vs) (sm : ∀ z ∈ fv as, z < b)
    (run : Rel n x (E os (σ.bindMany (ps.map (b+·)) vs) ks e)) :
    Rel n x (E os σ ks (prepare b ps as e)) := by
  induction ps generalizing vs σ as with
  | nil => exact run
  | cons y ps ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      cases as with
      | nil => cases hv
      | cons a as =>
        rw [evalPureAtoms] at hv
        split at hv <;> try contradiction
        next ha ht =>
          cases hv
          have sm' : ∀ z ∈ fv as, z < b := fun z hz => sm z (List.mem_append_right _ hz)
          have eq : Agree (fv as) σ (σ.bind (b+y) v) := by
            intro z hz
            have := sm' z hz
            rw [lookup,ite_eq_right (by omega)]
          have r := ih (Nat.succ.inj hl) (eq.atoms.symm.trans ht) sm' run
          rw [prepare,eLet,show R os σ (.atom a) = later (now (some v)) by
            funext i; cases i <;> simp [R,evalPureRhs,later,now,ha]]
          apply Rel.right
          apply Rel.symm
          apply gated (v := v) _ rfl
          exact r.symm

theorem callBody (ds : Table) (f : Nat) (d : AnfFunDecl) (hd : ds[f]? = some d)
    (vs : List PureVal) (hl : d.params.length = vs.length) :
    C ds f vs = E ds (PureEnv.bindMany [] (d.params.map Prod.fst) vs) [] d.body := by
  funext i; simp [C,evalPureModule,hd,hl,E]


theorem emptyLinks : Links ds os n p [] zs js ks := by
  intro _ _ _ _ _ _ _ _ _ h; contradiction

theorem doneReturns : Returns os n done none zs ks extra base σ :=
  ⟨fun _ => rfl,fun _ _ _ _ _ => Rel.const _ _⟩

def inlineTail (root : c.dest = none) {f : Nat} {d : AnfFunDecl} {as : List AnfAtom}
    (hd : ds[f]? = some d) (hl : d.params.length = as.length)
    (ha : ∀ x ∈ fv as, x ∈ s) (sm : ∀ x ∈ fv (as.map (atom c.base)), x < b)
    (body : Code ds ⟨b,c.dest,[],c.pins,[]⟩ (d.params.map Prod.fst) d.body) :
    Code ds c s (.tailCall f as) :=
  ⟨prepare b (d.params.map Prod.fst) (as.map (atom c.base)) body.exp,body.state,by
    intro os n ρ σ js ks p h
    obtain ⟨vs,hv,len⟩ := h.2.1.inputs ha
    have ht := hl.trans len
    rw [eTail,hv]
    have hp := h.2.2.2.1 root
    subst p
    rw [seqDone,Option.elim,callBody ds f d hd vs ht]
    apply Rel.left
    have len' : (d.params.map Prod.fst).length = vs.length := by simp [ht]
    apply prepare_ok len' ((h.2.1.args ha).symm.trans hv) sm
    rw [← seqDone (E ds _ _ _)]
    exact body.ok ⟨h.1,by
      simpa using Renamed.more (b := b) (s := []) (ρ := []) (σ := σ)
        (by simp [Renamed]) len',emptyLinks,by rw [root]; exact doneReturns⟩⟩

theorem prepareStep {x : Run} {as : List AnfAtom} (hl : ps.length = vs.length)
    (hv : evalPureAtoms σ as = some vs) (sm : ∀ z ∈ fv as, z < b)
    (ne : as ≠ []) (run : Rel n x (E os (σ.bindMany (ps.map (b+·)) vs) ks e)) :
    Rel (n+1) (later x) (E os σ ks (prepare b ps as e)) := by
  cases ps with
  | nil => cases vs with
    | cons => contradiction
    | nil => cases as with
      | nil => contradiction
      | cons => simp [evalPureAtoms] at hv; split at hv <;> cases hv
  | cons y ps =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      cases as with
      | nil => cases hv
      | cons a as =>
        rw [evalPureAtoms] at hv
        split at hv <;> try contradiction
        next ha ht =>
          cases hv
          have sm' : ∀ z ∈ fv as, z < b := fun z hz => sm z (List.mem_append_right _ hz)
          have eq : Agree (fv as) σ (σ.bind (b+y) v) := by
            intro z hz
            have := sm' z hz
            rw [lookup,ite_eq_right (by omega)]
          have r := prepare_ok (Nat.succ.inj hl) (eq.atoms.symm.trans ht) sm' run
          rw [prepare,eLet,show R os σ (.atom a) = later (now (some v)) by
            funext i; cases i <;> simp [R,evalPureRhs,later,now,ha]]
          apply Rel.step
          apply Rel.symm
          apply gated (v := v) _ rfl
          exact r.symm

/-- A single returning spine needs no join. Keeping it straight also
    leaves constructor producers next to their destructors for the next
    simplification pass. -/
structure Spine (ds : Table) (b : Nat) (s : Vars) (e : AnfExp) where
  emit : Nat → AnfExp → AnfExp
  ok : ∀ {os n ρ σ ks p dst k}, World ds os n → Renamed b s ρ σ →
    (∀ τ, Low b σ τ → ∀ v, Rel n (p v) (E os (τ.bind dst v) ks k)) →
    Rel n (seqR (E ds ρ [] e) p) (E os σ ks (emit dst k))

def spine (ds : Table) (b : Nat) : (s : Vars) → (e : AnfExp) → Option (Spine ds b s e)
  | s, .ret a =>
    if h : ∀ x ∈ av a, x ∈ s then
      some ⟨fun dst k => .letVal dst (.atom (atom b a)) k, by
        intro os n ρ σ ks p dst k _ ren cont
        rw [eRet,eLet,ren.read h]
        have e : R os σ (.atom (atom b a)) = later (now (evalPureAtom σ (atom b a))) := by
          funext i; cases i <;> rfl
        rw [e]
        apply Rel.right
        apply Rel.seq
        · cases evalPureAtom σ (atom b a) <;> exact (Rel.const _ _).both
        exact cont _ (fun _ _ => rfl)⟩
    else none
  | s, .letVal x r e rep => do
    if h : ∀ y ∈ reads r, y ∈ s then
      let a ← spine ds b (x::s) e
      return ⟨fun dst k => .letVal (b+x) (rhs b r) (a.emit dst k) rep, by
        intro os n ρ σ ks p dst k w ren cont
        cases n with
        | zero => exact Rel.zero ..
        | succ n =>
          rw [eLet,eLet,laterSeq,assoc,ren.rhsEq h ds]
          apply Rel.step
          apply (w.down (m := n) (by omega)).1 _ _ |>.seq
          intro v
          apply a.ok (w.down (by omega)) (ren.add x v)
          intro τ ht z
          apply shiftRel (i := 1) (n := n+1) _ (by omega)
          apply cont
          intro y hy
          rw [ht y hy,lookup,ite_eq_right (by omega)]⟩
    else none
  | _, _ => none

def inlineSpine {rep : SlotRep} (root : c.dest = none) {f x : Nat} {d : AnfFunDecl} {as : List AnfAtom}
    (hd : ds[f]? = some d) (hl : d.params.length = as.length)
    (ha : ∀ x ∈ fv as, x ∈ s) (sm : ∀ x ∈ fv (as.map (atom c.base)), x < b)
    (ne : as ≠ []) (low : ∀ x ∈ s, c.base+x < b) (st : Meta)
    (body : Spine ds b (d.params.map Prod.fst) d.body)
    (rest : Code ds c (x::s) e) : Code ds c s (.letVal x (.directCall f as) e rep) :=
  ⟨prepare b (d.params.map Prod.fst) (as.map (atom c.base))
    (body.emit (c.base+x) rest.exp),st,by
    intro os n ρ σ js ks p h
    obtain ⟨vs,hv,len⟩ := h.2.1.inputs ha
    have ht := hl.trans len
    have hp := h.2.2.2.1 root
    subst p
    rw [seqDone,eLet,rDirect,eTail,hv,Option.elim,callBody ds f d hd vs ht,laterSeq]
    apply Rel.left
    cases n with
    | zero => exact Rel.zero ..
    | succ n =>
      have len' : (d.params.map Prod.fst).length = vs.length := by simp [ht]
      apply prepareStep len' ((h.2.1.args ha).symm.trans hv) sm (by simpa using ne)
      apply body.ok (h.1.down (by omega))
      · simpa using Renamed.more (b := b) (s := []) (ρ := []) (σ := σ)
          (by simp [Renamed]) len'
      intro τ ht v
      have ren : Renamed c.base s ρ τ := by
        intro y hy
        obtain ⟨z,hz,he⟩ := h.2.1 y hy
        have bound := low y hy
        refine ⟨z,hz,?_⟩
        rw [ht _ bound,outside _ _ _ _ (by simp; omega)]
        exact he
      have run := rest.ok (ρ := ρ.bind x v) (σ := τ.bind (c.base+x) v)
        ⟨h.1,ren.add x v,h.2.2.1,by rw [root]; exact doneReturns⟩
      rw [seqDone] at run
      exact shiftRel run (i := 1) (m := n) (by omega)⟩

def inlineLet {rep : SlotRep} (root : c.dest = none) {f x : Nat} {d : AnfFunDecl} {as : List AnfAtom}
    (hd : ds[f]? = some d) (hl : d.params.length = as.length)
    (ha : ∀ x ∈ fv as, x ∈ s) (sm : ∀ x ∈ fv (as.map (atom c.base)), x < b)
    (j : Nat) (fresh : j ∉ c.pins)
    (body : Code ds ⟨b,some j,[],j::c.pins,[]⟩ (d.params.map Prod.fst) d.body)
    (rest : Code ds c (x::s) e) : Code ds c s (.letVal x (.directCall f as) e rep) :=
  ⟨.jp j [c.base+x] rest.exp
    (prepare b (d.params.map Prod.fst) (as.map (atom c.base)) body.exp),body.state,by
    intro os n ρ σ js ks p h
    obtain ⟨vs,hv,len⟩ := h.2.1.inputs ha
    have ht := hl.trans len
    have hp := h.2.2.2.1 root
    subst p
    rw [seqDone,eLet,rDirect,eTail,hv,Option.elim,callBody ds f d hd vs ht,eJp,laterSeq]
    cases n with
    | zero => exact Rel.zero ..
    | succ n =>
      apply Rel.left
      apply Rel.step
      have len' : (d.params.map Prod.fst).length = vs.length := by simp [ht]
      apply prepare_ok len' ((h.2.1.args ha).symm.trans hv) sm
      refine body.ok ⟨h.1.down (by omega),?_,emptyLinks,⟨by simp,?_⟩⟩
      · simpa using Renamed.more (b := b) (s := []) (ρ := []) (σ := σ)
          (by simp [Renamed]) len'
      intro ws hw _ _ v
      have hj := hw j (by simp)
      simp only [findJ,List.find?_cons,beq_self_eq_true] at hj
      simp only [Exit,J,findJ,hj,List.length_cons,List.length_nil,beq_self_eq_true,ite_true]
      apply Rel.right
      apply shiftRel (i := 1) (n := n+1) _ (by omega)
      have keep : Pin c.pins ks ws := unpin hw fresh
      have links : Links ds os (n+1) done c.labels c.pins js ws :=
        fun us ws' hu hw' => h.2.2.1 us ws' hu (fun z hz => (hw' z hz).trans (keep z hz))
      have ret : Returns os (n+1) done c.dest c.pins ws c.extra c.base (σ.bind (c.base+x) v) := by rw [root]; exact doneReturns
      have run := rest.ok (ρ := ρ.bind x v) (σ := σ.bind (c.base+x) v)
        ⟨h.1,h.2.1.add x v,links,ret⟩
      rw [seqDone] at run
      exact run⟩

/-- The fresh state formals precede the renamed ordinary formals. The
    application is performed at each returning leaf, before the shared
    continuation. No global closure index or externally visible arity changes. -/
def stateVars (base m : Nat) := (List.range m).map (base+·)

theorem stateSmall (base m : Nat) (x : Nat) (h : x ∈ stateVars base m) :
    x < base+m := by
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
  exact Nat.add_lt_add_left (List.mem_range.mp hj) _

theorem untouched {xs : Vars} {a : List AnfAtom} {ws : List PureVal}
    (ha : ∀ z ∈ fv a, z < b) (h : evalPureAtoms σ a = some vs) :
    evalPureAtoms (σ.bindMany (xs.map (b+·)) ws) a = some vs := by
  have eq : Agree (fv a) (σ.bindMany (xs.map (b+·)) ws) σ := by
    intro x hx
    have lt := ha x hx
    exact outside _ _ _ _ (by simp; omega)
  exact eq.atoms.trans h

def inlineEta {rep rep2 : SlotRep} (root : c.dest = none) {f x y : Nat} {d : AnfFunDecl}
    {as more : List AnfAtom} (hd : ds[f]? = some d) (hl : d.params.length = as.length)
    (ha : ∀ x ∈ fv as, x ∈ s) (hm : ∀ x ∈ fv more, x ∈ s)
    (sm : ∀ x ∈ fv (as.map (atom c.base)), x < b)
    (sm' : ∀ x ∈ fv (more.map (atom c.base)), x < b)
    (hx : x ∉ s) (ne : more ≠ []) (j : Nat) (fresh : j ∉ c.pins)
    (body : Code ds ⟨b+more.length,some j,[],j::c.pins,(stateVars b more.length).map .var⟩
      (d.params.map Prod.fst) d.body)
    (rest : Code ds c (y::s) e) :
    Code ds c s (.letVal x (.directCall f as) (.letVal y (.applyN (.var x) more) e rep2) rep) :=
  ⟨.jp j [c.base+y] rest.exp
    (prepare b (List.range more.length) (more.map (atom c.base))
      (prepare (b+more.length) (d.params.map Prod.fst) (as.map (atom c.base)) body.exp)),
    body.state,by
    intro os n ρ σ js ks p h
    obtain ⟨vs,hv,len⟩ := h.2.1.inputs ha
    obtain ⟨ms,he,le⟩ := h.2.1.inputs hm
    have ht := hl.trans len
    have hp := h.2.2.2.1 root
    subst p
    rw [seqDone,eLet,rDirect,eTail,hv,Option.elim,callBody ds f d hd vs ht,eJp,laterSeq]
    cases n with
    | zero => exact Rel.zero ..
    | succ n =>
      apply Rel.left
      apply Rel.step
      have len' : (d.params.map Prod.fst).length = vs.length := by simp [ht]
      let z := stateVars b more.length
      have lz : z.length = ms.length := by simp [z,stateVars,le]
      apply prepare_ok (by simp [le]) ((h.2.1.args hm).symm.trans he) sm'
      have sm2 : ∀ x ∈ fv (as.map (atom c.base)), x < b+more.length :=
        fun x h => Nat.lt_of_lt_of_le (sm x h) (by omega)
      apply prepare_ok len' (untouched sm ((h.2.1.args ha).symm.trans hv)) sm2
      refine body.ok ⟨h.1.down (by omega),?_,emptyLinks,⟨by simp,?_⟩⟩
      · simpa [z,stateVars] using Renamed.more (b := b+more.length) (s := []) (ρ := [])
          (σ := σ.bindMany z ms) (by simp [Renamed]) len'
      intro ws hw τ low v
      have hj := hw j (by simp)
      simp only [findJ,List.find?_cons,beq_self_eq_true] at hj
      have hz : z.Nodup := by
        unfold z stateVars List.Nodup
        rw [List.pairwise_map]
        exact List.Pairwise.imp (fun h eq => h (Nat.add_left_cancel eq)) List.nodup_range
      have read : evalPureAtoms τ (z.map .var) = some ms := by
        have eq : Agree (fv (z.map .var)) τ (σ.bindMany z ms) := by
          intro a ha
          have eq : fv (z.map .var) = z := by
            simp [fv,List.flatMap_map,av]
          rw [eq] at ha
          have lt := stateSmall _ _ a ha
          rw [low _ lt]
          exact outside _ _ _ _ (by simp; omega)
        exact eq.atoms.trans (readParams σ hz lz)
      have nz : z.map AnfAtom.var ≠ [] := by simp [z,stateVars,ne]
      have ex : Exit os ws (some j) (z.map .var) τ v =
          seqR (later (A os v ms)) (fun w => later (J os ws j [w])) := by
        cases hz' : z.map AnfAtom.var with
        | nil => contradiction
        | cons a as => rw [Exit,← hz',read]; rfl
      rw [ex]
      apply shiftRel (i := 1) (n := n+1) _ (by omega)
      rw [eLet]
      apply Rel.left
      have ren : Renamed c.base s (ρ.bind x v) σ := by
        intro u hu
        rw [lookup,ite_eq_right (show x ≠ u from by grind)]
        exact h.2.1 _ hu
      have args := (ren.args hm).trans ((h.2.1.args hm).symm.trans he)
      have app := h.1.1 (ρ.bind x v) (.applyN (.var x) more)
      rw [rApply os,evalPureAtom,lookup,ite_eq_left rfl,args] at app
      apply Rel.seq app
      intro w
      simp only [J,findJ,hj,List.length_cons,List.length_nil,beq_self_eq_true,ite_true]
      apply Rel.right
      have keep : Pin c.pins ks ws := unpin hw fresh
      have links : Links ds os (n+1) done c.labels c.pins js ws :=
        fun us ws' hu hw' => h.2.2.1 us ws' hu (fun z hz => (hw' z hz).trans (keep z hz))
      have ret : Returns os (n+1) done c.dest c.pins ws c.extra c.base (σ.bind (c.base+y) w) :=
        by rw [root]; exact doneReturns
      have run := rest.ok (ρ := (ρ.bind x v).bind y w) (σ := σ.bind (c.base+y) w)
        ⟨h.1,ren.add y w,links,ret⟩
      rw [seqDone] at run
      exact run⟩

def tailResult {rep : SlotRep} (root : c.dest = none) (x f : Nat) (as : List AnfAtom)
    (a : Code ds c s (.tailCall f as)) :
    Code ds c s (.letVal x (.directCall f as) (.ret (.var x)) rep) :=
  ⟨a.exp,a.state,by
    intro os n ρ σ js ks p h
    have run := a.ok h
    have hp := h.2.2.2.1 root
    subst p
    rw [seqDone] at run ⊢
    have eq : E ds ρ js (.letVal x (.directCall f as) (.ret (.var x)) rep) =
        later (E ds ρ js (.tailCall f as)) := by
      rw [eLet,rDirect,eTail,eTail]
      congr 1
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        simp only [seqR,later,eRet,evalPureAtom,lookup,ite_true,now]
        cases (evalPureAtoms ρ as).elim (now none) (C ds f) i <;> rfl
    rw [eq]
    exact run.left⟩

def FieldShift (l src : FieldLayout) (b : Nat) : FieldLayout :=
  {l with slots := src.slots.map (fun (x,r,read) => (b+x,r,read)) ++ l.slots}

structure Plan where
  cost : Bool → Nat → Nat
  hot : Bool
  growth : Nat := 64

mutual
def size : AnfExp → Nat
  | .jp _ ps a b => 1 + ps.length + size a + size b
  | .ifScalar _ a b => 1 + size a + size b
  | .letVal _ _ e _ => 1 + size e
  | .cases _ as d => 1 + sizes as + (match d with | none => 0 | some e => size e)
  | _ => 1
def sizes : List AnfAlt → Nat
  | [] => 0
  | .mk _ _ ps e :: as => ps.length + size e + sizes as
end

abbrev Visit (ds : Table) := ∀ (c : Site) (s : Vars) (_st : Meta) (_hot : Bool) (e : AnfExp),
  Option (Code ds c s e)

def copyArms (go : Visit ds) (c : Site) (s : Vars) (st : Meta) (hot : Bool)
    (as : List AnfAlt) (d : Option AnfExp) : Option (Arms ds c s as d) :=
  match as with
  | [] => match d with
    | none => some ⟨[],none,st,by intro _ _ _ _ _ _ _ _ _; exact Rel.const _ _⟩
    | some e => do
      let a ← go c s st hot e
      return ⟨[],some a.exp,a.state,by intro _ _ _ _ _ _ _ h _; exact a.ok h⟩
  | .mk t sc ps e :: as => do
    let l ← go c (ps++s) st hot e
    return armCode t sc ps l (← copyArms go c s l.state hot as d)

/-- Parameter moves on a straight spine disappear in the following
    substitution pass. Still charge them against the absolute growth cap. -/
def moves : AnfExp → Nat
  | .letVal _ (.atom _) k _ => 1 + moves k
  | .letVal _ _ k _ => moves k
  | _ => 0

def eligible (plan : Plan) (hot : Bool) (f : Nat) (d : AnfFunDecl) (st : Meta) : Bool :=
  d.signature.returns.isNone && size d.body + d.params.length ≤ plan.cost hot f + moves d.body &&
  d.params.length ≤ 32 && st.next < 1000000

def room (d : AnfFunDecl) (st : Meta) (b : Nat) : Meta :=
  ⟨b + max (ceiling d.body) (d.params.map Prod.fst |>.foldr max 0) + 1,
   FieldShift st.layout d.layout b⟩

/-- Read the current sweep table, including changes made by earlier
callers. The equality argument is erased along with the simulation. -/
structure Rows (ds : Table) where
  data : Array AnfFunDecl
  exact : data.toList = ds

theorem Rows.hit (rows : Rows ds) {f : Nat} {d : AnfFunDecl} (h : rows.data[f]? = some d) :
    ds[f]? = some d := by
  rw [← rows.exact]
  simpa using h

def expandTail (rows : Rows ds) (plan : Plan) (go : Visit ds) (c : Site) (s : Vars) (st : Meta)
    (hot : Bool) (f : Nat) (as : List AnfAtom) (ha : ∀ x ∈ fv as, x ∈ s) :
    Option (Code ds c s (.tailCall f as)) := do
  match hd : rows.data[f]? with
  | none => none
  | some d =>
    guard (eligible plan hot f d st && d.layout.wideResult == st.layout.wideResult)
    if ht : c.dest = none ∧ d.params.length = as.length ∧
        ∀ x ∈ fv (as.map (atom c.base)), x < st.next then
      let a ← go ⟨st.next,c.dest,[],c.pins,[]⟩ (d.params.map Prod.fst)
        (room d st st.next) hot d.body
      return inlineTail ht.1 (rows.hit hd) ht.2.1 ha ht.2.2 a
    else none

def expand {rep : SlotRep} (rows : Rows ds) (plan : Plan) (go : Visit ds) (hot : Bool) (x : Nat) (r : AnfRhs)
    (h : ∀ y ∈ reads r, y ∈ s) (rest : Code ds c (x::s) e) :
    Option (Code ds c s (.letVal x r e rep)) :=
  match r with
  | .directCall f as => do
    let st := rest.state
    let j := st.next
    let b := j+1
    match hd : rows.data[f]? with
    | none => none
    | some d =>
      guard (eligible plan hot f d st && d.layout.wideResult == st.layout.wide.contains (c.base+x))
      if ht : c.dest = none ∧ d.params.length = as.length ∧
          (∀ x ∈ fv (as.map (atom c.base)), x < b) ∧ j ∉ c.pins then
        if low : as ≠ [] ∧ ∀ z ∈ s, c.base+z < b then
          if let some linear := spine ds b (d.params.map Prod.fst) d.body then
            return inlineSpine ht.1 (rows.hit hd) ht.2.1 h ht.2.2.1 low.1 low.2 (room d st b) linear rest
        let a ← go ⟨b,some j,[],j::c.pins,[]⟩ (d.params.map Prod.fst) (room d st b) hot d.body
        return inlineLet ht.1 (rows.hit hd) ht.2.1 h ht.2.2.1 j ht.2.2.2 a rest
      else none
  | _ => none

def tryTail (rows : Rows ds) (plan : Plan) (go : Visit ds) (c : Site) (s : Vars) (st : Meta)
    (hot : Bool) (e : AnfExp) : Option (Code ds c s e) :=
  match e with
  | .letVal x (.directCall f as) (.ret (.var y)) rep =>
    if h : x = y ∧ c.dest = none ∧ ∀ z ∈ fv as, z ∈ s then do
      let a ← expandTail rows plan go c s st hot f as h.2.2
      return by obtain ⟨rfl,hr,_⟩ := h; exact tailResult hr x f as a
    else none
  | _ => none

/- Uniform return-PAP arity. A missing default is a failing path, not a
    competing return. Requiring the same deficit avoids over-saturating a
    different method on another arm. -/
mutual
def returnsPap (missing : Nat) : AnfExp → Bool
  | .letVal x (.mkPap _ ar cs) (.ret (.var y)) _ => x == y && ar == cs.length + missing
  | .letVal _ _ b _ => returnsPap missing b
  | .ifScalar _ a b => returnsPap missing a && returnsPap missing b
  | .cases _ as d => returnsPaps missing as &&
    (match d with | none => !as.isEmpty | some b => returnsPap missing b)
  | _ => false
def returnsPaps (missing : Nat) : List AnfAlt → Bool
  | [] => true
  | .mk _ _ _ b :: as => returnsPap missing b && returnsPaps missing as
end

def tryEta (rows : Rows ds) (plan : Plan) (go sub : Visit ds) (c : Site) (s : Vars) (st : Meta)
    (hot : Bool) (e : AnfExp) : Option (Code ds c s e) :=
  match e with
  | .letVal x (.directCall f as) (.letVal y (.applyN (.var z) more) k rep2) rep => do
    match hd : rows.data[f]? with
    | none => none
    | some d =>
      guard (plan.cost hot f > 0 && returnsPap more.length d.body &&
        size d.body + as.length + more.length ≤ 128 && d.signature.returns.isNone &&
        !d.layout.wideResult && !st.layout.wide.contains (c.base+y) &&
        !(fv more).any (fun i => st.layout.wide.contains (c.base+i)))
      if h : x = z ∧ c.dest = none ∧ d.params.length = as.length ∧ (∀ i ∈ fv as, i ∈ s) ∧
          (∀ i ∈ fv more, i ∈ s) ∧ x ∉ s ∧ more ≠ [] then
        let rest ← go c (y::s) st hot k
        let j := rest.state.next
        let b := j+1
        let base := b+more.length
        if hs : (∀ i ∈ fv (as.map (atom c.base)), i < b) ∧
            (∀ i ∈ fv (more.map (atom c.base)), i < b) ∧ j ∉ c.pins then
          let a ← sub ⟨base,some j,[],j::c.pins,(stateVars b more.length).map .var⟩
            (d.params.map Prod.fst) (room d rest.state base) hot d.body
          return by
            obtain ⟨rfl,root,hl,ha,hm,hx,ne⟩ := h
            exact inlineEta root (rows.hit hd) hl ha hm hs.1 hs.2.1 hx ne j hs.2.2 a rest
        else none
      else none
  | _ => none

def copy (rows : Rows ds) (plan : Plan) : Nat → Bool → Visit ds
  | 0, _, _, _, _, _, _ => none
  | k+1, top, c, s, st, hot, e =>
    let go := copy rows plan k top
    let sub := copy rows plan k false
    match (if top then tryEta rows plan go sub c s st hot e <|> tryTail rows plan sub c s st hot e else none) with
    | some a => some a
    | none =>
      match e with
      | .ret a =>
        if h : ∀ x ∈ av a, x ∈ s then some (retCode ds c s st a h) else none
      | .letVal x r e rep =>
        if h : ∀ y ∈ reads r, y ∈ s then do
          let t ← go c (x::s) st hot e
          return (if top then expand rows plan sub hot x r h t else none).getD (letCode x r h t)
        else none
      | .ifScalar a u e =>
        if h : ∀ x ∈ av a, x ∈ s then do
          let l ← go c s st hot u
          return ifCode a h l (← go c s l.state hot e)
        else none
      | .cases x as d =>
        if h : x ∈ s then do return caseCode x h (← copyArms go c s st hot as d) else none
      | .jp j ps u e =>
        if h : j ∉ c.labels.map Prod.fst ∧ c.base+j ∉ c.pins then do
          let l ← go (c.push j) (ps++s) st true u
          return joinCode j ps h.1 h.2 l (← go (c.push j) s l.state hot e)
        else none
      | .jmp j as =>
        if h : (∀ x ∈ fv as, x ∈ s) ∧ (j,c.base+j) ∈ c.labels then
          some (jumpCode ds c s st j as h.1 h.2)
        else none
      | .tailCall f as =>
        if h : (∀ x ∈ fv as, x ∈ s) ∧ c.extra = [] then
          some ((if top then expandTail rows plan sub c s st hot f as h.1 else none).getD
            (tailCode ds c s st f as h.1 ((rows.data[f]?.map (·.layout.wideResult)).getD false) h.2))
        else none
      | _ => none

def root : Site := ⟨0,none,[],[],[]⟩

/-- The depth limit alone admits exponentially many case arms. Bound
the whole residual tree across successive sweeps, counting join formals
and pattern fields too. The allowance of a particular plan can be smaller. -/
def bodyLimit : Nat := 256

def visitFrom (rows : Rows ds) (a : Plan) (d : AnfFunDecl) :
    Option (Code ds root (d.params.map Prod.fst) d.body) := do
  let before := size d.body
  guard (before < bodyLimit)
  let st : Meta := ⟨ceilingDecl d,d.layout⟩
  let out ← copy rows a 256 true root (d.params.map Prod.fst) st a.hot d.body
  guard (depth out.exp < 231 && size out.exp ≤ min bodyLimit (before + a.growth))
  return out

def changeFrom (rows : Rows ds) (a : Plan) (d : AnfFunDecl) : AnfFunDecl :=
  match visitFrom rows a d with
  | none => d
  | some t =>
    let bound := ({d with body := t.exp, signature := {}} : AnfFunDecl).layout.slots
    let slots := t.state.layout.slots.filter fun s => (bound.lookup s.1).isNone
    {d with body := t.exp, nextFreshId := t.state.next, signature := {d.signature with slots}}

def visit (ds : Table) := visitFrom (ds := ds) ⟨ds.toArray,by simp⟩
def change (ds : Table) := changeFrom (ds := ds) ⟨ds.toArray,by simp⟩

def one (ds : Table) (f : Nat) (a : Plan) : Table :=
  match ds[f]? with
  | none => ds
  | some d => ds.set f (change ds a d)

theorem one_at (ds : Table) (f g : Nat) (a : Plan) :
    (one ds f a)[g]? = ds[g]?.map fun d => if f = g then change ds a d else d := by
  unfold one
  cases hf : ds[f]? with
  | none =>
    by_cases h : f = g
    · subst g; simp [hf]
    · simp [h]
  | some d =>
    rw [List.getElem?_set]
    by_cases h : f = g
    · subst g
      obtain ⟨lt,rfl⟩ := List.getElem?_eq_some_iff.mp hf
      simp [lt]
    · simp [h]


def Correct (ds os : Table) :=
  ∀ n, World ds os n → Bodies ds os n → Calls ds os n

theorem simulation (ok : Correct ds os) (n : Nat) :
    Bodies ds os n ∧ Calls ds os n ∧ World ds os n ∧
    ∀ v vs, Rel n (A ds v vs) (A os v vs) := by
  induction n with
  | zero =>
    exact ⟨fun _ _ _ => Rel.zero ..,fun _ _ => Rel.zero ..,
      ⟨fun _ _ => Rel.zero ..,fun _ _ => Rel.zero ..⟩,fun _ _ => Rel.zero ..⟩
  | succ n ih =>
    obtain ⟨exp,call,world,ap⟩ := ih
    have w : World ds os (n+1) := ⟨rhsStep call ap,fun f vs => (call f vs).step⟩
    have b := identical exp call world.1
    exact ⟨b,ok _ w b,w,applyStep call ap⟩

theorem equivalent {a t : Run} (h : Same a t) (v : PureVal) :
    (∃ i, a i = some v) ↔ (∃ j, t j = some v) := by
  constructor
  · rintro ⟨i,hv⟩
    obtain ⟨k,hk⟩ := (h (i+1)).1 i (by omega) v hv
    exact ⟨_,hk k (Nat.le_refl _)⟩
  · rintro ⟨i,hv⟩
    obtain ⟨k,hk⟩ := (h (i+1)).2 i (by omega) v hv
    exact ⟨_,hk k (Nat.le_refl _)⟩

theorem code_ok (w : World ds os n) (a : Code ds root ps e) (hl : ps.length = vs.length) :
    Rel n (E ds (PureEnv.bindMany [] ps vs) [] e)
      (E os (PureEnv.bindMany [] ps vs) [] a.exp) := by
  have h : Renamed root.base ps (PureEnv.bindMany [] ps vs) (PureEnv.bindMany [] ps vs) := by
    intro x hx
    simpa [root] using inside [] [] hl x hx
  have t := a.ok (ρ := PureEnv.bindMany [] ps vs) (σ := PureEnv.bindMany [] ps vs)
    (js := []) (ks := []) ⟨w,h,emptyLinks,doneReturns⟩
  rw [seqDone] at t
  exact t

theorem one_sound (ds : Table) (f : Nat) (a : Plan) (g : Nat) (vs : List PureVal) (v : PureVal) :
    (∃ i, C ds g vs i = some v) ↔ (∃ j, C (one ds f a) g vs j = some v) := by
  suffices ok : Correct ds (one ds f a) from equivalent (fun n => (simulation ok n).2.1 g vs) v
  intro n w b k xs
  unfold C evalPureModule; simp only [one_at]
  cases ds[k]? with
  | none => exact Rel.const _ _
  | some d =>
    simp only [Option.map_some]
    by_cases ek : f = k
    · simp only [ite_eq_left ek,change,changeFrom]
      cases visitFrom (ds := ds) ⟨ds.toArray,by simp⟩ a d with
      | none =>
        by_cases len : d.params.length = xs.length
        · simp [len]; exact b _ _ _
        · simp [len]; exact Rel.const _ _
      | some t =>
        by_cases len : d.params.length = xs.length
        · simp [len]; exact code_ok (vs := xs) w t (by simp [len])
        · simp [len]; exact Rel.const _ _
    · by_cases len : d.params.length = xs.length
      · simp [len,ek]; exact b _ _ _
      · simp [len,ek]; exact Rel.const _ _

end Sinter.Perceus.Inline
namespace Sinter.Perceus.Inline
open CallArity

mutual
def refs (papOnly : Bool) : AnfExp → List Nat
  | .letVal _ r e _ => match r with
    | .directCall f _ => if papOnly then refs papOnly e else f :: refs papOnly e
    | .mkPap f .. => f :: refs papOnly e
    | _ => refs papOnly e
  | .tailCall f _ => if papOnly then [] else [f]
  | .ifScalar _ l r | .jp _ _ l r => refs papOnly l ++ refs papOnly r
  | .cases _ as d => altRefs papOnly as ++ (match d with | some e => refs papOnly e | none => [])
  | .dup _ e | .drop _ e | .dropReuse _ e | .reset _ _ _ _ e => refs papOnly e
  | _ => []
def altRefs (papOnly : Bool) : List AnfAlt → List Nat
  | [] => []
  | .mk _ _ _ e :: es => refs papOnly e ++ altRefs papOnly es
end

def edges := refs false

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
  let recs := VarBits.ofList <| cs.flatMap fun
    | [f] => if g[f]!.contains f then [f] else []
    | xs => xs
  let uses := g.toList.foldl (init := Array.replicate g.size 0) fun acc es =>
    es.foldl (init := acc) fun a f => if f < a.size then a.set! f (a[f]!+1) else a
  -- Keep non-leaf expansion small. Repeatedly cloning a call chain
  -- increases the live set at joins and can inhibit destructive updates.
  let cost := fun (hot : Bool) (f : Nat) =>
    if recs.contains f then 0 else if !(g[f]?.getD []).isEmpty then 6
    else if hot || uses[f]? == some 1 then 12 else 10
  cs.flatten.filterMap fun f =>
    if g[f]!.any (fun k => !recs.contains k) then some (f,{cost,hot := recs.contains f}) else none

def sweepList (ds : Table) (todo : List (Nat × Plan)) :=
  todo.foldl (fun fs p => one fs p.1 p.2) ds

private def updateRow (a : Array AnfFunDecl) (p : Nat × Plan) : Array AnfFunDecl :=
  match a[p.1]? with
  | none => a
  | some d => a.set! p.1 (changeFrom (ds := a.toList) ⟨a,rfl⟩ p.2 d)

private theorem updateRow_exact (a : Array AnfFunDecl) (p : Nat × Plan) :
    (updateRow a p).toList = one a.toList p.1 p.2 := by
  unfold updateRow one change
  simp only [Array.getElem?_toList, Array.toArray_toList]
  cases a[p.1]? <;> simp [Array.toList_set!]

def sweep (ds : Table) (todo : List (Nat × Plan)) :=
  (todo.foldl updateRow ds.toArray).toList

theorem sweep_exact (ds : Table) (todo : List (Nat × Plan)) :
    sweep ds todo = sweepList ds todo := by
  suffices h : ∀ a : Array AnfFunDecl, (todo.foldl updateRow a).toList = sweepList a.toList todo by
    simpa only [sweep, List.toList_toArray] using h ds.toArray
  induction todo with
  | nil => intro a; rfl
  | cons p ps ih =>
    intro a
    rw [List.foldl_cons, ih, updateRow_exact]
    rfl

theorem sweep_sound (todo : List (Nat × Plan)) (ds : Table) (g : Nat) (vs : List PureVal) (v : PureVal) :
    (∃ i, C ds g vs i = some v) ↔ (∃ j, C (sweep ds todo) g vs j = some v) := by
  rw [sweep_exact]
  induction todo generalizing ds with
  | nil => rfl
  | cons a as ih => exact (one_sound ds a.1 a.2 g vs v).trans (ih _)

def signature (d : AnfFunDecl) :=
  (d.name,d.params,d.signature.result,d.signature.returns)

theorem sweep_signature (todo : List (Nat × Plan)) (ds : Table) (g : Nat) :
    ((sweep ds todo)[g]?).map signature = ds[g]?.map signature := by
  rw [sweep_exact]
  induction todo generalizing ds with
  | nil => rfl
  | cons p ps ih =>
    change ((sweepList (one ds p.1 p.2) ps)[g]?).map signature = _
    rw [ih,one_at]
    cases ds[g]? with
    | none => rfl
    | some d =>
      simp only [Option.map_some]
      split
      · unfold change changeFrom; split <;> rfl
      · rfl

/-- Look for short projection adapters on a loop back edge. A lifted
    continuation may first permute the arguments, then pass the boxes
    to a second procedure that opens them. Exposing both calls lets the
    ordinary projection and dead-binding rules remove the round trip. -/
private def relay : AnfExp → Option (Nat × List AnfAtom)
  | .tailCall f args => some (f,args)
  | .letVal x (.directCall f args) (.ret (.var y)) _ =>
    if x == y then some (f,args) else none
  | _ => none

mutual
-- Before slot closure the layout may still live on the signature.
-- Consult it only for a unary box at a call, without rebuilding the tree.
private def boxedExits (l : FieldLayout) : AnfExp → List Nat
  | .letVal x (.ctorBox _ [_]) b rep =>
    match relay b with
    | some (f,args) =>
      let slot := if rep == .scannedPtr 0 then l.rep x else rep
      if slot == .scannedPtr 1 && args.contains (.var x) then [f] else []
    | none => boxedExits l b
  | .letVal _ _ b _ => boxedExits l b
  | .ifScalar _ a b | .jp _ _ a b => boxedExits l a ++ boxedExits l b
  | .cases _ as fb => boxedArms l as ++ (match fb with | some e => boxedExits l e | none => [])
  | _ => []
private def boxedArms (l : FieldLayout) : List AnfAlt → List Nat
  | [] => []
  | .mk _ _ _ e :: es => boxedExits l e ++ boxedArms l es
end

/-- Only expand toward the original loop, never through its header.
    Both steps use the checked copier and its absolute body limit.
    Leave recursive edges in the general small-function schedule alone. -/
def adapterPlan (ds : Table) : List (Nat × Plan) :=
  let table := ds.toArray
  ds.zipIdx.flatMap fun (d,i) => Id.run do
    let [f] := boxedExits d.signature d.body | return []
    let some first := table[f]? | return []
    let g := ((relay first.body).map Prod.fst).getD f
    let some target := table[g]? | return []
    if i == f || i == g || !(target.body matches .letVal _ (.projField ..) ..) ||
        size target.body > 12 || edges target.body != [i] then return []
    let step (j : Nat) : Nat × Plan :=
      (i, {cost := fun _ k => if k == j then 20 else 0, hot := true, growth := 24})
    return if f == g then [step g] else [step f, step g]

end Sinter.Perceus.Inline

namespace Sinter.Perceus

def inlineSmallFuncs (m : AnfModule) : AnfModule :=
  {m with funcs := Inline.sweep m.funcs (Inline.schedule m.funcs ++ Inline.adapterPlan m.funcs)}

theorem inlineSmallFuncs_sound (m : AnfModule) (args : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m args = some v) ↔
    (∃ j, evalPureModule j (inlineSmallFuncs m) args = some v) :=
  Inline.sweep_sound _ _ _ _ _

theorem inlineSmallFuncs_signatures (m : AnfModule) (i : Nat) :
    (inlineSmallFuncs m).funcs[i]?.map Inline.signature = m.funcs[i]?.map Inline.signature :=
  Inline.sweep_signature _ _ _

end Sinter.Perceus
