-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.TailModMonoid

/-! Inlining before ownership elaboration. Each invocation of a straight-line
helper is expanded into a strict parallel argument binding followed by its
renamed lets. Even a discarded, unbound argument must still fail. -/
set_option autoImplicit false
namespace Sinter.Perceus.Inline
open TailModMonoid

abbrev Ren := List (Nat × Nat)

def lookup (s : Ren) (x : Nat) := (s.find? (·.1 == x)).map Prod.snd

def atom (s : Ren) : AnfAtom → Option AnfAtom
  | .scalar n => some (.scalar n)
  | .var x => (lookup s x).map .var

def rhs (s : Ren) : AnfRhs → Option AnfRhs
  | .atom a => (atom s a).map .atom
  | .prim op a b => do return .prim op (← atom s a) (← atom s b)
  | .arrayLen x => (lookup s x).map .arrayLen
  | .arrayGet x i d => do return .arrayGet (← lookup s x) (← atom s i) d
  | .projField x i => do return .projField (← lookup s x) i
  | _ => none

structure Code where
  exp : AnfExp
  next : Nat
  wide : List Nat := []

def Code.push (c : Code) (l : FieldLayout) (x y : Nat) (r : AnfRhs) : Code :=
  {c with exp := .letVal y r c.exp, wide := if l.wide.contains x then y :: c.wide else c.wide}

-- The offset, independent of the caller's ceiling, is threaded across arms.
structure Site where
  base : Nat
  layout : FieldLayout
  dst : Nat
  cont : AnfExp

def copy (c : Site) : Nat → Ren → Nat → AnfExp → Option Code
  | 0, _, _, _ => none
  | _+1, s, n, .ret a => do
    return ⟨.letVal c.dst (.atom (← atom s a)) c.cont,n,[]⟩
  | k+1, s, n, .letVal x r e => do
    let r' ← rhs s r
    let y := c.base+n
    return (← copy c k ((x,y)::s) (n+1) e).push c.layout x y r'
  | _, _, _, _ => none

def prepare (c : Site) (budget : Nat) (e : AnfExp) :
    Ren → Nat → List Nat → List AnfAtom → Option Code
  | s, n, [], [] => copy c budget s n e
  | s, n, x::xs, a::as => do
    let y := c.base+n
    return (← prepare c budget e ((x,y)::s) (n+1) xs as).push c.layout x y (.atom a)
  | _, _, _, _ => none

variable {ρ σ τ : PureEnv} {b n : Nat} {s : Ren} {c : Site}

def Agree (b : Nat) (ρ σ : PureEnv) := ∀ x, x < b → ρ.lookup? x = σ.lookup? x

theorem Agree.fresh (h : Agree b ρ σ) (n : Nat) (v : PureVal) :
    Agree b ρ (σ.bind (b+n) v) := by
  intro x hx
  rw [lookup_bind,ite_eq_right (by omega),h x hx]

theorem Agree.add (h : Agree b ρ σ) (x : Nat) (v : PureVal) :
    Agree b (ρ.bind x v) (σ.bind x v) := by
  intro z hz
  rw [lookup_bind,lookup_bind,h z hz]

theorem Agree.many (h : Agree b ρ σ) (ps : List Nat) (vs : List PureVal) :
    Agree b (ρ.bindMany ps vs) (σ.bindMany ps vs) := by
  induction ps generalizing ρ σ vs with
  | nil => exact h
  | cons x xs ih =>
    cases vs with
    | nil => exact h
    | cons v vs => exact ih (h.add x v) vs

def Renamed (s : Ren) (m : Nat) (τ σ : PureEnv) :=
  ∀ x y, lookup s x = some y → y < m ∧ τ.lookup? x = σ.lookup? y

theorem Renamed.add (h : Renamed s (b+n) τ σ) (x : Nat) (v : PureVal) :
    Renamed ((x,b+n)::s) (b+(n+1)) (τ.bind x v) (σ.bind (b+n) v) := by
  intro i j hj
  by_cases eq : x = i
  · subst i
    simp [lookup] at hj
    subst j
    simp [lookup_bind,Nat.add_assoc]
  · have h' : lookup s i = some j := by simpa [lookup,eq] using hj
    obtain ⟨lt,r⟩ := h i j h'
    rw [lookup_bind,lookup_bind,ite_eq_right eq,ite_eq_right (by omega)]
    exact ⟨by omega,r⟩

theorem Renamed.read (h : Renamed s n τ σ) {a a' : AnfAtom} (ok : atom s a = some a') :
    evalPureAtom τ a = evalPureAtom σ a' := by
  cases a with
  | scalar => cases ok; rfl
  | var i =>
    obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact (h i j hj).2

theorem Renamed.step (h : Renamed s n τ σ) {r r' : AnfRhs} (ok : rhs s r = some r')
    (ds os : Table) (i j : Nat) :
    evalPureRhs (i+1) ds τ r = evalPureRhs (j+1) os σ r' := by
  cases r <;> simp only [rhs,Option.map_eq_some_iff,Bind.bind,Option.bind_eq_some_iff,
    pure,Option.some.injEq] at ok <;> try contradiction
  case atom =>
    obtain ⟨_,ha,rfl⟩ := ok
    exact h.read ha
  case prim =>
    obtain ⟨_,ha,_,hb,rfl⟩ := ok
    rw [evalPureRhs,evalPureRhs,h.read ha,h.read hb]
  case arrayGet =>
    obtain ⟨_,hx,_,ha,rfl⟩ := ok
    rw [evalPureRhs,evalPureRhs,(h _ _ hx).2,h.read ha]
  all_goals
    obtain ⟨_,hx,rfl⟩ := ok
    rw [evalPureRhs,evalPureRhs,(h _ _ hx).2]

def smallA (b : Nat) : AnfAtom → Bool
  | .var x => x < b
  | _ => true

theorem Agree.atom (h : Agree b ρ σ) {a : AnfAtom} (ok : smallA b a = true) :
    evalPureAtom ρ a = evalPureAtom σ a := by
  cases a with
  | scalar => rfl
  | var x => exact h x (of_decide_eq_true ok)

theorem Agree.atoms (h : Agree b ρ σ) {xs : List AnfAtom} (ok : xs.all (smallA b) = true) :
    evalPureAtoms ρ xs = evalPureAtoms σ xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    rw [evalPureAtoms,evalPureAtoms,h.atom ok.1,ih ok.2]

def enough (fw : Bool) (n i j : Nat) :=
  if fw then i ≤ n ∧ 256*n ≤ j else j ≤ n ∧ 256*n ≤ i

def KOk (c : Site) (ρ : PureEnv) (fw : Bool) (os : Table) (js : List PureJp)
    (p : PureVal → Option PureVal) (n : Nat) :=
  ∀ σ, Agree c.base ρ σ → ∀ v j, (if fw then 256*n ≤ j else j ≤ n) →
    Dir fw (p v) (evalPureExp j os (σ.bind c.dst v) js c.cont)

theorem letEq (ds : Table) (ρ : PureEnv) (js : List PureJp) (i x : Nat)
    (r : AnfRhs) (e : AnfExp) :
    evalPureExp (i+1) ds ρ js (.letVal x r e) =
      (evalPureRhs i ds ρ r).bind fun v => evalPureExp i ds (ρ.bind x v) js e := by
  rw [evalPureExp]
  cases evalPureRhs i ds ρ r <;> rfl

variable {ds os : Table} {fw : Bool} {js : List PureJp} {p : PureVal → Option PureVal}
  {k off : Nat} {e : AnfExp} {out : Code}

theorem copy_ok (hc : copy c k s off e = some out)
    (hs : Renamed s (c.base+off) τ σ) (ha : Agree c.base ρ σ)
    (kont : KOk c ρ fw os js p n) (i j : Nat)
    (fuel : if fw then 256*n+k+1 ≤ j else k+1 ≤ i ∧ j ≤ n+1) :
    Dir fw ((evalPureExp i ds τ [] e).bind p) (evalPureExp j os σ js out.exp) := by
  induction k generalizing off s e out τ σ i j with
  | zero => contradiction
  | succ k ih =>
    cases i with
    | zero => cases fw <;> simp [Dir,evalPureExp] at fuel ⊢
    | succ i =>
    cases j with
    | zero => cases fw <;> simp [Dir,evalPureExp] at fuel ⊢
    | succ j =>
    cases j with
    | zero =>
      cases fw <;> simp at fuel
      cases e <;> simp only [copy,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hc <;>
        try contradiction
      · obtain ⟨_,_,rfl⟩ := hc; simp [Dir,evalPureExp,evalPureRhs]
      · obtain ⟨_,_,_,_,rfl⟩ := hc; simp [Dir,Code.push,evalPureExp,evalPureRhs]
    | succ j =>
    cases e <;> simp only [copy,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hc <;>
      try contradiction
    case ret =>
      obtain ⟨_,hx,rfl⟩ := hc
      rw [evalPureExp,hs.read hx,letEq]
      simp only [evalPureRhs]
      apply TailModMonoid.bind (same _ _)
      intro v
      exact kont σ ha v _ (by cases fw <;> simp at fuel ⊢ <;> omega)
    case letVal x r body =>
      obtain ⟨_,hr,_,he,rfl⟩ := hc
      simp only [Code.push]
      rw [letEq,letEq,Option.bind_assoc]
      cases i with
      | zero => cases fw <;> simp [Dir,evalPureRhs] at fuel ⊢
      | succ i =>
        rw [hs.step hr ds os i j]
        apply TailModMonoid.bind (same _ _)
        intro v
        exact ih he (hs.add x v) (ha.fresh off v) _ _ (by cases fw <;> simp at fuel ⊢ <;> omega)

theorem prepare_ok {xs : List Nat} {as : List AnfAtom}
    (hc : prepare c k e s off xs as = some out) (len : xs.length = as.length)
    (sm : as.all (smallA c.base) = true)
    (hs : Renamed s (c.base+off) τ σ) (ha : Agree c.base ρ σ)
    (kont : KOk c ρ fw os js p n) (i j : Nat)
    (fuel : if fw then 256*n+k+1+xs.length ≤ j else k+1 ≤ i ∧ j ≤ n+1) :
    Dir fw ((evalPureAtoms ρ as).bind fun vs =>
        (evalPureExp i ds (τ.bindMany xs vs) [] e).bind p)
      (evalPureExp j os σ js out.exp) := by
  induction xs generalizing off s as out τ σ j with
  | nil =>
    cases as <;> try contradiction
    exact copy_ok hc hs ha kont _ _ fuel
  | cons x xs ih =>
    cases as with
    | nil => simp at len
    | cons a as =>
      simp only [prepare,Bind.bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at hc
      obtain ⟨u,hu,rfl⟩ := hc
      rw [List.all_cons,Bool.and_eq_true] at sm
      simp only [List.length_cons,Nat.succ.injEq] at len fuel
      cases j with
      | zero => cases fw <;> simp [Dir,evalPureExp] at fuel ⊢
      | succ j =>
      simp only [Code.push]
      rw [letEq]
      cases j with
      | zero => cases fw <;> simp [Dir,evalPureRhs] at fuel ⊢ <;> omega
      | succ j =>
      rw [evalPureRhs,evalPureAtoms,← ha.atom sm.1]
      cases evalPureAtom ρ a with
      | none => cases evalPureAtoms ρ as <;> exact same _ _
      | some v =>
        have t := ih hu len sm.2 (hs.add x v) (ha.fresh off v) (j+1)
          (by cases fw <;> simp at fuel ⊢ <;> omega)
        cases hv : evalPureAtoms ρ as <;> rw [hv] at t <;> exact t

def smallR (b : Nat) : AnfRhs → Bool
  | .atom a | .arrayReserve a => smallA b a
  | .prim _ a d | .arrayReplicate a d => smallA b a && smallA b d
  | .ctorBox _ as | .reuseCtor _ _ as | .directCall _ as | .mkPap _ _ as
  | .mkArray as | .runtimeCall _ as => as.all (smallA b)
  | .applyN a as => smallA b a && as.all (smallA b)
  | .projField x _ | .arrayLen x => x < b
  | .arrayGet x a _ | .arrayPushCow x a => x < b && smallA b a
  | .arraySwapCow x a d | .arraySetCow x a d => x < b && smallA b a && smallA b d

theorem Agree.rhs (h : Agree b ρ σ) {r : AnfRhs} (ok : smallR b r = true)
    (ds : Table) (i : Nat) : evalPureRhs i ds ρ r = evalPureRhs i ds σ r := by
  cases i with
  | zero => rfl
  | succ i =>
    cases r <;> simp only [smallR,Bool.and_eq_true,decide_eq_true_eq] at ok <;>
      rw [evalPureRhs,evalPureRhs] <;>
      try rfl
    all_goals
      first
      | exact h.atom ok
      | rw [h.atoms ok]
      | rw [h _ ok]
      | rw [h.atom ok]
      | rw [h.atom ok.1,h.atom ok.2]
      | rw [h.atom ok.1,h.atoms ok.2]
      | rw [h _ ok.1,h.atom ok.2]
      | rw [h _ ok.1.1,h.atom ok.1.2,h.atom ok.2]

def aMax : AnfAtom → Nat
  | .scalar _ => 0
  | .var x => x

def asMax : List AnfAtom → Nat
  | [] => 0
  | x :: xs => max (aMax x) (asMax xs)

def rMax : AnfRhs → Nat
  | .atom a | .arrayReserve a => aMax a
  | .prim _ a d | .arrayReplicate a d => max (aMax a) (aMax d)
  | .ctorBox _ as | .reuseCtor _ _ as | .directCall _ as | .mkPap _ _ as
  | .mkArray as | .runtimeCall _ as => asMax as
  | .applyN a as => max (aMax a) (asMax as)
  | .projField x _ | .arrayLen x => x
  | .arrayGet x a _ | .arrayPushCow x a => max x (aMax a)
  | .arraySwapCow x a d | .arraySetCow x a d => max (max x (aMax a)) (aMax d)

theorem aLt {a : AnfAtom} (h : aMax a < b) : smallA b a = true := by
  cases a <;> simp_all [aMax,smallA]

theorem max_lt_iff {x y z : Nat} : max x y < z ↔ x < z ∧ y < z := by omega

theorem asLt {as : List AnfAtom} (h : asMax as < b) : as.all (smallA b) = true := by
  induction as with
  | nil => rfl
  | cons x xs ih =>
    rw [asMax,max_lt_iff] at h
    rw [List.all_cons,aLt h.1,ih h.2]; rfl

theorem rLt {r : AnfRhs} (h : rMax r < b) : smallR b r = true := by
  cases r <;> simp only [rMax,max_lt_iff,smallR,Bool.and_eq_true,decide_eq_true_eq] at * <;>
    grind [aLt,asLt]

mutual
def ceiling : AnfExp → Nat
  | .ret a => aMax a
  | .letVal x r e => max (max x (rMax r)) (ceiling e)
  | .ifScalar a l r => max (aMax a) (max (ceiling l) (ceiling r))
  | .jp _ ps l r => max (ps.foldr max 0) (max (ceiling l) (ceiling r))
  | .cases x as d => max x (max (armsMax as) (match d with | none => 0 | some e => ceiling e))
  | .jmp _ as | .tailCall _ as => asMax as
  | .dup x e | .drop x e | .dropReuse x e => max x (ceiling e)
  | .reset y x _ ps e => max (max y (ps.foldr max 0)) (max x (ceiling e))
def armsMax : List AnfAlt → Nat
  | [] => 0
  | .mk _ _ ps e :: es => max (ps.foldr max 0) (max (ceiling e) (armsMax es))
end

structure Policy where
  budget : Bool → Nat → Nat
  base : Nat
  wide : List Nat
  room : Nat

def expand (ds : Table) (u : Policy) (hot : Bool) (x : Nat) (r : AnfRhs)
    (rest : Code) : Option Code := do
  let .directCall f as := r | none
  let k := min (u.budget hot f) (u.room - rest.next - as.length)
  if k == 0 then none else
  let d ← ds[f]?
  if d.params.length == as.length && d.params.length ≤ 64 && k ≤ 96 &&
     d.layout.rawCounts.isEmpty && d.layout.rawReads.isEmpty &&
     d.layout.wideResult == u.wide.contains x then
    let a ← prepare ⟨u.base,d.layout,x,rest.exp⟩ k d.body [] rest.next (d.params.map Prod.fst) as
    return {a with wide := a.wide ++ rest.wide}
  else none

structure Arms where
  alts : List AnfAlt
  next : Nat
  wide : List Nat

mutual
def visit (ds : Table) (u : Policy) (hot : Bool) (n : Nat) : AnfExp → Code
  | .letVal x r e =>
    let t := visit ds u hot n e
    (expand ds u hot x r t).getD {t with exp := .letVal x r t.exp}
  | .ifScalar a l r =>
    let t := visit ds u hot n l
    let f := visit ds u hot t.next r
    ⟨.ifScalar a t.exp f.exp,f.next,t.wide ++ f.wide⟩
  | .jp id ps l r =>
    let t := visit ds u true n l
    let f := visit ds u hot t.next r
    ⟨.jp id ps t.exp f.exp,f.next,t.wide ++ f.wide⟩
  | .cases x as d =>
    let t := visitArms ds u hot n as
    match d with
    | none => ⟨.cases x t.alts none,t.next,t.wide⟩
    | some e =>
      let f := visit ds u hot t.next e
      ⟨.cases x t.alts (some f.exp),f.next,t.wide ++ f.wide⟩
  | .dup x e => let t := visit ds u hot n e; {t with exp := .dup x t.exp}
  | .drop x e => let t := visit ds u hot n e; {t with exp := .drop x t.exp}
  | .dropReuse x e => let t := visit ds u hot n e; {t with exp := .dropReuse x t.exp}
  | .reset y x k ps e => let t := visit ds u hot n e; {t with exp := .reset y x k ps t.exp}
  | .ret a => ⟨.ret a,n,[]⟩
  | .jmp i as => ⟨.jmp i as,n,[]⟩
  | .tailCall i as => ⟨.tailCall i as,n,[]⟩

def visitArms (ds : Table) (u : Policy) (hot : Bool) (n : Nat) : List AnfAlt → Arms
  | [] => ⟨[],n,[]⟩
  | .mk tag sc ps e :: es =>
    let t := visit ds u hot n e
    let f := visitArms ds u hot t.next es
    ⟨.mk tag sc ps t.exp :: f.alts,f.next,t.wide ++ f.wide⟩
end

def edit (ds : Table) (u : Policy) (hot : Bool) (off : Nat) (e : AnfExp) :=
  (visit ds u hot off e).exp

variable {u : Policy} {hot : Bool}

theorem edit_match {as : List AnfAlt} (h : armsMax as < u.base) (v : PureVal)
    (ds : Table) (hot : Bool) (off : Nat) :
    match findMatchingPureAlt v as with
    | none => findMatchingPureAlt v (visitArms ds u hot off as).alts = none
    | some (ps,vs,e) => ceiling e < u.base ∧ ∃ m,
      findMatchingPureAlt v (visitArms ds u hot off as).alts = some (ps,vs,edit ds u hot m e) := by
  induction as generalizing off with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | mk tag sc xs body =>
      rw [armsMax,max_lt_iff,max_lt_iff] at h
      have tail := ih h.2.2 (visit ds u hot off body).next
      cases v <;> cases sc <;> simp only [findMatchingPureAlt,visitArms] <;> try exact tail
      · rename_i n
        by_cases eq : (n == tag.toUInt64 && xs.isEmpty) = true <;> simp only [eq,↓reduceIte]
        · exact ⟨h.2.1,off,rfl⟩
        · exact tail
      · rename_i t fs
        by_cases eq : (t == tag && xs.length == fs.length) = true <;> simp only [eq,↓reduceIte]
        · exact ⟨h.2.1,off,rfl⟩
        · exact tail

theorem args_len {as : List AnfAtom} {vs : List PureVal} (h : evalPureAtoms ρ as = some vs) :
    vs.length = as.length := by
  induction as generalizing vs with
  | nil => cases h; rfl
  | cons a as ih =>
    rw [evalPureAtoms] at h
    split at h <;> try contradiction
    next v vs' _ hs => cases h; simp [ih hs]

theorem expand_ok {x : Nat} {r : AnfRhs} {rest : Code}
    (ok : expand ds u hot x r rest = some out)
    (sm : smallR u.base r = true) (ha : Agree u.base ρ σ)
    (kont : ∀ σ, Agree u.base ρ σ → ∀ v j, (if fw then 256*n ≤ j else j ≤ n) →
       Dir fw (p v) (evalPureExp j os (σ.bind x v) js rest.exp))
    {i j : Nat} (fuel : enough fw (n+1) (i+1) (j+1)) :
    Dir fw ((evalPureRhs i ds ρ r).bind p) (evalPureExp (j+1) os σ js out.exp) := by
  cases r <;> try contradiction
  case directCall f as =>
    simp only [expand] at ok
    split at ok <;> try contradiction
    obtain ⟨d,hd,ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok <;> try contradiction
    next h =>
      simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      obtain ⟨⟨⟨⟨⟨len,cap⟩,budget⟩,_⟩,_⟩,_⟩ := h
      obtain ⟨t,hc,he⟩ := Option.bind_eq_some_iff.mp ok
      cases he
      cases i with
      | zero => cases fw <;> simp [enough,Dir,evalPureRhs] at fuel ⊢ <;> omega
      | succ i =>
        rw [direct,Option.bind_assoc]
        have run := prepare_ok (ds := ds) (os := os) (ρ := ρ) (τ := []) (js := js)
          (n := n) (fw := fw) (p := p) hc (by simp [len]) sm (by simp [Renamed,lookup])
          ha kont i (j+1) (by cases fw <;> simp [enough] at fuel ⊢ <;> omega)
        cases hv : evalPureAtoms ρ as with
        | none => rw [hv] at run; exact run
        | some vs =>
          rw [hv] at run
          simp only [Option.bind_some,invoke,evalPureModule,hd,← args_len hv,len,beq_self_eq_true,ite_true]
          exact run

def JPair (ds : Table) (u : Policy) (a b : PureJp) : Prop :=
  a.jpId = b.jpId ∧ a.params = b.params ∧ Agree u.base a.declEnv b.declEnv ∧
  ceiling a.jpBody < u.base ∧ ∃ m, b.jpBody = edit ds u true m a.jpBody

def JOk (ds : Table) (u : Policy) (xs ys : List PureJp) :=
  ∀ id, match xs.find? (·.jpId == id), ys.find? (·.jpId == id) with
    | none, none => True
    | some a, some b => JPair ds u a b
    | _, _ => False

theorem JOk.add {xs ys : List PureJp} (h : JOk ds u xs ys) {a b : PureJp}
    (hp : JPair ds u a b) : JOk ds u (a::xs) (b::ys) := by
  intro id
  simp only [List.find?,hp.1]
  by_cases eq : (b.jpId == id) = true <;> simp only [eq,↓reduceIte]
  · exact hp
  · exact h id

def Exps (ds os : Table) (fw : Bool) (n : Nat) :=
  ∀ i j, enough fw n i j → ∀ u ρ σ xs ys hot off e,
    Agree u.base ρ σ → JOk ds u xs ys → ceiling e < u.base →
    Dir fw (evalPureExp i ds ρ xs e) (evalPureExp j os σ ys (edit ds u hot off e))

def Rights (ds os : Table) (fw : Bool) (n : Nat) :=
  ∀ i j, enough fw n i j →
    (∀ ρ r, Dir fw (evalPureRhs i ds ρ r) (evalPureRhs j os ρ r)) ∧
    (∀ v vs, Dir fw (evalPureApply i ds v vs) (evalPureApply j os v vs))

def AllCalls (ds os : Table) (fw : Bool) (n : Nat) :=
  ∀ i j, enough fw n i j → ∀ f vs, Dir fw (invoke ds i f vs) (invoke os j f vs)

theorem smaller {i j : Nat} (h : enough fw (n+1) (i+1) (j+1)) : enough fw n i j := by
  cases fw <;> simp [enough] at h ⊢ <;> omega

theorem rights_next (prev : Rights ds os fw n) (calls : AllCalls ds os fw n) :
    Rights ds os fw (n+1) := by
  intro i j hf
  cases i <;> cases j
  case zero.zero | zero.succ | succ.zero =>
    cases fw <;> simp [Dir,enough,evalPureRhs,evalPureApply] at hf ⊢ <;> omega
  rename_i i j
  have call := calls _ _ (smaller hf)
  have ap := (prev _ _ (smaller hf)).2
  constructor
  · intro ρ r
    cases r <;> try exact same _ _
    case directCall f as =>
      rw [direct,direct]
      cases evalPureAtoms ρ as <;> first | exact same _ _ | exact call _ _
    case applyN =>
      rw [evalPureRhs,evalPureRhs]
      split <;> first | exact ap _ _ | exact same _ _
  · intro v vs
    cases v <;> try exact same _ _
    rename_i f ar cs
    by_cases h : (cs ++ vs).length < ar
    · simp only [evalPureApply,h,ite_true]; exact same _ _
    have run (fs : Table) (k : Nat) :
        evalPureApply (k+1) fs (.pap f ar cs) vs =
          (invoke fs k f ((cs ++ vs).take ar)).bind fun w =>
            if ((cs ++ vs).drop ar).isEmpty then some w
            else evalPureApply k fs w ((cs ++ vs).drop ar) := by
      simp only [evalPureApply,h,ite_false,invoke,evalPureModule,List.length_take,
        Nat.min_eq_left (Nat.le_of_not_lt h)]
      cases fs[f]? with
      | none => rfl
      | some d =>
        by_cases he : d.params.length = ar
        · simp only [he,beq_self_eq_true,bne_self_eq_false,Bool.false_eq_true,ite_true,ite_false]
          cases evalPureExp k fs _ [] d.body <;> rfl
        · simp [he]
    rw [run,run]
    apply TailModMonoid.bind (call _ _)
    intro w
    split <;> first | exact ap _ _ | exact same _ _

set_option maxHeartbeats 1100000 in
theorem exps_next (prev : Exps ds os fw n) (rights : Rights ds os fw n)
    (calls : AllCalls ds os fw n) : Exps ds os fw (n+1) := by
  intro i j hf u ρ σ xs ys hot off e h jp sm
  cases i <;> cases j
  case zero.zero | zero.succ | succ.zero =>
    cases fw <;> simp [Dir,enough,evalPureExp] at hf ⊢ <;> omega
  rename_i i j
  have ih := prev i j (smaller hf) u
  have rhs := (rights _ _ (smaller hf)).1
  have call := calls _ _ (smaller hf)
  cases e <;> rw [ceiling.eq_def] at sm <;> simp only [max_lt_iff] at sm
  case letVal x r e =>
    let rest := visit ds u hot off e
    simp only [letEq,edit,visit]
    cases ok : expand ds u hot x r (visit ds u hot off e) with
    | none =>
      simp only [Option.getD_none]
      rw [letEq,← h.rhs (rLt sm.1.2) os j]
      apply TailModMonoid.bind (rhs _ _)
      intro v
      exact ih _ _ xs ys hot off e (h.add x v) jp sm.2
    | some out =>
      apply expand_ok ok (rLt sm.1.2) h _ hf
      intro σ' h' v j' hj'
      exact prev i j' (by cases fw <;> simp [enough] at hf hj' ⊢ <;> omega)
        u _ _ xs ys hot off e (h'.add x v) jp sm.2
  case ret =>
    simp only [edit,visit,evalPureExp,h.atom (aLt sm)]
    exact same _ _
  case tailCall f as =>
    simp only [edit,visit]
    rw [tail,tail,direct,direct,h.atoms (asLt sm)]
    cases evalPureAtoms σ as <;> first | exact same _ _ | exact call _ _
  case jmp id as =>
    have rel := jp id
    simp only [edit,visit,evalPureExp.eq_def (i+1),evalPureExp.eq_def (j+1),h.atoms (asLt sm)]
    cases a : xs.find? (·.jpId == id) <;> cases d : ys.find? (·.jpId == id) <;>
      rw [a,d] at rel <;> try contradiction
    · cases evalPureAtoms σ as <;> exact same _ _
    next p q =>
      change JPair ds u p q at rel
      obtain ⟨_,ps,he,lt,m,eq⟩ := rel
      cases evalPureAtoms σ as <;> simp only [ps,eq] <;> try exact same _ _
      split
      · exact ih _ _ _ _ true m _ (he.many _ _) jp lt
      · exact same _ _
  case jp id ps l r =>
    simp only [edit,visit,evalPureExp.eq_def (i+1),evalPureExp.eq_def (j+1)]
    exact ih _ _ _ _ hot (visit ds u true off l).next r h
      (jp.add ⟨rfl,rfl,h,sm.2.1,off,rfl⟩) sm.2.2
  case ifScalar a l r =>
    simp only [edit,visit,evalPureExp.eq_def (i+1),evalPureExp.eq_def (j+1),h.atom (aLt sm.1)]
    split <;> try exact same _ _
    split
    · exact ih _ _ _ _ hot off l h jp sm.2.1
    · exact ih _ _ _ _ hot (visit ds u hot off l).next r h jp sm.2.2
  case reset y x k ps e =>
    simp only [edit,visit,evalPureExp.eq_def (i+1),evalPureExp.eq_def (j+1),h x sm.2.1]
    split <;> try exact same _ _
    split <;> first | exact same _ _ | exact ih _ _ _ _ hot off _ (h.many _ _) jp sm.2.2
  case cases x as d =>
    have arm := edit_match (u := u) sm.2.1 (ds := ds) (hot := hot) (off := off)
    cases d <;> simp only [edit,visit,evalPureExp.eq_def (i+1),evalPureExp.eq_def (j+1),h x sm.1]
    all_goals
      cases σ.lookup? x with
      | none => exact same _ _
      | some v =>
        dsimp only
        specialize arm v
        cases he : findMatchingPureAlt v as with
        | none =>
          rw [he] at arm
          rw [show findMatchingPureAlt v (visitArms ds u hot off as).alts = none from arm]
          first | exact same _ _ | exact ih _ _ _ _ hot (visitArms ds u hot off as).next _ h jp sm.2.2
        | some a =>
          obtain ⟨ps,vs,body⟩ := a
          rw [he] at arm
          obtain ⟨lt,m,eq⟩ := arm
          rw [eq]
          exact ih _ _ _ _ hot m _ (h.many _ _) jp lt
  all_goals
    simp only [edit,visit,evalPureExp.eq_def (i+1),evalPureExp.eq_def (j+1)]
    exact ih _ _ _ _ hot off _ h jp sm.2

def offPolicy (d : AnfFunDecl) : Policy := ⟨fun _ _ => 0,ceiling d.body + 1,[],0⟩

mutual
theorem visit_off (ds : Table) (d : AnfFunDecl) (hot : Bool) (n : Nat) (e : AnfExp) :
    visit ds (offPolicy d) hot n e = ⟨e,n,[]⟩ := by
  cases e <;> rw [visit.eq_def] <;> dsimp only <;> try rfl
  case letVal x r body =>
    rw [visit_off ds d hot n body]
    cases r <;> rfl
  case cases x as o =>
    rw [visitArms_off ds d hot n as]
    cases o with
    | none => rfl
    | some e => dsimp only; rw [visit_off ds d hot n e]; rfl
  case jp id ps l r =>
    rw [visit_off ds d true n l,visit_off ds d hot _ r]; rfl
  case ifScalar a l r =>
    rw [visit_off ds d hot n l,visit_off ds d hot _ r]; rfl
  all_goals
    rename_i e
    rw [visit_off ds d hot n e]

theorem visitArms_off (ds : Table) (d : AnfFunDecl) (hot : Bool) (n : Nat) (as : List AnfAlt) :
    visitArms ds (offPolicy d) hot n as = ⟨as,n,[]⟩ := by
  cases as with
  | nil => rfl
  | cons a as =>
    cases a with
    | mk t b xs e =>
      simp only [visitArms, visit_off ds d hot n e,visitArms_off ds d hot n as]; rfl
end

structure Plan where
  cost : Bool → Nat → Nat
  hot : Bool

def ceilingDecl (d : AnfFunDecl) :=
  max (ceiling d.body + 1) (max d.nextFreshId ((d.params.map Prod.fst).foldr max 0 + 1))

-- Perceus descends at most 256 levels. Charge the
-- newly inserted formals and lets against one shared growth budget.
mutual
def depth : AnfExp → Nat
  | .letVal _ _ e | .dup _ e | .drop _ e | .dropReuse _ e | .reset _ _ _ _ e => depth e + 1
  | .ifScalar _ l r | .jp _ _ l r => max (depth l) (depth r) + 1
  | .cases _ as d => max (armsDepth as) (match d with | some e => depth e | none => 0) + 1
  | _ => 1
def armsDepth : List AnfAlt → Nat
  | [] => 0
  | .mk _ _ _ e :: es => max (depth e) (armsDepth es) + 1
end

def policy (d : AnfFunDecl) (a : Plan) : Policy :=
  ⟨a.cost,ceilingDecl d,d.layout.wide,256 - depth d.body⟩

def change (ds : Table) (a : Plan) (d : AnfFunDecl) : AnfFunDecl :=
  let t := visit ds (policy d a) a.hot 0 d.body
  {d with body := t.exp, nextFreshId := ceilingDecl d + t.next
          layout := {d.layout with wide := t.wide ++ d.layout.wide}}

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
    · simp [h,Ne.symm h]

theorem allCalls {f : Nat} {a : Plan} (exp : Exps ds (one ds f a) fw n) :
    AllCalls ds (one ds f a) fw n := by
  intro i j h g vs
  simp only [invoke,evalPureModule,one_at]
  cases ds[g]? with
  | none => exact same _ _
  | some d =>
    simp only [Option.map_some]
    by_cases eq : f = g
    · rw [ite_eq_left eq]
      by_cases len : (d.params.length == vs.length) = true <;> simp only [change,len,↓reduceIte]
      · exact exp i j h (policy d a) _ _ [] [] a.hot 0 d.body (fun _ _ => rfl)
          (fun _ => trivial) (by simp only [policy,ceilingDecl]; omega)
      · exact same _ _
    rw [ite_eq_right eq]
    · split
      · have t := exp i j h (offPolicy d) (PureEnv.bindMany [] (d.params.map Prod.fst) vs)
          (PureEnv.bindMany [] (d.params.map Prod.fst) vs) [] [] false 0 d.body
          (fun _ _ => rfl) (fun _ => trivial) (Nat.lt_succ_self _)
        rw [edit, visit_off] at t
        exact t
      · exact same _ _

theorem simulation (ds : Table) (f : Nat) (a : Plan) (fw : Bool) (n : Nat) :
    Exps ds (one ds f a) fw n ∧ Rights ds (one ds f a) fw n := by
  induction n with
  | zero =>
    constructor <;> intro i j h <;> cases fw <;> simp [enough] at h <;>
      subst_vars <;> simp [Dir,evalPureExp,evalPureRhs,evalPureApply]
  | succ n ih =>
    exact ⟨exps_next ih.1 ih.2 (allCalls ih.1),rights_next ih.2 (allCalls ih.1)⟩

theorem one_sound (ds : Table) (f : Nat) (a : Plan) (g : Nat) (vs : List PureVal) (v : PureVal) :
    (∃ i, invoke ds i g vs = some v) ↔ (∃ j, invoke (one ds f a) j g vs = some v) := by
  constructor
  · rintro ⟨i,h⟩
    exact ⟨256*i,allCalls (simulation ds f a true i).1 _ _ ⟨Nat.le_refl _,Nat.le_refl _⟩ g vs v h⟩
  · rintro ⟨j,h⟩
    exact ⟨256*j,allCalls (simulation ds f a false j).1 _ _ ⟨Nat.le_refl _,Nat.le_refl _⟩ g vs v h⟩

#trjitt_verify_axioms one_sound
#trjitt_verify_axioms Agree.fresh
#trjitt_verify_axioms Agree.add
#trjitt_verify_axioms Agree.many
#trjitt_verify_axioms Renamed.add
#trjitt_verify_axioms Renamed.read
#trjitt_verify_axioms Renamed.step
#trjitt_verify_axioms Agree.atom
#trjitt_verify_axioms Agree.atoms
#trjitt_verify_axioms letEq
#trjitt_verify_axioms copy_ok
#trjitt_verify_axioms prepare_ok
#trjitt_verify_axioms Agree.rhs
#trjitt_verify_axioms aLt
#trjitt_verify_axioms max_lt_iff
#trjitt_verify_axioms asLt
#trjitt_verify_axioms rLt
#trjitt_verify_axioms edit_match
#trjitt_verify_axioms args_len
#trjitt_verify_axioms expand_ok
#trjitt_verify_axioms JOk.add
#trjitt_verify_axioms smaller
#trjitt_verify_axioms rights_next
#trjitt_verify_axioms exps_next
#trjitt_verify_axioms visit_off
#trjitt_verify_axioms visitArms_off
#trjitt_verify_axioms one_at
#trjitt_verify_axioms allCalls
#trjitt_verify_axioms simulation

end Sinter.Perceus.Inline
