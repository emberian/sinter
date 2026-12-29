-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.AnfRegion

set_option autoImplicit false
namespace Sinter.Perceus
namespace CallArity
variable {n : Nat} {a b : Run} {ds : Table} {ρ σ : PureEnv} {js ks : Stack}
variable {s xs ys ps : Vars} {vs : List PureVal}

/-! A region has variable inputs, jump targets and zero or more extracted
    exits. The proof field is erased. The compiler builds the edited code and
    its support together, without replaying or comparing two programs. -/

structure Exit where
  params : Vars
  body : AnfExp

def Installed (ks : Stack) : Nat → List Exit → Prop
  | _, [] => True
  | k, e::es => (∃ τ, findJ ks k = some ⟨k,e.params,τ,e.body⟩) ∧ Installed ks (k+1) es

theorem installedAppend {k : Nat} {es fs : List Exit} (h : Installed ks k (es ++ fs)) :
    Installed ks k es ∧ Installed ks (k+es.length) fs := by
  induction es generalizing k with
  | nil => exact ⟨trivial,h⟩
  | cons e es ih =>
    change _ ∧ Installed ks (k+1) (es ++ fs) at h
    obtain ⟨l,r⟩ := ih h.2
    exact ⟨⟨h.1,l⟩,by simpa [Nat.add_assoc,Nat.add_comm 1] using r⟩

structure Policy where
  protect : Vars
  holds : Table → PureEnv → PureEnv → Stack → Stack → Prop
  extend : ∀ {ds ρ σ js ks ps vs}, holds ds ρ σ js ks → (∀ x ∈ ps, x ∉ protect) →
    holds ds (PureEnv.bindMany ρ ps vs) (PureEnv.bindMany σ ps vs) js ks

structure Info where
  free : Vars := []
  edges : Vars := []
  exits : List Exit := []
  hit : Bool := false

def Info.plus (l r : Info) : Info :=
  ⟨l.free ++ r.free,l.edges ++ r.edges,l.exits ++ r.exits,l.hit || r.hit⟩

def Edges (ds : Table) (n : Nat) (js ks : Stack) (xs : Vars) :=
  ∀ j ∈ xs, ∀ vs, Rel n (later (J ds js j vs)) (later (J ds ks j vs))

def Ready (ds : Table) (n : Nat) (ρ σ : PureEnv) (js ks : Stack) (k : Nat) (i : Info) :=
  Agree i.free ρ σ ∧ Edges ds n js ks i.edges ∧ Installed ks k i.exits

variable {k : Nat} {l r : Info} {p : Policy} {e : AnfExp}
theorem Ready.pair (h : Ready ds n ρ σ js ks k (l.plus r)) :
    Ready ds n ρ σ js ks k l ∧ Ready ds n ρ σ js ks (k+l.exits.length) r := by
  obtain ⟨a,b⟩ := installedAppend (es := l.exits) (fs := r.exits) h.2.2
  exact ⟨⟨Agree.l h.1,fun j hj => h.2.1 j (List.mem_append_left _ hj),a⟩,
         ⟨Agree.r h.1,fun j hj => h.2.1 j (List.mem_append_right _ hj),b⟩⟩

structure Piece (p : Policy) (s : Vars) (k : Nat) (e : AnfExp) where
  out : AnfExp
  info : Info
  ok : ∀ {ds n ρ σ js ks}, p.holds ds ρ σ js ks → Bound s ρ →
    Ready ds n ρ σ js ks k info → Rel n (E ds ρ js e) (E ds σ ks out)

def leafRet (p : Policy) (s : Vars) (k : Nat) (a : AnfAtom) : Piece p s k (.ret a) :=
  ⟨.ret a,{free := av a},by
    intro ds n ρ σ js ks _ _ h
    rw [eRet,eRet,Agree.atom h.1]
    exact (Rel.const _ _).both⟩

def leafTail (p : Policy) (s : Vars) (k f : Nat) (as : List AnfAtom) : Piece p s k (.tailCall f as) :=
  ⟨.tailCall f as,{free := fv as},by
    intro ds n ρ σ js ks _ _ h
    rw [eTail,eTail,Agree.atoms h.1]
    exact (Rel.option _ ((self ds n).2.1 f)).both⟩

def leafJump (p : Policy) (s : Vars) (k j : Nat) (as : List AnfAtom) : Piece p s k (.jmp j as) :=
  ⟨.jmp j as,{free := fv as,edges := [j]},by
    intro ds n ρ σ js ks _ _ h
    rw [eJmp,eJmp,Agree.atoms h.1]
    cases evalPureAtoms σ as with
    | none => exact (Rel.const _ _).both
    | some vs => exact h.2.1 j (by simp) vs⟩

def letNode {x : Nat} (r : AnfRhs) (hx : x ∉ p.protect) (child : Piece p (x::s) k e) :
    Piece p s k (.letVal x r e) :=
  ⟨.letVal x r child.out,{child.info with free := reads r ++ minus child.info.free [x]},by
    intro ds n ρ σ js ks hp hb h
    have ha : Agree (reads r ++ minus child.info.free [x]) ρ σ := h.1
    rw [eLet,eLet,ha.l.rhs ds]
    apply Rel.both
    apply Rel.seq ((self ds n).2.2.1 _ _)
    intro v
    exact child.ok (p.extend (ps := [x]) (vs := [v]) hp (by simpa using hx))
      (hb.more (ps := [x]) (vs := [v]) rfl) ⟨ha.r.more (vs := [v]) rfl,h.2⟩⟩

def ifNode {t f : AnfExp} (a : AnfAtom) (u : Piece p s k t) (w : Piece p s (k+u.info.exits.length) f) :
    Piece p s k (.ifScalar a t f) :=
  ⟨.ifScalar a u.out w.out,{u.info.plus w.info with free := av a ++ (u.info.plus w.info).free},by
    intro ds n ρ σ js ks hp hb h
    have ha : Agree (av a ++ (u.info.plus w.info).free) ρ σ := h.1
    have ht : Ready ds n ρ σ js ks k (u.info.plus w.info) := ⟨ha.r,h.2⟩
    exact (Rel.test ha.l.atom (u.ok hp hb ht.pair.1) (w.ok hp hb ht.pair.2)).weaken
      (Nat.le_succ _)⟩

structure Arms (p : Policy) (s : Vars) (k : Nat) (as : List AnfAlt) (d : Option AnfExp) where
  out : List AnfAlt
  other : Option AnfExp
  info : Info
  ok : ∀ {ds n ρ σ js ks}, p.holds ds ρ σ js ks → Bound s ρ →
    Ready ds n ρ σ js ks k info → ∀ v,
    Rel n (branches ds ρ js v as d) (branches ds σ ks v out other)

def armNode {t : UInt16} {sc : Bool} {as : List AnfAlt} {d : Option AnfExp}
    (hx : ∀ x ∈ ps, x ∉ p.protect)
    (u : Piece p (ps++s) k e) (w : Arms p s (k+u.info.exits.length) as d) :
    Arms p s k (.mk t sc ps e :: as) d :=
  ⟨.mk t sc ps u.out :: w.out,w.other,({u.info with free := minus u.info.free ps} : Info).plus w.info,by
    intro ds n ρ σ js ks hp hb h v
    obtain ⟨ha,hw⟩ := h.pair
    have rest := w.ok hp hb hw v
    have arm (vs : List PureVal) (hl : ps.length = vs.length) :=
      u.ok (p.extend (ps := ps) (vs := vs) hp hx) (hb.more hl)
        (n := n) ⟨Agree.more (xs := u.info.free) ha.1 hl,ha.2⟩
    unfold branches at rest ⊢
    cases sc <;> cases v <;> simp only [findMatchingPureAlt] at rest ⊢ <;> try exact rest
    · rename_i tag fields
      by_cases he : (tag == t && ps.length == fields.length) = true
      · simp only [he,ite_true]; exact arm fields (eq_of_beq (Bool.and_eq_true_iff.mp he).2)
      · simp only [he,ite_false]; exact rest
    · rename_i value
      by_cases he : (value == t.toUInt64 && ps.isEmpty) = true
      · simp only [he,ite_true]
        have hn : ps = [] := List.isEmpty_iff.mp (Bool.and_eq_true_iff.mp he).2
        subst ps
        exact arm [] rfl
      · simp only [he,ite_false]; exact rest⟩

def caseNode {as : List AnfAlt} {d : Option AnfExp} (x : Nat) (u : Arms p s k as d) :
    Piece p s k (.cases x as d) :=
  ⟨.cases x u.out u.other,{u.info with free := x::u.info.free},by
    intro ds n ρ σ js ks hp hb h
    rw [eCases,eCases,h.1 x (by simp)]
    exact (Rel.option _ (u.ok hp hb ⟨fun y hy => h.1 y (List.mem_cons_of_mem _ hy),h.2⟩)).both⟩

/-- A rule may close a region directly or expose its children. Only the
    branch hook can extract an exit. Labels are numbered in source order. -/
structure Rules (p : Policy) where
  root : ∀ s k e, Option (Piece p s k e) := fun _ _ _ => none
  branch : ∀ {s k e}, Piece p s k e → Piece p s k e := fun b => b

mutual
def walk (rules : Rules p) (s : Vars) (k : Nat) (e : AnfExp) : Option (Piece p s k e) :=
  match rules.root s k e with
  | some u => some u
  | none =>
    match e with
    | .ret a => some (leafRet p s k a)
    | .jmp j as => some (leafJump p s k j as)
    | .tailCall f as => some (leafTail p s k f as)
    | .letVal x r b =>
      if hx : x ∉ p.protect then do
        return letNode r hx (← walk rules (x::s) k b)
      else none
    | .ifScalar a t f => do
      let u := rules.branch (← walk rules s k t)
      return ifNode a u (rules.branch (← walk rules s (k+u.info.exits.length) f))
    | .cases x as d =>
      return caseNode x (← walkArms rules s k as d (fun i => match d with
        | none => some ⟨[],none,{},by intro _ _ _ _ _ _ _ _ _ _; exact Rel.const _ _⟩
        | some b => do
          let u := rules.branch (← walk rules s i b)
          return ⟨[],some u.out,u.info,by intro _ _ _ _ _ _ hp hb h _; exact u.ok hp hb h⟩))
    | _ => none

def walkArms (rules : Rules p) (s : Vars) (k : Nat) (as : List AnfAlt) (d : Option AnfExp)
    (finish : ∀ i, Option (Arms p s i [] d)) : Option (Arms p s k as d) :=
  match as with
  | .mk _ _ ps b :: rest =>
    if h : ∀ x ∈ ps, x ∉ p.protect then do
      let u := rules.branch (← walk rules (ps++s) k b)
      return armNode h u (← walkArms rules s (k+u.info.exits.length) rest d finish)
    else none
  | [] => finish k
end

theorem fvVars (ps : Vars) : fv (ps.map .var) = ps := by
  induction ps <;> simp_all [fv,av]

theorem agreeVars {as : Vars} (h : evalPureAtoms ρ (as.map .var) = some vs)
    (g : evalPureAtoms σ (as.map .var) = some vs) : Agree as ρ σ := by
  induction as generalizing vs with
  | nil => simp [Agree]
  | cons x as ih =>
    simp only [List.map_cons,evalPureAtoms,evalPureAtom] at h g
    cases ρ.lookup? x <;> cases hx : evalPureAtoms ρ (as.map .var) <;>
      simp_all only [Option.some.injEq,reduceCtorEq]
    all_goals grind [Agree]

def flat : Policy := ⟨[],fun _ _ _ _ _ => True,fun _ _ => trivial⟩

def distinct : Vars → Vars
  | [] => []
  | x::xs => let rest := distinct xs; if rest.contains x then rest else x::rest

theorem distinct_ok (xs : Vars) : (distinct xs).Nodup ∧ ∀ x, x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    rw [distinct]
    by_cases h : x ∈ distinct xs
    · simp only [show (distinct xs).contains x = true by simpa using h,ite_true,ih.1,true_and,ih.2,List.mem_cons]
      have := (ih.2 _).mp h
      grind
    · simp [h,ih.1,ih.2,show x ∉ xs from fun a => h ((ih.2 _).mpr a)]

/-- Maximal jump-free arms become blocks closed over exactly their free
    variables. Repeated reads share one formal. A branch with an unbound
    variable cannot be moved, even if it would not evaluate that read. -/
def extract (u : Piece flat s k e) : Piece flat s k e :=
  let ps := distinct u.info.free
  if h : u.info.edges = [] ∧ u.info.exits.isEmpty = true ∧ ∀ x ∈ ps, x ∈ s then
    ⟨.jmp k (ps.map .var),{free := u.info.free, exits := [⟨ps,u.out⟩]},by
      intro ds n ρ σ js ks _ hb ready
      have ha : Agree u.info.free ρ σ := ready.1
      have hag : Agree (fv (ps.map .var)) ρ σ := by
        rw [fvVars]
        exact fun x hx => ha x (((distinct_ok _).2 x).mp hx)
      obtain ⟨vs,hv,hl⟩ := available (as := ps.map .var) hb (by rw [fvVars]; exact h.2.2)
      rw [List.length_map] at hl
      obtain ⟨τ,ht⟩ := ready.2.2.1
      rw [eJmp,← hag.atoms,hv]
      simp only [Option.elim,J,ht,hl,beq_self_eq_true,ite_true]
      apply Rel.right
      apply u.ok trivial hb
      refine ⟨?_,?_,?_⟩
      · have hx := agreeVars hv (readParams τ (distinct_ok _).1 hl)
        exact fun x he => hx x (((distinct_ok _).2 x).mpr he)
      · simp [Edges,h.1]
      · rw [List.isEmpty_iff.mp h.2.1]; trivial⟩
  else u

def wrap (k : Nat) (exits : List Exit) (e : AnfExp) : AnfExp :=
  match exits with
  | [] => e
  | q :: qs => .jp k q.params q.body (wrap (k+1) qs e)

def push (ρ : PureEnv) (k : Nat) (exits : List Exit) (ks : Stack) : Stack :=
  match exits with
  | [] => ks
  | q :: qs => push ρ (k+1) qs (⟨k,q.params,ρ,q.body⟩ :: ks)

theorem push_old {j : Nat} (h : j < k) (ρ : PureEnv) (es : List Exit) (ks : Stack) :
    findJ (push ρ k es ks) j = findJ ks j := by
  induction es generalizing k ks with
  | nil => rfl
  | cons q qs ih =>
    rw [push,ih (by omega)]
    unfold findJ
    rw [List.find?_cons_of_neg (by simp [Nat.ne_of_gt h])]

theorem installed (ρ : PureEnv) (k : Nat) (es : List Exit) (ks : Stack) :
    Installed (push ρ k es ks) k es := by
  induction es generalizing k ks with
  | nil => trivial
  | cons q qs ih =>
    rw [push,Installed]
    exact ⟨⟨ρ,by rw [push_old (Nat.lt_succ_self _)]; simp [findJ,List.find?]⟩,ih _ _⟩

theorem wrap_ok (es : List Exit) (h : Rel n a (E ds ρ (push ρ k es ks) e)) :
    Rel n a (E ds ρ ks (wrap k es e)) := by
  induction es generalizing k ks with
  | nil => exact h
  | cons q qs ih =>
    rw [wrap,eJp]
    exact (ih h).right

/-! One-shot call arity. The only consuming leaf is an exact tail
    application. Branches choose one leaf, and no path through this region
    can re-enter it. Other uses remain in the free-variable set. -/

def oneShot (x j ar : Nat) : Policy where
  protect := [x]
  holds ds ρ _ _ ks := ∃ w, ρ.lookup? x = some w ∧
    ∀ vs : List PureVal, vs.length = ar → A ds w vs = J ds ks j vs
  extend := by
    intro ds ρ σ js ks ps vs h hx
    obtain ⟨w,hw,ho⟩ := h
    exact ⟨w,(outside ρ ps vs x (fun he => hx x he (by simp))).trans hw,ho⟩

theorem tailResult (ds : Table) (ρ : PureEnv) (js : Stack) (y : Nat) (r : AnfRhs) :
    E ds ρ js (.letVal y r (.ret (.var y))) = later (R ds ρ r) := by
  rw [eLet]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [seqR,eRet,later,now,evalPureAtom,lookup,ite_true]
    cases R ds ρ r (i+1) <;> rfl

theorem stableJ (ds : Table) (n : Nat) (ks : Stack) (j : Nat) (vs : List PureVal) :
    Rel n (J ds ks j vs) (J ds ks j vs) := by
  unfold J
  split
  · split <;> first | exact (self ds n).1 _ _ _ | exact Rel.const _ _
  · exact Rel.const _ _

def saturated (x j ar : Nat) (s : Vars) (k : Nat) (e : AnfExp) :
    Option (Piece (oneShot x j ar) s k e) :=
  match e with
  | .letVal y (.applyN (.var f) as) (.ret (.var z)) =>
    if h : f = x ∧ z = y ∧ as.length = ar then
      some ⟨.jmp j as,{free := fv as,hit := true},by
        intro ds n ρ σ js ks hp _ hr
        obtain ⟨rfl,rfl,rfl⟩ := h
        obtain ⟨w,hw,call⟩ := hp
        rw [tailResult,rApply,evalPureAtom,hw,eJmp,Agree.atoms hr.1]
        cases ha : evalPureAtoms σ as with
        | none => exact (Rel.const _ _).both.left
        | some vs =>
          simp only [Option.elim,call vs (evalLength ha).symm]
          exact (stableJ ds n ks j vs).both.left⟩
    else none
  | _ => none

theorem evalAppend {as bs : List AnfAtom} {ws : List PureVal}
    (h : evalPureAtoms ρ as = some vs) (g : evalPureAtoms ρ bs = some ws) :
    evalPureAtoms ρ (as ++ bs) = some (vs ++ ws) := by
  induction as generalizing vs with
  | nil => simp [evalPureAtoms] at h; subst vs; exact g
  | cons a as ih =>
    rw [evalPureAtoms] at h
    cases ht : evalPureAtom ρ a <;> cases he : evalPureAtoms ρ as <;>
      simp only [ht,he,Option.some.injEq,reduceCtorEq] at h
    subst vs
    rw [List.cons_append,evalPureAtoms,ht,ih he]; rfl

theorem exactCall (ds : Table) (f ar : Nat) (cs vs : List PureVal)
    (h : (cs ++ vs).length = ar) : A ds (.pap f ar cs) vs = later (C ds f (cs ++ vs)) := by
  subst ar
  rw [aFull _ _ _ _ _ (Nat.le_refl _),List.take_length,List.drop_length]
  congr 1
  funext i
  simp [seqR,now]

def eta (f : Nat) (cap : List AnfAtom) (ps : Vars) : AnfExp :=
  .tailCall f (cap ++ ps.map .var)

theorem etaCall {cap : List AnfAtom} {cs : List PureVal} {f ar j : Nat}
    (h : evalPureAtoms ρ cap = some cs) (hd : ps.Nodup)
    (hf : ∀ x ∈ fv cap, x ∉ ps) (hl : cs.length + ps.length = ar)
    (ds : Table) (js : Stack) (vs : List PureVal) (hv : vs.length = ps.length) :
    A ds (.pap f ar cs) vs =
      J ds (⟨j,ps,ρ,eta f cap ps⟩ :: js) j vs := by
  have ha : Agree (fv cap) (ρ.bindMany ps vs) ρ := fun x hx => outside _ _ _ _ (hf x hx)
  have he := evalAppend (ha.atoms.trans h) (readParams ρ hd hv.symm)
  simp only [J,findJ,List.find?,beq_self_eq_true,hv,ite_true,eta,eTail,he,Option.elim]
  rw [exactCall _ _ _ _ _ (by simp [hv,hl])]

theorem constantLet {x : Nat} {r : AnfRhs} {v : PureVal}
    (hr : ∀ i, evalPureRhs (i+1) ds ρ r = some v) :
    E ds ρ js (.letVal x r e) = later (E ds (ρ.bind x v) js e) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => rfl
    | succ i => simp only [E,evalPureExp.eq_def (i+2),hr,later]

/-- Exact arity is the difference between the worker arity and the number
    already supplied. Shadowing and any residual occurrence of x disqualify
    this site. A call in each of two exclusive arms is still one shot. -/
def contify (start j : Nat) (p : Policy) (s : Vars) (k x f ar : Nat)
    (cap : List AnfAtom) (b : AnfExp) : Option (Piece p s k (.letVal x (.mkPap f ar cap) b)) := do
  let u ← walk {root := saturated x j (ar - cap.length)} (x::s) k b
  if ok : u.info.hit ∧ x ∉ u.info.free ∧ u.info.edges = [] ∧ u.info.exits.isEmpty then
    let ps := List.range' (max start (1 + (fv cap).foldl max 0)) (ar - cap.length)
    if h : cap.length < ar ∧ ∀ y ∈ fv cap, y ∈ s ∧ y ∉ ps then
      return ⟨.jp j ps (eta f cap ps) u.out,{free := fv cap ++ u.info.free,hit := true},by
        intro ds n ρ σ js ks _ hb ready
        have ha : Agree (fv cap ++ u.info.free) ρ σ := ready.1
        obtain ⟨cs,hc,hl⟩ := available (as := cap) hb (fun y hy => (h.2 y hy).1)
        rw [constantLet (v := .pap f ar cs) (by intro i; simp [evalPureRhs,hc]),eJp]
        apply Rel.both
        apply u.ok
        · exact ⟨.pap f ar cs,by simp [lookup],fun vs hvs =>
            etaCall (ha.l.atoms.symm.trans hc) (List.nodup_range' _)
              (fun y hy => (h.2 y hy).2) (by
                have := h.1
                simp only [ps,List.length_range']
                omega) ds ks vs (by simpa [ps] using hvs)⟩
        · exact hb.more (ps := [x]) (vs := [.pap f ar cs]) rfl
        · refine ⟨?_,?_,?_⟩
          · intro y hy
            have hxy : x ≠ y := fun eq => ok.2.1 (eq.symm ▸ hy)
            simpa [lookup,hxy] using ha.r y hy
          · simp [Edges,ok.2.2.1]
          · rw [List.isEmpty_iff.mp ok.2.2.2]; trivial⟩
    else none
  else none

theorem appendNone {cap as : List AnfAtom} (h : evalPureAtoms σ as = none) :
    evalPureAtoms σ (cap ++ as) = none := by
  induction cap with
  | nil => exact h
  | cons a cap ih =>
    rw [List.cons_append,evalPureAtoms,ih]
    cases evalPureAtom σ a <;> rfl

/-- An existing join can receive the saturated result directly. This is
    the administrative reduction of a one-use eta block at the edge. -/
def forward (p : Policy) (s : Vars) (k : Nat) (e : AnfExp) : Option (Piece p s k e) :=
  match e with
  | .letVal x (.mkPap f ar cap) (.letVal y (.applyN (.var z) as) (.jmp j args)) =>
    if h : z = x ∧ cap.length < ar ∧ cap.length + as.length = ar ∧
        x ∉ fv as ∧ x ∉ fv args ∧ (∀ v ∈ fv cap, v ∈ s) then
      some ⟨.letVal y (.directCall f (cap ++ as)) (.jmp j args),
        {free := fv cap ++ (fv as ++ minus (fv args) [y]),edges := [j],hit := true},by
        intro ds n ρ σ js ks _ hb ready
        obtain ⟨rfl,_,hl,hn,he,hc⟩ := h
        obtain ⟨cs,hcs,hcl⟩ := available hb hc
        have ha : Agree (fv cap ++ (fv as ++ minus (fv args) [y])) ρ σ := ready.1
        let w := PureVal.pap f ar cs
        have eq (xs : Vars) (hx : z ∉ xs) (ha : Agree xs ρ σ) : Agree xs (ρ.bind z w) σ := by
          intro i hi
          rw [lookup,ite_eq_right (show z ≠ i from fun h => hx (h.symm ▸ hi))]
          exact ha _ hi
        rw [constantLet (v := w) (by intro m; simp [evalPureRhs,hcs,w]),eLet,eLet]
        apply Rel.left
        apply Rel.both
        apply Rel.seq
        · rw [rApply,rDirect,eTail,evalPureAtom,lookup,ite_eq_left rfl,(eq _ hn ha.r.l).atoms]
          have hc' := ha.l.atoms.symm.trans hcs
          cases hv : evalPureAtoms σ as with
          | none =>
            rw [appendNone hv]
            exact (Rel.const _ _).both
          | some vs =>
            rw [evalAppend hc' hv]
            simp only [Option.elim,w,exactCall ds f ar cs vs (by
              have := evalLength hv
              rw [List.length_append]
              omega)]
            exact ((self ds n).2.1 _ _).both.left
        · intro v
          have hb' := (eq _ (fun hx => he (List.mem_filter.mp hx).1) ha.r.r).more (vs := [v]) rfl
          rw [eJmp,eJmp,show evalPureAtoms ((ρ.bind z w).bind y v) args =
            evalPureAtoms (σ.bind y v) args from hb'.atoms]
          cases evalPureAtoms (σ.bind y v) args with
          | none => exact (Rel.const _ _).both
          | some vs => exact ready.2.1 j (by simp) vs⟩
    else none
  | _ => none

def localPap (start j : Nat) (p : Policy) (s : Vars) (k : Nat) (e : AnfExp) :
    Option (Piece p s k e) :=
  match e with
  | .letVal x (.mkPap f ar cap) b =>
    forward p s k (.letVal x (.mkPap f ar cap) b) <|> contify start j p s k x f ar cap b
  | _ => none

/-! Float a live pure binding. In addition to the entry test, protect both
    the captured operands and the destination on the path to its old site.
    The path below the old site may of course shadow any of them. -/

def invariant (s : Vars) : AnfRhs → Bool
  | .mkPap _ _ cap => (fv cap).all s.contains
  | .atom (.scalar _) | .prim _ (.scalar _) (.scalar _) => true
  | _ => false

theorem invariant_value {r : AnfRhs} (h : invariant s r = true) (hb : Bound s ρ) (ds : Table) :
    ∃ v, ∀ i, evalPureRhs (i+1) ds ρ r = some v := by
  unfold invariant at h
  split at h
  · rename_i f ar cap
    obtain ⟨cs,hc,_⟩ := available (as := cap) hb (by simpa using h)
    exact ⟨.pap f ar cs,by intro i; simp [evalPureRhs,hc]⟩
  · exact ⟨_,fun _ => rfl⟩
  · exact ⟨_,fun _ => rfl⟩
  · contradiction

def floated (x : Nat) (r : AnfRhs) : Policy where
  protect := x :: reads r
  holds ds ρ σ _ _ := ∃ v, (∀ i, evalPureRhs (i+1) ds ρ r = some v) ∧ σ.lookup? x = some v
  extend := by
    intro ds ρ σ js ks ps vs h hx
    obtain ⟨v,hv,hw⟩ := h
    have ha : Agree (reads r) (ρ.bindMany ps vs) ρ :=
      fun y hy => outside _ _ _ _ (fun he => hx y he (by simp [hy]))
    exact ⟨v,fun i => (congrFun (ha.rhs ds) (i+1)).trans (hv i),
      (outside σ ps vs x (fun he => hx x he (by simp))).trans hw⟩

def loopRules (start j : Nat) : Rules flat :=
  {root := localPap start j flat, branch := extract}

def removeSite (start j x : Nat) (r : AnfRhs) (s : Vars) (k : Nat) (e : AnfExp) :
    Option (Piece (floated x r) s k e) :=
  match e with
  | .letVal y t b => do
    if h : y = x ∧ t = r then
      let u ← walk (loopRules start j) (x::s) k b
      if x ∈ u.info.free then
        return ⟨u.out,{u.info with free := minus u.info.free [x],hit := true},by
          intro ds n ρ σ js ks hp hb ready
          obtain ⟨rfl,rfl⟩ := h
          obtain ⟨v,hv,hw⟩ := hp
          rw [constantLet hv]
          apply Rel.left
          apply u.ok trivial (hb.more (ps := [y]) (vs := [v]) rfl)
          refine ⟨?_,ready.2⟩
          intro z hz
          change (ρ.bind y v).lookup? z = _
          rw [lookup]
          split
          next he => subst z; exact hw.symm
          next he => exact ready.1 z (by simp [minus,hz,Ne.symm he])⟩
      else none
    else none
  | _ => none

def liftRules (start j x : Nat) (r : AnfRhs) : Rules (floated x r) :=
  {root := removeSite start j x r}

def LoopRel (ds : Table) (j : Nat) (ps : Vars) (ρ σ : PureEnv)
    (b out : AnfExp) (info : Info) :=
  ∀ (n : Nat) (js ks : Stack) (vs : List PureVal), ps.length = vs.length →
    Edges ds n js ks info.edges → Installed ks (j+1) info.exits →
    Rel n (E ds (ρ.bindMany ps vs) js b) (E ds (σ.bindMany ps vs) ks out)

def loopCode (j : Nat) (ps : Vars) (out : AnfExp) (info : Info) (args : List AnfAtom) :=
  wrap (j+1) info.exits (.jp j ps out (.jmp j args))

/-- Guarded induction at the backedge. A jump uses the dynamic join stack,
    even though it restores the lexical variable environment. The only old
    target permitted in a transformed region is the original header. -/
theorem loop_ok {j : Nat} {b out : AnfExp} {info : Info} {args : List AnfAtom}
    (he : ∀ i ∈ info.edges, i = j) (ha : Agree (fv args) ρ σ)
    (h : LoopRel ds j ps ρ σ b out info) (js ks : Stack) (n : Nat) :
    Rel n (E ds ρ js (.jp j ps b (.jmp j args)))
      (E ds σ ks (loopCode j ps out info args)) := by
  let src := PureJp.mk j ps ρ b :: js
  let dst := PureJp.mk j ps σ out :: push σ (j+1) info.exits ks
  have inst : Installed dst (j+1) info.exits := by
    have aux (es : List Exit) (k : Nat) (hk : j < k)
        (hi : Installed (push σ (j+1) info.exits ks) k es) : Installed dst k es := by
      induction es generalizing k with
      | nil => trivial
      | cons e es ih =>
        obtain ⟨⟨τ,ht⟩,hr⟩ := hi
        refine ⟨⟨τ,?_⟩,ih _ (by omega) hr⟩
        unfold dst findJ
        rw [List.find?_cons_of_neg (by simp [Nat.ne_of_lt hk])]
        exact ht
    exact aux _ _ (by omega) (installed _ _ _ _)
  have edges (m : Nat) : Edges ds m src dst info.edges := by
    induction m with
    | zero => exact fun _ _ _ => Rel.zero ..
    | succ m ih =>
      intro i hi vs
      rw [he i hi]
      apply Rel.step
      simp only [J,src,dst,findJ,List.find?,beq_self_eq_true]
      split
      next hl => exact h m src dst vs (eq_of_beq hl) ih inst
      next => exact Rel.const _ _
  apply wrap_ok
  rw [eJp,eJp,eJmp,eJmp,ha.atoms]
  apply Rel.both
  apply Rel.both
  apply Rel.option
  intro vs
  simp only [J,findJ,List.find?,beq_self_eq_true]
  split
  next hl => exact h n src dst vs (eq_of_beq hl) (edges n) inst
  next => exact Rel.const _ _

def top : Policy where
  protect := []
  holds _ ρ σ js ks := ρ = σ ∧ js = ks
  extend h _ := ⟨by rw [h.1],h.2⟩

abbrev Rewrite (s : Vars) (e : AnfExp) :=
  { out : AnfExp // ∀ {ds ρ js}, Bound s ρ → Same (E ds ρ js e) (E ds ρ js out) }

def stationary (s : Vars) (e : AnfExp) : Rewrite s e :=
  ⟨e,fun {ds _ _} _ n => (self ds n).1 _ _ _⟩

def close (u : Rewrite s e) (k : Nat) : Piece top s k e :=
  ⟨u.val,{},by
    intro ds n ρ σ js ks hp hb _
    obtain ⟨rfl,rfl⟩ := hp
    exact u.property hb n⟩

def recursive (j : Nat) (info : Info) :=
  info.edges.contains j && info.edges.all (· == j)

theorem recursive_ok {j : Nat} {info : Info} (h : recursive j info = true) :
    ∀ i ∈ info.edges, i = j := by
  simpa using (Bool.and_eq_true_iff.mp h).2

def plainLoop (start j : Nat) (s ps : Vars) (b : AnfExp) (args : List AnfAtom) :
    Option (Rewrite s (.jp j ps b (.jmp j args))) := do
  let u ← walk (loopRules start j) (ps++s) (j+1) b
  if he : recursive j u.info then
    return ⟨loopCode j ps u.out u.info args,by
      intro ds ρ js hb n
      apply loop_ok (recursive_ok he) (fun _ _ => rfl)
      intro m src dst vs hl edges inst
      exact u.ok trivial (hb.more hl) ⟨fun _ _ => rfl,edges,inst⟩⟩
  else none

def floatLoop (start j : Nat) (s ps : Vars) (b : AnfExp) (args : List AnfAtom)
    (x : Nat) (r : AnfRhs) : Option (Rewrite s (.jp j ps b (.jmp j args))) := do
  if h : invariant s r ∧ x ∉ fv args ∧ x ∉ ps ∧ (∀ y ∈ reads r, y ∉ ps) then
    let u ← walk (liftRules start j x r) (ps++s) (j+1) b
    if he : recursive j u.info ∧ u.info.hit ∧ x ∉ u.info.free then
      return ⟨.letVal x r (loopCode j ps u.out u.info args),by
        intro ds ρ js hb n
        obtain ⟨v,hv⟩ := invariant_value h.1 hb ds
        rw [constantLet hv]
        apply Rel.right
        have old (ys : Vars) (hy : x ∉ ys) : Agree ys ρ (ρ.bind x v) := by
          intro y hm
          have hxy : x ≠ y := fun eq => hy (eq.symm ▸ hm)
          simp [lookup,hxy]
        apply loop_ok (recursive_ok he.1) (old _ h.2.1)
        intro m src dst vs hl edges inst
        have ha : Agree (reads r) (ρ.bindMany ps vs) ρ :=
          fun y hy => outside _ _ _ _ (h.2.2.2 y hy)
        apply u.ok _ (hb.more hl)
        · exact ⟨Agree.more (old _ (fun hm => he.2.2 (List.mem_filter.mp hm).1)) hl,edges,inst⟩
        · exact ⟨v,fun i => (congrFun (ha.rhs ds) (i+1)).trans (hv i),
            (outside _ _ _ _ h.2.2.1).trans (by simp [lookup])⟩⟩
    else none
  else none

/-- Counted folds test i < limit before evaluating the step. Put the
    allocation behind a positive-trip guard and return the seed directly
    on the zero path. This also preserves failure for non-scalar limits. -/
def countedBody (i acc t : Nat) (limit : AnfAtom) (step : AnfExp) : AnfExp :=
  .letVal t (.prim .lt (.var i) limit) (.ifScalar (.var t) step (.ret (.var acc)))

theorem counted_guard {i acc t j : Nat} {limit z : AnfAtom} {step : AnfExp}
    (hi : i ≠ acc) (ht : t ≠ acc) (hf : ∀ y ∈ av limit, y ∉ [i,acc])
    (hz : ∀ y ∈ av z, y ∈ s)
    (u : Rewrite s (.jp j [i,acc] (countedBody i acc t limit step) (.jmp j [.scalar 0,z])))
    (hb : Bound s ρ) (ds : Table) (js : Stack) (n : Nat) :
    Rel n (E ds ρ js (.jp j [i,acc] (countedBody i acc t limit step) (.jmp j [.scalar 0,z])))
      (E ds ρ js (.ifScalar limit u.val (.ret z))) := by
  rw [eIf]
  obtain ⟨v,hv⟩ : ∃ v, evalPureAtom ρ z = some v := by
    cases z with
    | scalar v => exact ⟨.scalar v,rfl⟩
    | var x => exact hb x (hz x (by simp [av]))
  let env := ρ.bindMany [i,acc] [.scalar 0,v]
  have ha : Agree (av limit) env ρ := fun y hy => outside _ _ _ _ (hf y hy)
  have hi' : env.lookup? i = some (.scalar 0) := by
    change ((ρ.bind i (.scalar 0)).bind acc v).lookup? i = _
    simp [lookup,Ne.symm hi]
  have hv' : (env.bind t (.scalar 0)).lookup? acc = some v := by
    change (((ρ.bind i (.scalar 0)).bind acc v).bind t (.scalar 0)).lookup? acc = _
    simp [lookup,ht]
  have enter : E ds ρ js (.jp j [i,acc] (countedBody i acc t limit step) (.jmp j [.scalar 0,z])) =
      later (later (E ds env (⟨j,[i,acc],ρ,countedBody i acc t limit step⟩::js)
        (countedBody i acc t limit step))) := by
    rw [eJp,eJmp]
    rw [evalPureAtoms,evalPureAtoms,hv]; simp [evalPureAtoms,evalPureAtom,J,findJ,List.find?,env]
  have hread : evalPureAtom env (.var i) = some (.scalar 0) := hi'
  have fail (hh : ∀ m, evalPureAtom ρ limit ≠ some (.scalar m)) :
      E ds ρ js (.jp j [i,acc] (countedBody i acc t limit step) (.jmp j [.scalar 0,z])) =
        now none := by
    rw [enter,countedBody,eLet,peelR]
    funext l
    match l with
    | 0 | 1 | 2 | 3 => rfl
    | l+4 =>
      simp only [later,seqR,evalPureRhs.eq_def (l+1),hread,ha.atom,now]
      cases he : evalPureAtom ρ limit with
      | none => rfl
      | some w => cases w <;> first | rfl | exact False.elim (hh _ he)
  cases h : evalPureAtom ρ limit with
  | some w =>
    cases w with
    | scalar m =>
      by_cases hm : m = 0
      · subst m
        simp only [bne_self_eq_false,Bool.false_eq_true,ite_false]
        rw [enter,countedBody,constantLet (v := .scalar 0) (by
          intro k; rw [evalPureRhs,hread,ha.atom,h]; rfl),eIf]
        have ht' : evalPureAtom (env.bind t (.scalar 0)) (.var t) = some (.scalar 0) := by
          simp [evalPureAtom,lookup]
        have hv'' : evalPureAtom (env.bind t (.scalar 0)) (.var acc) = some v := hv'
        simp only [ht',bne_self_eq_false,Bool.false_eq_true,ite_false,eRet,hv,hv'']
        exact (Rel.const _ _).both.both.left.left.left
      · simp only [bne_iff_ne,ite_eq_left hm]
        exact (u.property hb n).right
    | _ => rw [fail (by simp [h])]; exact (Rel.const _ _).right
  | none => rw [fail (by simp [h])]; exact (Rel.const _ _).right

def tryFloat (start j : Nat) (s ps : Vars) (b : AnfExp) (args : List AnfAtom) :
    Option (Rewrite s (.jp j ps b (.jmp j args))) :=
  match ps,b,args with
  | [i,acc], .letVal t (.prim .lt (.var m) limit)
      (.ifScalar (.var c) (.letVal x r rest) (.ret (.var y))), [.scalar 0,z] => do
    guard (limit != .scalar 0)
    if h : i = m ∧ c = t ∧ y = acc ∧ i ≠ acc ∧ t ≠ acc ∧
        (∀ v ∈ av limit, v ∉ [i,acc]) ∧ (∀ v ∈ av z, v ∈ s) then
      let u ← floatLoop start j s [i,acc] (countedBody i acc t limit (.letVal x r rest))
        [.scalar 0,z] x r
      return ⟨.ifScalar limit u.val (.ret z),by
        intro ds ρ js hb n
        obtain ⟨rfl,rfl,rfl,hi,ht,hf,hz⟩ := h
        exact counted_guard hi ht hf hz u hb ds js n⟩
    else none
  | ps, .letVal x r rest, args =>
    if ps.length == args.length && (fv args).all s.contains &&
        (forward flat (ps++s) (j+1) (.letVal x r rest)).isNone then
      floatLoop start j s ps (.letVal x r rest) args x r
    else none
  | _,_,_ => none

/-! A homogeneous function-valued left fold. The pair of edges agrees
    on a binary worker with one captured value. Pass that value around the
    loop. The hot use is a saturated call and the last use a tail join.
    Neither the initial action nor an intermediate action has an address. -/
structure Carrier where
  j : Nat
  f : Nat
  first : Nat
  i : Nat
  acc : Nat
  t : Nat
  y : Nat
  next : Nat
  inc : Nat
  result : Nat
  seed : AnfAtom
  limit : AnfAtom
  finalArg : AnfAtom

namespace Carrier
variable (c : Carrier)

def test := AnfRhs.prim .lt (.var c.i) c.limit
def bump := AnfRhs.prim .add (.var c.i) (.scalar 1)

def step : AnfExp :=
  .letVal c.y (.applyN (.var c.acc) [.var c.i])
    (.letVal c.next (.mkPap c.f 2 [.var c.y])
      (.letVal c.inc c.bump (.jmp c.j [.var c.inc,.var c.next])))

def body : AnfExp :=
  .letVal c.t c.test (.ifScalar (.var c.t) c.step
    (.letVal c.result (.applyN (.var c.acc) [c.finalArg]) (.ret (.var c.result))))

def source : AnfExp :=
  .letVal c.first (.mkPap c.f 2 [c.seed])
    (.jp c.j [c.i,c.acc] c.body (.jmp c.j [.scalar 0,.var c.first]))

def direct : AnfExp :=
  .letVal c.y (.directCall c.f [.var c.acc,.var c.i])
    (.letVal c.inc c.bump (.jmp c.j [.var c.inc,.var c.y]))

def worker : AnfExp :=
  .letVal c.t c.test (.ifScalar (.var c.t) c.direct (.jmp (c.j+1) [.var c.acc]))

def finish : AnfExp := .tailCall c.f [.var c.acc,c.finalArg]

def target : AnfExp :=
  .jp (c.j+1) [c.acc] c.finish
    (.jp c.j [c.i,c.acc] c.worker (.jmp c.j [.scalar 0,c.seed]))

def safe (s : Vars) :=
  [c.i,c.acc,c.t,c.y,c.next,c.inc].Nodup ∧ (∀ x ∈ av c.seed, x ∈ s) ∧
  (∀ x ∈ av c.limit, x ∉ [c.first,c.i,c.acc]) ∧
  (∀ x ∈ av c.finalArg, x ∉ [c.first,c.i,c.acc,c.t])

def action (w : PureVal) := PureVal.pap c.f 2 [w]

def Back (ds : Table) (js ks : Stack) (n : Nat) :=
  ∀ i w, Rel n (later (J ds js c.j [i,c.action w])) (later (J ds ks c.j [i,w]))

theorem hot (h : c.safe s) {idx w : PureVal}
    (hi : ρ.lookup? c.i = some idx) (hi' : σ.lookup? c.i = some idx)
    (ha : ρ.lookup? c.acc = some (c.action w)) (ha' : σ.lookup? c.acc = some w)
    (back : c.Back ds js ks n) : Rel n (E ds ρ js c.step) (E ds σ ks c.direct) := by
  have hn := h.1
  simp at hn
  rw [step,direct,eLet,eLet]
  apply Rel.both
  apply Rel.seq
  · rw [rApply,rDirect,eTail]
    simp only [evalPureAtoms,evalPureAtom,hi,hi',ha,ha',action,Option.elim,
      exactCall ds c.f 2 [w] [idx] rfl]
    exact ((self ds n).2.1 _ _).both.left
  intro v
  rw [constantLet (v := c.action v) (by intro k; simp [evalPureRhs,evalPureAtoms,
    evalPureAtom,lookup,action]),eLet,eLet]
  apply Rel.left
  apply Rel.both
  apply Rel.seq
  · have eq : Agree (reads c.bump) ((ρ.bind c.y v).bind c.next (c.action v)) (σ.bind c.y v) := by
      simp [Agree,bump,reads,av,lookup,hi,hi',Ne.symm hn.1.2.2.1,Ne.symm hn.1.2.2.2.1]
    rw [eq.rhs]
    exact (self ds n).2.2.1 _ _
  intro q
  rw [eJmp,eJmp]
  simp only [evalPureAtoms,evalPureAtom,lookup,ite_true,ite_eq_right (Ne.symm hn.2.2.2.2),
    ite_eq_right (Ne.symm hn.2.2.2.1.2)]
  exact back q v

def stateEnv (ρ : PureEnv) (idx w : PureVal) :=
  ((ρ.bind c.first w).bind c.i idx)

def src (ρ : PureEnv) (z : PureVal) (js : Stack) : Stack :=
  ⟨c.j,[c.i,c.acc],ρ.bind c.first (c.action z),c.body⟩ :: js

def dst (ρ : PureEnv) (js : Stack) : Stack :=
  ⟨c.j,[c.i,c.acc],ρ,c.worker⟩ :: ⟨c.j+1,[c.acc],ρ,c.finish⟩ :: js

theorem cold (h : c.safe s) {z idx w v : PureVal} :
    Rel n (E ds (((c.stateEnv ρ idx z).bind c.acc (c.action w)).bind c.t v) js
        (.letVal c.result (.applyN (.var c.acc) [c.finalArg]) (.ret (.var c.result))))
      (E ds (((ρ.bind c.i idx).bind c.acc w).bind c.t v) (c.dst ρ ks)
        (.jmp (c.j+1) [.var c.acc])) := by
  have ht : c.t ≠ c.acc := by have := h.1; simp at this; grind
  have ha : Agree (av c.finalArg) (((c.stateEnv ρ idx z).bind c.acc (c.action w)).bind c.t v)
      (ρ.bind c.acc w) := by
    intro x hx
    have := h.2.2.2 x hx
    simp at this
    simp [Carrier.stateEnv,lookup,Ne.symm this.1,Ne.symm this.2.1,Ne.symm this.2.2.1,
      Ne.symm this.2.2.2]
  have ne : (c.j == c.j+1) = false := by simp
  rw [tailResult,rApply,eJmp]
  simp only [evalPureAtoms,evalPureAtom.eq_1,lookup,ite_true,ht,ite_false,ha.atom,Option.elim,
    J,dst,findJ,List.find?,ne,beq_self_eq_true,List.length_cons,List.length_nil,
    finish,eTail]
  change Rel n _ (later (later ((evalPureAtoms (ρ.bind c.acc w) [.var c.acc,c.finalArg]).elim
    (now none) (C ds c.f))))
  simp only [evalPureAtoms,evalPureAtom.eq_1,lookup,ite_true]
  cases evalPureAtom (ρ.bind c.acc w) c.finalArg with
  | none => exact (Rel.const _ none).both.both
  | some arg =>
    simp only [Option.elim,action,exactCall ds c.f 2 [w] [arg] rfl]
    exact ((self ds n).2.1 _ _).both.both.left

theorem carry (h : c.safe s) (ds : Table) (ρ : PureEnv) (z : PureVal) (js : Stack) (n : Nat) :
    c.Back ds (c.src ρ z js) (c.dst ρ js) n := by
  induction n with
  | zero => exact fun _ _ => Rel.zero ..
  | succ n ih =>
    intro idx w
    apply Rel.step
    let l := (c.stateEnv ρ idx (c.action z)).bind c.acc (c.action w)
    let r := (ρ.bind c.i idx).bind c.acc w
    have hn := h.1
    simp at hn
    have hi : l.lookup? c.i = some idx := by simp [l,Carrier.stateEnv,lookup,Ne.symm hn.1.1]
    have hi' : r.lookup? c.i = some idx := by simp [r,lookup,Ne.symm hn.1.1]
    have ha : Agree (reads c.test) l r := by
      intro x hx
      simp [test,reads,av] at hx
      rcases hx with rfl | hx
      · exact hi.trans hi'.symm
      · have := h.2.2.1 x hx
        simp at this
        simp [l,r,Carrier.stateEnv,lookup,Ne.symm this.1,Ne.symm this.2.2]
    have ht : c.t ≠ c.i := by grind
    have ht' : c.t ≠ c.acc := by grind
    have eq (e : AnfExp) (a : PureEnv) (stack : Stack) (w : PureVal) :
        J ds (⟨c.j,[c.i,c.acc],a,e⟩::stack) c.j [idx,w] =
          E ds ((a.bind c.i idx).bind c.acc w) (⟨c.j,[c.i,c.acc],a,e⟩::stack) e := by
      simp [J,findJ,List.find?,PureEnv.bindMany]
    unfold src dst
    rw [eq,eq]
    change Rel n (E ds l (c.src ρ z js) c.body) (E ds r (c.dst ρ js) c.worker)
    rw [body,worker,eLet,eLet,ha.rhs ds]
    apply Rel.both
    apply Rel.seq ((self ds n).2.2.1 _ _)
    intro v
    apply Rel.weaken _ (Nat.le_succ _)
    apply Rel.test
    · simp [evalPureAtom,lookup]
    · apply c.hot h (idx := idx) (w := w) _ _ _ _ ih
      · simp [lookup,ht,hi]
      · simp [lookup,ht,hi']
      · simp [lookup,ht',l]
      · simp [lookup,ht',r]
    · exact c.cold h

theorem sound (h : c.safe s) (hb : Bound s ρ) (ds : Table) (js : Stack) (n : Nat) :
    Rel n (E ds ρ js c.source) (E ds ρ js c.target) := by
  obtain ⟨z,hz⟩ : ∃ z, evalPureAtom ρ c.seed = some z := by
    have hs := h.2.1
    cases he : c.seed with
    | scalar v => exact ⟨.scalar v,rfl⟩
    | var x => exact hb x (hs x (by simp [he,av]))
  rw [source,target,constantLet (v := c.action z) (by
    intro m; simp only [evalPureRhs,evalPureAtoms,hz]; rfl),eJp,eJp,eJp,eJmp,eJmp]
  simp only [evalPureAtoms,evalPureAtom.eq_1,evalPureAtom.eq_2,lookup,ite_true,hz,Option.elim]
  exact (c.carry h ds ρ z js n _ _).both.both

end Carrier

instance (c : Carrier) (s : Vars) : Decidable (c.safe s) := by
  unfold Carrier.safe
  infer_instance

def carried (s : Vars) (e : AnfExp) : Option (Rewrite s e) :=
  match e with
  | .letVal first (.mkPap f 2 [seed])
      (.jp j [i,a]
        (.letVal t (.prim .lt (.var ix) bound)
          (.ifScalar (.var flag)
            (.letVal y (.applyN (.var fun1) [.var arg])
              (.letVal next (.mkPap g 2 [.var capture])
                (.letVal inc (.prim .add (.var i') (.scalar 1))
                  (.jmp back [.var index, .var val]))))
            (.letVal res (.applyN (.var fun2) [last]) (.ret (.var ret)))))
        (.jmp enter [.scalar 0,.var init])) =>
    let c : Carrier := ⟨j,f,first,i,a,t,y,next,inc,res,seed,bound,last⟩
    if h : ix = i ∧ flag = t ∧ fun1 = a ∧ arg = i ∧ g = f ∧ capture = y ∧
        i' = i ∧ back = j ∧ index = inc ∧ val = next ∧ fun2 = a ∧ ret = res ∧
        enter = j ∧ init = first ∧ c.safe s then
      some ⟨c.target,by
        obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,ok⟩ := h
        intro ds ρ js hb n
        exact Carrier.sound _ ok hb ds js n⟩
    else none
  | _ => none

def optimizeLoop (start j : Nat) (s ps : Vars) (b : AnfExp) (args : List AnfAtom) :
    Rewrite s (.jp j ps b (.jmp j args)) :=
  match tryFloat start j s ps b args with
  | some u => u
  | none => (plainLoop start j s ps b args).getD (stationary _ _)

def region (rules : Rules top) (s : Vars) (e : AnfExp) : Rewrite s e :=
  match walk rules s 0 e with
  | none => stationary s e
  | some u =>
    if h : u.info.exits.isEmpty then
      ⟨u.out,by
        intro ds ρ js hb n
        apply u.ok ⟨rfl,rfl⟩ hb
        refine ⟨fun _ _ => rfl,fun j _ vs => (stableJ ds n js j vs).both,?_⟩
        rw [List.isEmpty_iff.mp h]
        trivial⟩
    else stationary s e

def entryRegion (start j : Nat) (s ps : Vars) (b e : AnfExp) : Rewrite s (.jp j ps b e) :=
  let u := region {root := localPap start (j+1) top} s e
  ⟨.jp j ps b u.val,by
    intro ds ρ js hb n
    rw [eJp,eJp]
    exact (u.property hb n).both⟩

def atRoot (start : Nat) (s : Vars) (k : Nat) (e : AnfExp) : Option (Piece top s k e) :=
  match e with
  | .jp j ps b (.jmp i args) =>
    if h : i = j then
      some (close (h.symm ▸ optimizeLoop start j s ps b args : Rewrite s (.jp j ps b (.jmp i args))) k)
    else some (close (stationary _ _) k)
  | .jp j ps b e => some (close (entryRegion start j s ps b e) k)
  | .dup .. | .drop .. | .dropReuse .. | .reset .. => some (close (stationary _ _) k)
  | other =>
    match carried s other with
    | some u => some (close u k)
    | none => localPap start 0 top s k other

def optimize (start : Nat) (s : Vars) (e : AnfExp) : Rewrite s e :=
  region {root := atRoot start} s e

def decl (d : AnfFunDecl) : AnfExp :=
  if d.layout.wide.isEmpty && !d.layout.wideResult then
    (optimize d.nextFreshId (d.params.map Prod.fst) d.body).val
  else d.body

theorem decl_ok : Local decl := by
  intro d vs hl ds
  unfold decl
  split
  · apply (optimize _ _ _).property
    have hb : Bound [] [] := by simp [Bound]
    simpa using hb.more (ps := d.params.map Prod.fst) (vs := vs) (by simp [hl])
  · exact fun n => (self ds n).1 _ _ _

#trjitt_verify_axioms installedAppend
#trjitt_verify_axioms Ready.pair
#trjitt_verify_axioms fvVars
#trjitt_verify_axioms agreeVars
#trjitt_verify_axioms distinct_ok
#trjitt_verify_axioms push_old
#trjitt_verify_axioms installed
#trjitt_verify_axioms wrap_ok
#trjitt_verify_axioms tailResult
#trjitt_verify_axioms stableJ
#trjitt_verify_axioms evalAppend
#trjitt_verify_axioms exactCall
#trjitt_verify_axioms etaCall
#trjitt_verify_axioms constantLet
#trjitt_verify_axioms invariant_value
#trjitt_verify_axioms loop_ok
#trjitt_verify_axioms recursive_ok
#trjitt_verify_axioms counted_guard
#trjitt_verify_axioms Carrier.hot
#trjitt_verify_axioms Carrier.cold
#trjitt_verify_axioms Carrier.carry
#trjitt_verify_axioms Carrier.sound
#trjitt_verify_axioms decl_ok

#trjitt_verify_axioms saturated
#trjitt_verify_axioms removeSite
#trjitt_verify_axioms appendNone
#trjitt_verify_axioms forward
#trjitt_verify_axioms entryRegion
#trjitt_verify_axioms walk
#trjitt_verify_axioms contify
#trjitt_verify_axioms extract
#trjitt_verify_axioms carried
#trjitt_verify_axioms plainLoop
#trjitt_verify_axioms floatLoop
#trjitt_verify_axioms tryFloat

end CallArity

open CallArity in
def callArityExitify (m : AnfModule) : AnfModule := {m with funcs := edited m.funcs decl}

open CallArity in
theorem callArityExitify_sound (m : AnfModule) (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m xs = some v) ↔
    (∃ j, evalPureModule j (callArityExitify m) xs = some v) := by
  have run (n : Nat) := (transfer decl_ok m.funcs n).2.1 m.entryFunc xs
  constructor
  · rintro ⟨i,h⟩
    obtain ⟨j,hj⟩ := (run (i+1)).1 i (by omega) v h
    exact ⟨j,hj j (Nat.le_refl _)⟩
  · rintro ⟨j,h⟩
    obtain ⟨i,hi⟩ := (run (j+1)).2 j (by omega) v h
    exact ⟨i,hi i (Nat.le_refl _)⟩

#trjitt_verify_axioms callArityExitify_sound
end Sinter.Perceus
