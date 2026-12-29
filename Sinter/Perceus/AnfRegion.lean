-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Anf

set_option autoImplicit false
namespace Sinter.Perceus.CallArity

/-! A step index bounds observations of the source on each side of a
bisimulation. The other machine may take any finite number of administrative
steps. Requiring success at *all* sufficiently large fuels lets a let-binding
and its continuation share fuel. None of these relations is executable. -/

abbrev Table := List AnfFunDecl
abbrev Stack := List PureJp
abbrev Run := Nat → Option PureVal
def Refines (n : Nat) (a b : Run) :=
  ∀ i, i < n → ∀ v, a i = some v → ∃ k, ∀ j, k ≤ j → b j = some v
def Rel (n : Nat) (a b : Run) := Refines n a b ∧ Refines n b a
def Same (a b : Run) := ∀ n, Rel n a b
def now (v : Option PureVal) : Run := fun _ => v
def later (a : Run) : Run
  | 0 => none
  | i+1 => a i
def seqR (a : Run) (k : PureVal → Run) : Run := fun i => (a i).bind fun v => k v i

variable {n : Nat} {a b c : Run}

theorem Rel.zero (a b : Run) : Rel 0 a b := by simp [Rel,Refines]
theorem Rel.const (n : Nat) (v : Option PureVal) : Rel n (now v) (now v) := by
  constructor <;> intro _ _ _ h <;> exact ⟨0,fun _ _ => h⟩
theorem Rel.symm (h : Rel n a b) : Rel n b a := ⟨h.2,h.1⟩
theorem Rel.weaken (h : Rel n a b) {m : Nat} (le : m ≤ n) : Rel m a b :=
  ⟨fun i hi => h.1 i (Nat.lt_of_lt_of_le hi le),fun i hi => h.2 i (Nat.lt_of_lt_of_le hi le)⟩

theorem Rel.step (h : Rel n a b) : Rel (n+1) (later a) (later b) := by
  have go {x y : Run} (hh : Refines n x y) : Refines (n+1) (later x) (later y) := by
    rintro (_|i) hi v hv
    · contradiction
    obtain ⟨k,hk⟩ := hh i (by omega) v hv
    refine ⟨k+1,?_⟩
    rintro (_|j) hj
    · omega
    exact hk j (by omega)
  exact ⟨go h.1,go h.2⟩

theorem Rel.left (h : Rel n a b) : Rel n (later a) b := by
  constructor
  · rintro (_|i) hi v hv
    · contradiction
    exact h.1 i (by omega) v hv
  · intro i hi v hv
    obtain ⟨k,hk⟩ := h.2 i hi v hv
    refine ⟨k+1,?_⟩
    rintro (_|j) hj
    · omega
    exact hk j (by omega)

theorem Rel.right (h : Rel n a b) : Rel n a (later b) := h.symm.left.symm
theorem Rel.both (h : Rel n a b) : Rel n (later a) (later b) := h.left.right

theorem Rel.seq {f g : PureVal → Run} (h : Rel n a b) (hk : ∀ v, Rel n (f v) (g v)) :
    Rel n (seqR a f) (seqR b g) := by
  have go {x y : Run} {u w : PureVal → Run} (hx : Refines n x y)
      (hu : ∀ v, Refines n (u v) (w v)) : Refines n (seqR x u) (seqR y w) := by
    intro i hi v hv
    obtain ⟨z,hz,he⟩ := Option.bind_eq_some_iff.mp hv
    obtain ⟨k,hk⟩ := hx i hi z hz
    obtain ⟨l,hl⟩ := hu z i hi v he
    exact ⟨max k l,fun j hj => Option.bind_eq_some_iff.mpr
      ⟨z,hk j (by omega),hl j (by omega)⟩⟩
  exact ⟨go h.1 (fun v => (hk v).1),go h.2 (fun v => (hk v).2)⟩

theorem Same.trans (h : Same a b) (g : Same b c) : Same a c := by
  have go {n : Nat} {x y z : Run} (p : Refines n x y) (q : ∀ m, Refines m y z) : Refines n x z := by
    intro i hi v hv
    obtain ⟨k,hk⟩ := p i hi v hv
    exact q (k+1) k (by omega) v (hk k (Nat.le_refl _))
  exact fun m => ⟨go (h m).1 (fun j => (g j).1),go (g m).2 (fun j => (h j).2)⟩

def E (ds : Table) (ρ : PureEnv) (js : Stack) (e : AnfExp) : Run := fun i => evalPureExp i ds ρ js e
def R (ds : Table) (ρ : PureEnv) (r : AnfRhs) : Run := fun i => evalPureRhs i ds ρ r
def A (ds : Table) (v : PureVal) (vs : List PureVal) : Run := fun i => evalPureApply i ds v vs
def C (ds : Table) (f : Nat) (vs : List PureVal) : Run := fun i => evalPureModule i ⟨ds,f⟩ vs
def findJ (js : Stack) (j : Nat) := js.find? (fun q => q.jpId == j)
def J (ds : Table) (js : Stack) (j : Nat) (vs : List PureVal) : Run :=
  match findJ js j with
  | some q => if q.params.length == vs.length then
      E ds (q.declEnv.bindMany q.params vs) js q.jpBody else now none
  | none => now none

variable {ds os : Table} {ρ σ : PureEnv} {js ks : Stack}

theorem eLet (ds : Table) (ρ : PureEnv) (js : Stack) (x : Nat) (r : AnfRhs) (e : AnfExp) :
    E ds ρ js (.letVal x r e) = later (seqR (R ds ρ r) (fun v => E ds (ρ.bind x v) js e)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i => simp only [E,later,seqR,R,evalPureExp.eq_def (i+1)]; cases evalPureRhs i ds ρ r <;> rfl

theorem eJp (ds : Table) (ρ : PureEnv) (js : Stack) (j : Nat) (ps : List Nat) (u e : AnfExp) :
    E ds ρ js (.jp j ps u e) = later (E ds ρ (⟨j,ps,ρ,u⟩ :: js) e) := by
  funext i; cases i <;> rfl

theorem eJmp (ds : Table) (ρ : PureEnv) (js : Stack) (j : Nat) (xs : List AnfAtom) :
    E ds ρ js (.jmp j xs) = later ((evalPureAtoms ρ xs).elim (now none) (J ds js j)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [E,evalPureExp.eq_def (i+1),later,J,findJ]
    cases evalPureAtoms ρ xs <;> simp only [Option.elim,J,findJ] <;> cases js.find? (fun q => q.jpId == j) <;>
      first | rfl | simp only []; split <;> rfl

theorem eTail (ds : Table) (ρ : PureEnv) (js : Stack) (f : Nat) (xs : List AnfAtom) :
    E ds ρ js (.tailCall f xs) = later ((evalPureAtoms ρ xs).elim (now none) (C ds f)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [E,evalPureExp.eq_def (i+1),later,C,evalPureModule]
    cases evalPureAtoms ρ xs <;> simp only [Option.elim,C,evalPureModule] <;> cases ds[f]? <;> rfl

theorem rDirect (ds : Table) (ρ : PureEnv) (f : Nat) (xs : List AnfAtom) :
    R ds ρ (.directCall f xs) = E ds ρ [] (.tailCall f xs) := by
  funext i; cases i <;> rfl

theorem rApply (ds : Table) (ρ : PureEnv) (a : AnfAtom) (xs : List AnfAtom) :
    R ds ρ (.applyN a xs) = later (match evalPureAtom ρ a, evalPureAtoms ρ xs with
      | some w, some vs => A ds w vs
      | _, _ => now none) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [R,evalPureRhs.eq_def (i+1),later]
    cases evalPureAtom ρ a <;> cases evalPureAtoms ρ xs <;> rfl

theorem aFull (ds : Table) (f ar : Nat) (cs vs : List PureVal) (h : ar ≤ (cs ++ vs).length) :
    A ds (.pap f ar cs) vs = later (seqR (C ds f ((cs ++ vs).take ar)) fun w =>
      if ((cs ++ vs).drop ar).isEmpty then now (some w) else A ds w ((cs ++ vs).drop ar)) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [A,evalPureApply.eq_def (i+1),Nat.not_lt.mpr h,ite_false,later,seqR,C,
      evalPureModule,List.length_take,Nat.min_eq_left h]
    cases ds[f]? with
    | none => rfl
    | some d =>
      by_cases he : d.params.length = ar
      · simp only [he,beq_self_eq_true,bne_self_eq_false,Bool.false_eq_true,ite_true,ite_false]
        cases evalPureExp i ds (PureEnv.bindMany [] (d.params.map Prod.fst)
          ((cs ++ vs).take ar)) [] d.body <;> simp [now,A] <;> split <;> rfl
      · simp [he]

def branches (ds : Table) (ρ : PureEnv) (js : Stack) (v : PureVal)
    (alts : List AnfAlt) (d : Option AnfExp) : Run :=
  match findMatchingPureAlt v alts with
  | some (ps,vs,e) => E ds (ρ.bindMany ps vs) js e
  | none => d.elim (now none) (E ds ρ js)

theorem eCases (ds : Table) (ρ : PureEnv) (js : Stack) (x : Nat) (as : List AnfAlt)
    (d : Option AnfExp) :
    E ds ρ js (.cases x as d) = later ((ρ.lookup? x).elim (now none) fun v =>
      branches ds ρ js v as d) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [E,evalPureExp.eq_def (i+1),later,branches]
    cases ρ.lookup? x with
    | none => rfl
    | some v => simp only [Option.elim]; cases findMatchingPureAlt v as <;> cases d <;> rfl

theorem eIf (ds : Table) (ρ : PureEnv) (js : Stack) (a : AnfAtom) (u w : AnfExp) :
    E ds ρ js (.ifScalar a u w) = later (match evalPureAtom ρ a with
      | some (.scalar c) => E ds ρ js (if c != 0 then u else w)
      | _ => now none) := by
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    simp only [E,evalPureExp.eq_def (i+1),later]
    cases evalPureAtom ρ a with | none => rfl | some v => cases v <;> rfl

theorem Rel.option {α : Type} (v : Option α) {g h : α → Run} (p : ∀ x, Rel n (g x) (h x)) :
    Rel n (v.elim (now none) g) (v.elim (now none) h) := by
  cases v with | none => exact Rel.const _ _ | some x => exact p x

theorem Rel.test {u w u' w' : AnfExp} {x : AnfAtom} (ha : evalPureAtom ρ x = evalPureAtom σ x)
    (t : Rel n (E ds ρ js u) (E os σ ks u')) (f : Rel n (E ds ρ js w) (E os σ ks w')) :
    Rel (n+1) (E ds ρ js (.ifScalar x u w)) (E os σ ks (.ifScalar x u' w')) := by
  rw [eIf,eIf,ha]
  apply Rel.step
  split
  · split <;> assumption
  · exact Rel.const _ _

def Bodies (ds os : Table) (n : Nat) :=
  ∀ ρ js e, Rel n (E ds ρ js e) (E os ρ js e)
def Calls (ds os : Table) (n : Nat) :=
  ∀ f vs, Rel n (C ds f vs) (C os f vs)

theorem eRet (ds : Table) (ρ : PureEnv) (js : Stack) (a : AnfAtom) :
    E ds ρ js (.ret a) = later (now (evalPureAtom ρ a)) := by funext i; cases i <;> rfl

theorem peelE (ds : Table) (ρ : PureEnv) (js : Stack) (e : AnfExp) :
    E ds ρ js e = later (fun i => evalPureExp (i+1) ds ρ js e) := by funext i; cases i <;> rfl

theorem peelR (ds : Table) (ρ : PureEnv) (r : AnfRhs) :
    R ds ρ r = later (fun i => evalPureRhs (i+1) ds ρ r) := by funext i; cases i <;> rfl

theorem identical (h : Bodies ds os n) (hc : Calls ds os n)
    (hr : ∀ ρ r, Rel n (R ds ρ r) (R os ρ r)) : Bodies ds os (n+1) := by
  intro ρ js e
  cases e with
  | ret a => rw [eRet,eRet]; exact (Rel.const n (evalPureAtom ρ a)).step
  | letVal x r e =>
    rw [eLet,eLet]; exact ((hr ρ r).seq fun v => h _ _ _).step
  | jp => rw [eJp,eJp]; exact (h _ _ _).step
  | jmp =>
    rw [eJmp,eJmp]
    apply Rel.step
    apply Rel.option
    intro vs
    unfold J
    split
    · split <;> first | exact h _ _ _ | exact Rel.const _ _
    · exact Rel.const _ _
  | tailCall f xs =>
    rw [eTail,eTail]; exact (Rel.option _ (hc f)).step
  | ifScalar => exact Rel.test rfl (h _ _ _) (h _ _ _)
  | cases =>
    rw [eCases,eCases]
    apply Rel.step
    apply Rel.option
    intro v
    unfold branches
    split
    · exact h _ _ _
    · exact Rel.option _ (h _ _)
  | reset r x k ps e =>
    have eq (ts : Table) : E ts ρ js (.reset r x k ps e) = later (match ρ.lookup? x with
        | some (.ctor _ vs) => if vs.length == k && ps.length == k then
            E ts (ρ.bindMany ps vs) js e else now none
        | _ => now none) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        simp only [E,evalPureExp.eq_def (i+1),later]
        cases ρ.lookup? x with
        | none => rfl
        | some v => cases v <;> simp [now] <;> split <;> rfl
    rw [eq,eq]
    apply Rel.step
    split
    · split <;> first | exact h _ _ _ | exact Rel.const _ _
    · exact Rel.const _ _
  | dup _ e | drop _ e | dropReuse _ e => rw [peelE,peelE]; exact (h ρ js e).step

theorem rhsStep (hc : Calls ds os n) (ha : ∀ w vs, Rel n (A ds w vs) (A os w vs))
    (ρ : PureEnv) (r : AnfRhs) : Rel (n+1) (R ds ρ r) (R os ρ r) := by
  cases r
  case directCall f xs =>
    rw [rDirect,rDirect,eTail,eTail]; exact (Rel.option _ (hc f)).step
  case applyN =>
    rw [rApply,rApply]; apply Rel.step
    split <;> first | exact ha _ _ | exact Rel.const _ _
  all_goals
    rw [peelR,peelR]
    simp only [evalPureRhs.eq_def (_+1)]
    exact (Rel.const n _).step

theorem applyStep (hc : Calls ds os n) (ha : ∀ w vs, Rel n (A ds w vs) (A os w vs))
    (w : PureVal) (vs : List PureVal) : Rel (n+1) (A ds w vs) (A os w vs) := by
  have peel (ts : Table) (v : PureVal) : A ts v vs = later (fun i => evalPureApply (i+1) ts v vs) := by
    funext i; cases i <;> rfl
  cases w <;> try (rw [peel,peel]; exact (Rel.const n none).step)
  rename_i f ar cs
  by_cases h : ar ≤ (cs ++ vs).length
  · rw [aFull _ _ _ _ _ h,aFull _ _ _ _ _ h]
    apply Rel.step
    apply Rel.seq (hc _ _)
    intro w
    split <;> first | exact ha _ _ | exact Rel.const _ _
  · have eq (ts : Table) : A ts (.pap f ar cs) vs = later (now (some (.pap f ar (cs ++ vs)))) := by
      funext i; cases i <;> simp only [A,evalPureApply,later,now,Nat.lt_of_not_ge h,ite_true]
    rw [eq,eq]
    exact (Rel.const _ _).step

/-- Transfer through the whole recursive table, including calls originating
    in arbitrary input values, partially applied and over-applied functions. -/
def Local (edit : AnfFunDecl → AnfExp) :=
  ∀ (d : AnfFunDecl) (vs : List PureVal), d.params.length = vs.length →
    ∀ ts, let env := PureEnv.bindMany [] (d.params.map Prod.fst) vs
          Same (E ts env [] d.body) (E ts env [] (edit d))

/-- The overflow packer uses the declaration watermark directly. When the
    table needs packing, reserve a bank of eta formals shared by disjoint
    lexical blocks. RC independently computes the maximum binder. -/
def edited (ds : Table) (edit : AnfFunDecl → AnfExp) :=
  let width := ds.foldl (fun n d => max n d.params.length) 0
  ds.map fun d => {d with
    body := edit d
    nextFreshId := if width > 5 then d.nextFreshId + width else d.nextFreshId}

theorem transfer {edit : AnfFunDecl → AnfExp} (ok : Local edit) (ds : Table) (n : Nat) :
    let os := edited ds edit
    Bodies ds os n ∧ Calls ds os n ∧ (∀ ρ r, Rel n (R ds ρ r) (R os ρ r)) ∧
      (∀ v vs, Rel n (A ds v vs) (A os v vs)) := by
  let os := edited ds edit
  have liftCall {m : Nat} (h : Bodies ds os m) : Calls ds os m := by
    intro f vs
    have eq (ts : Table) : C ts f vs =
        match ts[f]? with
        | some d => if d.params.length == vs.length then
            E ts (PureEnv.bindMany [] (d.params.map Prod.fst) vs) [] d.body else now none
        | none => now none := by
      funext i
      simp only [C,evalPureModule]
      cases ts[f]? <;> simp only [] <;> first | rfl | split <;> rfl
    rw [eq,eq]
    simp only [os,edited,List.getElem?_map]
    cases ds[f]? with
    | none => exact Rel.const _ _
    | some d =>
      simp only [Option.map_some]
      split
      next he =>
        have hl := eq_of_beq he
        have chain {x y z : Run} (hx : Refines m x y) (hy : Same y z) : Refines m x z := by
          intro i hi v hv
          obtain ⟨j,hj⟩ := hx i hi v hv
          exact (hy (j+1)).1 j (by omega) v (hj j (Nat.le_refl _))
        exact ⟨chain (h _ _ d.body).1 (ok d vs hl os),
               chain (h _ _ (edit d)).2 (fun k => (ok d vs hl ds k).symm)⟩
      next => exact Rel.const _ _
  induction n with
  | zero => exact ⟨fun _ _ _ => Rel.zero ..,fun _ _ => Rel.zero ..,fun _ _ => Rel.zero ..,
      fun _ _ => Rel.zero ..⟩
  | succ n ih =>
    obtain ⟨e,f,r,w⟩ := ih
    have t := identical e f r
    exact ⟨t,liftCall t,rhsStep f w,applyStep f w⟩

theorem self (ts : Table) (k : Nat) : Bodies ts ts k ∧ Calls ts ts k ∧
      (∀ ρ r, Rel k (R ts ρ r) (R ts ρ r)) ∧ (∀ v ws, Rel k (A ts v ws) (A ts v ws)) := by
    induction k with
    | zero => exact ⟨fun _ _ _ => Rel.zero ..,fun _ _ => Rel.zero ..,fun _ _ => Rel.zero ..,
        fun _ _ => Rel.zero ..⟩
    | succ k ih =>
      obtain ⟨e,f,r,w⟩ := ih
      have t := identical e f r
      refine ⟨t,?_,rhsStep f w,applyStep f w⟩
      intro j ws
      unfold C evalPureModule
      cases ts[j]? with
      | none => exact Rel.const _ _
      | some q =>
        by_cases he : q.params.length = ws.length
        · simp only [he,beq_self_eq_true,ite_true]; exact t _ _ _
        · simp [he]; exact Rel.const _ _

/-! Lexical support. The same calculation supplies the negative escape check,
    invariant operand check and the parameter list of a floated exit. -/

abbrev Vars := List Nat
def av : AnfAtom → Vars
  | .var x => [x]
  | .scalar _ => []
def fv (xs : List AnfAtom) := xs.flatMap av
def reads : AnfRhs → Vars
  | .atom a | .arrayReserve a => av a
  | .prim _ a b | .arrayReplicate a b => av a ++ av b
  | .ctorBox _ as | .directCall _ as | .mkPap _ _ as | .mkArray as | .runtimeCall _ as => fv as
  | .reuseCtor x _ as => x :: fv as
  | .projField x _ | .arrayLen x => [x]
  | .applyN a as => av a ++ fv as
  | .arraySwapCow x i v | .arraySetCow x i v => x :: (av i ++ av v)
  | .arrayGet x i _ | .arrayPushCow x i => x :: av i

def Agree (xs : Vars) (ρ σ : PureEnv) := ∀ x ∈ xs, ρ.lookup? x = σ.lookup? x
def Bound (s : Vars) (ρ : PureEnv) := ∀ x ∈ s, ∃ v, ρ.lookup? x = some v
def minus (xs ps : Vars) := xs.filter fun x => !ps.contains x

variable {s xs ys ps : Vars} {vs : List PureVal}
theorem lookup (ρ : PureEnv) (x y : Nat) (v : PureVal) :
    (ρ.bind x v).lookup? y = if x = y then some v else ρ.lookup? y := by
  by_cases h : x = y <;> simp [PureEnv.lookup?,PureEnv.bind,h]

theorem outside (ρ : PureEnv) (ps : Vars) (vs : List PureVal) (x : Nat) (h : x ∉ ps) :
    (ρ.bindMany ps vs).lookup? x = ρ.lookup? x := by
  induction ps generalizing ρ vs with
  | nil => rfl
  | cons y ps ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp at h
      exact (ih (ρ.bind y v) vs h.2).trans (by simp [lookup,Ne.symm h.1])

theorem inside (ρ σ : PureEnv) (hl : ps.length = vs.length) (x : Nat) (h : x ∈ ps) :
    ∃ v, (ρ.bindMany ps vs).lookup? x = some v ∧ (σ.bindMany ps vs).lookup? x = some v := by
  induction ps generalizing ρ σ vs with
  | nil => contradiction
  | cons y ps ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp at hl
      by_cases hx : x ∈ ps
      · exact ih (ρ.bind y v) (σ.bind y v) hl hx
      have : x = y := by simpa [hx] using h
      subst y
      refine ⟨v,?_,?_⟩
      · exact (outside (ρ.bind x v) ps vs x hx).trans (by simp [lookup])
      · exact (outside (σ.bind x v) ps vs x hx).trans (by simp [lookup])

theorem Bound.more (h : Bound s ρ) (hl : ps.length = vs.length) :
    Bound (ps ++ s) (ρ.bindMany ps vs) := by
  intro x hx
  by_cases hp : x ∈ ps
  · obtain ⟨v,hh,_⟩ := inside ρ ρ hl x hp
    exact ⟨_,hh⟩
  rw [outside _ _ _ _ hp]
  exact h x (by simpa [hp] using hx)

theorem Agree.l (h : Agree (xs ++ ys) ρ σ) : Agree xs ρ σ :=
  fun x hx => h x (List.mem_append_left _ hx)
theorem Agree.r (h : Agree (xs ++ ys) ρ σ) : Agree ys ρ σ :=
  fun x hx => h x (List.mem_append_right _ hx)

theorem Agree.more (h : Agree (minus xs ps) ρ σ) (hl : ps.length = vs.length) :
    Agree xs (ρ.bindMany ps vs) (σ.bindMany ps vs) := by
  intro x hx
  by_cases hp : x ∈ ps
  · obtain ⟨v,ha,hb⟩ := inside ρ σ hl x hp
    exact ha.trans hb.symm
  rw [outside _ _ _ _ hp,outside _ _ _ _ hp]
  exact h x (by simp [minus,hx,hp])

theorem Agree.atom {a : AnfAtom} (h : Agree (av a) ρ σ) : evalPureAtom ρ a = evalPureAtom σ a := by
  cases a with | scalar => rfl | var x => exact h x (by simp [av])

theorem Agree.atoms {as : List AnfAtom} (h : Agree (fv as) ρ σ) :
    evalPureAtoms ρ as = evalPureAtoms σ as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    change Agree (av a ++ fv as) ρ σ at h
    rw [evalPureAtoms,evalPureAtoms,h.l.atom,ih h.r]

theorem Agree.rhs {r : AnfRhs} (h : Agree (reads r) ρ σ) (ds : Table) :
    R ds ρ r = R ds σ r := by
  have loc (x : Nat) (hx : x ∈ reads r) := h x hx
  have one (a : AnfAtom) (ha : ∀ x ∈ av a, x ∈ reads r) :=
    Agree.atom (a := a) (fun x hx => loc x (ha x hx))
  have many (as : List AnfAtom) (ha : ∀ x ∈ fv as, x ∈ reads r) :=
    Agree.atoms (as := as) (fun x hx => loc x (ha x hx))
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases r <;> simp only [reads] at one many loc <;>
      simp (disch := grind)
        only [R,evalPureRhs,loc,one,many]

theorem available {as : List AnfAtom} (h : Bound s ρ) (ha : ∀ x ∈ fv as, x ∈ s) :
    ∃ vs, evalPureAtoms ρ as = some vs ∧ as.length = vs.length := by
  induction as with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons a as ih =>
    change ∀ x ∈ av a ++ fv as, x ∈ s at ha
    obtain ⟨vs,he,hl⟩ := ih (fun x hx => ha x (List.mem_append_right _ hx))
    obtain ⟨w,hw⟩ : ∃ w, evalPureAtom ρ a = some w := by
      cases a with
      | scalar v => exact ⟨.scalar v,rfl⟩
      | var x => exact h x (ha x (by simp [av]))
    exact ⟨w::vs,by rw [evalPureAtoms,hw,he],by simp [hl]⟩

theorem evalLength {as : List AnfAtom} (h : evalPureAtoms ρ as = some vs) :
    as.length = vs.length := by
  induction as generalizing vs with
  | nil => simp [evalPureAtoms] at h; subst vs; rfl
  | cons a as ih =>
    rw [evalPureAtoms] at h
    cases ht : evalPureAtom ρ a <;> cases he : evalPureAtoms ρ as <;>
      simp only [ht,he,Option.some.injEq,reduceCtorEq] at h
    subst vs
    exact congrArg Nat.succ (ih he)

theorem readParams (ρ : PureEnv) (hd : ps.Nodup) (hl : ps.length = vs.length) :
    evalPureAtoms (ρ.bindMany ps vs) (ps.map .var) = some vs := by
  induction ps generalizing ρ vs with
  | nil => cases vs <;> simp_all [evalPureAtoms]
  | cons x ps ih =>
    cases vs with
    | nil => simp at hl
    | cons v vs =>
      simp at hl
      obtain ⟨hn,hp⟩ := List.nodup_cons.mp hd
      change evalPureAtoms ((ρ.bind x v).bindMany ps vs) (.var x :: ps.map .var) = _
      rw [evalPureAtoms,evalPureAtom,outside _ _ _ _ hn,lookup,ite_eq_left rfl,ih _ hp hl]

#trjitt_verify_axioms Rel.zero
#trjitt_verify_axioms Rel.const
#trjitt_verify_axioms Rel.symm
#trjitt_verify_axioms Rel.weaken
#trjitt_verify_axioms Rel.step
#trjitt_verify_axioms Rel.left
#trjitt_verify_axioms Rel.right
#trjitt_verify_axioms Rel.both
#trjitt_verify_axioms Rel.seq
#trjitt_verify_axioms Same.trans
#trjitt_verify_axioms eLet
#trjitt_verify_axioms eJp
#trjitt_verify_axioms eJmp
#trjitt_verify_axioms eTail
#trjitt_verify_axioms rDirect
#trjitt_verify_axioms rApply
#trjitt_verify_axioms aFull
#trjitt_verify_axioms eCases
#trjitt_verify_axioms eIf
#trjitt_verify_axioms Rel.option
#trjitt_verify_axioms Rel.test
#trjitt_verify_axioms eRet
#trjitt_verify_axioms peelE
#trjitt_verify_axioms peelR
#trjitt_verify_axioms identical
#trjitt_verify_axioms rhsStep
#trjitt_verify_axioms applyStep
#trjitt_verify_axioms transfer
#trjitt_verify_axioms self
#trjitt_verify_axioms lookup
#trjitt_verify_axioms outside
#trjitt_verify_axioms inside
#trjitt_verify_axioms Bound.more
#trjitt_verify_axioms Agree.l
#trjitt_verify_axioms Agree.r
#trjitt_verify_axioms Agree.more
#trjitt_verify_axioms Agree.atom
#trjitt_verify_axioms Agree.atoms
#trjitt_verify_axioms Agree.rhs
#trjitt_verify_axioms available
#trjitt_verify_axioms evalLength
#trjitt_verify_axioms readParams

end Sinter.Perceus.CallArity
