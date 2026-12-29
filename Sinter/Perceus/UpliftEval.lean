/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.TailModMonoid

/-! Compositional equations for the existing depth-bounded evaluator.
All choice below is confined to the specification. A finite success
persists for every sufficiently large bound, including through PAPs. -/
set_option autoImplicit false
namespace Sinter.Perceus.Uplift
open TailModMonoid

abbrev Computation := Nat → Option PureVal
def Settles (x : Computation) (v : Option PureVal) :=
  ∃ k, ∀ j, k ≤ j → x j = v

def Transfers (x : Option PureVal) (y : Computation) :=
  ∀ v, x = some v → Settles y (some v)

variable {ds os : Table} {n : Nat}

theorem constant (x : Option PureVal) : Transfers x (fun _ => x) :=
  fun _ h => ⟨0, fun _ _ => h⟩

theorem later {x : Option PureVal} {y : Computation}
    (h : Transfers x (fun j => y (j+1))) : Transfers x y := by
  intro v hv
  obtain ⟨k,hk⟩ := h _ hv
  refine ⟨k+1,?_⟩
  rintro (_|j) hj
  · omega
  exact hk j (by omega)

theorem chain {x : Option PureVal} {y : Computation} (h : Transfers x y)
    (a : PureVal → Option PureVal) (b : PureVal → Computation)
    (hb : ∀ w, Transfers (a w) (b w)) :
    Transfers (x.bind a) (fun j => (y j).bind (b · j)) := by
  intro v hv
  obtain ⟨w,hw,ha⟩ := Option.bind_eq_some_iff.mp hv
  obtain ⟨k,hk⟩ := h _ hw
  obtain ⟨l,hl⟩ := hb _ _ ha
  exact ⟨max k l,fun j hj => by dsimp only; rw [hk j (by omega)]; exact hl j (by omega)⟩

def Edits (ds os : Table) :=
  ∀ f d, ds[f]? = some d → ∃ o, os[f]? = some o ∧ d.params = o.params ∧
    (d.body = o.body ∨ ∀ vs i, Transfers (invoke ds i f vs) (fun j => invoke os j f vs))

def BodySim (ds os : Table) (n : Nat) :=
  ∀ ρ js e, Transfers (evalPureExp n ds ρ js e) (fun j => evalPureExp j os ρ js e)

theorem calls (h : Edits ds os) (ih : BodySim ds os n) (f : Nat) (vs : List PureVal) :
    Transfers (invoke ds n f vs) (fun j => invoke os j f vs) := by
  cases hd : ds[f]? with
  | none => simp [Transfers,invoke,evalPureModule,hd]
  | some d =>
    obtain ⟨o,ho,hp,eq|run⟩ := h f d hd
    · simp only [invoke_some hd,invoke_some ho,hp,eq]
      split
      · exact ih _ _ _
      · exact constant _
    · exact run vs n

theorem apply_step (h : Edits ds os) (ih : BodySim ds os n)
    (app : ∀ a vs, Transfers (evalPureApply n ds a vs) (fun j => evalPureApply j os a vs))
    (a : PureVal) (vs : List PureVal) :
    Transfers (evalPureApply (n+1) ds a vs) (fun j => evalPureApply j os a vs) := by
  apply later
  cases a <;> try exact constant none
  case pap f arity cap =>
    simp only [evalPureApply.eq_def (_+1)]
    split
    · exact constant _
    cases hd : ds[f]? with
    | none => simp [Transfers]
    | some d =>
      obtain ⟨o,ho,hp,_⟩ := h f d hd
      simp only [ho,← hp]
      split
      · exact constant _
      next hn =>
        let xs := (cap ++ vs).take arity
        let rest := (cap ++ vs).drop arity
        have len : (d.params.length == xs.length) = true := by
          simp [xs] at *
          omega
        have sat := calls h ih f xs
        simp only [invoke_some hd,invoke_some ho,← hp,len,ite_true] at sat
        have step := chain sat
          (fun v => if rest.isEmpty then some v else evalPureApply n ds v rest)
          (fun v j => if rest.isEmpty then some v else evalPureApply j os v rest)
          (by intro v; split; exact constant _; exact app _ _)
        intro v hv
        obtain ⟨k,hk⟩ := step v (by
          dsimp only [xs,rest]
          split at hv <;> simp_all only [Option.bind_none, Option.bind_some] <;> contradiction)
        refine ⟨k,fun j hj => ?_⟩
        specialize hk j hj
        dsimp only [xs,rest] at hk ⊢
        split <;> simp_all only [Option.bind_none, Option.bind_some]

theorem transfer (h : Edits ds os) (i : Nat) :
    BodySim ds os i ∧
    (∀ ρ r, Transfers (evalPureRhs i ds ρ r) (fun j => evalPureRhs j os ρ r)) ∧
    (∀ a vs, Transfers (evalPureApply i ds a vs) (fun j => evalPureApply j os a vs)) := by
  induction i with
  | zero => simp [BodySim,Transfers,evalPureExp,evalPureRhs,evalPureApply]
  | succ i ih =>
    obtain ⟨body,rhs,app⟩ := ih
    have directSim (ρ : PureEnv) (f : Nat) (args : List AnfAtom) :
        Transfers (evalPureRhs (i+1) ds ρ (.directCall f args))
          (fun j => evalPureRhs (j+1) os ρ (.directCall f args)) := by
      simp only [direct]
      cases evalPureAtoms ρ args with
      | none => exact constant _
      | some vs => exact calls h body f vs
    refine ⟨?_,?_,apply_step h body app⟩
    · intro ρ js e
      apply later
      cases e
      case tailCall => simp only [tail]; exact directSim _ _ _
      case letVal x r b =>
        have step := chain (rhs ρ r) (fun w => evalPureExp i ds (ρ.bind x w) js b)
          (fun w j => evalPureExp j os (ρ.bind x w) js b) (fun _ => body _ _ _)
        simp only [evalPureExp.eq_def (_+1)]
        intro v hv
        obtain ⟨k,hk⟩ := step v (by cases he : evalPureRhs i ds ρ r <;> rw [he] at hv <;> exact hv)
        refine ⟨k,fun j hj => ?_⟩
        specialize hk j hj
        dsimp only at hk ⊢
        cases he : evalPureRhs j os ρ r <;> rw [he] at hk <;> exact hk
      all_goals
        simp only [evalPureExp.eq_def (_+1)]
        repeat' first | exact body _ _ _ | exact constant _ | split
    · intro ρ r
      apply later
      cases r
      case directCall => exact directSim _ _ _
      case applyN =>
        simp only [evalPureRhs.eq_def (_+1)]
        split
        · exact app _ _
        · exact constant _
      all_goals simp only [evalPureRhs.eq_def (_+1)]; exact constant _

theorem stable {x : Computation} (h : ∀ i, Transfers (x i) x) :
    ∃ v, Settles x v := by
  by_cases pos : ∃ k v, x k = some v
  · obtain ⟨k,v,hv⟩ := pos
    exact ⟨some v,h k v hv⟩
  · exact ⟨none,0,fun j _ => by cases hj : x j; rfl; exact False.elim (pos ⟨_,_,hj⟩)⟩

theorem Settles.unique {x : Computation} {v w : Option PureVal}
    (a : Settles x v) (b : Settles x w) : v = w := by
  obtain ⟨k,hk⟩ := a
  obtain ⟨l,hl⟩ := b
  exact (hk (max k l) (by omega)).symm.trans (hl _ (by omega))

theorem selfEdits (ds : Table) : Edits ds ds := fun _ d hd => ⟨d,hd,rfl,.inl rfl⟩

noncomputable section
def run (ds : Table) (ρ : PureEnv) (js : List PureJp) (e : AnfExp) :=
  Classical.choose (stable (x := fun j => evalPureExp j ds ρ js e)
    (fun i => (transfer (selfEdits ds) i).1 ρ js e))

theorem run_spec (ds : Table) (ρ : PureEnv) (js : List PureJp) (e : AnfExp) :
    Settles (fun j => evalPureExp j ds ρ js e) (run ds ρ js e) :=
  Classical.choose_spec (stable (x := fun j => evalPureExp j ds ρ js e)
    (fun i => (transfer (selfEdits ds) i).1 ρ js e))

def call (ds : Table) (f : Nat) (args : List PureVal) :=
  Classical.choose (stable (x := fun j => invoke ds j f args)
    (fun i => calls (selfEdits ds) (transfer (selfEdits ds) i).1 f args))

theorem call_spec (ds : Table) (f : Nat) (args : List PureVal) :
    Settles (fun j => invoke ds j f args) (call ds f args) :=
  Classical.choose_spec (stable (x := fun j => invoke ds j f args)
    (fun i => calls (selfEdits ds) (transfer (selfEdits ds) i).1 f args))

theorem call_ok (ds : Table) (f : Nat) (args : List PureVal) (v : PureVal) :
    call ds f args = some v ↔ ∃ j, invoke ds j f args = some v := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := call_spec ds f args
    exact ⟨k,(hk k (Nat.le_refl _)).trans h⟩
  · rintro ⟨i,hi⟩
    exact (call_spec ds f args).unique (calls (selfEdits ds) (transfer (selfEdits ds) i).1 f args v hi)

theorem unfolding_call {f : Nat} {d : AnfFunDecl} (hd : ds[f]? = some d)
    (args : List PureVal) :
    call ds f args = if d.params.length == args.length then
      run ds (PureEnv.bindMany [] (d.params.map Prod.fst) args) [] d.body else none := by
  apply (call_spec ds f args).unique
  simp only [invoke_some hd]
  split
  · exact run_spec ..
  exact ⟨0,fun _ _ => rfl⟩

theorem step {ρ : PureEnv} {js : List PureJp} {e : AnfExp} {v : Option PureVal}
    (h : Settles (fun j => evalPureExp (j+1) ds ρ js e) v) : run ds ρ js e = v := by
  apply (run_spec ..).unique
  obtain ⟨k,hk⟩ := h
  refine ⟨k+1,?_⟩
  rintro (_|j) hj
  · omega
  exact hk j (by omega)

theorem ret (ds : Table) (ρ : PureEnv) (js : List PureJp) (a : AnfAtom) :
    run ds ρ js (.ret a) = evalPureAtom ρ a := step ⟨0,fun _ _ => rfl⟩

theorem branch (ds : Table) (ρ : PureEnv) (js : List PureJp) (a : AnfAtom) (t b : AnfExp) :
    run ds ρ js (.ifScalar a t b) =
      match evalPureAtom ρ a with
      | some (.scalar c) => run ds ρ js (if c != 0 then t else b)
      | _ => none := by
  apply step
  simp only [evalPureExp.eq_def (_+1)]
  cases evalPureAtom ρ a with
  | none => exact ⟨0,fun _ _ => rfl⟩
  | some v => cases v <;> first | exact run_spec .. | exact ⟨0,fun _ _ => rfl⟩

theorem let_step (ds : Table) (ρ : PureEnv) (js : List PureJp) (x : Nat) (r : AnfRhs)
    (e : AnfExp) (v : Option PureVal) (h : Settles (fun j => evalPureRhs j ds ρ r) v) :
    run ds ρ js (.letVal x r e) = v.bind (fun y => run ds (ρ.bind x y) js e) := by
  apply step
  obtain ⟨k,hk⟩ := h
  simp only [evalPureExp.eq_def (_+1)]
  dsimp only at hk
  cases v with
  | none => exact ⟨k, fun j hj => by dsimp only; rw [hk j hj]; rfl⟩
  | some v =>
    obtain ⟨l,hl⟩ := run_spec ds (ρ.bind x v) js e
    exact ⟨max k l, fun j hj => by dsimp only; rw [hk j (by omega)]; exact hl j (by omega)⟩

theorem let_prim (ds : Table) (ρ : PureEnv) (js : List PureJp) (x : Nat) (op : AnfPrimOp)
    (a b : AnfAtom) (e : AnfExp) :
    run ds ρ js (.letVal x (.prim op a b) e) =
      (match evalPureAtom ρ a, evalPureAtom ρ b with
        | some (.scalar u), some (.scalar v) => some (PureVal.scalar (evalAnfPrim op u v))
        | _,_ => none).bind (fun y => run ds (ρ.bind x y) js e) := by
  apply let_step
  exact ⟨1, fun j hj => by cases j; omega; rfl⟩

theorem let_box (ds : Table) (ρ : PureEnv) (js : List PureJp) (x : Nat) (t : UInt16)
    (as : List AnfAtom) (e : AnfExp) :
    run ds ρ js (.letVal x (.ctorBox t as) e) =
      ((evalPureAtoms ρ as).map (PureVal.ctor t)).bind (fun y => run ds (ρ.bind x y) js e) := by
  apply let_step
  exact ⟨1, fun j hj => by cases j; omega; rfl⟩

theorem let_call (ds : Table) (ρ : PureEnv) (js : List PureJp) (x f : Nat)
    (as : List AnfAtom) (e : AnfExp) :
    run ds ρ js (.letVal x (.directCall f as) e) =
      ((evalPureAtoms ρ as).bind (call ds f)).bind (fun y => run ds (ρ.bind x y) js e) := by
  apply let_step
  cases h : evalPureAtoms ρ as with
  | none =>
    exact ⟨1, fun j hj => by cases j; omega; dsimp only; rw [direct,h]; rfl⟩
  | some vs =>
    obtain ⟨k,hk⟩ := call_spec ds f vs
    refine ⟨k+1,?_⟩
    rintro (_|j) hj
    · omega
    dsimp only
    rw [direct,h]
    exact hk j (by omega)

theorem tail_call (ds : Table) (ρ : PureEnv) (js : List PureJp) (f : Nat) (as : List AnfAtom) :
    run ds ρ js (.tailCall f as) = (evalPureAtoms ρ as).bind (call ds f) := by
  apply step
  simp only [tail,direct]
  cases evalPureAtoms ρ as
  · exact ⟨0,fun _ _ => rfl⟩
  exact call_spec ..

theorem case_of (ds : Table) (ρ : PureEnv) (js : List PureJp) (x : Nat) (as : List AnfAlt) :
    run ds ρ js (.cases x as none) =
      (ρ.lookup? x).bind fun v =>
        (findMatchingPureAlt v as).bind fun (ps,vs,e) => run ds (ρ.bindMany ps vs) js e := by
  apply step
  simp only [evalPureExp.eq_def (_+1)]
  cases ρ.lookup? x with
  | none => exact ⟨0,fun _ _ => rfl⟩
  | some v =>
    simp only [Option.bind_some]
    cases findMatchingPureAlt v as with
    | none => exact ⟨0,fun _ _ => rfl⟩
    | some triple => rcases triple with ⟨_,_,_⟩; exact run_spec ..

end
/-- Exact pattern matching on the pre-RC subset used by the list helpers. -/
def fits : AnfExp → AnfExp → Bool
  | .ret x, .ret y => decide (x = y)
  | .tailCall f xs, .tailCall g ys => decide (f = g ∧ xs = ys)
  | .letVal x r e, .letVal y s b => decide (x = y ∧ r = s) && fits e b
  | .ifScalar a e t, .ifScalar b u v => decide (a = b) && fits e u && fits t v
  | .cases x [.mk 0 true [] a, .mk 1 false ps b] none,
    .cases y [.mk 0 true [] u, .mk 1 false qs v] none =>
      decide (x = y ∧ ps = qs) && fits a u && fits b v
  | _, _ => false

theorem fits_eq {a b : AnfExp} (h : fits a b = true) : a = b := by
  induction a,b using fits.induct <;> simp only [fits, Bool.and_eq_true,decide_eq_true_eq] at h
  all_goals first | contradiction | grind

def Has (ds : Table) (f : Nat) (ps : List Nat) (e : AnfExp) :=
  ∃ d, ds[f]? = some d ∧ d.params.map Prod.fst = ps ∧ d.body = e

def has (ds : Table) (f : Nat) (ps : List Nat) (e : AnfExp) : Bool :=
  match ds[f]? with
  | some d => d.layout.isEmpty && d.params.map Prod.fst == ps && fits d.body e
  | none => false

theorem has_ok {f : Nat} {ps : List Nat} {e : AnfExp}
    (h : has ds f ps e = true) : Has ds f ps e := by
  unfold has at h
  split at h <;> try contradiction
  simp only [Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨_,by assumption,h.1.2,fits_eq h.2⟩

theorem Has.eqn {f : Nat} {ps : List Nat} {e : AnfExp}
    (h : Has ds f ps e) (vs : List PureVal) :
    call ds f vs = if ps.length == vs.length then run ds (PureEnv.bindMany [] ps vs) [] e else none := by
  obtain ⟨d,hd,rfl,rfl⟩ := h
  simp only [unfolding_call hd,List.length_map]

theorem Has.keep {f g : Nat} {ps : List Nat} {e : AnfExp}
    (h : Has ds f ps e) (ne : g ≠ f) (o : AnfFunDecl) : Has (ds.set g o) f ps e := by
  obtain ⟨d,hd,rfl,rfl⟩ := h
  exact ⟨d,by simp [List.getElem?_set,ne,hd],rfl,rfl⟩

def replace (d : AnfFunDecl) (e : AnfExp) (fresh : Nat) : AnfFunDecl :=
  { d with body := e, nextFreshId := max fresh d.nextFreshId }

abbrev Change (ds : Table) (f : Nat) :=
  {o : AnfFunDecl // ∃ d, ds[f]? = some d ∧ d.params = o.params ∧
    ∀ xs, call ds f xs = call (ds.set f o) f xs}

theorem Has.set {f : Nat} {ps : List Nat} {e : AnfExp} (h : Has ds f ps e)
    (o : AnfFunDecl) (hp : o.params.map Prod.fst = ps) :
    Has (ds.set f o) f ps o.body := by
  obtain ⟨d,hd,_⟩ := h
  have lt := (List.getElem?_eq_some_iff.mp hd).choose
  exact ⟨o, by simp [List.getElem?_set,lt],hp,rfl⟩

theorem edits_of {f : Nat} (away : ∀ i, i ≠ f → ds[i]? = os[i]?)
    {d o : AnfFunDecl} (hd : ds[f]? = some d) (ho : os[f]? = some o)
    (hp : d.params = o.params) (he : ∀ xs, call ds f xs = call os f xs) : Edits ds os := by
  intro i a ha
  by_cases hi : i = f
  · subst i
    rw [hd] at ha
    cases ha
    refine ⟨o,ho,hp,.inr ?_⟩
    intro xs k v hv
    have same := (he xs).symm.trans ((call_ok ds f xs v).mpr ⟨k,hv⟩)
    rw [← same]; exact call_spec os f xs
  exact ⟨a,(away i hi).symm.trans ha,rfl,.inl rfl⟩

theorem transfer_call (h : Edits ds os) (f : Nat) (xs : List PureVal) {v : PureVal}
    (hv : call ds f xs = some v) : call os f xs = some v := by
  obtain ⟨k,hk⟩ := (call_ok ds f xs v).mp hv
  exact (call_spec os f xs).unique (calls h (transfer h k).1 f xs v hk)

def commit (ds : Table) (f : Nat) : Option (Change ds f) → Table
  | none => ds
  | some c => ds.set f c.val

theorem commit_sound (f : Nat) (c : Option (Change ds f)) (g : Nat) (xs : List PureVal) :
    call ds g xs = call (commit ds f c) g xs := by
  cases c with
  | none => rfl
  | some c =>
    obtain ⟨d,hd,hp,he⟩ := c.property
    have lt := (List.getElem?_eq_some_iff.mp hd).choose
    have ho : (ds.set f c.val)[f]? = some c.val := by simp [List.getElem?_set,lt]
    have away : ∀ i, i ≠ f → ds[i]? = (ds.set f c.val)[i]? := by
      intro i hi
      simp [List.getElem?_set,Ne.symm hi,hi]
    have a := @transfer_call _ _ (edits_of away hd ho hp he) g xs
    have b := @transfer_call _ _ (edits_of (fun i hi => (away i hi).symm) ho hd hp.symm
      (fun v => (he v).symm)) g xs
    unfold commit
    cases h : call ds g xs with
    | some v => exact (a h).symm
    | none =>
      cases h' : call (ds.set f c.val) g xs with
      | none => rfl
      | some v => rw [b h'] at h; contradiction

#trjitt_verify_axioms constant
#trjitt_verify_axioms later
#trjitt_verify_axioms chain
#trjitt_verify_axioms calls
#trjitt_verify_axioms apply_step
#trjitt_verify_axioms transfer
#trjitt_verify_axioms stable
#trjitt_verify_axioms Settles.unique
#trjitt_verify_axioms selfEdits
#trjitt_verify_axioms run_spec
#trjitt_verify_axioms call_spec
#trjitt_verify_axioms call_ok
#trjitt_verify_axioms unfolding_call
#trjitt_verify_axioms step
#trjitt_verify_axioms ret
#trjitt_verify_axioms branch
#trjitt_verify_axioms let_step
#trjitt_verify_axioms let_prim
#trjitt_verify_axioms let_box
#trjitt_verify_axioms let_call
#trjitt_verify_axioms tail_call
#trjitt_verify_axioms case_of
#trjitt_verify_axioms fits_eq
#trjitt_verify_axioms has_ok
#trjitt_verify_axioms Has.eqn
#trjitt_verify_axioms Has.keep
#trjitt_verify_axioms Has.set
#trjitt_verify_axioms edits_of
#trjitt_verify_axioms transfer_call
#trjitt_verify_axioms commit_sound

end Sinter.Perceus.Uplift
