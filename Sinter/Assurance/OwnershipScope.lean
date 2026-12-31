/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OwnershipStage

/-! Derive the compiler's ownership contexts from lexical scope. The grammar
carries no liveness assertions, jump environments or capture certificates.
In particular a recursive join may close over an arbitrary number of owners
and may itself contain nested joins and calls. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 900000
namespace Sinter.Assurance.Ownership
open Perceus Perceus.Production Perceus.RcSound

/-- Arms may return any selected field or an immediate. The three
possible insertion strategies are inferred from the scrutinee and targets. -/
inductive Selections : List AnfAlt → Prop where
  | nil : Selections []
  | cons {tag sc xs a as} : (∀ v, atomTouchesVar v a = true → v ∈ xs) →
      Selections as → Selections (.mk tag sc xs (.ret a) :: as)

inductive Program : AnfExp → Prop where
  | ret (a) : Program (.ret a)
  | bind {x r as b rep} : Op r as → Program b → Program (.letVal x r b rep)
  | call {x i as b rep} : Program b → Program (.letVal x (.directCall i as) b rep)
  | tail (i as) : Program (.tailCall i as)
  | branch {a u b} : Program u → Program b → Program (.ifScalar a u b)
  | join {i xs u b} : Program u → Program b → Program (.jp i xs u b)
  | jump (i as) : Program (.jmp i as)
  | project {x y i rep} : Program (.letVal x (.projField y i) (.ret (.var x)) rep)
  | select {x arms} : Selections arms → Program (.cases x arms none)

variable {p : AnfModule} {e b u : AnfExp} {r : AnfRhs} {x i : Nat} {rep : SlotRep}
  {Γ os bs xs cap : Vars} {js L : Labels} {J : JoinEnv}

private theorem remove_live {s : VarBits} (ok : s.Valid) (vs : Vars) :
    (s.remove vs).Valid ∧ ∀ v, v ∉ vs → s.contains v = true → (s.remove vs).contains v = true := by
  induction vs generalizing s with
  | nil => exact ⟨ok,fun _ _ h => h⟩
  | cons w vs ih =>
    obtain ⟨valid,hit⟩ := VarBits.bind_valid ok w false
    obtain ⟨good,mem⟩ := ih valid
    refine ⟨good, fun v hv h => mem v (fun bad => hv (List.mem_cons_of_mem _ bad)) ?_⟩
    rw [hit,ite_eq_right (fun eq => hv (List.mem_cons.mpr (.inl eq.symm)))]
    exact h

private theorem Selections.local_reads {arms} (choices : Selections arms) (v : Nat) :
    altsMentionVar v arms = false := by
  induction choices with
  | nil => rfl
  | @cons tag sc xs a as localUse _ ih =>
    simp only [altsMentionVar,expMentionsVar,ih,Bool.or_false]
    split
    · rfl
    next miss => exact Bool.eq_false_iff.mpr fun read => miss (List.contains_iff_mem.mpr (localUse v read))

private theorem Selections.valid {arms} (choices : Selections arms) :
    (LiveInfo.buildArms arms).free.Valid := by
  induction choices with
  | nil => exact VarBits.empty_valid
  | @cons tag sc xs a as _ _ ih =>
    exact (VarBits.union_valid (remove_live (Flow.ret a).live.1 xs).1 ih).1

private theorem Selections.branches {arms} (choices : Selections arms) :
    Branches p.funcs bs L J os x arms := by
  induction choices with
  | nil => exact .nil
  | @cons tag sc xs a as localUse _ ih =>
    refine .cons ?_ ih
    cases h : resetHere J os x sc xs (.ret a) with
    | true =>
      cases sc
      · refine .release h (fun _ => rfl) (.ret ?_)
        intro v hv
        exact .inl (List.mem_append_left _ (List.mem_filter.mpr
          ⟨localUse v hv,Bool.or_eq_true_iff.mpr (.inr ((Flow.ret a).live.2 v hv))⟩))
      · simp [resetHere] at h
    | false =>
      apply Arm.loan h
      cases a with
      | scalar => exact .body (.ret (by simp [atomTouchesVar]))
      | var v =>
        by_cases owner : v ∈ retained os x sc xs (.ret (.var v)) ++ baseOwners os x
        · refine .body (.ret ?_)
          intro i hi
          have eq : i = v := beq_iff_eq.mp hi
          subst i
          exact .inl owner
        exact .field (localUse v (by simp [atomTouchesVar])) owner

private def Live (e : AnfExp) :=
  (LiveInfo.build e).free.Valid ∧ ∀ v, expMentionsVar v e = true →
    (LiveInfo.build e).free.contains v = true

private theorem bind_live (next : Live b)
    (read : ∀ {s : VarBits}, s.Valid → (LiveInfo.rhsVars s r).Valid ∧
      ∀ i, (LiveInfo.rhsVars s r).contains i = (rhsTouchesVar i r || s.contains i)) :
    Live (.letVal x r b rep) := by
  obtain ⟨v,h⟩ := VarBits.bind_valid next.1 x false
  obtain ⟨ok,t⟩ := read v
  refine ⟨ok,fun i use => ?_⟩
  rw [expMentionsVar,Bool.or_eq_true] at use
  simp only [LiveInfo.build,VarBits.erase,t,h,Bool.or_eq_true]
  apply use.imp_right
  split <;> simp_all [Live]

private theorem Program.live (src : Program e) : Live e := by
  induction src with
  | ret a => exact (Flow.ret a).live
  | @project x y i _ => exact bind_live (Flow.ret (.var x)).live (Op.move (.var y)).live
  | @select x arms choices =>
    obtain ⟨ok,_⟩ := VarBits.union_valid choices.valid VarBits.empty_valid
    obtain ⟨good,hit⟩ := VarBits.bind_valid ok x true
    refine ⟨good,fun v use => ?_⟩
    simp [expMentionsVar,choices.local_reads] at use
    subst v
    simp only [LiveInfo.build,VarBits.insert,hit,ite_true]
  | bind op _ ih => exact bind_live ih op.live
  | @call x i as b rep _ ih => exact bind_live ih (Op.ctor 0 as).live
  | tail _ as | jump _ as =>
    obtain ⟨ok,hit⟩ := (Op.ctor 0 as).live VarBits.empty_valid
    exact ⟨ok,fun v hv => (hit v).trans (Bool.or_eq_true_iff.mpr (.inl hv))⟩
  | @branch a u b _ _ lu lb =>
    obtain ⟨ok,hit⟩ := VarBits.union_valid lu.1 lb.1
    obtain ⟨good,get⟩ := (Op.move a).live ok
    refine ⟨good,fun v hv => (get v).trans (Bool.or_eq_true_iff.mpr ?_)⟩
    simp only [expMentionsVar,Bool.or_eq_true] at hv
    rcases hv with (h | h) | h
    · exact .inl h
    · exact .inr (hit v (.inl (lu.2 v h)))
    · exact .inr (hit v (.inr (lb.2 v h)))
  | @join i xs u b _ _ lu lb =>
    obtain ⟨ok,mem⟩ := remove_live lu.1 xs
    obtain ⟨good,hit⟩ := VarBits.union_valid ok lb.1
    refine ⟨good,fun v hv => hit v ?_⟩
    rw [expMentionsVar,Bool.or_eq_true] at hv
    rcases hv with h | h
    · split at h <;> try contradiction
      next miss => exact .inl (mem v (by simpa using miss) (lu.2 v h))
    · exact .inr (lb.2 v h)

private theorem Program.scope (src : Program e) (ok : Syntax.body p Γ js e = true)
    (v : Nat) (use : expMentionsVar v e = true) : v ∈ Γ := by
  induction src generalizing Γ js with
  | ret => exact atom_scope ok use
  | project =>
    simp only [Syntax.body,Syntax.rhs,Bool.and_eq_true] at ok
    simp only [expMentionsVar,rhsTouchesVar,atomTouchesVar,Bool.or_eq_true,beq_iff_eq] at use
    rcases use with eq | h
    · subst v
      exact List.contains_iff_mem.mp ok.1
    split at h <;> simp_all
  | select choices =>
    simp [expMentionsVar,choices.local_reads] at use
    subst v
    exact List.contains_iff_mem.mp ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
  | tail | jump =>
    rw [Syntax.body,Bool.and_eq_true] at ok
    exact atoms_scope ok.2 use
  | bind op _ ih =>
    rw [Syntax.body,Bool.and_eq_true] at ok
    rw [expMentionsVar,Bool.or_eq_true] at use
    rcases use with h | h
    · exact rhs_scope op ok.1 h
    split at h <;> try contradiction
    exact (List.mem_cons.mp (ih ok.2 h)).resolve_left (by intro eq; subst v; simp_all)
  | call _ ih =>
    simp only [Syntax.body,Syntax.rhs,Bool.and_eq_true] at ok
    rw [expMentionsVar,Bool.or_eq_true] at use
    rcases use with h | h
    · exact atoms_scope ok.1.2 h
    split at h <;> try contradiction
    exact (List.mem_cons.mp (ih ok.2 h)).resolve_left (by intro eq; subst v; simp_all)
  | branch _ _ il ir =>
    simp only [Syntax.body,Bool.and_eq_true] at ok
    simp only [expMentionsVar,Bool.or_eq_true] at use
    exact use.elim (Or.rec (atom_scope ok.1.1) (il ok.1.2)) (ir ok.2)
  | join _ _ il ir =>
    simp only [Syntax.body,Bool.and_eq_true] at ok
    rw [expMentionsVar,Bool.or_eq_true] at use
    rcases use with h | h
    · split at h <;> try contradiction
      next miss => exact (List.mem_append.mp (il ok.1.2 h)).resolve_left (by simpa using miss)
    · exact ir ok.2 h

/-- A single-entry join may disappear from the active capture list while
its body runs. Resolve only labels that are actually targeted in this body. -/
private structure Active (js L : Labels) (J : JoinEnv) (os : Vars) (e : AnfExp) : Prop where
  valid : J.captured.Valid
  names : ∀ j ∈ J.targets.map Prod.fst, (js.lookup j).isSome
  pin : ∀ v, J.captured.contains v = true → v ∈ os
  target : ∀ j, jumpsTo j e = true → (js.lookup j).isSome →
    L.lookup j = js.lookup j ∧ ∃ vs, J.targets.find? (fun t => t.1 == j) = some (j,vs) ∧
      ∀ v ∈ vs, J.captured.contains v = true

private theorem Active.child (h : Active js L J os e)
    (sub : ∀ j, jumpsTo j b = true → jumpsTo j e = true) : Active js L J os b :=
  ⟨h.valid,h.names,h.pin,fun j hit => h.target j (sub j hit)⟩

private theorem Active.move (h : Active js L J os e) {ys : Vars}
    (save : ∀ v, J.captured.contains v = true → v ∈ ys) : Active js L J ys e :=
  ⟨h.valid,h.names,save,h.target⟩

private theorem Active.bind (h : Active js L J os (.letVal x r b rep)) :
    Active js L J (x :: os.filter (keep J x b)) b := by
  refine (h.child (b := b) (fun _ e => e)).move ?_
  intro v hv
  by_cases eq : v = x
  · exact List.mem_cons.mpr (.inl eq)
  exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h.pin v hv,by simp [keep,liveWithJps,hv,eq]⟩)

private theorem Active.push (h : Active js L J os (.jp i xs u b))
    (sub : ∀ j, jumpsTo j e = true → jumpsTo j u = true ∨ jumpsTo j b = true)
    (own : ∀ v ∈ cap, v ∈ os) :
    Active ((i,xs.length)::js) ((i,xs.length)::L) (J.push i cap) os e := by
  obtain ⟨valid,mem⟩ := additions h.valid cap
  refine ⟨valid,?_,fun v hv => ((mem v).mp hv).elim (own v) (h.pin v),?_⟩
  · intro j hj
    change j ∈ i :: J.targets.map Prod.fst at hj
    by_cases eq : j = i
    · simp [List.lookup,eq]
    simpa only [List.lookup,beq_eq_false_iff_ne.mpr eq] using h.names j ((List.mem_cons.mp hj).resolve_left eq)
  · intro j hit someJ
    by_cases eq : j = i
    · subst j
      exact ⟨by simp [List.lookup],cap,by simp [JoinEnv.push],
        fun v hv => (mem v).mpr (.inl hv)⟩
    have outer : jumpsTo j (.jp i xs u b) = true := by
      rw [jumpsTo,Bool.and_eq_true,Bool.or_eq_true]
      exact ⟨bne_iff_ne.mpr (Ne.symm eq),sub _ hit⟩
    obtain ⟨lookup,vs,find,live⟩ := h.target j outer (by simpa only [List.lookup,beq_eq_false_iff_ne.mpr eq] using someJ)
    refine ⟨by simp only [List.lookup,beq_eq_false_iff_ne.mpr eq,lookup],vs,?_,fun v hv => (mem v).mpr (.inr (live v hv))⟩
    simp [JoinEnv.push,Ne.symm eq,find]

private theorem Active.inside (h : Active js L J os (.jp i xs u b)) :
    let vs := captures J os xs u
    Active ((i,xs.length)::js) (bodyLabels L i xs vs u)
      (Production.inside J i vs u) (xs ++ vs) u := by
  intro vs
  have sub (v) (hv : v ∈ vs) := (List.mem_filter.mp hv).1
  have save (v) (hv : J.captured.contains v = true) : v ∈ xs ++ vs := by
    by_cases hx : v ∈ xs
    · exact List.mem_append_left _ hx
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨h.pin v hv,by simp [liveWithJps,hv,hx]⟩)
  unfold bodyLabels Production.inside
  split
  · have pushed := h.push (e := u) (fun _ a => .inl a) sub
    apply pushed.move
    intro v hv
    rcases ((additions h.valid vs).2 v).mp hv with mem | mem
    · exact List.mem_append_right _ mem
    · exact save v mem
  next no =>
    refine ⟨h.valid,?_,save,?_⟩
    · intro j hj
      by_cases eq : j = i
      · simp [List.lookup,eq]
      simpa only [List.lookup,beq_eq_false_iff_ne.mpr eq] using h.names j hj
    · intro j hit has
      have eq : j ≠ i := by rintro rfl; simp [hit] at no
      have outer : jumpsTo j (.jp i xs u b) = true := by simp [jumpsTo,Ne.symm eq,hit]
      simp only [List.lookup,beq_eq_false_iff_ne.mpr eq] at has ⊢
      exact h.target j outer has

private theorem bind_reads (src : Program b) (read : Reads os bs (.letVal x r b rep)) :
    Reads (x :: os.filter (keep J x b)) bs b := by
  intro v hv
  by_cases eq : v = x
  · exact .inl (List.mem_cons.mpr (.inl eq))
  have mem := read v (by simp [expMentionsVar,Ne.symm eq,hv])
  exact mem.imp_left fun ho => List.mem_cons_of_mem _
    (List.mem_filter.mpr ⟨ho,by simp [keep,liveWithJps,src.live.2 _ hv,eq]⟩)

private theorem callee {as : List AnfAtom} (arity : Syntax.arity p i as.length = true) :
    ∃ d, p.funcs[i]? = some d ∧ d.params.length = as.length := by
  unfold Syntax.arity at arity
  cases h : p.funcs[i]? with
  | none => rw [h] at arity; contradiction
  | some d => exact ⟨d,rfl,by simp [h] at arity; exact arity⟩

private theorem Program.control (src : Program e)
    (single : ∀ d ∈ p.funcs, d.signature.returns = none)
    (ok : Syntax.body p Γ js e = true) (read : Reads os bs e) (active : Active js L J os e) :
    Control p.funcs bs L J os e := by
  induction src generalizing Γ js os L J with
  | ret => exact .ret read
  | @project x y i _ =>
    refine .project (read y (by simp [expMentionsVar,rhsTouchesVar])) ?_
    by_cases owner : x ∈ projectedOwners J os x y (.ret (.var x))
    · refine .body (.ret ?_)
      intro v hv
      have eq : v = x := beq_iff_eq.mp hv
      subst v
      exact .inl owner
    · have loan : y ∉ os := by
        intro mem
        have live := (Flow.ret (.var x)).live.2 x (by simp [expMentionsVar,atomTouchesVar])
        exact owner (by simp [projectedOwners,takeField,liveWithJps,mem,live])
      exact .field (by simp [loan]) owner
  | @select x _ choices =>
    exact .cases (read x (by simp [expMentionsVar])) choices.branches (by simp)
  | bind op next ih =>
    rw [Syntax.body,Bool.and_eq_true] at ok
    exact .bind op (fun i hi => read i (by simp [expMentionsVar,hi]))
      (ih ok.2 (bind_reads next read) active.bind)
  | @call x i as b rep next ih =>
    simp only [Syntax.body,Syntax.rhs,Bool.and_eq_true] at ok
    obtain ⟨d,hd,len⟩ := callee (as := as) ok.1.1
    exact .call hd len (single d (List.mem_of_getElem? hd))
      (fun v hv => read v (by simp [expMentionsVar,rhsTouchesVar,hv]))
      (ih ok.2 (bind_reads next read) active.bind)
  | tail i as =>
    rw [Syntax.body,Bool.and_eq_true] at ok
    obtain ⟨d,hd,len⟩ := callee (as := as) ok.1
    exact .tail hd len read
  | branch _ _ il ir =>
    simp only [Syntax.body,Bool.and_eq_true] at ok
    refine .branch (fun v hv => read v (by simp [expMentionsVar,hv])) ?_ ?_
    · exact il ok.1.2 (fun v hv => read v (by simp [expMentionsVar,hv]))
        (active.child (fun j h => by simp [jumpsTo,h]))
    · exact ir ok.2 (fun v hv => read v (by simp [expMentionsVar,hv]))
        (active.child (fun j h => by simp [jumpsTo,h]))
  | jump j as =>
    rw [Syntax.body,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨eq,vs,hit,mem⟩ := active.target j (by simp [jumpsTo]) (by rw [ok.1]; rfl)
    exact .jmp hit (eq.trans ok.1) (fun v hv => active.pin v (mem v hv)) read
  | @join j ys a b left _ il ir =>
    simp only [Syntax.body,Bool.and_eq_true,Bool.not_true,Bool.false_or] at ok
    refine .jp ?_ (il ok.1.2 ?_ active.inside) (ir ok.2 ?_ ?_)
    · intro mem
      have has := active.names j mem
      have miss := ok.1.1.1
      cases eq : js.lookup j <;> rw [eq] at has miss <;> contradiction
    · intro v hv
      by_cases bound : v ∈ ys
      · exact .inl (List.mem_append_left _ bound)
      have mem := read v (by simp [expMentionsVar,bound,hv])
      exact mem.imp_left fun h => List.mem_append_right _ (List.mem_filter.mpr
        ⟨h,by simp [liveWithJps,left.live.2 _ hv,bound]⟩)
    · exact fun v hv => read v (by simp [expMentionsVar,hv])
    · exact active.push (fun _ h => .inr h) (fun _ h => (List.mem_filter.mp h).1)

/-- No live sets, target terms or executions are inputs. Scope supplies
all reads, jump arities and call destinations. -/
theorem Program.structured {d : AnfFunDecl} (src : Program d.body)
    (single : ∀ w ∈ p.funcs, w.signature.returns = none)
    (ok : Syntax.body p (d.params.map Prod.fst) [] d.body = true) :
    Structured p.funcs d := by
  apply src.control single ok (fun i hi => (formalNames _ _).mp (src.scope ok i hi))
  exact ⟨VarBits.empty_valid,by simp,by simp [VarBits.contains_empty],by simp⟩

/-- Mix arbitrary recursive programs with the existing projection, case,
reuse and loan rules, declaration by declaration in a single table. -/
def Covered (D : Decls) (d : AnfFunDecl) :=
  Program d.body ∨ Structured D d ∨ Supported D d

theorem insert {xs : List PureVal} {v : PureVal} {k : Nat}
    (scope : PureScope p) (single : ∀ w ∈ p.funcs, w.signature.returns = none)
    (src : ∀ d ∈ p.funcs, Covered p.funcs d) (run : evalPureModule k p xs = some v) :
    ∃ r h, Owned (perceusCompileModule p) xs v r h := by
  apply owned_of_sound
  refine table_sound ?_ run
  intro d hd
  obtain ⟨clean,ok⟩ := scope.2 d hd
  rcases src d hd with prog | ctrl | other
  · exact (prog.structured single ok).check clean
  · exact ctrl.check clean
  · exact other.check

theorem insert_scalar {xs : List PureVal} {v : PureVal} {k : Nat}
    (wf : PureWf p) (src : ∀ d ∈ p.funcs, Covered p.funcs d)
    (run : evalPureModule k p xs = some v) :
    ∃ r h, Owned (perceusCompileModule p) xs v r h := by
  exact insert wf.1 wf.2.single src run

end Sinter.Assurance.Ownership
