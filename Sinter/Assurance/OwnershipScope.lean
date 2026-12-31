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

/-- Paths to a constructor of the credited size. Ordinary bindings can
intervene, including recursive calls. Branches may disagree about whether
they allocate. The losing branch releases its ticket immediately. -/
inductive Rebuild (w : Nat) : AnfExp → (Nat → AnfExp) → Bool → Prop where
  | cancel {b} : (∀ t, (tryInsertReuse t w b).2 = false) →
      Rebuild w b (fun t => .dropReuse t b) false
  | spend {x tag as b rep} : sameSlabClass w as.length = true →
      Rebuild w (.letVal x (.ctorBox tag as) b rep) (fun t => .letVal x (.reuseCtor t tag as) b rep) true
  | bind {x r as b rep u} : Op r as →
      (∀ tag args, r = .ctorBox tag args → sameSlabClass w args.length = false) →
      Rebuild w b u true → Rebuild w (.letVal x r b rep) (fun t => .letVal x r (u t) rep) true
  | call {x i as b rep u} : Rebuild w b u true →
      Rebuild w (.letVal x (.directCall i as) b rep) (fun t => .letVal x (.directCall i as) (u t) rep) true
  | branch {a l r u v i j} : Rebuild w l u i → Rebuild w r v j → (i || j) = true →
      Rebuild w (.ifScalar a l r) (fun t => .ifScalar a (u t) (v t)) true

theorem Rebuild.rewrite {w b u hit} (path : Rebuild w b u hit) (t : Nat) :
    (tryInsertReuse t w b).2 = hit ∧
    (if hit then (tryInsertReuse t w b).1 else .dropReuse t b) = u t := by
  induction path with
  | cancel no => exact ⟨no t,rfl⟩
  | spend fit => simp [tryInsertReuse,fit]
  | call _ ih => simp [tryInsertReuse,ih.1,show (tryInsertReuse _ _ _).1 = _ from ih.2]
  | bind op skip _ ih =>
    simp only [↓reduceIte] at ih
    cases op
    case ctor => simp [tryInsertReuse,skip _ _ rfl,ih.1,ih.2]
    all_goals simp [tryInsertReuse,ih.1,ih.2]
  | @branch a l r u v i j _ _ yes il ir =>
    cases i <;> cases j <;> simp_all [tryInsertReuse]

inductive Shell (x : AnfVar) (xs : Vars) : AnfExp → Prop where
  | empty {b} : xs = [] → Shell x xs b
  | keep {b} : expMentionsVar x b = true → Shell x xs b
  | release {b} : (∀ t, (tryInsertReuse t xs.length b).2 = false) → Shell x xs b
  | rebuild {b u} : Rebuild xs.length b u true → Shell x xs b

/-- `own` identifies names known not to be borrowed parameters.
The grammar does not ask which names are still live. In particular
join parameters, local bindings and matched fields can all be split. -/
inductive Pattern (own : AnfVar → Prop) : AnfExp → Prop where
  | ret (a) : Pattern own (.ret a)
  | bind {x r as b rep} : Op r as → Pattern own b → Pattern own (.letVal x r b rep)
  | call {x i as b rep} : Pattern own b → Pattern own (.letVal x (.directCall i as) b rep)
  | tail (i as) : Pattern own (.tailCall i as)
  | branch {a u b} : Pattern own u → Pattern own b → Pattern own (.ifScalar a u b)
  | join {i xs u b} : Pattern own u → Pattern own b → Pattern own (.jp i xs u b)
  | jump (i as) : Pattern own (.jmp i as)
  | project {x y i rep} : Pattern own (.letVal x (.projField y i) (.ret (.var x)) rep)
  | select {x arms} : Selections arms → Pattern own (.cases x arms none)
  | proj {x y i b rep} : own y → Pattern own b →
      Pattern own (.letVal x (.projField y i) b rep)
  | cases {x as d} :
      (∀ t sc xs b, AnfAlt.mk t sc xs b ∈ as →
        (∀ v ∈ xs, expMentionsVar v b = true → own x ∧ sc = false) ∧ Shell x xs b) →
      (∀ t sc xs b, AnfAlt.mk t sc xs b ∈ as → Pattern own b) →
      (∀ b, d = some b → Pattern own b) → Pattern own (.cases x as d)

/-- Programs that work for every parameter mode. -/
abbrev Program := Pattern (fun _ => False)

variable {p : AnfModule} {e b u : AnfExp} {r : AnfRhs} {x i : Nat} {rep : SlotRep}
  {own : AnfVar → Prop} {Γ os bs xs cap : Vars} {js L : Labels} {J : JoinEnv}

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

/-- A rewrite can introduce the fresh ticket. Only preservation of
source reads is needed, even across a branch that cancels the ticket. -/
private def Covers (b u : AnfExp) :=
  (LiveInfo.build u).free.Valid ∧ ∀ v, expMentionsVar v b = true →
    (LiveInfo.build u).free.contains v = true

private abbrev Live (e : AnfExp) := Covers e e

private theorem bind_live (next : Covers b u)
    (read : ∀ {s : VarBits}, s.Valid → (LiveInfo.rhsVars s r).Valid ∧
      ∀ i, (LiveInfo.rhsVars s r).contains i = (rhsTouchesVar i r || s.contains i)) :
    Covers (.letVal x r b rep) (.letVal x r u rep) := by
  obtain ⟨v,h⟩ := VarBits.bind_valid next.1 x false
  obtain ⟨ok,t⟩ := read v
  refine ⟨ok,fun i use => ?_⟩
  rw [expMentionsVar,Bool.or_eq_true] at use
  simp only [LiveInfo.build,VarBits.erase,t,h,Bool.or_eq_true]
  apply use.imp_right
  split <;> simp_all [Covers]

private theorem arms_live {as : List AnfAlt}
    (ih : ∀ t sc xs b, AnfAlt.mk t sc xs b ∈ as → Live b) :
    (LiveInfo.buildArms as).free.Valid ∧ ∀ v, altsMentionVar v as = true →
      (LiveInfo.buildArms as).free.contains v = true := by
  induction as with
  | nil => exact ⟨VarBits.empty_valid,by simp [altsMentionVar]⟩
  | cons a as tail =>
    obtain ⟨t,sc,xs,b⟩ := a
    obtain ⟨good,hit⟩ := ih t sc xs b (by simp)
    obtain ⟨ok,add⟩ := remove_live good xs
    obtain ⟨valid,mem⟩ := tail (fun _ _ _ _ h => ih _ _ _ _ (List.mem_cons_of_mem _ h))
    obtain ⟨vld,get⟩ := VarBits.union_valid ok valid
    refine ⟨vld,fun v hv => get v ?_⟩
    rw [altsMentionVar,Bool.or_eq_true] at hv
    rcases hv with h | h
    · split at h <;> try contradiction
      next miss => exact .inl (add v (by simpa using miss) (hit v h))
    · exact .inr (mem v h)

private theorem cases_reads {as : List AnfAlt} {d : Option AnfExp} {v : Nat} :
    expMentionsVar v (.cases x as d) = true ↔
      (v = x ∨ altsMentionVar v as = true) ∨ ∃ b, d = some b ∧ expMentionsVar v b = true := by
  cases d <;> simp [expMentionsVar]

private theorem cases_scope {as : List AnfAlt} {d : Option AnfExp}
    (ok : Syntax.body p Γ js (.cases x as d) = true) :
    (x ∈ Γ ∧ Syntax.arms p Γ js as = true) ∧ ∀ b, d = some b → Syntax.body p Γ js b = true := by
  cases d <;> simp [Syntax.body] at ok ⊢ <;> exact ok

private theorem Pattern.live (src : Pattern own e) : Live e := by
  induction src with
  | ret a => exact (Flow.ret a).live
  | @proj x y i _ _ _ _ ih => exact bind_live ih (Op.move (.var y)).live
  | @cases x as d _ _ _ ia id =>
    obtain ⟨ok,hit⟩ := arms_live ia
    let fallback := match d with | some b => LiveInfo.build b | none => {}
    have valid : fallback.free.Valid := by
      cases d
      · exact VarBits.empty_valid
      · exact (id _ rfl).1
    obtain ⟨good,add⟩ := VarBits.union_valid ok valid
    obtain ⟨vld,get⟩ := VarBits.bind_valid good x true
    refine ⟨by cases d <;> exact vld,fun v hv => ?_⟩
    rw [cases_reads] at hv
    suffices (((LiveInfo.buildArms as).free.union fallback.free).bind x true).contains v = true by
      cases d <;> exact this
    rw [get]
    split
    · rfl
    next ne =>
      apply add v
      rcases hv with (eq|h)|h
      · exact (ne eq.symm).elim
      · exact .inl (hit v h)
      · obtain ⟨b,rfl,m⟩ := h
        exact .inr ((id _ rfl).2 v m)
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

private theorem Rebuild.live {w u hit} (path : Rebuild w b u hit) (src : Pattern own b) (t : Nat) :
    Covers b (u t) := by
  induction path with
  | cancel =>
    obtain ⟨v,h⟩ := VarBits.bind_valid src.live.1 t true
    refine ⟨v,fun i hi => ?_⟩
    simp [LiveInfo.build,VarBits.insert,h,src.live.2 i hi]
  | @spend x tag as b rep fit =>
    cases src with
    | bind _ next =>
      obtain ⟨e,mem⟩ := VarBits.bind_valid next.live.1 x false
      obtain ⟨v,h⟩ := VarBits.bind_valid e t true
      obtain ⟨ok,get⟩ := (Op.ctor tag as).live v
      refine ⟨ok,fun i hi => ?_⟩
      rw [expMentionsVar,Bool.or_eq_true] at hi
      refine (get i).trans (Bool.or_eq_true_iff.mpr (hi.imp_right ?_))
      intro read
      split at read <;> try contradiction
      next miss =>
        simp [h,mem,beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr miss),next.live.2 i read]
  | bind op _ _ ih =>
    cases src with
    | bind _ next => exact bind_live (ih next) op.live
    | call | project | proj => cases op
  | @call x i as b rep u _ ih =>
    cases src with
    | bind op => cases op
    | call next => exact bind_live (ih next) (Op.ctor 0 as).live
  | @branch a l r _ _ _ _ _ _ _ il ir =>
    cases src with
    | branch left right =>
      obtain ⟨vl,hl⟩ := il left
      obtain ⟨vr,hr⟩ := ir right
      obtain ⟨ok,hit⟩ := VarBits.union_valid vl vr
      obtain ⟨good,get⟩ := (Op.move a).live ok
      refine ⟨good,fun v hv => (get v).trans (Bool.or_eq_true_iff.mpr ?_)⟩
      simp only [expMentionsVar,Bool.or_eq_true] at hv
      rcases hv with (h | h) | h
      · exact .inl h
      · exact .inr (hit v (.inl (hl v h)))
      · exact .inr (hit v (.inr (hr v h)))

private theorem arms_scope {as : List AnfAlt}
    (ok : Syntax.arms p Γ js as = true)
    (ih : ∀ t sc xs b, AnfAlt.mk t sc xs b ∈ as →
      Syntax.body p (xs ++ Γ) js b = true → ∀ v, expMentionsVar v b = true → v ∈ xs ++ Γ)
    (v : Nat) (hv : altsMentionVar v as = true) : v ∈ Γ := by
  induction as with
  | nil => contradiction
  | cons a as tail =>
    obtain ⟨t,sc,xs,b⟩ := a
    simp only [Syntax.arms,Bool.and_eq_true] at ok
    rw [altsMentionVar,Bool.or_eq_true] at hv
    rcases hv with h | h
    · split at h <;> try contradiction
      next miss =>
        exact (List.mem_append.mp (ih t sc xs b (by simp) ok.1.2 v h)).resolve_left (by simpa using miss)
    · exact tail ok.2 (fun _ _ _ _ m => ih _ _ _ _ (List.mem_cons_of_mem _ m)) h

private theorem Pattern.scope (src : Pattern own e) (ok : Syntax.body p Γ js e = true)
    (v : Nat) (use : expMentionsVar v e = true) : v ∈ Γ := by
  induction src generalizing Γ js v with
  | @cases x as d _ _ _ ia id =>
    have ok := cases_scope ok
    rw [cases_reads] at use
    rcases use with (h|h)|h
    · subst v
      exact ok.1.1
    · exact arms_scope ok.1.2 (fun _ _ _ _ m a i => ia _ _ _ _ m a i) v h
    · obtain ⟨b,eq,m⟩ := h
      exact id b eq (ok.2 b eq) v m
  | proj _ _ ih =>
    simp only [Syntax.body,Syntax.rhs,Bool.and_eq_true] at ok
    simp only [expMentionsVar,rhsTouchesVar,Bool.or_eq_true,beq_iff_eq] at use
    rcases use with eq | h
    · subst v
      exact List.contains_iff_mem.mp ok.1
    split at h <;> try contradiction
    exact (List.mem_cons.mp (ih ok.2 v h)).resolve_left (by intro eq; subst v; simp_all)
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
    exact (List.mem_cons.mp (ih ok.2 v h)).resolve_left (by intro eq; subst v; simp_all)
  | call _ ih =>
    simp only [Syntax.body,Syntax.rhs,Bool.and_eq_true] at ok
    rw [expMentionsVar,Bool.or_eq_true] at use
    rcases use with h | h
    · exact atoms_scope ok.1.2 h
    split at h <;> try contradiction
    exact (List.mem_cons.mp (ih ok.2 v h)).resolve_left (by intro eq; subst v; simp_all)
  | branch _ _ il ir =>
    simp only [Syntax.body,Bool.and_eq_true] at ok
    simp only [expMentionsVar,Bool.or_eq_true] at use
    exact use.elim (Or.rec (atom_scope ok.1.1) (il ok.1.2 v)) (ir ok.2 v)
  | join _ _ il ir =>
    simp only [Syntax.body,Bool.and_eq_true] at ok
    rw [expMentionsVar,Bool.or_eq_true] at use
    rcases use with h | h
    · split at h <;> try contradiction
      next miss => exact (List.mem_append.mp (il ok.1.2 v h)).resolve_left (by simpa using miss)
    · exact ir ok.2 v h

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

private theorem Active.bind (h : Active js L J os (.letVal x r b rep)) (target : AnfExp := b) :
    Active js L J (x :: os.filter (keep J x target)) b := by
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

private theorem callee {as : List AnfAtom} (arity : Syntax.arity p i as.length = true) :
    ∃ d, p.funcs[i]? = some d ∧ d.params.length = as.length := by
  unfold Syntax.arity at arity
  cases h : p.funcs[i]? with
  | none => rw [h] at arity; contradiction
  | some d => exact ⟨d,rfl,by simp [h] at arity; exact arity⟩

private structure Derived (D : Decls) (bs : Vars) (L : Labels) (J : JoinEnv) (os : Vars)
    (b : AnfExp) : Prop where
  ctrl : Control D bs L J os b
  spend : ∀ {w u}, Rebuild w b u true → ∀ t, Pending D bs L J os t w b (u t)

private theorem Derived.both {D : Decls} (d : Derived D bs L J os b) {w u h}
    (path : Rebuild w b u h) (t : Nat) : Pending D bs L J os t w b (u t) := by
  cases h
  · cases path; exact .cancel d.ctrl
  · exact d.spend path t

private theorem bind_reads {target : AnfExp} (sub : Covers b target)
    (read : Reads os bs (.letVal x r b rep)) :
    Reads (x :: os.filter (keep J x target)) bs b := by
  intro v hv
  by_cases eq : v = x
  · exact .inl (List.mem_cons.mpr (.inl eq))
  have mem := read v (by simp [expMentionsVar,Ne.symm eq,hv])
  exact mem.imp_left fun ho => List.mem_cons_of_mem _
    (List.mem_filter.mpr ⟨ho,by simp [keep,liveWithJps,sub.2 _ hv,eq]⟩)

private theorem base_mem {v : Nat} (h : v ∈ os) : v ∈ baseOwners os x := by
  by_cases eq : v = x
  · subst v; simp [baseOwners,h]
  · unfold baseOwners
    split <;> simp [others,h,eq]

/-- Unpacking may pin the parent, cancel a ticket and drop dead fields,
or transfer every field to a rebuilding continuation. In all cases
the suspended joins keep their captures. -/
private theorem split_arm {sc : Bool}
    (fields : ∀ v ∈ xs, expMentionsVar v b = true → x ∈ os ∧ sc = false)
    (shell : Shell x xs b) (live : Live b)
    (outer : ∀ v, expMentionsVar v b = true → v ∉ xs → v ∈ os ∨ v ∈ bs)
    (active : Active js L J os b)
    (ih : ∀ {ys}, Reads ys bs b → Active js L J ys b → Derived p.funcs bs L J ys b) :
    Arm p.funcs bs L J os x sc xs b := by
  cases reset : resetHere J os x sc xs b with
  | false =>
    apply Arm.loan reset
    apply Loan.body
    apply Derived.ctrl
    apply ih
    · intro v hv
      by_cases m : v ∈ xs
      · obtain ⟨has,rfl⟩ := fields v m hv
        exact .inl (List.mem_append_left _ (by simp [retained,has,m,live.2 v hv]))
      · exact (outer v hv m).imp_left (fun h => List.mem_append_right _ (base_mem h))
    · exact active.move fun i hi => List.mem_append_right _ (base_mem (active.pin i hi))
  | true =>
    cases sc
    case true => simp [resetHere] at reset
    have dead : liveWithJps J (.build b) x = false := by simp [resetHere] at reset; grind
    have miss : expMentionsVar x b ≠ true :=
      fun h => by simp [liveWithJps,live.2 x h] at dead
    have more (ys : Vars) (kept : ∀ v ∈ xs, expMentionsVar v b = true → v ∈ ys) :
        Derived p.funcs bs L J (ys ++ others os x) b := by
      apply ih
      · intro v hv
        by_cases m : v ∈ xs
        · exact .inl (List.mem_append_left _ (kept v m hv))
        have ne : v ≠ x := by rintro rfl; exact miss hv
        exact (outer v hv m).imp_left (fun h => List.mem_append_right _ (by simp [others,h,ne]))
      · apply active.move
        intro v hv
        have ne : v ≠ x := by rintro rfl; simp [liveWithJps,hv] at dead
        exact List.mem_append_right _ (by simp [others,active.pin v hv,ne])
    cases shell with
    | empty h => simp [resetHere,h] at reset
    | keep h => exact (miss h).elim
    | release no =>
      exact .release reset no (more _ fun v m hv =>
        List.mem_filter.mpr ⟨m,Bool.or_eq_true_iff.mpr (.inr (live.2 v hv))⟩).ctrl
    | rebuild path =>
      apply Arm.spend reset (fun t => (path.rewrite t).1)
      intro t
      rw [show (tryInsertReuse t xs.length b).1 = _ from (path.rewrite t).2]
      exact (more xs (fun _ m _ => m)).spend path t

private theorem split_arms {as : List AnfAlt}
    (ok : Syntax.arms p Γ js as = true)
    (read : ∀ v, altsMentionVar v as = true → v ∈ os ∨ v ∈ bs)
    (active : ∀ b, (∀ j, jumpsTo j b = true → armsJumpTo j as = true) → Active js L J os b)
    (rules : ∀ t sc xs b, AnfAlt.mk t sc xs b ∈ as →
      (∀ v ∈ xs, expMentionsVar v b = true → x ∈ os ∧ sc = false) ∧ Shell x xs b)
    (ih : ∀ t sc xs b, AnfAlt.mk t sc xs b ∈ as → Live b ∧
      (Syntax.body p (xs ++ Γ) js b = true → ∀ {ys},
        Reads ys bs b → Active js L J ys b → Derived p.funcs bs L J ys b)) :
    Branches p.funcs bs L J os x as := by
  induction as with
  | nil => exact .nil
  | cons a as tail =>
    obtain ⟨t,sc,xs,b⟩ := a
    simp only [Syntax.arms,Bool.and_eq_true] at ok
    obtain ⟨fields,shell⟩ := rules t sc xs b (by simp)
    obtain ⟨live,ctrl⟩ := ih t sc xs b (by simp)
    refine .cons (split_arm fields shell live ?_ ?_ (ctrl ok.1.2)) ?_
    · exact fun v hv miss => read v (by simp [altsMentionVar,miss,hv])
    · exact active _ fun j hit => by simp [armsJumpTo,hit]
    · exact tail ok.2 (fun v hv => read v (by simp [altsMentionVar,hv]))
        (fun c h => active c fun j hit => by simp [armsJumpTo,h j hit])
        (fun _ _ _ _ m => rules _ _ _ _ (List.mem_cons_of_mem _ m))
        (fun _ _ _ _ m => ih _ _ _ _ (List.mem_cons_of_mem _ m))

private theorem Pattern.control (src : Pattern own e)
    (owned : ∀ v, own v → v ∉ bs)
    (single : ∀ d ∈ p.funcs, d.signature.returns = none)
    (ok : Syntax.body p Γ js e = true) (read : Reads os bs e) (active : Active js L J os e) :
    Derived p.funcs bs L J os e := by
  induction src generalizing Γ js os L J with
  | @proj x y i b rep field next ih =>
    refine ⟨?_,by intro w u path; cases path with | bind op => cases op⟩
    have has := (read y (by simp [expMentionsVar,rhsTouchesVar])).resolve_right (owned y field)
    refine .project (.inl has) (.body (ih (Bool.and_eq_true_iff.mp ok).2 ?_ ?_).ctrl)
    · intro v hv
      have inScope := bind_reads (J := J) next.live read v hv
      unfold projectedOwners
      split
      · exact inScope
      next dead =>
        have ne : v ≠ x := by
          rintro rfl
          simp [takeField,has,liveWithJps,next.live.2 v hv] at dead
        exact inScope.imp_left (fun m => (List.mem_cons.mp m).resolve_left ne)
    · apply (active.child (b := b) (fun _ h => h)).move
      intro v hv
      have m := (active.bind.pin v hv)
      unfold projectedOwners
      split
      · exact m
      next dead =>
        have ne : v ≠ x := by rintro rfl; simp [takeField,has,liveWithJps,hv] at dead
        exact (List.mem_cons.mp m).resolve_left ne
  | @cases x as d rules arms _ ia id =>
    refine ⟨?_,by intro w u path; cases path⟩
    have ok := cases_scope ok
    have has := read x (cases_reads.mpr (.inl (.inl rfl)))
    refine .cases has (split_arms ok.1.2 ?_ ?_ ?_ ?_) ?_
    · exact fun v h => read v (cases_reads.mpr (.inl (.inr h)))
    · exact fun c sub => active.child fun j hit => by cases d <;> simp [jumpsTo,sub j hit]
    · intro t sc xs b m
      obtain ⟨fields,shell⟩ := rules t sc xs b m
      exact ⟨fun v hv h => ⟨has.resolve_right (owned x (fields v hv h).1),(fields v hv h).2⟩,shell⟩
    · exact fun t sc xs b m => ⟨(arms t sc xs b m).live,fun ok => ia t sc xs b m ok⟩
    · rintro b rfl
      exact (id b rfl (ok.2 b rfl) (fun v hv => read v (by simp [expMentionsVar,hv]))
        (active.child fun j h => by simp [jumpsTo,h])).ctrl
  | ret => exact ⟨.ret read,by intro w u path; cases path⟩
  | @project x y i _ =>
    refine ⟨?_,by intro w u path; cases path with | bind op => cases op⟩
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
    refine ⟨?_,by intro w u path; cases path⟩
    exact .cases (read x (by simp [expMentionsVar])) choices.branches (by simp)
  | @bind x r as b rep op next ih =>
    rw [Syntax.body,Bool.and_eq_true] at ok
    have use (i) (hi : rhsTouchesVar i r = true) := read i (by simp [expMentionsVar,hi])
    have sub := ih ok.2 (bind_reads (J := J) next.live read) active.bind
    refine ⟨.bind op use sub.ctrl,?_⟩
    intro w u path t
    cases path with
    | spend fit => exact .spend fit use sub.ctrl
    | call => cases op
    | @bind _ _ _ _ _ v _ _ path =>
      exact .bind op use ((ih ok.2 (bind_reads (path.live next t) read)
        (active.bind (v t))).spend path t)
  | @call x i as b rep next ih =>
    simp only [Syntax.body,Syntax.rhs,Bool.and_eq_true] at ok
    obtain ⟨d,hd,len⟩ := callee (as := as) ok.1.1
    have ord := single d (List.mem_of_getElem? hd)
    have use : Accessible os bs as := fun v hv => read v (by simp [expMentionsVar,rhsTouchesVar,hv])
    refine ⟨.call hd len ord use (ih ok.2 (bind_reads next.live read) active.bind).ctrl,?_⟩
    intro w u path t
    cases path with
    | bind op => cases op
    | @call _ _ _ _ _ v path =>
      exact .call hd len ord use ((ih ok.2 (bind_reads (path.live next t) read)
        (active.bind (v t))).spend path t)
  | tail i as =>
    rw [Syntax.body,Bool.and_eq_true] at ok
    obtain ⟨d,hd,len⟩ := callee (as := as) ok.1
    exact ⟨.tail hd len read,by intro w u path; cases path⟩
  | @branch a l r _ _ il ir =>
    simp only [Syntax.body,Bool.and_eq_true] at ok
    have use (v) (hv : atomTouchesVar v a = true) := read v (by simp [expMentionsVar,hv])
    have left := il ok.1.2 (fun v hv => read v (by simp [expMentionsVar,hv]))
      (active.child (fun j h => by simp [jumpsTo,h]))
    have right := ir ok.2 (fun v hv => read v (by simp [expMentionsVar,hv]))
      (active.child (fun j h => by simp [jumpsTo,h]))
    refine ⟨.branch use left.ctrl right.ctrl,?_⟩
    intro w u path t
    cases path with
    | branch pl pr => exact .branch use (left.both pl t) (right.both pr t)
  | jump j as =>
    refine ⟨?_,by intro w u path; cases path⟩
    rw [Syntax.body,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨eq,vs,hit,mem⟩ := active.target j (by simp [jumpsTo]) (by rw [ok.1]; rfl)
    exact .jmp hit (eq.trans ok.1) (fun v hv => active.pin v (mem v hv)) read
  | @join j ys a b left _ il ir =>
    simp only [Syntax.body,Bool.and_eq_true,Bool.not_true,Bool.false_or] at ok
    refine ⟨.jp ?_ (il ok.1.2 ?_ active.inside).ctrl (ir ok.2 ?_ ?_).ctrl,
      by intro w u path; cases path⟩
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
theorem Pattern.structured {d : AnfFunDecl} (src : Pattern own d.body)
    (owned : ∀ v, own v → v ∉ (formal d.params).borrowed)
    (single : ∀ w ∈ p.funcs, w.signature.returns = none)
    (ok : Syntax.body p (d.params.map Prod.fst) [] d.body = true) :
    Structured p.funcs d := by
  apply Derived.ctrl
  apply src.control owned single ok (fun i hi => (formalNames _ _).mp (src.scope ok i hi))
  exact ⟨VarBits.empty_valid,by simp,by simp [VarBits.contains_empty],by simp⟩

theorem Program.structured {d : AnfFunDecl} (src : Program d.body)
    (single : ∀ w ∈ p.funcs, w.signature.returns = none)
    (ok : Syntax.body p (d.params.map Prod.fst) [] d.body = true) :
    Structured p.funcs d :=
  Pattern.structured src (fun _ h => h.elim) single ok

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

theorem insert_patterns {xs : List PureVal} {v : PureVal} {k : Nat}
    (scope : PureScope p) (single : ∀ d ∈ p.funcs, d.signature.returns = none)
    (src : ∀ d ∈ p.funcs, Pattern (fun v => v ∉ (formal d.params).borrowed) d.body)
    (run : evalPureModule k p xs = some v) :
    ∃ r h, Owned (perceusCompileModule p) xs v r h :=
  insert scope single (fun d hd => .inr (.inl
    ((src d hd).structured (fun _ h => h) single (scope.2 d hd).2))) run

theorem insert_scalar {xs : List PureVal} {v : PureVal} {k : Nat}
    (wf : PureWf p) (src : ∀ d ∈ p.funcs, Covered p.funcs d)
    (run : evalPureModule k p xs = some v) :
    ∃ r h, Owned (perceusCompileModule p) xs v r h := by
  exact insert wf.1 wf.2.single src run

end Sinter.Assurance.Ownership
