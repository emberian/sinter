/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FrontendBoundary

/-! Scope preservation by the last pass of the production frontend.
All references to workers, including those stored in PAP and dispatch
tables, keep their original function number and target arity. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.Erasure
open Frontend Perceus Perceus.AlphaHygiene Cert

variable {s t : State} {Γ Δ : Syntax.Scope} {m : AnfModule} {js : Syntax.Joins}

def Renames (s : State) (Γ Δ : Syntax.Scope) :=
  ∀ x ∈ Γ, s.vars.read x ∈ Δ

private theorem Renames.bind (h : Renames s Γ Δ) (x : Nat) :
    Renames (s.bind x) (x::Γ) (fresh s.next::Δ) := by
  intro y hy
  simp only [State.bind,Names.read_write,List.mem_cons] at hy ⊢
  split
  · exact .inl rfl
  next ne => exact .inr (h y (hy.resolve_left (Ne.symm ne)))

private theorem Renames.after {run} (h : Renames s Γ Δ) (step : Done s t run) :
    Renames t Γ Δ := by
  intro x hx
  rw [step.vars]
  exact h x hx

private theorem Renames.many (h : Renames s Γ Δ) (ps : List Nat) :
    Renames (enter ps s).state (ps++Γ) ((enter ps s).ids++Δ) := by
  induction ps generalizing s Γ Δ with
  | nil => exact h
  | cons p ps ih =>
    have r := ih (h.bind p)
    intro x hx
    simp only [enter,List.cons_append,List.mem_cons,List.mem_append] at hx ⊢
    have got := r x (by simp only [List.mem_append,List.mem_cons]; exact or_left_comm.mp hx)
    simp only [List.mem_append,List.mem_cons] at got
    exact or_left_comm.mp got

private theorem entered (s : State) (ps : List Nat) : (enter ps s).ids.Nodup := by
  obtain ⟨_,h,_⟩ := (enter_trace ps s).ok {} (fun _ _ => BitSet.contains_empty _)
  exact (distinct h).1

theorem fresh_arity (m : AnfModule) : Syntax.arity (freshenModule m) = Syntax.arity m := by
  funext i n
  simp only [Syntax.arity,freshenModule,List.getElem?_map]
  cases m.funcs[i]? <;> simp [freshenDecl_arity]

private theorem Renames.get (r : Renames s Γ Δ) {x} (h : Γ.contains x = true) :
    Δ.contains (s.vars.read x) = true := by simpa using r x (by simpa using h)

private theorem Renames.read (r : Renames s Γ Δ) {a} (h : Syntax.atom Γ a = true) :
    Syntax.atom Δ (atom s.vars a) = true := by
  cases a with
  | scalar => rfl
  | var => exact r.get h

private theorem Renames.all (r : Renames s Γ Δ) {as : List AnfAtom} (h : as.all (Syntax.atom Γ) = true) :
    (as.map (atom s.vars)).all (Syntax.atom Δ) = true := by
  rw [List.all_eq_true] at h ⊢
  intro _ mem
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp mem
  exact r.read (h a ha)

theorem Renames.rhs_scope (r : Renames s Γ Δ) {a} (h : Syntax.rhs m Γ a = true) :
    Syntax.rhs (freshenModule m) Δ (rhs s a) = true := by
  cases a <;> simp only [Syntax.rhs,rhs,fresh_arity,List.length_map,Bool.and_eq_true] at h ⊢
  all_goals
    repeat' first | apply And.intro | assumption | apply r.read | apply r.get | apply r.all
    all_goals first | exact h.1 | exact h.2 | exact h.1.1 | exact h.1.2

mutual
theorem Renames.body_scope {s : State} {Γ Δ : Syntax.Scope} {js : Syntax.Joins}
    (e : AnfExp) (r : Renames s Γ Δ) (h : Syntax.body m Γ js e = true) :
    Syntax.body (freshenModule m) Δ js (visit e s).1 = true := by
  cases e with
  | ret a => exact r.read h
  | jmp j args | tailCall j args =>
    simp only [Syntax.body,visit,Bool.and_eq_true,List.length_map,fresh_arity] at h ⊢
    exact ⟨h.1,r.all h.2⟩
  | dup | drop | dropReuse | reset => cases h
  | letVal x a b rep =>
    simp only [Syntax.body,visit,Bool.and_eq_true] at h ⊢
    exact ⟨r.rhs_scope h.1,body_scope b (r.bind x) h.2⟩
  | ifScalar c a b =>
    simp only [Syntax.body,visit,readCond,Bool.and_eq_true] at h ⊢
    exact ⟨⟨r.read h.1.1,body_scope a r h.1.2⟩,body_scope b (r.after (visit_done a s)) h.2⟩
  | jp j ps a b =>
    simp only [Syntax.body,visit,enter_length,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨⟨⟨h.1.1.1,entered s ps⟩,body_scope a (r.many ps) h.1.2⟩,
      body_scope b (r.after (Done.scope ps (visit_done a _))) h.2⟩
  | cases x as d =>
    cases d with
    | none =>
      simp only [Syntax.body,visit,visitDefault,Bool.and_true,Bool.and_eq_true] at h ⊢
      exact ⟨r.get h.1,arms_scope as r h.2⟩
    | some b =>
      simp only [Syntax.body,visit,visitDefault,Bool.and_eq_true] at h ⊢
      exact ⟨⟨r.get h.1.1,arms_scope as r h.1.2⟩,body_scope b (r.after (arms_done as s)) h.2⟩

theorem Renames.arms_scope {s : State} {Γ Δ : Syntax.Scope} {js : Syntax.Joins}
    (as : List AnfAlt) (r : Renames s Γ Δ) (h : Syntax.arms m Γ js as = true) :
    Syntax.arms (freshenModule m) Δ js (visitArms as s).1 = true := by
  match as with
  | [] => rfl
  | .mk _ _ ps a :: tail =>
    simp only [Syntax.arms,visitArms,Bool.and_eq_true,decide_eq_true_eq] at h ⊢
    exact ⟨⟨entered s ps,body_scope a (r.many ps) h.1.2⟩,
      arms_scope tail (r.after (Done.scope ps (visit_done a _))) h.2⟩
end

/-- The input formals may repeat. The renamer records the last binder,
creates distinct output formals and restores scope across siblings. -/
theorem fresh_scope (valid : m.entryFunc < m.funcs.length) (validBodies : bodies m = true) :
    PureScope (freshenModule m) := by
  refine ⟨by simpa [freshenModule] using valid,?_⟩
  intro d hd
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hd
  refine ⟨freshenDecl_noShadow _,?_⟩
  rw [formal_names]
  have base : Renames (State.start w) [] [] := by simp [Renames]
  have ren := base.many (w.params.map Prod.fst)
  rw [List.append_nil,List.append_nil] at ren
  exact Renames.body_scope w.body ren (List.all_eq_true.mp validBodies w hw)

theorem freshen_wf (h : PureScope m) : PureScope (freshenModule m) :=
  fresh_scope h.1 (List.all_eq_true.mpr fun w hw => (h.2 w hw).2)

end Sinter.Assurance.Erasure
