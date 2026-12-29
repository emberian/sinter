/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf

/-! Eliminate a loop whose only exit is independent of its loop parameters.
    This is a forward simulation for terminating executions. -/
set_option autoImplicit false
namespace Sinter.Perceus.InvariantExit

def back (j : Nat) : AnfExp → Bool
  | .jmp i _ => i == j
  | .letVal _ _ b => back j b
  | .ifScalar _ t f => back j t && back j f
  | _ => false

def fixed (ps : List Nat) : AnfAtom → Bool
  | .scalar _ => true
  | .var x => !ps.contains x

def outside (ps : List Nat) : AnfExp → Bool
  | .ret a => fixed ps a
  | .tailCall _ args => args.all (fixed ps)
  | _ => false

def exit (j : Nat) (ps : List Nat) : AnfExp → AnfExp → Option AnfExp
  | .ifScalar _ t f, .jmp i _ =>
    if i == j && back j t && outside ps f then some f else none
  | _, _ => none

variable {ds : List AnfFunDecl} {s e : PureEnv} {js : List PureJp} {k j : Nat}
  {ps : List Nat} {d b : AnfExp} {v : PureVal}

theorem back_step (hb : back j b = true)
    (run : evalPureExp k ds e (⟨j,ps,s,d⟩ :: js) b = some v) :
    ∃ l < k, ∃ vs, evalPureExp l ds (s.bindMany ps vs) (⟨j,ps,s,d⟩ :: js) d = some v := by
  induction k generalizing b e with
  | zero => contradiction
  | succ k ih =>
    cases b <;> simp only [back,Bool.and_eq_true,beq_iff_eq] at hb <;> try contradiction
    case jmp i xs =>
      subst i
      simp only [evalPureExp,List.find?_cons,beq_self_eq_true,↓reduceIte] at run
      cases he : evalPureAtoms e xs <;> rw [he] at run <;> try contradiction
      dsimp only at run
      split at run <;> try contradiction
      exact ⟨k,by omega,_,run⟩
    case letVal =>
      rw [evalPureExp] at run
      split at run <;> try contradiction
      obtain ⟨l,h,vs,hv⟩ := ih hb run
      exact ⟨l,by omega,vs,hv⟩
    case ifScalar =>
      rw [evalPureExp] at run
      split at run <;> try contradiction
      split at run
      · obtain ⟨l,h,vs,hv⟩ := ih hb.1 run
        exact ⟨l,by omega,vs,hv⟩
      · obtain ⟨l,h,vs,hv⟩ := ih hb.2 run
        exact ⟨l,by omega,vs,hv⟩

theorem fixed_atom {a : AnfAtom} (vs : List PureVal) (h : fixed ps a = true) :
    evalPureAtom (s.bindMany ps vs) a = evalPureAtom s a := by
  cases a with
  | scalar => rfl
  | var x =>
    simp [fixed] at h
    induction ps generalizing s vs with
    | nil => rfl
    | cons y ps ih =>
      cases vs with
      | nil => rfl
      | cons v vs =>
        simp only [List.mem_cons,not_or] at h
        refine (ih (s := s.bind y v) vs h.2).trans ?_
        simp [evalPureAtom,PureEnv.lookup?,PureEnv.bind,Ne.symm h.1]

theorem fixed_atoms {xs : List AnfAtom} (vs : List PureVal) (h : xs.all (fixed ps) = true) :
    evalPureAtoms (s.bindMany ps vs) xs = evalPureAtoms s xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [evalPureAtoms, fixed_atom vs h.1,ih h.2,evalPureAtoms]

theorem external (vs : List PureVal) (h : outside ps b = true) :
    evalPureExp k ds (s.bindMany ps vs) (⟨j,ps,s,d⟩ :: js) b = evalPureExp k ds s js b := by
  cases k with
  | zero => rfl
  | succ k =>
    cases b <;> simp only [outside] at h <;> try contradiction
    case ret => exact fixed_atom vs h
    case tailCall => rw [evalPureExp,evalPureExp,fixed_atoms vs h]

theorem leave {t f : AnfExp} {c : AnfAtom} (ht : back j t = true) (hf : outside ps f = true)
    (vs : List PureVal)
    (run : evalPureExp k ds (s.bindMany ps vs) (⟨j,ps,s,.ifScalar c t f⟩ :: js)
      (.ifScalar c t f) = some v) : ∃ l, evalPureExp l ds s js f = some v := by
  induction k using Nat.strongRecOn generalizing vs with
  | ind k ih =>
    obtain _|k := k
    · contradiction
    rw [evalPureExp] at run
    split at run <;> try contradiction
    split at run
    · obtain ⟨l,lt,us,h⟩ := back_step ht run
      exact ih l (by omega) us h
    · rw [external vs hf] at run
      exact ⟨k,run⟩

theorem sound {f : AnfExp} (h : exit j ps d b = some f)
    (run : evalPureExp k ds s js (.jp j ps d b) = some v) :
    ∃ l, evalPureExp l ds s js f = some v := by
  rw [exit.eq_def] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i ok
  cases h
  simp only [Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨rfl,ht⟩,hf⟩ := ok
  cases k with
  | zero => contradiction
  | succ k =>
    rw [evalPureExp] at run
    obtain ⟨_,_,vs,go⟩ := back_step (by simp [back]) run
    exact leave ht hf vs go

#trjitt_verify_axioms sound
end Sinter.Perceus.InvariantExit
