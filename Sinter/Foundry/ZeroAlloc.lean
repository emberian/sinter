/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf

/-! Unconditional exclusion of fresh allocations, on the executable RC
semantics. A shared input can invalidate a reset token, so reuseCtor
without a uniqueness certificate is deliberately outside this fragment. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Sinter.Foundry.GlassBox
open Sinter.Perceus

def freeRhs : AnfRhs → Bool
  | .atom .. | .prim .. | .returnFields .. | .readResult .. | .projField ..
  | .arrayLen .. | .arrayGet .. => true
  | _ => false

mutual
def freeExp : AnfExp → Bool
  | .ret _ | .jmp .. => true
  | .tailCall .. => false
  | .letVal _ r b _ => freeRhs r && freeExp b
  | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => freeExp b
  | .ifScalar _ a b | .jp _ _ a b => freeExp a && freeExp b
  | .cases _ as d => freeAlts as && (match d with | some e => freeExp e | none => true)
def freeAlts : List AnfAlt → Bool
  | [] => true
  | .mk _ _ _ e :: as => freeExp e && freeAlts as
end

private theorem dup_ok {h g : RcHeap} {v : RcVal} (run : h.dupVal v = .ok g) :
    g.freshAllocs = h.freshAllocs := by
  unfold RcHeap.dupVal at run
  split at run
  · cases run; rfl
  split at run <;> try contradiction
  split at run <;> cases run
  simp [RcHeap.setCell]; split <;> rfl

private theorem many_ok {h g : RcHeap} {vs : List RcVal} (run : h.dupVals vs = .ok g) :
    g.freshAllocs = h.freshAllocs := by
  induction vs generalizing h with
  | nil => cases run; rfl
  | cons v vs ih =>
    simp only [RcHeap.dupVals,Bind.bind,Except.bind] at run
    split at run <;> try contradiction
    next r hr => exact (ih run).trans (dup_ok hr)

private theorem fold_ok {f : RcHeap → RcVal → Except RcFault RcHeap}
    (hf : ∀ {h v g}, f h v = .ok g → g.freshAllocs = h.freshAllocs)
    {h g : RcHeap} {vs : List RcVal} (run : vs.foldlM f h = .ok g) :
    g.freshAllocs = h.freshAllocs := by
  induction vs generalizing h with
  | nil => cases run; rfl
  | cons v vs ih =>
    simp only [List.foldlM_cons,Bind.bind,Except.bind] at run
    split at run <;> try contradiction
    next r hr => exact (ih run).trans (hf hr)

private theorem drop_ok {fuel : Nat} {h g : RcHeap} {v : RcVal}
    (run : h.dropVal fuel v = .ok g) : g.freshAllocs = h.freshAllocs := by
  induction fuel generalizing h g v with
  | zero => cases v <;> cases run; rfl
  | succ n ih =>
    cases v with
    | scalar => cases run; rfl
    | ptr =>
      rw [RcHeap.dropVal] at run
      split at run <;> try contradiction
      split at run <;> try contradiction
      split at run
      · refine (fold_ok (f := RcHeap.dropVal n) (fun e => ih e) run).trans ?_
        simp [RcHeap.setCell]; split <;> rfl
      · cases run; simp [RcHeap.setCell]; split <;> rfl

private theorem reset_ok {h g : RcHeap} {v : RcVal} {n : Nat} {t : ReuseTok} {fs : List RcVal}
    (run : h.resetCtor v n = .ok (t,fs,g)) : g.freshAllocs = h.freshAllocs := by
  unfold RcHeap.resetCtor at run
  split at run <;> try contradiction
  split at run <;> try contradiction
  split at run <;> try contradiction
  split at run <;> try contradiction
  split at run
  · cases run; simp [RcHeap.setCell]; split <;> rfl
  dsimp only at run
  split at run <;> try contradiction
  next r hr =>
    cases run
    refine (many_ok hr).trans ?_
    simp [RcHeap.setCell]; split <;> rfl

private theorem token_ok {h g : RcHeap} {t : ReuseTok}
    (run : h.dropReuseTok t = .ok g) : g.freshAllocs = h.freshAllocs := by
  unfold RcHeap.dropReuseTok at run
  split at run
  · cases run; rfl
  split at run <;> cases run
  simp [RcHeap.setCell]; split <;> rfl

private theorem rhs_ok {fuel : Nat} {ds : List AnfFunDecl} {h g : RcHeap} {v : RcVal}
    {ρ σ : RcEnv} {r : AnfRhs} (safe : freeRhs r)
    (run : evalRcRhs fuel ds h ρ r = .ok (v,g,σ)) : g.freshAllocs = h.freshAllocs := by
  cases fuel with
  | zero => cases run
  | succ =>
    cases r <;> try contradiction
    all_goals
      simp only [evalRcRhs,Bind.bind,Except.bind,Pure.pure,Except.pure] at run
      repeat' first | contradiction | split at run
      all_goals cases run <;> first | rfl | (simp [RcHeap.setCell]; split <;> rfl)

private theorem arm_ok {h : RcHeap} {v : RcVal} {as : List AnfAlt}
    {ps : List Nat} {e : AnfExp} (safe : freeAlts as)
    (run : findMatchingRcAlt h v as = .ok (some (ps,e))) : freeExp e := by
  induction as with
  | nil => cases run
  | cons a as ih =>
    obtain ⟨t,sc,vs,b⟩ := a
    simp only [freeAlts,Bool.and_eq_true] at safe
    cases sc <;> cases v <;> simp only [findMatchingRcAlt] at run
    all_goals repeat' first | contradiction | exact ih safe.2 run | split at run
    all_goals cases run; exact safe.1

private theorem eval_ok {fuel : Nat} {ds : List AnfFunDecl} {h g : RcHeap} {v : RcVal}
    {ρ : RcEnv} {js : List RcJp} {e : AnfExp} (safe : freeExp e)
    (jok : ∀ j ∈ js, freeExp j.jpBody)
    (run : evalRcExp fuel ds h ρ js e = .ok (v,g)) : g.freshAllocs = h.freshAllocs := by
  induction fuel generalizing e h ρ js with
  | zero => cases run
  | succ n ih =>
    rw [freeExp.eq_def] at safe
    cases e <;> simp only [Bool.and_eq_true] at safe
    case tailCall => contradiction
    case letVal x r b rep =>
      cases hr : evalRcRhs n ds h ρ r with
      | error err =>
        cases r <;> simp [evalRcExp,hr,Bind.bind,Except.bind] at run
      | ok t =>
        obtain ⟨w,u,σ⟩ := t
        have hg := rhs_ok safe.1 hr
        cases r <;> simp only [evalRcExp,hr,Bind.bind,Except.bind] at run <;>
          exact (ih safe.2 jok run).trans hg
    case jp =>
      rw [evalRcExp] at run
      apply ih safe.2 _ run
      intro j hj
      rcases List.mem_cons.mp hj with rfl | mem
      · exact safe.1
      · exact jok _ mem
    case jmp j args =>
      rw [evalRcExp] at run
      split at run <;> try contradiction
      next p hp =>
        have ok := jok p (List.mem_of_find?_eq_some hp)
        simp only [Bind.bind,Except.bind] at run
        split at run <;> try contradiction
        split at run <;> try contradiction
        exact ih ok jok run
    case ifScalar =>
      simp only [evalRcExp,Bind.bind,Except.bind] at run
      split at run <;> try contradiction
      split at run <;> try contradiction
      split at run
      · exact ih safe.1 jok run
      · exact ih safe.2 jok run
    case cases x as d =>
      rw [evalRcExp.eq_def] at run
      dsimp only at run
      split at run <;> try contradiction
      next sv _ =>
        cases hm : findMatchingRcAlt h sv as with
        | error => simp [hm,Bind.bind,Except.bind] at run
        | ok opt =>
          cases opt with
          | none =>
            cases d <;> simp only [hm,Bind.bind,Except.bind] at run <;> try contradiction
            exact ih safe.2 jok run
          | some p =>
            obtain ⟨ps,b⟩ := p
            have ok := arm_ok safe.1 hm
            simp only [hm,Bind.bind,Except.bind] at run
            repeat' first | contradiction | exact ih ok jok run | split at run
    case ret =>
      simp only [evalRcExp,Bind.bind,Except.bind] at run
      split at run <;> cases run
      rfl
    all_goals
      simp only [evalRcExp,Bind.bind,Except.bind] at run
      repeat' first | contradiction | split at run
      all_goals
        refine (ih safe jok run).trans ?_
        first | apply dup_ok (by assumption) | apply drop_ok (by assumption)
              | apply reset_ok (by assumption) | apply token_ok (by assumption)

structure ZeroCert (fn : AnfFunDecl) : Type where
  checked : freeExp fn.body = true

def verifyZeroAlloc (fn : AnfFunDecl) : Except String (ZeroCert fn) :=
  if h : freeExp fn.body then .ok ⟨h⟩ else .error fn.name

def allocCount (before after : RcHeap) := after.freshAllocs - before.freshAllocs

/-- With unrestricted inputs, including shared cells, and any fuel,
every returning RC run preserves the fresh allocation counter exactly. -/
theorem checkZeroAllocContract_sound {fn : AnfFunDecl} {cert : ZeroCert fn}
    (_ok : verifyZeroAlloc fn = .ok cert) {fuel : Nat} {ds : List AnfFunDecl}
    {before after : RcHeap} {ρ : RcEnv} {v : RcVal}
    (run : evalRcExp fuel ds before ρ [] fn.body = .ok (v,after)) :
    after.freshAllocs = before.freshAllocs ∧ allocCount before after = 0 := by
  have eq := eval_ok cert.checked (by simp) run
  exact ⟨eq, by simp [allocCount,eq]⟩

end Sinter.Foundry.GlassBox
