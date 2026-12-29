/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Hints.RuleInline

/-! Constructing evaluator proofs at schema definition time. Cancellation
works in any argument subtree, including repeated or higher-order slots.
No evaluation of a call site, code comparison or proof replay at a site. -/
set_option autoImplicit false
namespace Sinter.Hints.VerifiedRules
open Sinter.Frontend Sinter.Frontend.CicErasureSim
variable {E : KEnv}

theorem succeeds_var (x : CicVal) (σ : List CicVal) (v : CicVal) :
    succeeds (x :: σ) (.var 0) v ↔ v = x := by
  constructor
  · rintro ⟨_ | k,h⟩
    · contradiction
    exact (Option.some.inj h).symm
  · rintro rfl
    exact ⟨1,rfl⟩

#trjitt_verify_axioms succeeds_var

theorem succeeds_id (ρ : List CicVal) (z : Bool) (b : Term) (σ : List CicVal) :
    succeeds ρ (.delta (.lam false (.var 0))) (.closure z b σ) ↔
    z = false ∧ b = .var 0 ∧ σ = [] := by
  constructor
  · rintro ⟨_ | _ | k,h⟩
    · contradiction
    · contradiction
    have eq : CicVal.closure false (.var 0) [] = .closure z b σ := Option.some.inj h
    cases eq
    exact ⟨rfl,rfl,rfl⟩
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨2,rfl⟩

#trjitt_verify_axioms succeeds_id

/-- A transparent one-live-argument identity has no effect even on a
partial computation. Erased binders would not have this property. -/
def identityHead (E : KEnv) : Pat → Bool
  | .atom (.const n []) =>
    match lookup E n with
    | .delta [] _ (.lam _ ty (.bvar 0)) =>
      !zeroType E [] (ty.instLevels []) && (domains E [] (ty.instLevels []) == [])
    | _ => false
  | _ => false

theorem identity_decode {p : Pat} (h : identityHead E p = true) (ρ : List CicVal)
    (ls : Levels) (σ : Nat → Den) :
    p.eval E ρ ls σ = some (meaning ρ ⟨.delta (.lam false (.var 0)), [false]⟩) := by
  unfold identityHead at h
  split at h
  · rename_i n
    split at h
    · rename_i ty name type hl
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      change (resolveGlobal E (resolveAt E (lookup E) (E.decls.length + 1)) []
        (lookup E n)).toOption.map (meaning ρ) = _
      rw [hl]
      simp [resolveGlobal, KExpr.instLevels, readExpr, h.1, h.2, binder,
        Except.toOption, Bind.bind, Except.bind, Pure.pure, Except.pure, meaning]
    · contradiction
  · contradiction

#trjitt_verify_axioms identity_decode

theorem identity_call (ρ : List CicVal) (a : Option (CicVal → Prop)) :
    observe (call (some (meaning ρ ⟨.delta (.lam false (.var 0)), [false]⟩)) a) = a := by
  cases a with
  | none => rfl
  | some arg =>
    apply congrArg some
    funext v
    apply propext
    change (∃ b σ x, succeeds ρ (.delta (.lam false (.var 0))) (.closure false b σ) ∧
      arg x ∧ succeeds (x :: σ) b v) ↔ arg v
    constructor
    · rintro ⟨b,σ,x,h,a,hb⟩
      obtain ⟨_,rfl,rfl⟩ := (succeeds_id ..).mp h
      exact (succeeds_var ..).mp hb ▸ a
    · intro h
      exact ⟨_,_,v,(succeeds_id ..).mpr ⟨rfl,rfl,rfl⟩,h,(succeeds_var ..).mpr rfl⟩

#trjitt_verify_axioms identity_call

/-- Schema normal form. Preserve heads in function position where their
residual calling convention is observable. -/
def cancel (E : KEnv) (fn : Bool) : Pat → Pat
  | .app f a =>
    if !fn && identityHead E f then cancel E false a
    else .app (cancel E true f) (cancel E false a)
  | p => p

theorem cancel_eval (E : KEnv) (ρ : List CicVal) (ls : Levels) (σ : Nat → Den)
    (p : Pat) (fn : Bool) :
    if fn then (cancel E fn p).eval E ρ ls σ = p.eval E ρ ls σ
    else observe ((cancel E fn p).eval E ρ ls σ) = observe (p.eval E ρ ls σ) := by
  induction p generalizing fn with
  | app f a ihf iha =>
    have hf : (cancel E true f).eval E ρ ls σ = f.eval E ρ ls σ := ihf true
    have ha : observe ((cancel E false a).eval E ρ ls σ) =
        observe (a.eval E ρ ls σ) := iha false
    cases fn
    · by_cases h : identityHead E f = true
      · simp only [cancel, h, Bool.not_false, Bool.and_self, ↓reduceIte, Bool.false_eq_true,
          Pat.eval, identity_decode h, identity_call, ha]
      · simp [cancel,h,Pat.eval,hf,ha]
    · simp [cancel,Pat.eval,hf,ha]
  | _ => cases fn <;> rfl

#trjitt_verify_axioms cancel_eval

/-- A sufficient, decidable schema criterion. A library may also supply
a proof of Models directly, for instance from an algebraic operator law. -/
def inferLaw (E : KEnv) (t : Templates) : Option (PLift (Models E t)) :=
  if h : cancel E false t.lhs = cancel E false t.rhs then
    some ⟨by
      intro ρ ls σ
      have a : observe ((cancel E false t.lhs).eval E ρ ls σ) = _ :=
        cancel_eval E ρ ls σ t.lhs false
      have b : observe ((cancel E false t.rhs).eval E ρ ls σ) = _ :=
        cancel_eval E ρ ls σ t.rhs false
      rw [h] at a
      exact a.symm.trans b⟩
  else none

/-! A strict associative library operator. The first projection is
associative but not a valid dead-argument rewrite: even an ignored
operand can overflow. The domain of the operation matters. -/
abbrev Obs := Option (CicVal → Prop)

def leftOp (a b : Obs) : Obs := do
  let x ← a
  let y ← b
  return fun v => x v ∧ ∃ w, y w

theorem left_assoc (a b c : Obs) : leftOp (leftOp a b) c = leftOp a (leftOp b c) := by
  cases a with
  | none => rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      cases c with
      | none => rfl
      | some z =>
        apply congrArg some
        funext v
        apply propext
        change ((x v ∧ ∃ w, y w) ∧ ∃ w, z w) ↔ (x v ∧ ∃ u, y u ∧ ∃ w, z w)
        constructor
        · rintro ⟨⟨h,⟨u,hu⟩⟩,hz⟩
          exact ⟨h,u,hu,hz⟩
        · rintro ⟨h,u,hu,hz⟩
          exact ⟨⟨h,u,hu⟩,hz⟩

#trjitt_verify_axioms left_assoc

def leftSource : Source :=
  ⟨.delta (.lam false (.lam false (.var 1))), [false,false]⟩

theorem left_call (ρ : List CicVal) (a b : Obs) :
    observe (call (call (some (meaning ρ leftSource)) a) b) = leftOp a b := by
  cases a with
  | none => rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      apply congrArg some
      funext v
      apply propext
      change (∃ t σ w, (∃ u τ z,
        succeeds ρ (.delta (.lam false (.lam false (.var 1)))) (.closure false u τ) ∧
        x z ∧ succeeds (z :: τ) u (.closure false t σ)) ∧
        y w ∧ succeeds (w :: σ) t v) ↔ (x v ∧ ∃ w, y w)
      constructor
      · rintro ⟨t,σ,w,⟨u,τ,z,⟨k,hk⟩,hx,⟨l,hl⟩⟩,hy,⟨m,hm⟩⟩
        cases k with
        | zero => contradiction
        | succ k =>
          cases k with
          | zero => contradiction
          | succ =>
            have hu : CicVal.closure false (.lam false (.var 1)) [] = .closure false u τ :=
              Option.some.inj hk
            cases hu
            cases l with
            | zero => contradiction
            | succ =>
              have ht : CicVal.closure false (.var 1) [z] = .closure false t σ :=
                Option.some.inj hl
              cases ht
              cases m with
              | zero => contradiction
              | succ =>
                have hv : z = v := Option.some.inj hm
                exact ⟨hv ▸ hx, w,hy⟩
      · rintro ⟨hx,w,hy⟩
        exact ⟨.var 1,[v],w,⟨.lam false (.var 1),[],v,⟨2,rfl⟩,hx,⟨1,rfl⟩⟩,hy,⟨1,rfl⟩⟩

#trjitt_verify_axioms left_call

/-- Recognize the implementation, independent of spelling or carrier. -/
def leftHead (E : KEnv) : Pat → Bool
  | .atom (.const n []) =>
    match lookup E n with
    | .delta [] _ (.lam _ a (.lam _ b (.bvar 1))) =>
      let i := binder E [] (a.instLevels [])
      let j := binder E [i] (b.instLevels [])
      !i.zero && !j.zero && i.domains == []
    | _ => false
  | _ => false

theorem left_decode {p : Pat} (h : leftHead E p = true) (ρ : List CicVal)
    (ls : Levels) (σ : Nat → Den) :
    p.eval E ρ ls σ = some (meaning ρ leftSource) := by
  unfold leftHead at h
  split at h
  · rename_i n
    split at h
    · rename_i ty na a nb b hl
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h
      change (resolveGlobal E (resolveAt E (lookup E) (E.decls.length + 1)) []
        (lookup E n)).toOption.map (meaning ρ) = _
      rw [hl]
      simp [resolveGlobal, KExpr.instLevels, readExpr, h.1.1, h.1.2, h.2,
        Except.toOption, Bind.bind, Except.bind, Pure.pure, Except.pure, meaning, leftSource]
    · contradiction
  · contradiction

#trjitt_verify_axioms left_decode

def bin (op x y : Pat) : Pat := .app (.app op x) y

/-- Lift a library law through arbitrary subpatterns, including nonlinear
ones. Neither argument order nor definedness is inferred from a name. -/
theorem models_assoc {op : Pat} (a b c : Pat) (head : KName)
    (h : ∀ ρ ls σ x y, observe (call (call (op.eval E ρ ls σ) x) y) = leftOp x y) :
    Models E ⟨head,bin op (bin op a b) c,bin op a (bin op b c)⟩ := by
  intro ρ ls σ
  simp only [bin, Pat.eval, h, left_assoc]

#trjitt_verify_axioms models_assoc

def assocLaw (E : KEnv) (t : Templates) : Option (PLift (Models E t)) := do
  let .app (.app op (.app (.app _ a) b)) c := t.lhs | none
  if ho : leftHead E op = true then
    if ht : t = ⟨t.head,bin op (bin op a b) c,bin op a (bin op b c)⟩ then
      return ⟨by
        rw [ht]
        apply models_assoc
        intro ρ ls σ x y
        rw [left_decode ho, left_call]⟩
    else none
  else none

/-- Proofs erase. Construction inspects only a fixed set of rule
schemas once, before any traversal. More general library models can
construct this type with an ordinary Lean proof. -/
structure Certified (E : KEnv) where
  prg : Program E
  laws : prg.valid

def law? (E : KEnv) (t : Templates) : Option (PLift (Models E t)) :=
  inferLaw E t <|> assocLaw E t <|> Fusion.infer E t <|> Inline.infer E t

/-- A library can extend automatic inference with a typed proof
constructor. Failure names the first schema lacking a model. -/
abbrev Provider := (env : KEnv) → (t : Templates) → Option (PLift (Models env t))

def inferAll (provide : Provider) : (rs : List (VerifiedExprRule E)) →
    Except KName (PLift (∀ r ∈ rs, Models E r.templates))
  | [] => .ok ⟨by simp⟩
  | r :: rs => do
    let some law := provide E r.templates | throw r.directive.name
    let rest ← inferAll provide rs
    return ⟨by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact law.down
      · exact rest.down _ hx⟩

def certifyWith (provide : Provider) (prg : Program E) : Except KName (Certified E) :=
  (inferAll provide prg.rules).map fun pf => ⟨prg,pf.down⟩

def certify (prg : Program E) : Except KName (Certified E) := certifyWith law? prg

#trjitt_verify_axioms certify

theorem Certified.sound (c : Certified E) (e : KExpr) (ρ : List CicVal) (v : CicVal) :
    (∃ k, evalCic k E ρ e = some v) ↔
    (∃ k, evalCic k E ρ (runPhasedRules c.prg e).expr = some v) :=
  runPhasedRules_sound c.prg c.laws e false ρ v

#trjitt_verify_axioms Certified.sound

end Sinter.Hints.VerifiedRules
