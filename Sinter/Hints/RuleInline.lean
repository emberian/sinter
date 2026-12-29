/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Hints.RuleFusion

/-! Saturated inlining for monomorphic, strict n-ary functions. A delta
resets the frame whereas a literal lambda can capture its surroundings.
The obligation below rules out even an observable extra closure field. -/
set_option autoImplicit false
namespace Sinter.Hints.VerifiedRules.Inline
open Sinter.Frontend Sinter.Frontend.CicErasureSim Fusion

/-- No dependency on the resolver's delta budget. Types on binders
are analyzed by binder, independent of the resolver. -/
def localCode : KExpr → Bool
  | .bvar _ | .lit _ | .sort _ | .forallE .. => true
  | .app f a => localCode f && localCode a
  | .lam _ _ b => localCode b
  | _ => false

theorem local_read (E : KEnv) (r s : Resolve) (ctx : List Binder) (v : KExpr)
    (h : localCode v = true) :
    readExpr E r none ctx v = readExpr E s none ctx v := by
  induction v generalizing ctx with
  | app f a hf ha =>
    simp only [localCode, Bool.and_eq_true] at h
    rw [readExpr,readExpr,hf _ h.1,ha _ h.2]
  | lam n t b _ ih => simp only [readExpr,ih _ h]
  | lit l => cases l <;> rfl
  | _ => first | rfl | contradiction

#trjitt_verify_axioms local_read

def confined (n : Nat) : Term → Bool
  | .var i => i < n
  | .app _ f a => confined n f && confined n a
  | .word _ | .erased | .delta _ => true
  | _ => false

theorem frame (vs extra : List CicVal) (t : Term) (h : confined vs.length t = true) :
    succeeds vs t = succeeds (vs ++ extra) t := by
  induction t with
  | var i =>
    have hi : i < vs.length := of_decide_eq_true h
    funext v
    simp only [var_iff, List.getElem?_append_left hi]
  | app z f a ihf iha =>
    simp only [confined, Bool.and_eq_true] at h
    funext v
    simp only [succeeds_app, ihf h.1, iha h.2]
  | word | erased | delta =>
    funext v
    apply propext
    apply exists_congr
    intro k
    cases k <;> rfl
  | _ => contradiction

#trjitt_verify_axioms frame

def strictBody (n : Nat) : Nat → Term → Bool
  | 0, t => confined n t
  | k+1, .lam false b => strictBody (n+1) k b
  | _, _ => false

/-- Extensional equality after exactly n live arguments. -/
def Agree : Nat → Graph → Graph → Prop
  | 0, f, g => f = g
  | k+1, f, g => ∀ x, Agree k (ap f x) (ap g x)

theorem choice (k : Nat) (p : Graph) (f g : CicVal → Graph)
    (h : ∀ v, Agree k (f v) (g v)) :
    Agree k (fun y => ∃ v, p v ∧ f v y) (fun y => ∃ v, p v ∧ g v y) := by
  induction k generalizing f g with
  | zero =>
    have e : f = g := funext h
    rw [e,Agree]
  | succ k ih =>
    intro x
    have dist (a : CicVal → Graph) :
        ap (fun y => ∃ v, p v ∧ a v y) x = fun y => ∃ v, p v ∧ ap (a v) x y := by
      funext y
      apply propext
      constructor
      · rintro ⟨fn,q,⟨v,hv,hf⟩,hx,he⟩; exact ⟨v,hv,fn,q,hf,hx,he⟩
      · rintro ⟨v,hv,fn,q,hf,hx,he⟩; exact ⟨fn,q,⟨v,hv,hf⟩,hx,he⟩
    rw [dist,dist]
    exact ih _ _ fun v => h v x

#trjitt_verify_axioms choice

theorem beta (σ : List CicVal) (b : Term) (x : Graph) :
    ap (succeeds σ (.lam false b)) x = fun v => ∃ u, x u ∧ succeeds (u::σ) b v := by
  funext v
  apply propext
  constructor
  · rintro ⟨_,u,h,hu,t,τ,rfl,hv⟩
    have eq := (lam_iff ..).mp h
    cases eq
    exact ⟨u,hu,hv⟩
  · rintro ⟨u,hx,h⟩
    exact ⟨.closure false b σ,u,⟨1,rfl⟩,hx,_,_,rfl,h⟩

#trjitt_verify_axioms beta

theorem saturated (k : Nat) (vs extra : List CicVal) (b : Term)
    (h : strictBody vs.length k b = true) :
    Agree k (succeeds vs b) (succeeds (vs ++ extra) b) := by
  induction k generalizing b vs with
  | zero => exact frame vs extra b h
  | succ k ih =>
    cases b with
    | lam z t =>
      cases z with
      | false =>
        intro x
        rw [beta,beta]
        apply choice
        intro v
        exact ih (v::vs) t h
      | true => contradiction
    | _ => contradiction

#trjitt_verify_axioms saturated

theorem spine (E : KEnv) (ρ : List CicVal) (ls : Levels) (σ : Nat → Den)
    (args : List Pat) (l r : Pat) (f g : Graph)
    (hl : l.eval E ρ ls σ = some ⟨List.replicate args.length false,f⟩)
    (hr : r.eval E ρ ls σ = some ⟨List.replicate args.length false,g⟩)
    (h : Agree args.length f g) :
    observe ((args.foldl Pat.app l).eval E ρ ls σ) =
    observe ((args.foldl Pat.app r).eval E ρ ls σ) := by
  induction args generalizing l r f g with
  | nil =>
    have he : f = g := h
    simp only [List.foldl_nil, hl, hr, he]
  | cons a args ih =>
    simp only [List.foldl_cons]
    cases hx : observe (a.eval E ρ ls σ) with
    | none =>
      have eq : (.app l a : Pat).eval E ρ ls σ = (.app r a : Pat).eval E ρ ls σ := by
        rw [Pat.eval,Pat.eval,hx,hl,hr]; rfl
      suffices ∀ (as : List Pat) (u v : Pat), u.eval E ρ ls σ = v.eval E ρ ls σ →
          (as.foldl Pat.app u).eval E ρ ls σ = (as.foldl Pat.app v).eval E ρ ls σ from
        congrArg observe (this args _ _ eq)
      intro as
      induction as with
      | nil => exact fun _ _ h => h
      | cons a _ hi =>
        intro u v he
        apply hi
        rw [Pat.eval,Pat.eval,he]
    | some x =>
      refine ih _ _ (ap f x) (ap g x) ?_ ?_ (h x)
      · rw [Pat.eval,hl,hx,call_ap _ _ (by rfl)]; rfl
      · rw [Pat.eval,hr,hx,call_ap _ _ (by rfl)]; rfl

#trjitt_verify_axioms spine

def template (n : KName) (v : KExpr) (args : List Pat) : Templates :=
  ⟨n, args.foldl Pat.app (.atom (.const n [])), args.foldl Pat.app (.closed v)⟩

theorem models {E : KEnv} {n : KName} {v ty : KExpr} {src : Source} {args : List Pat}
    (hd : lookup E n = .delta [] ty v)
    (hl : localCode (v.instLevels []) = true)
    (hs : decode E (v.instLevels []) = .ok src)
    (hm : src.mask = List.replicate args.length false)
    (hb : strictBody 0 args.length src.term = true) :
    Models E (template n (v.instLevels []) args) := by
  intro ρ ls σ
  have hv : decode E (.const n []) = .ok ⟨.delta src.term,src.mask⟩ := by
    change resolveGlobal E (resolveAt E (lookup E) (E.decls.length + 1)) [] (lookup E n) = _
    rw [hd,resolveGlobal]
    have e := (local_read E (resolveAt E (lookup E) (E.decls.length + 1))
      (resolveBase E) [] _ hl).trans hs
    simp [e, Bind.bind, Except.bind, Pure.pure, Except.pure]
  apply spine E ρ ls σ args _ _ (succeeds [] src.term) (succeeds ρ src.term)
  · change denote E ρ (.const n []) = _
    have eq : succeeds ρ (.delta src.term) = succeeds [] src.term :=
      funext fun v => propext (delta_iff ..)
    simp [denote,hv,meaning,Except.toOption,hm,eq]
  · simp [Pat.eval,denote,hs,meaning,Except.toOption,hm]
  · exact saturated _ [] ρ _ hb

#trjitt_verify_axioms models

def infer (E : KEnv) (t : Templates) : Option (PLift (Models E t)) := do
  match hd : lookup E t.head with
  | .delta [] _ v =>
    let b := v.instLevels []
    if hl : localCode b = true then
      let args := (List.range (arity t.lhs)).reverse.map Pat.slot
      if ht : t = template t.head b args then
        match hs : decode E b with
        | .ok src =>
          if hm : src.mask = List.replicate args.length false then
            if hb : strictBody 0 args.length src.term = true then
              some ⟨by rw [ht]; exact models hd hl hs hm hb⟩
            else none
          else none
        | _ => none
      else none
    else none
  | _ => none

end Sinter.Hints.VerifiedRules.Inline
