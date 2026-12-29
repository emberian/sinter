/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Hints.VerifiedRules

/-! Fusion for strict, higher-order application and composition. Function
arguments can be arbitrary closures with arbitrary captured substitutions.
In particular no totality of either callback is assumed. -/
set_option autoImplicit false
namespace Sinter.Hints.VerifiedRules.Fusion
open Sinter.Frontend Sinter.Frontend.CicErasureSim

abbrev Graph := CicVal → Prop
def invoke (fn arg result : CicVal) : Prop :=
  ∃ body frame, fn = .closure false body frame ∧ succeeds (arg :: frame) body result

def ap (f a : Graph) : Graph := fun v => ∃ g x, f g ∧ a x ∧ invoke g x v

theorem call_ap (f : Meaning) (arg : Graph) (h : f.mask.headD false = false) :
    call (some f) (some arg) = some ⟨f.mask.drop 1, ap f.yields arg⟩ := by
  apply congrArg some
  apply congrArg (Meaning.mk (f.mask.drop 1))
  funext v
  apply propext
  change (∃ b σ x, f.yields (.closure (f.mask.headD false) b σ) ∧
    (if f.mask.headD false then x = CicVal.erasedTypeOrProp else arg x) ∧
    succeeds (x :: σ) b v) ↔ _
  rw [h]
  constructor
  · rintro ⟨b,σ,x,hf,hx,hb⟩
    exact ⟨_,x,hf,hx,b,σ,rfl,hb⟩
  · rintro ⟨_,x,hf,hx,b,σ,rfl,hb⟩
    exact ⟨b,σ,x,hf,hx,hb⟩

#trjitt_verify_axioms call_ap

def body : Term := .app false (.var 1) (.var 0)
def comp : Term := .app false (.var 2) body
def source (b : Term) (k : Nat) : Source :=
  let mask := List.replicate k false
  ⟨.delta (mask.foldr Term.lam b),mask⟩

def captured (b : Term) (g f : Graph) : Graph :=
  fun v => ∃ u w, g u ∧ f w ∧ succeeds [w,u] b v

theorem lam_iff (b : Term) (σ : List CicVal) (v : CicVal) :
    succeeds σ (.lam false b) v ↔ .closure false b σ = v := by
  constructor
  · rintro ⟨_ | k,h⟩
    · contradiction
    exact Option.some.inj h
  · rintro rfl; exact ⟨1,rfl⟩

theorem delta_iff (ρ : List CicVal) (b : Term) (v : CicVal) :
    succeeds ρ (.delta b) v ↔ succeeds [] b v := by
  constructor
  · rintro ⟨_ | k,h⟩
    · contradiction
    exact ⟨k,h⟩
  · rintro ⟨k,h⟩; exact ⟨k+1,h⟩

theorem var_iff (σ : List CicVal) (i : Nat) (v : CicVal) :
    succeeds σ (.var i) v ↔ σ[i]? = some v := by
  constructor
  · rintro ⟨_ | k,h⟩
    · contradiction
    exact h
  · intro h; exact ⟨1,h⟩

#trjitt_verify_axioms lam_iff
#trjitt_verify_axioms delta_iff
#trjitt_verify_axioms var_iff

theorem capture (ρ : List CicVal) (t : Term) (g f : Graph) :
    ap (ap (succeeds ρ (.delta (.lam false (.lam false t)))) g) f = captured t g f := by
  funext v
  apply propext
  constructor
  · rintro ⟨_,w,⟨_,u,h,hu,b,σ,rfl,hb⟩,hw,c,τ,rfl,hc⟩
    have e := (lam_iff ..).mp ((delta_iff ..).mp h)
    cases e
    have d := (lam_iff ..).mp hb
    cases d
    exact ⟨u,w,hu,hw,hc⟩
  · rintro ⟨u,w,hu,hw,h⟩
    exact ⟨.closure false t [u],w,⟨.closure false (.lam false t) [],u,⟨2,rfl⟩,hu,
      _,_,rfl,⟨1,rfl⟩⟩,hw,_,_,rfl,h⟩

#trjitt_verify_axioms capture

theorem body_iff (g x : CicVal) (σ : List CicVal) (v : CicVal) :
    succeeds (x :: g :: σ) body v ↔ invoke g x v := by
  simp [body, succeeds_app, var_iff, invoke]

theorem comp_iff (g f x v : CicVal) :
    succeeds [x,f,g] comp v ↔ ∃ y, invoke f x y ∧ invoke g y v := by
  unfold comp
  rw [succeeds_app]
  simp only [var_iff, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
    Bool.false_eq_true, ↓reduceIte, body_iff]
  constructor
  · rintro ⟨b,σ,y,hg,hf,hb⟩
    exact ⟨y,hf,b,σ,hg,hb⟩
  · rintro ⟨y,hf,b,σ,hg,hb⟩
    exact ⟨b,σ,y,hg,hf,hb⟩

#trjitt_verify_axioms body_iff
#trjitt_verify_axioms comp_iff

theorem map_call (ρ : List CicVal) (g x : Graph) :
    observe (call (call (some (meaning ρ (source body 2))) (some g)) (some x)) =
    some (ap g x) := by
  rw [call_ap _ _ (by rfl), call_ap _ _ (by rfl)]
  change some (ap (ap (succeeds ρ (.delta (.lam false (.lam false body)))) g) x) = _
  rw [capture]
  apply congrArg some
  funext v
  simp only [captured, body_iff, ap]

theorem compose_call (ρ : List CicVal) (g f : Graph) :
    observe (call (call (some (meaning ρ (source comp 3))) (some g)) (some f)) =
    some (captured (.lam false comp) g f) := by
  rw [call_ap _ _ (by rfl), call_ap _ _ (by rfl)]
  exact congrArg some (capture ρ _ g f)

#trjitt_verify_axioms map_call
#trjitt_verify_axioms compose_call

theorem fusion (g f x : Graph) :
    ap (captured (.lam false comp) g f) x = ap g (ap f x) := by
  funext v
  apply propext
  constructor
  · rintro ⟨_,a,⟨u,w,hu,hw,h⟩,ha,t,σ,rfl,hv⟩
    have e := (lam_iff ..).mp h
    cases e
    obtain ⟨y,hy,he⟩ := (comp_iff ..).mp hv
    exact ⟨u,y,hu,⟨w,a,hw,ha,hy⟩,he⟩
  · rintro ⟨u,y,hu,⟨w,a,hw,ha,hy⟩,he⟩
    exact ⟨.closure false comp [w,u],a,⟨u,w,hu,hw,⟨1,rfl⟩⟩,ha,_,_,rfl,
      (comp_iff ..).mpr ⟨y,hy,he⟩⟩

#trjitt_verify_axioms fusion

def binary (fn a b : Pat) : Pat := .app (.app fn a) b

theorem models {E : KEnv} (m c : KName)
    (hm : decode E (.const m []) = .ok (source body 2))
    (hc : decode E (.const c []) = .ok (source comp 3))
    (g f x : Pat) :
    let op := Pat.atom (.const m [])
    let cmp := Pat.atom (.const c [])
    Models E ⟨m, binary op g (binary op f x),binary op (binary cmp g f) x⟩ := by
  intro op cmp ρ ls σ
  simp only [op, cmp, binary, Pat.eval, KExpr.instLevels, List.map_nil]
  have em : denote E ρ (.const m []) = some (meaning ρ (source body 2)) := by
    unfold denote; rw [hm]; rfl
  have ec : denote E ρ (.const c []) = some (meaning ρ (source comp 3)) := by
    unfold denote; rw [hc]; rfl
  rw [em,ec]
  cases observe (g.eval E ρ ls σ) <;> cases observe (f.eval E ρ ls σ) <;>
    cases observe (x.eval E ρ ls σ) <;> try rfl
  rw [map_call, map_call, compose_call, map_call, fusion]

#trjitt_verify_axioms models

/-- Inspect the definitions of the two operators at registration. These
are fixed schemas, independent of the expression being optimized. -/
def infer (E : KEnv) (t : Templates) : Option (PLift (Models E t)) := do
  let .app (.app (.atom (.const m [])) g) (.app (.app _ f) x) := t.lhs | none
  let .app (.app _ (.app (.app (.atom (.const c [])) _) _)) _ := t.rhs | none
  let op := Pat.atom (.const m [])
  let cmp := Pat.atom (.const c [])
  if ht : t = ⟨m, binary op g (binary op f x),binary op (binary cmp g f) x⟩ then
    match hm : decode E (.const m []) with
    | .ok ⟨.delta (.lam false (.lam false (.app false (.var 1) (.var 0)))),[false,false]⟩ =>
      match hc : decode E (.const c []) with
      | .ok ⟨.delta (.lam false (.lam false (.lam false
          (.app false (.var 2) (.app false (.var 1) (.var 0)))))),[false,false,false]⟩ =>
        some ⟨by rw [ht]; exact models m c hm hc g f x⟩
      | _ => none
    | _ => none
  else none

end Sinter.Hints.VerifiedRules.Fusion
