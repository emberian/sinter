/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.CicErasureSim

/-! Observations on returned CIC values. Incoming arguments retain the
reference relation. A produced function may have a different worker and
capture layout, provided each call simulates its source closure. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance
open Frontend Perceus CicErasureSim

mutual
inductive Observed (ds : Table) : CicVal → PureVal → Prop where
  | reference {v w} : Related ds v w → Observed ds v w
  | box {tag np a as' ps} : ObservedFields ds (a :: as') ps →
      Observed ds (.indCtor tag np (a :: as')) (.ctor tag ps)
  | quot {a p} : Observed ds a p → Observed ds (.quotMk a) p
  | closure {b ρ k n vs d}
      (worker : ds[k]? = some d) (arity : d.params.length = n)
      (openSlot : vs.length < n)
      (call : ∀ {x q fuel v}, Related ds x q → reduce fuel (x :: ρ) b = some v →
        ObservedCall ds (.pap k n vs) q v) :
      Observed ds (.closure false b ρ) (.pap k n vs)
inductive ObservedCall (ds : Table) : PureVal → PureVal → CicVal → Prop where
  | done {f q v w i} : evalPureApply i ds f [q] = some w → Observed ds v w →
      ObservedCall ds f q v
inductive ObservedFields (ds : Table) : List CicVal → List PureVal → Prop where
  | nil : ObservedFields ds [] []
  | cons {v p xs ps} : Observed ds v p → ObservedFields ds xs ps →
      ObservedFields ds (v :: xs) (p :: ps)
end

namespace Observed
variable {ds : Table} {v w : CicVal} {p q : PureVal}

theorem field {xs : List CicVal} {tag np} {i : Nat}
    (h : Observed ds (.indCtor tag np xs) p) (read : xs[i]? = some v) :
    ∃ ps q, p = .ctor tag ps ∧ ps[i]? = some q ∧ Observed ds v q := by
  have aux : ∀ {xs ps}, ObservedFields ds xs ps → xs[i]? = some v →
      ∃ q, ps[i]? = some q ∧ Observed ds v q := by
    clear read
    induction i with
    | zero =>
      intro xs ps fs atI
      cases fs with
      | nil => contradiction
      | cons r _ => cases atI; exact ⟨_,rfl,r⟩
    | succ i ih =>
      intro xs ps fs atI
      cases fs with
      | nil => contradiction
      | cons _ tail => exact ih tail atI
  cases h with
  | reference h =>
    cases h with
    | enum => simp at read
    | box fs =>
      obtain ⟨q,r,atI⟩ := fs.get read
      exact ⟨_,q,rfl,atI,.reference r⟩
  | box fs =>
    obtain ⟨q,atI,r⟩ := aux fs read
    exact ⟨_,q,rfl,atI,r⟩

/-- A live call through either representation. Only source termination
is required. Target fuel follows from the worker proof. -/
theorem apply {b ρ fuel}
    (h : Observed ds (.closure false b ρ) p) (arg : Related ds v q)
    (ev : reduce fuel (v :: ρ) b = some w) :
    ∃ r i, evalPureApply i ds p [q] = some r ∧ Observed ds w r := by
  cases h with
  | closure _ _ _ call =>
    cases call arg ev with
    | done run rel => exact ⟨_,_,run,rel⟩
  | reference h =>
    cases h with
    | clos fr code =>
      have pushed := fr.push arg
      obtain ⟨r,rel,run⟩ := simulate ev pushed code (Nat.le_refl _)
      exact ⟨r,_,applyPap pushed.lengths run,.reference rel⟩

theorem nat {a} (h : Observed ds (.nat a) p) : p = .nat a := by
  cases h with
  | reference r => cases r; rfl

/-- Successive calls may enter different workers. Each step invokes the
actual PAP that the preceding target computation returned. -/
inductive Calls (ds : Table) : PureVal → List PureVal → PureVal → Prop where
  | nil {f} : Calls ds f [] f
  | cons {f a g xs r fuel} : evalPureApply fuel ds f [a] = some g →
      Calls ds g xs r → Calls ds f (a :: xs) r

/-- The source spine records that all the supplied arguments are live.
In particular an argument which is itself a function retains its code proof. -/
inductive Live (ds : Table) : CicVal → List PureVal → CicVal → Prop where
  | nil {f} : Live ds f [] f
  | cons {b ρ a q g xs r fuel} : Related ds a q → reduce fuel (a :: ρ) b = some g →
      Live ds g xs r → Live ds (.closure false b ρ) (q :: xs) r

theorem calls {xs} (h : Observed ds v p) (steps : Live ds v xs w) :
    ∃ r, Calls ds p xs r ∧ Observed ds w r := by
  induction steps generalizing p with
  | nil => exact ⟨_,.nil,h⟩
  | cons arg ev _ ih =>
    obtain ⟨_,_,run,rel⟩ := h.apply arg ev
    obtain ⟨r,rest,answer⟩ := ih rel
    exact ⟨r,.cons run rest,answer⟩

end Observed
end Sinter.Assurance
