/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ClosureLink
import Sinter.Perceus.Optimize

/-! Transport open interfaces across ABI-preserving worker optimizations.
Successful entry calls alone do not suffice. Clients may call any PAP they
obtain, and supply their own functions to workers. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.ClosureLink
open Frontend Perceus CicErasureSim

/-- Same public worker slots and same behavior for arbitrary PAP calls.
There is no syntactic restriction on the new bodies. -/
structure Agreement (ds os : Table) : Prop where
  slots : ∀ k : Nat, (ds[k]?).map (fun d => d.params.length) =
    (os[k]?).map (fun d => d.params.length)
  calls : ∀ f q v, (∃ i, evalPureApply i ds f [q] = some v) ↔
    (∃ j, evalPureApply j os f [q] = some v)

variable {ds os : Table} {A B C D : Rel} {v : CicVal} {p : PureVal}

theorem Agreement.symm (h : Agreement ds os) : Agreement os ds :=
  ⟨fun k => (h.slots k).symm,fun f q v => (h.calls f q v).symm⟩

theorem Agreement.trans {ts : Table} (h : Agreement ds os) (g : Agreement os ts) :
    Agreement ds ts :=
  ⟨fun k => (h.slots k).trans (g.slots k),fun f q v => (h.calls f q v).trans (g.calls f q v)⟩

/-- An interface is interpreted separately before and after optimization.
Its argument relation travels backwards and its result travels forwards. -/
theorem Arrow.transport (h : Arrow A B ds v p) (world : Agreement ds os)
    (domain : ∀ x q, C os x q → A ds x q)
    (result : ∀ y r, B ds y r → D os y r) : Arrow C D os v p := by
  cases h with
  | @pap b ρ k n vs d worker arity slot call =>
    obtain ⟨d',atK,len⟩ := Option.map_eq_some_iff.mp
      ((world.slots k).symm.trans (by rw [worker,Option.map_some,arity]))
    refine .pap atK len slot ?_
    intro x q i y arg ev
    obtain ⟨r,j,run,out⟩ := call (domain x q arg) ev
    obtain ⟨l,run'⟩ := (world.calls _ _ _).mp ⟨j,run⟩
    exact ⟨r,l,run',result y r out⟩

def Equivalent (ds os : Table) (A B : Rel) : Prop :=
  ∀ v p, A ds v p ↔ B os v p

theorem Equivalent.arrow (domain : Equivalent ds os A C) (result : Equivalent ds os B D)
    (world : Agreement ds os) : Equivalent ds os (Arrow A B) (Arrow C D) := by
  intro v p
  exact ⟨fun h => h.transport world (fun x q => (domain x q).mpr) (fun y r => (result y r).mp),
    fun h => h.transport world.symm (fun x q => (domain x q).mp) (fun y r => (result y r).mpr)⟩

open Perceus.Specialize

/-- The production simplifier preserves all PAP slots, including the
ones the entry never calls. Its recursive simulation handles callbacks. -/
theorem simplify_agreement (m : AnfModule) (l : Limits) :
    Agreement m.funcs (simplify m l).funcs := by
  constructor
  · intro k
    simp only [simplify,List.getElem?_map]
    cases m.funcs[k]? with
    | none => rfl
    | some d =>
      simp only [Option.map_some,simplifyDecl]
      split
      next a _ =>
        split
        · exact congrArg some (a.arity Key.fn).symm
        · rfl
      next => rfl
  · intro f q v
    exact Inline.equivalent (fun n =>
      (Inline.simulation (simplifyCorrect m.funcs l) n).2.2.2 f [q]) v

/-- A polymorphic callback consumer is still open to *any* interface in
the optimized table. Instantiate the original proof at the new interface
before transporting its arrows. -/
theorem twice_simplified (A : Rel) (ρ : List CicVal) (m : AnfModule) (l : Limits)
    {d : AnfFunDecl} {k fn arg tmp dst : Nat}
    (atK : m.funcs[k]? = some d) (params : d.params.map Prod.fst = [fn,arg])
    (code : d.body = twiceCode fn arg tmp dst) (sep : arg ≠ fn) (live : tmp ≠ fn) :
    Endo (Endo A) (simplify m l).funcs (twice ρ) (.pap k 2 []) := by
  let old : Rel := fun _ => A (simplify m l).funcs
  have base : Equivalent m.funcs (simplify m l).funcs old A := fun _ _ => Iff.rfl
  have world := simplify_agreement m l
  have cb := base.arrow base world
  exact (cb.arrow cb world _ _).mp (twice_link old ρ atK params code sep live)

end Sinter.Assurance.ClosureLink
