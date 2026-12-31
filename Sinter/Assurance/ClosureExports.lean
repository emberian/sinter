/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ClosureRelocate
import Sinter.Assurance.ClosureSpecialize
import Sinter.Assurance.OpenCalls

/-! Open components export values that stay related in future placements.
A client can call an export now and move the result later, including a
callback with captures from several components. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.ClosureLink
open Frontend Perceus CicErasureSim Perceus.Relocate

variable {σ τ : Nat → Nat} {ds os ts : Table} {v x : CicVal}
  {p q : PureVal} {A B : Rel}

theorem move_id (p : PureVal) : move id p = p := by
  induction p using move.induct <;> simp [move]
  all_goals
    rename_i ih
    exact List.map_congr_left ih |>.trans (List.map_id _)

theorem move_comp (τ σ : Nat → Nat) (p : PureVal) :
    move τ (move σ p) = move (τ ∘ σ) p := by
  induction p using move.induct <;> simp [move,List.map_map]
  all_goals
    rename_i ih
    exact ih

theorem move_nat (σ : Nat → Nat) (n : Nat) : move σ (.nat n) = .nat n := by
  unfold PureVal.nat
  cases NatPayload.encode n <;> simp [PureVal.ofPayload,move,List.map_map,Function.comp_def]

private theorem rhs_comp (τ σ : Nat → Nat) (r : AnfRhs) :
    rhs τ (rhs σ r) = rhs (τ ∘ σ) r ∧ pinned (rhs σ r) = pinned r := by
  cases r <;> exact ⟨rfl,rfl⟩

mutual
private theorem edit_comp (τ σ : Nat → Nat) : ∀ e,
    edit τ (edit σ e) = edit (τ ∘ σ) e ∧ pins (edit σ e) = pins e
  | .letVal _ r e _ => by
    simp only [edit,pins,(rhs_comp τ σ r).1,(rhs_comp τ σ r).2,(edit_comp τ σ e).1,
      (edit_comp τ σ e).2,and_self]
  | .jp _ _ a b | .ifScalar _ a b => by
    simp only [edit,pins,(edit_comp τ σ a).1,(edit_comp τ σ a).2,
      (edit_comp τ σ b).1,(edit_comp τ σ b).2,and_self]
  | .cases _ as none => by
    simp [edit,pins,(arms_comp τ σ as).1,(arms_comp τ σ as).2]
  | .cases _ as (some b) => by
    simp [edit,pins,(arms_comp τ σ as).1,(arms_comp τ σ as).2,
      (edit_comp τ σ b).1,(edit_comp τ σ b).2]
  | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => by
    simp [edit,pins,(edit_comp τ σ b).1,(edit_comp τ σ b).2]
  | .ret _ | .jmp .. | .tailCall .. => by simp [edit,pins]
private theorem arms_comp (τ σ : Nat → Nat) : ∀ as,
    editArms τ (editArms σ as) = editArms (τ ∘ σ) as ∧ armPins (editArms σ as) = armPins as
  | [] => by simp [editArms,armPins]
  | .mk _ _ _ e :: as => by
    simp [editArms,armPins,(edit_comp τ σ e).1,(edit_comp τ σ e).2,
      (arms_comp τ σ as).1,(arms_comp τ σ as).2]
end

theorem pins_edit (σ : Nat → Nat) (e : AnfExp) : pins (edit σ e) = pins e :=
  (edit_comp id σ e).2

theorem Placement.trans (a : Placement σ ds os) (b : Placement τ os ts) :
    Placement (τ ∘ σ) ds ts := by
  refine ⟨b.inj.comp a.inj,?_,?_⟩
  · intro f d atF
    simpa only [Function.comp_apply,(edit_comp τ σ d.body).1] using
      b.linked _ _ (a.linked _ _ atF)
  · intro d hd k hk
    obtain ⟨f,atF⟩ := List.mem_iff_getElem?.mp hd
    have fixed := b.fixed _ (List.mem_of_getElem? (a.linked _ _ atF))
    rw [Function.comp_apply,a.fixed d hd k hk]
    apply fixed k
    simpa only [(edit_comp τ σ d.body).2] using hk

theorem Placement.append (ds os : Table) : Placement id ds (ds ++ os) := by
  refine ⟨fun _ _ eq => eq,?_,fun _ _ _ _ => rfl⟩
  intro f d atF
  rw [edit_id]
  exact PrivateSlots.prefixLookup atF os

theorem Placement.refl (ds : Table) : Placement id ds ds := by
  simpa using Placement.append ds []

/-- Install another component at the end of the table, relocating its
direct calls, tail calls and PAP creation sites by the same offset. -/
def install (ds os : Table) : Table :=
  ds ++ os.map fun d => {d with body := edit (ds.length + ·) d.body}

theorem Placement.left (ds os : Table) : Placement id ds (install ds os) :=
  Placement.append ds _

theorem Placement.right (ds os : Table) (hp : ∀ d ∈ os, pins d.body = []) :
    Placement (ds.length + ·) os (install ds os) := by
  refine ⟨fun _ _ => Nat.add_left_cancel,?_,?_⟩
  · intro f d atF
    rw [install,List.getElem?_append_right (Nat.le_add_right _ f)]
    simp [atF]
  · intro d hd; simp [Fixed,hp d hd]

/-- Each placement may supply its own workers and arguments. At an arrow
interface these include PAPs that do not exist in the original table. -/
def Export (A : Rel) (ds : Table) (v : CicVal) (p : PureVal) : Prop :=
  ∀ ⦃σ os⦄, Placement σ ds os → A os v (move σ p)

namespace Export

theorem here (h : Export A ds v p) : A ds v p := by
  simpa only [move_id] using h (Placement.refl ds)

theorem place (h : Export A ds v p) (atNew : Placement σ ds os) :
    Export A os v (move σ p) := by
  intro τ ts next
  rw [move_comp]
  exact h (atNew.trans next)

theorem left (h : Export A ds v p) (os : Table) : Export A (install ds os) v p := by
  simpa only [move_id] using h.place (Placement.left ds os)

theorem right (h : Export A os v p) (ds : Table) (hp : ∀ d ∈ os, pins d.body = []) :
    Export A (install ds os) v (move (ds.length + ·) p) :=
  h.place (Placement.right ds os hp)

private theorem deterministic {f u w : PureVal} {i j : Nat}
    (a : evalPureApply i ds f [q] = some u) (b : evalPureApply j ds f [q] = some w) :
    u = w := by
  obtain ⟨k,hk⟩ := ((CallArity.self ds (i+1)).2.2.2 f [q]).1 i (by omega) u a
  obtain ⟨l,hl⟩ := ((CallArity.self ds (j+1)).2.2.2 f [q]).1 j (by omega) w b
  exact Option.some.inj ((hk _ (Nat.le_max_left k l)).symm.trans (hl _ (Nat.le_max_right k l)))

/-- Link first, call once, and export the actual result. Determinism
identifies every future semantic witness with the relocated result. -/
theorem apply {b ρ fuel}
    (fn : Export (Arrow A B) ds (.closure false b ρ) p)
    (arg : Export A ds x q) (ev : reduce fuel (x :: ρ) b = some v) :
    ∃ r n, evalPureApply n ds p [q] = some r ∧ Export B ds v r := by
  obtain ⟨r,n,run,_⟩ := fn.here.apply arg.here ev
  refine ⟨r,n,run,?_⟩
  intro σ os link
  obtain ⟨w,j,run',out⟩ := (fn link).apply (arg link) ev
  rw [deterministic (link.apply run) run']
  exact out

theorem nat (ds : Table) (x : Nat) : Export Observed ds (.nat x) (.nat x) := by
  intro σ os _
  rw [move_nat]
  exact .reference (.nat x)

theorem twice (A : Rel) (ρ : List CicVal) {d : AnfFunDecl} {k fn arg tmp dst : Nat}
    (atK : ds[k]? = some d) (params : d.params.map Prod.fst = [fn,arg])
    (code : d.body = twiceCode fn arg tmp dst) (sep : arg ≠ fn) (live : tmp ≠ fn) :
    Export (Endo (Endo A)) ds (ClosureLink.twice ρ) (.pap k 2 []) := by
  intro σ os link
  rw [move,List.map_nil]
  refine twice_link A ρ (dst := dst) (link.linked _ _ atK) params ?_ sep live
  simp [code,twiceCode,edit,rhs]

open OpenArrow
open Sinter.Cert.LogicalRelation Sinter.Cert.CompositionalLink

mutual
theorem depth_move (σ : Nat → Nat) (p : PureVal) :
    depth (move σ p) = depth p := by
  cases p <;> simp only [move,depth] <;> rw [fields_move]
theorem fields_move (σ : Nat → Nat) (xs : List PureVal) :
    fieldsDepth (xs.map (move σ)) = fieldsDepth xs := by
  cases xs <;> simp only [List.map,fieldsDepth]
  rw [depth_move,fields_move]
end

/-- Compute an application's cost and result depth once. These same
bounds suffice for every future placement in a dispatcher language
whose machine environment represents the relocated arguments. -/
theorem invoke {b ρ fuel}
    (fn : Export (Arrow A B) ds (.closure false b ρ) p)
    (arg : Export A ds x q) (ev : reduce fuel (x :: ρ) b = some v) :
    ∃ g n, evalPureApply n ds p [q] = some g ∧ Export B ds v g ∧
      ∀ {σ} {C : Language}, Placement σ ds C.pureCode →
        evalPureApply n C.pureCode (move σ p) [move σ q] = some (move σ g) ∧
        ∀ {k a r F W w y}, n ≤ k → depth g ≤ k →
          Sinter.Cert.LogicalRelation.ValRel C (k+1) (.arrow a r) (move σ p) w W →
          Enter (Sinter.Cert.LogicalRelation.ValRel C k) [(.arrow a r,.owned),(a,.owned)]
            [move σ p,move σ q] [w,y] F W →
          ∃ U z, Dispatch C F W w y U z ∧ Settled C k r F U (move σ g) z := by
  obtain ⟨g,n,run,out⟩ := fn.apply arg ev
  refine ⟨g,n,run,out,?_⟩
  intro σ C link
  refine ⟨link.apply run,?_⟩
  intro k a r F W w y cost limit repr enter
  exact OpenArrow.apply (link.apply run) cost (by rw [depth_move]; exact limit) repr enter

end Export
end Sinter.Assurance.ClosureLink
