/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ClosureExports

/-! A local arrow can be inhabited, and work on every available callback,
yet break when the table grows. Further controls exercise the restrictions
on relocation itself. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.ClosureLink.Extension
open Frontend Perceus CicErasureSim Perceus.Relocate

def constant : AnfFunDecl :=
  {name := "one",params := [(0,.owned)],body := .ret (.scalar 1)}

def identity : AnfFunDecl := {constant with name := "id",body := .ret (.var 0)}

def use : CicVal := .closure false (.app false (.var 0) (.nat 0)) []

/-- The only callable PAP returns one for every argument. -/
private theorem only {f : CicVal} {p q r : PureVal} {n : Nat}
    (g : Endo Observed [constant] f p)
    (run : evalPureApply n [constant] p [q] = some r) : r = .scalar 1 := by
  cases g with
  | @pap _ _ k ar vs d atK len slot _ =>
    cases k with
    | succ => simp at atK
    | zero =>
      cases atK
      subst ar
      have empty := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero
        (Nat.le_of_lt_succ (show vs.length < 1 from slot)))
      subst vs
      cases n with
      | zero => contradiction
      | succ n => cases n <;> first | contradiction | cases run; rfl

theorem local_arrow : Arrow (Endo Observed) Observed [constant] use (.pap 0 1 []) := by
  refine .pap (d := constant) rfl rfl (by decide) ?_
  intro f p n y g ev
  cases n with
  | zero => contradiction
  | succ n =>
    obtain ⟨b,ρ,x,left,right,body⟩ := app_inv ev
    cases n with
    | zero => contradiction
    | succ =>
      cases left
      cases right
      obtain ⟨_,_,run,out⟩ := g.apply (.reference (.nat 0)) body
      rw [only g run] at out
      exact ⟨_,2,rfl,out⟩

theorem available : Endo Observed [constant] (.closure false (.nat 1) []) (.pap 0 1 []) := by
  refine .pap (d := constant) rfl rfl (by decide) ?_
  intro x q n v _ ev
  cases n with
  | zero => contradiction
  | succ =>
    cases ev
    exact ⟨_,2,rfl,.reference (.nat 1)⟩

/-- Adding an identity worker changes the set of allowed arguments.
The old consumer still returns one when the source now returns zero. -/
theorem after_append :
    ¬ Arrow (Endo Observed) Observed [constant,identity] use (.pap 0 1 []) := by
  intro bad
  have arg : Endo Observed [constant,identity] (.closure false (.var 0) []) (.pap 1 1 []) := by
    refine .pap (d := identity) rfl rfl (by decide) ?_
    intro x q n v rel ev
    cases n with
    | zero => contradiction
    | succ =>
      cases ev
      exact ⟨_,2,rfl,rel⟩
  obtain ⟨q,n,run,res⟩ := bad.apply arg (fuel := 2) (v := .nat 0) rfl
  rw [res.nat] at run
  cases n with
  | zero => contradiction
  | succ n =>
    cases n with
    | zero => contradiction
    | succ =>
      change some (PureVal.scalar 1) = some (PureVal.scalar 0) at run
      have := PureVal.scalar.inj (Option.some.inj run)
      exact (by decide : (1 : UInt64) ≠ 0) this

theorem not_export : ¬ Export (Arrow (Endo Observed) Observed) [constant] use (.pap 0 1 []) := by
  intro h
  have ext := h (Placement.append [constant] [identity])
  rw [move_id] at ext
  exact after_append ext

def packet : AnfFunDecl :=
  {name := "packet",params := [],body := finish (.papData 0 [(0,0)] 1 [])}

/-- A static label skipped by production relocation silently selects
an old slot. This direct execution explains the fixed-slot premise. -/
theorem changed_label :
    PrivateSlots.Linked (1 + ·) [packet] (install [identity] [packet]) ∧
    evalPureModule 2 ⟨[packet],0⟩ [] = some (.pap 0 1 []) ∧
    evalPureModule 2 ⟨install [identity] [packet],1⟩ [] ≠
      some (move (1 + ·) (.pap 0 1 [])) := by
  refine ⟨?_,rfl,?_⟩
  · intro f d atF
    cases f with
    | zero => cases atF; rfl
    | succ => simp at atF
  · rw [move]
    simp only [install,List.map,edit,packet,finish,rhs]
    change some (PureVal.pap 0 1 []) ≠ some (PureVal.pap 1 1 [])
    simp

/-- Pure array equality can distinguish PAPs by worker identity even
when both workers have the same behavior. -/
theorem collision :
    let args := [PureVal.array [.pap 0 1 []],.array [.pap 1 1 []]]
    let op := RuntimeOp.bytes .equal
    op.evalPure (some args) = some (.scalar 0) ∧
    op.evalPure (some (args.map (move (fun _ => 0)))) = some (.scalar 1) := by
  refine ⟨rfl,?_⟩
  simp only [List.map,move]
  rfl

end Sinter.Assurance.ClosureLink.Extension
