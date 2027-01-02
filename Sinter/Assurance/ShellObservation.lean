-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.EffectBoundary
import Sinter.Perceus.ObservationFlow
import Sinter.Perceus.Structured

/-! Interpret the observation-flow check as an effect boundary for an
abstract shell probe. A concrete heap simulation still has to justify
the mapping from machine effects to these probes. -/
set_option autoImplicit false
namespace Sinter.Assurance.ShellObservation
open Core.Omni Perceus Perceus.ObservationFlow

/-- Emit a probe on the source side. The target retains a different
    state: a world and a private counter. No public event is spent. -/
def probe (i : Nat) : OmniTree ObservePtE Unit := trigger i

def interface (see : Nat → Bool) : Boundary Nat (Nat × Nat) :=
  Boundary.observing see (fun s t => s = t.1)

def silent (see : Nat → Bool) (i : Nat) :=
  ∀ s n, (interface see).At observe charge (fun _ _ => Eq)
    (probe i) (.ret ()) s (s,n)

theorem silent_iff (see : Nat → Bool) (i : Nat) :
    silent see i ↔ see i = false := by
  constructor
  · intro ok
    have safe : OmniWP observe (probe i) 0 (fun _ _ _ => True) :=
      .vis ⟨(),0,⟨[.observe i],0⟩,rfl,rfl⟩ (fun _ _ _ _ => .ret trivial)
    have h := Boundary.iff_post.mp (ok 0 0) safe
    cases h with
    | ret h =>
      obtain ⟨⟨_,_,_⟩,run,_,cov,_⟩ := h
      change Exec _ _ _ _ _ _ at run
      cases run with
      | vis step tail =>
        obtain ⟨rfl,rfl⟩ := step
        cases tail
        simpa [interface,Boundary.observing,Boundary.project,Boundary.visible,Grade.idle]
          using cov.1
  · intro absent s n Q wp
    cases wp with
    | vis _ all =>
      have k := all () s ⟨[.observe i],0⟩ ⟨rfl,rfl⟩
      cases k with
      | ret h =>
        refine .ret (h ((),(s,n),.idle) ⟨rfl,?_,rfl⟩)
        simp [interface,Boundary.observing,Boundary.project,Boundary.visible,
              Grade.idle,Grade.seq,Grade.covers,absent]

/-- Specify visibility independently of the solver's upper bound.
    An allowed probe must have an actual path to a whole use. -/
noncomputable def visible (s : Solution) (i : Nat) : Bool := by
  classical
  exact decide (∃ d, s.observes i d ∧ d.whole = true)

theorem checked (s : Solution) (i : Nat) (h : s.privateShell i = true) :
    silent (visible s) i := by
  apply (silent_iff ..).mpr
  simp only [visible,decide_eq_false_iff_not]
  rintro ⟨d,path,whole⟩
  exact Bool.noConfusion (whole.symm.trans (s.privateShell_backward h d path))

theorem required (s : Solution) (i : Nat) {d : Demand} (obs : s.observes i d)
    (whole : d.whole = true) : ¬ silent (visible s) i := by
  intro hide
  have absent := (silent_iff ..).mp hide
  simp only [visible,decide_eq_false_iff_not] at absent
  exact absent ⟨d,obs,whole⟩

/-- The actual local permission can only be granted by a checked
    solution of this body. Both names are justified in that same graph. -/
theorem permitted_pair (d : AnfFunDecl) (x y : AnfVar)
    (permit : (Structured.Sharing.localOnly.permit d).any
      (fun allow => allow x && allow y) = true) :
    ∃ s, solve? (ObservationGraph.isolated d) = some s ∧
      silent (visible s) x ∧ silent (visible s) y := by
  change (((solve? _).map Solution.shells).any (fun m => m[x]?.getD false) &&
    ((solve? _).map Solution.shells).any (fun m => m[y]?.getD false)) = true at permit
  cases h : solve? (ObservationGraph.isolated d) with
  | none => simp [h] at permit
  | some s =>
    rw [h] at permit
    exact ⟨s,rfl,checked s x (Bool.and_eq_true_iff.mp permit).1,
      checked s y (Bool.and_eq_true_iff.mp permit).2⟩

attribute [local instance] lexOrd

/-- The whole-table permission discharges probes at one caller's name.
    The callee's formal demands include every direct edge in this graph. -/
noncomputable def visibleIn (s : Solution) (m : AnfModule) (name : String) (x : Nat) : Bool := by
  classical
  exact decide (∃ d, s.observesBy (Structured.shellKey (m.funcs.toArray.map (·.name)))
    (name,x) d ∧ d.whole = true)

private theorem checkedIn (s : Solution) (m : AnfModule) (name : String) (x : Nat)
    (h : ((s.shellsBy (Structured.shellKey (m.funcs.toArray.map (·.name))))[(name,x)]?).getD false = true) :
    silent (visibleIn s m name) x := by
  apply (silent_iff ..).mpr
  simp only [visibleIn,decide_eq_false_iff_not]
  rintro ⟨d,path,whole⟩
  exact Bool.noConfusion (whole.symm.trans (s.shellsBy_backward _ h d path))

theorem permitted_across_calls (m : AnfModule) (d : AnfFunDecl) (x y : AnfVar)
    (permit : (Structured.shellPolicy (Structured.shellIndex m) d).any
      (fun allow => allow x && allow y) = true) :
    ∃ s, solve? (ObservationGraph.forSharing m) = some s ∧
      silent (visibleIn s m d.name) x ∧ silent (visibleIn s m d.name) y := by
  cases h : solve? (ObservationGraph.forSharing m) with
  | none => simp [Structured.shellPolicy,Structured.shellIndex,Thunk.get,h] at permit
  | some s =>
    simp [Structured.shellPolicy,Structured.shellIndex,Thunk.get,h] at permit
    exact ⟨s,rfl,checkedIn s m d.name x (by simpa using permit.1),
      checkedIn s m d.name y (by simpa using permit.2)⟩

end Sinter.Assurance.ShellObservation
