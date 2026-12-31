-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationDispatch

set_option autoImplicit false
namespace Sinter.Core.Observation.DispatchTest
open Sinter.Core.Omni

structure Request where
  useLeft : Bool
  x : Nat
  y : Nat

def value (i : Request) := if i.useLeft then i.x else i.y
def source (i : Request) : OmniTree ObservePtE Nat := .vis (value i) fun _ => .ret (value i)

/-- The preferred arm keeps its own field and adds a fallback payload
    when the other field is requested. -/
def primary (chooseX : Bool) : Plan source id where
  Input := Nat × Option Nat
  project i :=
    if chooseX then (i.x, if i.useLeft then none else some i.y)
    else (i.y, if i.useLeft then some i.x else none)
  run p := .vis (p.2.getD p.1) fun _ => .ret (p.2.getD p.1)
  correct := by
    rintro ⟨b,x,y⟩
    cases b <;> cases chooseX <;> exact Answers.id _

abbrev left := primary true
abbrev right := primary false

def keep (i : Request) := (i.useLeft, value i)

/-- No space is needed for the inactive payload. -/
def split : Plan.Dispatch keep Request.useLeft left right :=
  .ofBranches Prod.fst (fun k _ => (k.2,none)) (fun k _ => (k.2,none)) (fun _ => rfl)
    (by rintro ⟨b,x,y⟩ h; cases b <;> first | rfl | contradiction)
    (by rintro ⟨b,x,y⟩ h; cases b <;> first | rfl | contradiction)

theorem reduced :
    split.route (true,8) = .inl ((8,none) : Nat × Option Nat) ∧
    split.route (false,9) = .inr ((9,none) : Nat × Option Nat) :=
  ⟨rfl,rfl⟩

/-- Both global reconstruction requirements would be too strong. -/
theorem neither_global :
    (¬ ∃ f : Bool × Nat → left.Input, ∀ i, f (keep i) = left.project i) ∧
    (¬ ∃ f : Bool × Nat → right.Input, ∀ i, f (keep i) = right.project i) := by
  constructor
  · exact cannot_decode (f := keep) (x := ⟨false,0,8⟩) (y := ⟨false,1,8⟩)
      rfl (fun h => Nat.zero_ne_one (congrArg Prod.fst h))
  · exact cannot_decode (f := keep) (x := ⟨true,8,0⟩) (y := ⟨true,8,1⟩)
      rfl (fun h => Nat.zero_ne_one (congrArg Prod.fst h))

def recovered : Plan.Dispatch keep Request.useLeft left right :=
  .ofStable (fun k => ⟨k.1,k.2,k.2⟩)
    (by rintro ⟨b,x,y⟩; cases b <;> rfl) split.stable

theorem agrees (i : Request) :
    recovered.route (keep i) = split.route (keep i) :=
  (recovered.correct i).trans (split.correct i).symm

theorem client {R : Type} (k : Nat → OmniTree ObservePtE R) (i : Request) :
    (source i).bind k =
      (split.delayed.run (split.delayed.project i)).bind k :=
  split.delayed.correct i R k

/-- Identical plans can still give rise to a branch whose tag cannot be
    recovered from their common projection. -/
def minimal : Plan source id where
  Input := Nat
  project := value
  run n := .vis n fun _ => .ret n
  correct _ := Answers.id _

theorem tag_missing :
    ¬ Nonempty (Plan.Dispatch value Request.useLeft minimal minimal) := by
  rintro ⟨d⟩
  have impossible : true = false :=
    (d.stable ⟨true,8,9⟩ ⟨false,9,8⟩ rfl).1
  contradiction

/-- If only the interaction tree matters, the selector can instead be
    eliminated altogether. -/
theorem tag_irrelevant (i : Request) :
    let p := Plan.select Request.useLeft minimal minimal
    p.run (p.project i) = minimal.run (minimal.project i) :=
  (answers_iff.mp ((Plan.select Request.useLeft minimal minimal).correct i)).symm.trans
    (answers_iff.mp (minimal.correct i))

/-- A selector computed from the carrier alone cannot recover a missing
    argument on its active branch. -/
theorem active_missing :
    ¬ Nonempty (Plan.Dispatch Request.useLeft Request.useLeft left right) := by
  rintro ⟨d⟩
  have h := (d.stable ⟨true,0,8⟩ ⟨true,1,8⟩ rfl).2.1 rfl
  exact Nat.zero_ne_one (congrArg Prod.fst h)

/-- The dead encoder is discharged by the impossible selector result. -/
def unreachable : Plan.Dispatch value (fun _ => true) minimal left :=
  .ofBranches (fun _ => true) (fun n _ => n)
    (fun _ h => nomatch h) (fun _ => rfl) (fun _ _ => rfl) (fun _ h => nomatch h)

example (i : Request) : unreachable.route (value i) = .inl (value i) := rfl

/-- The counterexample reports the inputs, including the erased selector. -/
theorem diagnostic :
    letI : DecidableEq minimal.Input := (inferInstance : DecidableEq Nat)
    let a : Request := ⟨true,8,9⟩
    let b : Request := ⟨false,9,8⟩
    Plan.Dispatch.collision? [a,b] value Request.useLeft minimal minimal = some (a,b) := by
  rfl

/-- An active payload mismatch survives a fixed selector. Saving only
    the active value and tag removes that conflict. -/
theorem payload_diagnostic :
    letI : DecidableEq left.Input := (inferInstance : DecidableEq (Nat × Option Nat))
    letI : DecidableEq right.Input := (inferInstance : DecidableEq (Nat × Option Nat))
    let a : Request := ⟨true,8,9⟩
    let b : Request := ⟨true,9,9⟩
    let c : Request := ⟨true,8,2⟩
    Plan.Dispatch.collision? [a,b,c] Request.useLeft Request.useLeft left right = some (a,b) ∧
      Plan.Dispatch.collision? [a,b,c] keep Request.useLeft left right = none := by
  exact ⟨rfl,rfl⟩

end Sinter.Core.Observation.DispatchTest
