-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.ObservationFeedback
set_option autoImplicit false

namespace Sinter.Core.Observation.FeedbackTest
open Sinter.Core.Omni Feedback

abbrev Flags := Bool × Bool

/-- Report the current state, then rotate the flags and optionally
    complement the bit moving into the second position. -/
def rotate (x : Flags) (i : Bool) : Flags × Flags := (x,x.2,xor x.1 i)
def parity (x : Flags) := xor x.1 x.2
def states : List Flags := [(false,false),(false,true),(true,false),(true,true)]
def inputs := [false,true]

theorem total : ∀ x, x ∈ states := by
  rintro ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem allInputs : ∀ x, x ∈ inputs := by intro x; cases x <;> decide

/-- One bit suffices for the next visible answer. -/
theorem first (x : Flags) (i : Bool) :
    Answers (E := ObservePtE) (.ret (rotate x i)) (fun r => r.1.1) (.ret x.1) :=
  Answers.pure rfl

theorem conflict :
    conflict? rotate Prod.fst Prod.fst states inputs =
      some ((false,false),(false,true),false) := by decide +kernel

/-- The conflict above has a public witness two turns long. -/
theorem distinguish :
    replies rotate Prod.fst (false,false) [false,false] = [false,false] ∧
    replies rotate Prod.fst (false,true) [false,false] = [false,true] := by decide +kernel

/-- The second answer requires the hidden bit. In fact, every stable
    representation for this observer distinguishes all four states. -/
theorem full_state {B : Type} {save : Flags → B} (h : Stable rotate Prod.fst save) :
    Function.Injective save := by
  intro x y eq
  have trace : [x.1,x.2] = [y.1,y.2] :=
    replies_eq rotate Prod.fst save h eq [false,false]
  exact Prod.ext (List.cons.inj trace).1 (List.cons.inj (List.cons.inj trace).2).1

theorem reject : ¬ Nonempty (Feedback (source (E := ObservePtE) rotate (false,false))
    Prod.fst Prod.fst) := by
  rintro ⟨d⟩
  have inj := full_state (necessary rotate Prod.fst Prod.fst d)
  exact (by decide : (false,false) ≠ (false,true)) (inj rfl)

theorem rejected :
    (synthesize? (E := ObservePtE) rotate Prod.fst Prod.fst (false,false)
      states inputs total allInputs).isSome = false := by decide +kernel

/-- Change only the question. One parity bit now suffices forever. -/
def small := synthesize? (E := ObservePtE) rotate parity parity (false,false)
  states inputs total allInputs

theorem accepted : small.isSome = true := by decide +kernel

def compressed := small.get accepted

theorem updated (b i : Bool) : compressed.turn b i = .ret (b,xor b i) := by
  cases b <;> cases i <;> rfl

theorem open_client {S : Type} (h : Handler ObservePtE S) :
    OpenRefines h (wrapMod id parity (source rotate (false,false))) compressed.machine :=
  compressed.openRefines h

end Sinter.Core.Observation.FeedbackTest
