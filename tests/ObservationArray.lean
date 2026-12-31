-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationFinite
import Sinter.Core.ObservationArray

set_option autoImplicit false
namespace ArrayObservationTest

/-- The client only reads the total. The next turn also needs the length
    of the previous history, even if no input has been read yet. -/
def advance (state : Nat × Array Nat) (x : Nat) :=
  (state.1 + state.2.size + x, state.2.push x)

def process (xs : Array Nat) (lo hi seed : Nat) : Nat :=
  (xs.foldl advance (seed, #[]) lo hi).1

synthesize_observations_for process
example : process = process_recurrence := process_recurrence_correct
example (xs : Array Nat) (lo hi seed : Nat) :
    process_recurrence xs lo hi seed =
      (xs.foldl (fun p x => (p.1 + p.2 + x, p.2 + 1)) (seed, 0) lo hi).1 := rfl

#guard process_recurrence #[4,7,10,20] 1 3 8 == 26
#guard process_recurrence #[4,7,10,20] 1 99 8 == 48
#guard process_recurrence #[4,7,10,20] 2 2 8 == 8
#guard process_recurrence #[4,7,10,20] 10 2 8 == 8
#guard process_recurrence #[] 0 40 8 == 8

/-- Array order matters. The inner consumer reads the entire growing
    buffer, so one projected turn can supply it immediately on push. -/
def digits (xs : Array Nat) : Nat :=
  let ys := xs.foldl (fun a x => a.push (x+1)) (#[] : Array Nat)
  ys.foldl (fun a x => 10*a+x) 0

synthesize_recurrence digits as fused
example : digits = fused := fused_correct
example (xs : Array Nat) : fused xs = xs.foldl (fun a x => 10*a+(x+1)) 0 := rfl
#guard fused #[0,1,2] == 123
#guard fused #[2,1,0] == 321

-- Keep the public materializing path for an escaping history.
def keep (xs : Array Nat) := xs.foldl advance (1, #[])
synthesize_observations_for keep
run_cmd do
  unless ((Lean.Compiler.CSimp.ext.getState (← Lean.getEnv)).map.find? ``keep).isNone do
    throwError "unexpected rewrite of a returned history"

end ArrayObservationTest

def arrayEntry (n : Nat) := ArrayObservationTest.process (Array.range n) 1 (n+2) 9
