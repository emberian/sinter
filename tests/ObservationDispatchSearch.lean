-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationFinite
import tests.observations.Derived
import tests.observations.Reuse

set_option autoImplicit false
namespace DispatchSearch
open Sinter.Core.Observation.Difference

def closed (k i j n : Nat) := Trial.free (seed k) i j n
def unrestricted (s : State) (n : Nat) := Trial.free s 2 3 n
def shifted (n x : Nat) := Reuse.lookup (n+1+1) (fun i => x+i*i) (x%(n+1)+1)
def entry (s : State) (x : Nat) :=
  (closed 11 3 4 x, unrestricted s x, shifted 8 x)
synthesize_observations_for entry

example : closed = closed_abduced := closed_abduced_correct
example : shifted = shifted_abduced := shifted_abduced_correct
example (n x : Nat) : shifted_abduced n x =
    some (x+(x%(n+1)+1)*(x%(n+1)+1)) := rfl
open Lean in
run_cmd do
  let rules := (Compiler.CSimp.ext.getState (← getEnv)).map
  if (rules.find? ``unrestricted).isSome then
    throwError "a sibling's known seed must not discharge this caller's obligation"
end DispatchSearch
