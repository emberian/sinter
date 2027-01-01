-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationDriver
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace SplitTest
open Sinter.Elab ObservationSplit ObservationTuning Lean Meta Elab Command

private def row (i : Nat) (copy : Bool := false) : Row :=
  ⟨i,s!"{i}",50,if copy then some "0" else none, #[],0⟩
private def images := #[row 0,row 1,row 2 true]
private def inputs := #[101,1,1001]
private def costs := #[#[100,10,1000],#[50,50,50],#[0,0,0]]

-- The duplicate has impossible zero cost. It cannot define a baseline,
-- earn a place in a dispatcher, or be selected as an implementation.
#guard (ObservationSplit.decide inputs images costs).toOption == some ⟨1,50000,some ⟨46,0,1⟩,10000⟩
#guard (ObservationSplit.decide #[1,101,1001] images #[#[10,100,1000],#[50,50,50],#[0,0,0]]).toOption ==
  (ObservationSplit.decide inputs images costs).toOption
#guard (ObservationSplit.decide #[1,1] images #[#[10,10],#[50,50],#[1,1]]).toOption == some ⟨0,10000,none,10000⟩
#guard (ObservationSplit.decide #[1,1] images #[#[10,10],#[50,50],#[1,1]] true).toOption == some ⟨1,50000,none,50000⟩
#guard (ObservationSplit.decide inputs images #[#[1],#[2],#[3]]).toOption.isNone
#guard (medians #[1,2] #[#[0,9],#[1,9],#[2,8],#[7,9],#[8,1],#[20,8]]).toOption == some #[9,17]
#guard (ObservationDriver.parse ["A","--entry","q","--tune-split","--tune","2","--tune","2","-o","x"]).toOption.isNone
#guard (ObservationDriver.parse ["A","--entry","q","--tune","2","--tune-split","--tune","3","-o","x"]).toOption.any (·.split)

def value (x : Nat) := (([3,2,7,1] : List Nat).zipIdx (x % 4)).foldl (fun a p => a + p.2 * p.1) 0
def unrelated (x : Nat) := x + 100

-- Exercise the exact kernel checker used after timing, independently
-- of noisy timings. An inadmissible arm must never be published.
run_cmd liftTermElabM do
  let r ← ObservationAuto.optimize ``value `SplitTest.pick {explore := true}
  let m : ObservationAuto.Manifest := ⟨r,#[],#[],#[]⟩
  let accepted ← observing? (m.switch `Init ``unrelated r.selected 46)
  if accepted.isSome then throwError "accepted a name outside the proven alternatives"
  discard <| m.switch `Init ``value r.selected 46

example : value = pick_dispatch := pick_dispatch_link
example : pick_dispatch 45 = value 45 := by decide +kernel
example : pick_dispatch 46 = value 46 := by decide +kernel
end SplitTest
