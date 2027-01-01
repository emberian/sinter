-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAuto

set_option autoImplicit false
namespace AutoTest
open Lean Meta Elab Command Sinter.Elab.ObservationAuto

-- No knowledge of the hidden lookup or recursive helper is supplied
-- at the request site.
def charge (x : Nat) :=
  (([x+1,3,0,7] : List Nat).drop (x % 4)).head?.getD 13

def step (n s : Nat) := charge (s+n) + s
def walk : Nat → Nat → Nat
  | 0, s => s
  | n+1,s => walk n (step n s)
def entry (n : Nat) := walk n 11

optimize_observations entry as direct
example : entry = direct := direct_link

-- The same entry remains untouched after a bounded miss. A stopped
-- search is separate from one that visited all reachable definitions.
def identity (n : Nat) := n
run_cmd liftTermElabM do
  let stop ← optimize ``entry `AutoTest.stop {attempts := 0}
  unless stop.truncated && stop.cuts.isEmpty && stop.selected == ``entry &&
      !(← getEnv).contains `AutoTest.stop do throwError "incorrect cutoff"
  let miss ← optimize ``identity `AutoTest.absent
  unless !miss.truncated && miss.link.isNone && miss.selected == ``identity do
    throwError "incorrect miss"
  if ((Compiler.CSimp.ext.getState (← getEnv)).map.find? ``charge).isSome then
    throwError "search published a global replacement"

-- A reusable equation can answer a non-finite observation as well.
def combine (xs : List Nat) := (xs.map Nat.succ).reverse
theorem first (xs : List Nat) : combine xs = xs.reverse.map Nat.succ := by
  simp [combine,List.map_reverse]
register_observation_laws [first]
def client (xs : List Nat) := combine xs
optimize_observations client as mapped
example : client = mapped := mapped_link

end AutoTest

namespace AutoTest
-- The head screen is allowed to save work only on impossible routes.
-- Sorting and deduplicating compete here. Their different helper modules
-- must be discovered independently, even when paths are shared.
def distinct (xs : List Nat) := (xs.mergeSort (· ≤ ·)).eraseDups

open Lean Meta Elab Command Sinter.Elab.ObservationAuto in
run_cmd liftTermElabM do
  let m ← manifest `Init ``distinct `AutoTest.indexed {explore := true} 4
  for tag in ["_sort", "_unique"] do
    unless m.plan.trials.any (fun t => t.strategy == tag && t.candidate.isSome) do
      throwError "missing eligible proposal {tag}"
  let mut inputs := #[m.inputs]
  for v in m.alternatives do
    if let .ok (_,files) := v.linked then inputs := inputs.push files
  unless inputs.size ≥ 2 do throwError "expected two reachable implementations"
  for name in [`Sinter.Core.ObservationSort, `Sinter.Core.ObservationUnique] do
    let path := (← findOLean name).toString
    if m.originalInputs.contains path || !inputs.any (·.contains path) then
      throwError "wrong helper dependencies for {name}"
  for files in inputs do
    unless files.toList.eraseDups.length == files.size do throwError "duplicate compiler input"

end AutoTest
