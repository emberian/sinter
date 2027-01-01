-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationUnique

set_option autoImplicit false
namespace UniqueTest

def direct (xs : List Nat) := (xs.mergeSort (· ≤ ·)).eraseDups
def staged (xs : List Nat) :=
  let sorted := xs.mergeSort (· ≤ ·)
  sorted.eraseDups

def unsorted (xs : List Nat) := xs.eraseDups
def shared (xs : List Nat) :=
  let sorted := xs.mergeSort (· ≤ ·)
  (sorted,sorted.eraseDups)
def descending (xs : List Nat) := (xs.mergeSort (· ≥ ·)).eraseDups
def different (xs : List Nat) :=
  letI : BEq Nat := ⟨fun x y => (x % 2) == (y % 2)⟩
  (xs.mergeSort (· ≤ ·)).eraseDups

open Lean Meta Elab Command Sinter.Core.Observation Sinter.Elab in
run_cmd liftTermElabM do
  let g := ObservationUnique.strategy
  for name in [``direct,``staged] do
    let .defnInfo d ← getConstInfo name | failure
    let (v,h) ← g.plan d
    unless (v.find? (·.isConstOf ``Unique.unique)).isSome do throwError "missed {name}"
    if (v.find? (·.isConstOf ``List.eraseDups)).isSome then throwError "membership scan survived"
    let dst := name.appendAfter "Fast"
    let link := name.appendAfter "Link"
    Lean.addAndCompile (.defnDecl {
      name := dst, levelParams := [], type := d.type,
      value := v, hints := .abbrev, safety := .safe})
    let t ← mkEq (mkConst name) (mkConst dst)
    Lean.addDecl (.thmDecl {name := link, levelParams := [], type := t, value := h})
    for ax in ← collectAxioms link do
      unless ax == ``propext || ax == ``Quot.sound || (← collectAxioms name).contains ax do
        throwError "unexpected axiom {ax}"
  for name in [``unsorted,``shared,``descending,``different] do
    let .defnInfo d ← getConstInfo name | failure
    if (← observing? (g.plan d)).isSome then throwError "unexpected replacement in {name}"

example : direct = directFast := directLink
example : staged = stagedFast := stagedLink
#guard stagedFast [] == []
#guard stagedFast [9,9,9] == [9]
#guard directFast [2,5,2,0,1,2,3,0,5] == [0,1,2,3,5]
#guard unsorted [1,2,1] == [1,2]
end UniqueTest
