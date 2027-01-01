-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationSort

set_option autoImplicit false
namespace SortTest

def direct (xs : List Nat) := (xs.mergeSort (· ≤ ·)).eraseDups
def keyed (xs : List (Nat × String)) := xs.mergeSort (fun x y => x.1 ≤ y.1)
def backward (xs : List Nat) := xs.mergeSort (· ≥ ·)
def unstable (xs : List Nat) := xs.mergeSort (· < ·)
def custom (xs : List Nat) := xs.mergeSort (fun a b => (a+1) % 10 ≤ (b+1) % 10)
def hidden (xs : List Nat) := xs
@[implemented_by hidden] def redirected (xs : List Nat) := xs.mergeSort (· ≤ ·)

open Lean Meta Elab Command Sinter.Elab in
run_cmd liftTermElabM do
  let g := ObservationSort.strategy
  for name in [``direct,``keyed] do
    let .defnInfo d ← getConstInfo name | failure
    let (v,h) ← g.plan d
    if (v.find? (·.isConstOf ``List.mergeSort)).isSome then throwError "sort survived in {name}"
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
  for name in [``backward,``unstable,``custom,``redirected] do
    let .defnInfo d ← getConstInfo name | failure
    if (← observing? (g.plan d)).isSome then throwError "unexpected replacement in {name}"

example : direct = directFast := directLink
example : keyed = keyedFast := keyedLink
#guard directFast [] == []
#guard directFast [9,8,8,7,7,6,6,5,4,3] == [3,4,5,6,7,8,9]
#guard keyedFast [(2,"a"),(1,"x"),(2,"b"),(1,"y")] ==
  [(1,"x"),(1,"y"),(2,"a"),(2,"b")]

-- A globally affordable large move and a reverse order that must fall back.
open Sinter.Core.Observation.Sort
#guard probe (fun a b : Nat => decide (a ≤ b)) 7 [] [5,4,3,2,1,0,9] ==
  some [0,1,2,3,4,5,9]
#guard probe (fun a b : Nat => decide (a ≤ b)) 5 [] [0,1,2,3,4] == none
#guard keyedFast [(6,"a"),(5,"b"),(5,"c"),(4,"d"),(3,"e"),(2,"f")] ==
  [(2,"f"),(3,"e"),(4,"d"),(5,"b"),(5,"c"),(6,"a")]
end SortTest
