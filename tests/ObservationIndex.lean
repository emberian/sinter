-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationIndex

set_option autoImplicit false
namespace IndexTest

def captured (input : List Nat) (keys : Array Nat) : Nat := Id.run do
  let xs := input.map (· + 7)
  let mut t := 0
  for k in keys do
    if k + 1 < xs.length then t := t + xs[k]! + xs[k+1]!
  return t

def parameter (shift : Nat) (xs : List String) (keys : List Nat) :=
  keys.foldl (fun s k => s + xs[k+shift]!.length) 0

def once (xs : List Nat) (i : Nat) := xs[i]!
def fixedKey (xs keys : List Nat) (i : Nat) := keys.map (fun _ => xs[i]!)
def residual (xs keys : List Nat) := (xs.reverse, keys.map fun i => xs[i]!)
def changing (rows : List (List Nat)) := rows.map fun row => row[row.length - 1]!
def vector (xs : Array Nat) (keys : List Nat) := keys.map fun i => xs[i]!

open Lean Meta Elab Command Sinter.Core.Observation Sinter.Elab in
run_cmd liftTermElabM do
  let g := ObservationIndex.strategy
  for name in [``captured,``parameter] do
    let .defnInfo d ← getConstInfo name | failure
    unless g.candidate (← getEnv) d do throwError "missed {name}"
    let (v,h) ← g.plan d
    let rec count (e : Expr) : Nat :=
      match e with
      | .app t u | .lam _ t u _ | .forallE _ t u _ => count t + count u
      | .letE _ t a b _ => count t + count a + count b
      | .proj _ _ t | .mdata _ t => count t
      | _ => if e.isConstOf ``List.toArray then 1 else 0
    unless count v == 1 && (v.find? (·.isConstOf ``Index.read)).isSome do
      throwError "expected exactly one array conversion in {name}"
    if (v.find? fun e => e.isConstOf ``GetElem?.getElem! || e.isConstOf ``List.length).isSome then
      throwError "list reader survived in {name}"
    let dst := name.appendAfter "Fast"
    let link := name.appendAfter "Link"
    Lean.addAndCompile (.defnDecl {
      name := dst, levelParams := [], type := d.type,
      value := v,hints := .abbrev,safety := .safe})
    let t ← mkEq (mkConst name) (mkConst dst)
    Lean.addDecl (.thmDecl {name := link,levelParams := [],type := t,value := h})
    for ax in ← collectAxioms link do
      unless ax == ``propext || ax == ``Quot.sound || (← collectAxioms name).contains ax do
        throwError "unexpected axiom {ax}"
  for name in [``once,``fixedKey,``residual,``changing,``vector] do
    let .defnInfo d ← getConstInfo name | failure
    if (← observing? (g.plan d)).isSome then throwError "unexpected table in {name}"

example : captured = capturedFast := capturedLink
example : parameter = parameterFast := parameterLink
example (xs : List Nat) (i : Nat) (miss : xs.length ≤ i) :
    Sinter.Core.Observation.Index.read xs.toArray i = xs[i]! := by
  unfold Sinter.Core.Observation.Index.read
  rw [dite_eq_right (Nat.not_lt.mpr miss : ¬ i < xs.toArray.size)]

#guard capturedFast [1,2,3] #[0,1,2,3] == 36
#guard capturedFast [] #[1,2] == 0
#guard parameterFast 1 ["abc","λ","ββ"] [0,1,1] == 5
end IndexTest
