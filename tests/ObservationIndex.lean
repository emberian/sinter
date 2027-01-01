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

def nth {α : Type} : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n+1 => nth xs n

def fromReader (xs : List Char) (keys : List Nat) :=
  keys.map fun i => nth xs i

def fromOption (xs : List String) (keys : Array Nat) :=
  keys.foldl (fun n i => if (xs[i]?).isSome then n + 1 else n) 0

def wrong : List Nat → Nat → Option Nat
  | [], _ => none
  | _ :: _, 0 => none
  | _ :: xs, n+1 => wrong xs n

@[implemented_by wrong] def disguised : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n+1 => disguised xs n

def wrongClient (xs keys : List Nat) := keys.map fun i => wrong xs i
def disguisedClient (xs keys : List Nat) := keys.map fun i => disguised xs i

open Lean Meta Elab Command Sinter.Core.Observation Sinter.Elab in
run_cmd liftTermElabM do
  let g := ObservationIndex.strategy
  for name in [``captured,``parameter,``fromReader,``fromOption] do
    let .defnInfo d ← getConstInfo name | failure
    unless g.candidate (← getEnv) d do throwError "missed {name}"
    let (v,h) ← g.plan d
    let rec count (e : Expr) : Nat :=
      match e with
      | .app t u | .lam _ t u _ | .forallE _ t u _ => count t + count u
      | .letE _ t a b _ => count t + count a + count b
      | .proj _ _ t | .mdata _ t => count t
      | _ => if e.isConstOf ``List.toArray then 1 else 0
    let op := if name == ``fromReader || name == ``fromOption then ``Index.read? else ``Index.read
    unless count v == 1 && (v.find? (·.isConstOf op)).isSome do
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
  for name in [``once,``fixedKey,``residual,``changing,``vector,``wrongClient,``disguisedClient] do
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
example : fromReader = fromReaderFast := fromReaderLink
example : fromOption = fromOptionFast := fromOptionLink
#guard fromReaderFast ['a','β'] [0,1,2,2^80] == [some 'a',some 'β',none,none]
#guard fromReaderFast [] [0] == [none]
#guard fromOptionFast ["hi","λ"] #[1,2,0,2^80] == 2
end IndexTest
