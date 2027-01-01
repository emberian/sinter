-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationBank
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace BankTest
open Lean Meta Elab Command Sinter.Elab Sinter.Core.Observation

-- A later request depends on an earlier answer. Replacing only the
-- producer at its function type preserves that dependency.
def sample (x : Nat) :=
  let xs := (Array.range (x%13)).map fun k => (k+x)%5
  let ys := Runs.compress xs
  ys.foldl (fun h v => (h*7+v)%257) ys.size

def adaptive (n : Nat) :=
  (List.range n).foldl (fun h i => (h + sample (h+i))%271) 11

-- Variable width, with a partial bucket at the final stopping point.
-- Accidental use of floor(length/width) loses the last observation.
def chunks (x : Nat) :=
  let xs := (Array.range (8+2*(x%7))).map fun k =>
    let j := k/(3+x%5)
    (j*j + j*x)%4
  let ys := Runs.compress xs
  ys.foldl (fun h v => (h*11+v)%1009) ys.size

def fixed (n : Nat) := (List.range n).foldl (fun h i => h + chunks i) 0

-- The generator need not depend on the query. This yields one row.
def single (x : Nat) :=
  let xs := (Array.range (x%11)).map fun k => k/2
  let ys := Runs.compress xs
  ys.foldl (fun h v => (h*3+v)%13) ys.size

def oneRow (n : Nat) := (List.range n).foldl (fun h i => h + single i) 0
def leftArray (n : Nat) := (Array.range n).foldl (fun h i => h + chunks i) 0
def reverseFold (n : Nat) := (List.range n).foldr (fun i h => h + chunks i) 0
def iterate (n : Nat) := Nat.repeat sample n 9

section
-- The threshold comparison must not use this ambient order.
local instance : LT Nat := ⟨fun _ _ => False⟩

run_cmd liftTermElabM do
  for (name,dst,rows,cap) in [(``adaptive,`BankTest.fast,5,12),
      (``fixed,`BankTest.shared,4,7),(``oneRow,`BankTest.one,1,5),
      (``leftArray,`BankTest.arr,4,7),(``reverseFold,`BankTest.rev,4,7),
      (``iterate,`BankTest.iter,5,12)] do
    let .defnInfo d ← getConstInfo name | throwError "expected a definition"
    let (v,h) ← ObservationBank.plan d
    let some table := v.find? (·.isAppOfArity ``Prepared.bank 5)
      | throwError "unprepared caller {name}"
    unless (← getNatValue? table.appFn!.appArg!) == some rows &&
        (← getNatValue? table.appArg!) == some cap do
      throwError "unexpected dimensions {table}"
    addAndCompile (.defnDecl {name := dst, type := d.type, value := v, levelParams := [], hints := .abbrev, safety := .safe})
    let type ← mkEq (mkConst d.name) (mkConst dst)
    addDecl (.thmDecl {name := dst.appendAfter "_link", levelParams := [], type, value := h})
    for ax in ← collectAxioms dst do
      unless name == ``leftArray && ax == ``propext do
        throwError "unexpected dependency {ax} for {name}"

end

example : adaptive = fast := fast_link
example : fixed = shared := shared_link
example : oneRow = one := one_link
#guard (List.range 45).all fun n =>
  adaptive n == fast n && fixed n == shared n && oneRow n == one n &&
  leftArray n == arr n && reverseFold n == rev n && iterate n == iter n

-- A bounded final residue need not determine the generator. A table
-- may also be too large even when each axis fits its separate budget.
def escape (x : Nat) :=
  let xs := (Array.range (x%7)).map fun k => (k + x/2)%3
  let ys := Runs.compress xs
  ys.foldl (fun h v => (h*7+v)%257) ys.size

def huge (x : Nat) :=
  let xs := (Array.range (x%512)).map fun k => (k+x)%32
  let ys := Runs.compress xs
  ys.foldl (fun h v => (h*7+v)%257) ys.size

def openLength (x : Nat) :=
  let xs := (Array.range x).map fun k => (k+x)%3
  let ys := Runs.compress xs
  ys.foldl (fun h v => (h*7+v)%257) ys.size

def tooMany (x : Nat) :=
  let xs := (Array.range (x%8)).map fun k => (k+x)%65
  let ys := Runs.compress xs
  ys.foldl (fun h v => (h*7+v)%257) ys.size

def a (n : Nat) := (List.range n).foldl (fun h i => h + escape i) 0
def b (n : Nat) := (List.range n).foldl (fun h i => h + huge i) 0
def c (n : Nat) := (List.range n).foldl (fun h i => h + openLength i) 0
def d (n : Nat) := (List.range n).foldl (fun h i => h + tooMany i) 0
def e (n : Nat) := (Array.range n).foldl (fun h i => h + chunks i) 0 1 n
def g (n : Nat) := Nat.repeat sample (n%2) 9

run_cmd liftTermElabM do
  for name in [``a,``b,``c,``d,``e,``g] do
    let .defnInfo defn ← getConstInfo name | throwError "expected a definition"
    unless ObservationBank.candidate (← getEnv) defn do throwError "failed to reach {name}"
    if (← observing? (ObservationBank.plan defn)).isSome then throwError "unexpected plan for {name}"
end BankTest
