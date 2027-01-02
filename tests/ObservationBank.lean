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
def twice (n : Nat) :=
  (List.range n).foldl (fun h i => let j := i+1; h + chunks i + chunks j) 0
def reused (n : Nat) := (List.range n).foldl (fun h i => let v := chunks i; h + v + v) 0
def empty (n : Nat) := (List.range n).foldl (fun h _ => h + sample 0) 0

-- The same four generator classes as chunks, but longer stopping points.
def dense (x : Nat) :=
  let xs := (Array.range (17+x%4)).map fun i => (i*i + i*x)%4
  let ys := Runs.compress xs
  ys.foldl (fun h v => (h*11+v)%1009) ys.size

def long (n : Nat) := (List.range n).foldl (fun h i => h + dense i) 0

-- The generator need not depend on the query. This yields one row.
def single (x : Nat) :=
  let xs := (Array.range (x%11)).map fun k => k/2
  let ys := Runs.compress xs
  ys.foldl (fun h v => (h*3+v)%13) ys.size

def oneRow (n : Nat) := (List.range n).foldl (fun h i => h + single i) 0
def leftArray (n : Nat) := (Array.range n).foldl (fun h i => h + chunks i) 0
def reverseFold (n : Nat) := (List.range n).foldr (fun i h => h + chunks i) 0
def iterate (n : Nat) := Nat.repeat sample n 9
def back (n : Nat) := (List.range n).foldr (fun i h => (h + sample (h+i))%271) 11
def arrayBatch (n : Nat) := (Array.range n).foldl (fun h i => (h + sample (h+i))%271) 11

-- Count occurrences, not distinct expression nodes. The compiler must
-- not sink a table construction into a repeatedly called step.
private partial def tables (e : Expr) : Nat :=
  if e.isAppOfArity ``Prepared.bank 5 then 1 else
  match e with
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => tables b
  | .letE _ _ v b _ | .app v b => tables v + tables b
  | _ => 0

section
-- The threshold comparison must not use this ambient order.
local instance : LT Nat := ⟨fun _ _ => False⟩

run_cmd liftTermElabM do
  for (name,dst,rows,cap) in [(``adaptive,`BankTest.fast,5,12),
      (``fixed,`BankTest.shared,4,7),(``oneRow,`BankTest.one,1,5),
      (``twice,`BankTest.paired,4,7),(``long,`BankTest.densePlan,4,20),
      (``reused,`BankTest.reusedPlan,4,7),(``empty,`BankTest.emptyPlan,5,12),
      (``back,`BankTest.onlineBack,5,12),(``arrayBatch,`BankTest.onlineArray,5,12),
      (``leftArray,`BankTest.arr,4,7),(``reverseFold,`BankTest.rev,4,7),
      (``iterate,`BankTest.iter,5,12)] do
    let .defnInfo d ← getConstInfo name | throwError "expected a definition"
    let (v,h) ← ObservationBank.plan d
    unless tables v == 1 do throwError "wrong number of tables for {name}"
    let some table := v.find? (·.isAppOfArity ``Prepared.bank 5)
      | throwError "unprepared caller {name}"
    unless (← getNatValue? table.appFn!.appArg!) == some rows &&
        (← getNatValue? table.appArg!) == some cap do
      throwError "unexpected dimensions {table}"
    addAndCompile (.defnDecl {name := dst, type := d.type, value := v, levelParams := [], hints := .abbrev, safety := .safe})
    let type ← mkEq (mkConst d.name) (mkConst dst)
    addDecl (.thmDecl {name := dst.appendAfter "_link", levelParams := [], type, value := h})
    for ax in ← collectAxioms (dst.appendAfter "_link") do
      unless [``propext,``Quot.sound].contains ax do
        throwError "unexpected proof dependency {ax} for {name}"
    for ax in ← collectAxioms dst do
      unless [``leftArray,``arrayBatch].contains name && ax == ``propext do
        throwError "unexpected dependency {ax} for {name}"

end

example : adaptive = fast := fast_link
example : fixed = shared := shared_link
example : oneRow = one := one_link
example : twice = paired := paired_link
example : long = densePlan := densePlan_link
example : back = onlineBack := onlineBack_link
example : arrayBatch = onlineArray := onlineArray_link
#guard (List.range 45).all fun n =>
  adaptive n == fast n && fixed n == shared n && oneRow n == one n &&
  leftArray n == arr n && reverseFold n == rev n && iterate n == iter n &&
  twice n == paired n && long n == densePlan n &&
  arrayBatch n == onlineArray n && back n == onlineBack n

-- Inspect the actual tests in the generated bodies. Four rows no longer
-- imply a common threshold. Both numbers of questions and lengths matter.
run_cmd liftTermElabM do
  for (name,cutoff) in [(``shared,18),(``arr,18),(``rev,18),(``reusedPlan,18),
                         (``paired,10),(``densePlan,9),(``one,7)] do
    let .defnInfo d ← getConstInfo name | failure
    for (n,want) in [(cutoff-1,false),(cutoff,true)] do
      let body := (mkApp d.value (mkNatLit n)).headBeta
      let some test := body.find? (·.isAppOfArity ``Prepared.worth 5)
        | throwError "missing extent test at {name}"
      unless ← isDefEq test (toExpr want) do throwError "incorrect guard at {name} {n}"
  let .defnInfo zero ← getConstInfo ``emptyPlan | failure
  let body := (mkApp zero.value (mkNatLit (2^60))).headBeta
  let some test := body.find? (·.isAppOfArity ``Prepared.worth 5) | failure
  unless ← isDefEq test (toExpr false) do throwError "empty queries should never prepare"
  for name in [``fast,``iter,``onlineBack,``onlineArray] do
    let .defnInfo d ← getConstInfo name | failure
    unless d.value.isLambda && d.value.bindingBody!.isAppOf ``Prepared.schedule do
      throwError "adaptive query was replayed ahead of time"

-- Deliberately distinguish direct and prepared steps to observe when
-- switching occurs. One remaining query cannot repay a four-unit bank.
private def policy (n : Nat) :=
  Prepared.schedule (fun s _ => s+1) (fun _ s _ => s+10) (fun _ _ => 1) n 0 4 0 2
#guard policy 5 == 5 && policy 6 == 24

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
def gated (n : Nat) :=
  (List.range n).foldl (fun h i => if i == 0 then h + chunks i else h) 0

run_cmd liftTermElabM do
  for name in [``a,``b,``c,``d,``e,``g,``gated] do
    let .defnInfo defn ← getConstInfo name | throwError "expected a definition"
    unless ObservationBank.candidate (← getEnv) defn do throwError "failed to reach {name}"
    if (← observing? (ObservationBank.plan defn)).isSome then throwError "unexpected plan for {name}"
end BankTest

namespace BankTest
open Lean Meta Elab Command Sinter.Elab Sinter.Core.Observation

def aliases (n : Nat) :=
  let count := n
  let xs := List.range count
  let f := chunks
  xs.foldl (fun h i => h + f i) 0

def deep (n : Nat) :=
  (List.range n).foldl (fun h i => h + chunks i + 0 + 0 + 0 + 0 + 0 + 0 + 0) 0

def discarded (n : Nat) :=
  (List.range n).foldl (fun h i => let _unused := tooMany i; h + chunks i) 0

def invalidFirst (n : Nat) := (List.range n).foldl (fun h i => h + tooMany i + chunks i) 0
def invalidLast (n : Nat) := (List.range n).foldl (fun h i => h + chunks i + tooMany i) 0

def denseFirst (n : Nat) := (List.range n).foldl (fun h i => h + dense i + chunks i) 0
def denseLast (n : Nat) := (List.range n).foldl (fun h i => h + chunks i + dense i) 0

def sharedRange (n : Nat) :=
  let xs := List.range n
  xs.foldl (fun h i => h + chunks i) xs.length

def deadOnly (n : Nat) :=
  (List.range n).foldl (fun h i => let _unused := dense i; h+i) 0

-- Each width is determined by the selected producer. A live but
-- unprepared sibling must survive. An unused one must not pay for a table.
run_cmd liftTermElabM do
  for (name,cap,other) in [(``aliases,7,none),(``deep,7,none),(``discarded,7,none),
      (``invalidFirst,7,some ``tooMany),(``invalidLast,7,some ``tooMany),
      (``denseFirst,20,some ``chunks),(``denseLast,20,some ``chunks)] do
    let .defnInfo d ← getConstInfo name | failure
    let (v,h) ← ObservationBank.plan d
    let some table := v.find? (·.isAppOfArity ``Prepared.bank 5) | failure
    unless tables v == 1 && (← getNatValue? table.appArg!) == some cap do
      throwError "wrong table for {name}"
    if let some sibling := other then
      unless v.getUsedConstants.contains sibling do throwError "lost sibling {sibling}"
    else if v.getUsedConstants.contains ``tooMany then
      throwError "dead producer still evaluated"
    let type ← mkEq (mkConst name) v
    addDecl (.thmDecl {name := name.appendAfter "_checked",levelParams := [],type,value := h})
  for name in [``sharedRange,``deadOnly] do
    let .defnInfo d ← getConstInfo name | failure
    if (← observing? (ObservationBank.plan d)).isSome then
      throwError "copied range or charged unused query in {name}"

end BankTest

namespace BankTest
open Lean Meta Elab Command Sinter.Elab

-- A discarded call with a compound, unscreened argument stays strict.
-- A conditional occurrence does not compete with a guaranteed one.
def slowArg (i : Nat) := (List.range i).length
def compound (n : Nat) :=
  (List.range n).foldl (fun h i => let _unused := tooMany (slowArg i); h + chunks i) 0
def conditional (n : Nat) :=
  (List.range n).foldl (fun h i => (if i == 0 then dense i else h) + chunks i) 0

run_cmd liftTermElabM do
  for (name,kept) in [(``compound,``slowArg),(``conditional,``dense)] do
    let .defnInfo d ← getConstInfo name | failure
    let (v,h) ← ObservationBank.plan d
    unless v.getUsedConstants.contains kept && !v.getUsedConstants.contains ``chunks do
      throwError "wrong strictness at {name}"
    let type ← mkEq (mkConst name) v
    addDecl (.thmDecl {name := name.appendAfter "_checked",levelParams := [],type,value := h})
end BankTest
