-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationGuard

set_option autoImplicit false
namespace GuardTest
open Lean Meta Elab Command Sinter.Elab ObservationGuard

-- The residue is only visible inside a callback. The second argument
-- must stay symbolic in every specialized branch.
def select (f : Nat → Nat) (a : Nat) := if f 2 < f 4 then a + 2 else a
def use (x y : Nat) := select (fun i => (i+x)%7) y
def mul (x y : Nat) := select (fun i => (x*i)%7) y

-- All rows, including the wrap, must agree with a proposed counter.
def reassemble (n : Nat) :=
  ([7,n%128,11] : List Nat).foldl (fun s i => (s*97+i)%499) 0
def striped (n : Nat) :=
  let a := n%128
  match (if n%8 == 3 then some a else none) with
  | some y => y+4
  | none => 12

-- A late anomaly must defeat the obvious affine fit.
def exceptionAtEnd (n : Nat) :=
  if n%64 == 63 then 91 else n%64*5
def falling (n : Nat) :=
  let k := n%100
  if k < 5 then 42 else 86-k
def tooMany (n : Nat) := if n%129 == 41 then 17 else 0
def runtime (n k : Nat) := if n%k == 41 then 17 else 0

run_cmd do
  for n in [``use,``mul,``reassemble,``striped,``exceptionAtEnd,``falling] do
    ObservationSynthesis.discover [strategy] (mkIdent n)
  liftTermElabM do
    for n in [``tooMany,``runtime] do
      let .defnInfo d ← getConstInfo n | throwError "missing definition"
      if (← observing? (plan d)).isSome then throwError "unbounded guard accepted"

example : use = use_guard := use_guard_correct
example : mul = mul_guard := mul_guard_correct
example : reassemble = reassemble_guard := reassemble_guard_correct
example : striped = striped_guard := striped_guard_correct
example : exceptionAtEnd = exceptionAtEnd_guard := exceptionAtEnd_guard_correct
example : falling = falling_guard := falling_guard_correct
#guard use_guard 2 (2^80) == 2^80+2
#guard striped_guard 11 == 15 && striped_guard 123 == 127
#guard exceptionAtEnd_guard 63 == 91 && exceptionAtEnd_guard 62 == 310
#guard (List.range 300).all fun x =>
  use x 20 == use_guard x 20 && mul x 10 == mul_guard x 10 &&
  reassemble x == reassemble_guard x && striped x == striped_guard x &&
  exceptionAtEnd x == exceptionAtEnd_guard x && falling x == falling_guard x
end GuardTest

namespace GuardTest
open Lean Meta Elab Command Sinter.Elab ObservationGuard

-- Choosing one residue cannot hide a second, unrestricted input.
def unknown (x : Nat) (f : Nat → Nat) := if x%4 == 0 then x else f x
def unknownTail (x y k : Nat) := if x%65 == 0 then y%k else x
def loose (xs : List Nat) := xs.foldl (fun i j => (i+j)%7) 0

section
local instance : HMod Nat Nat Nat := ⟨fun x _ => x⟩
def other (x : Nat) := if x%4 == 0 then 0 else 1
end

run_cmd liftTermElabM do
  for n in [``unknown,``unknownTail,``loose,``other] do
    let .defnInfo d ← getConstInfo n | throwError "missing definition"
    if (← observing? (plan d)).isSome then throwError "missed unsupported input {n}"

-- The congruence transformation is inside a lambda under a lambda.
def nested (x : Nat) := [0,1,3].foldl (fun s n =>
  s + select (fun i => ((i+n)+x)%7) 0) 0
def deep (x : Nat) :=
  if (x%16)%2 == x%2 then x%8 else 113

section
local instance : LT Nat := ⟨fun _ _ => False⟩
def twoRuns (x : Nat) := if x%2 == 0 then 8 else 9
run_cmd ObservationSynthesis.discover [strategy] (mkIdent ``twoRuns)
example : twoRuns = twoRuns_guard := twoRuns_guard_correct
end

run_cmd ObservationSynthesis.discover [strategy] (mkIdent ``nested)
example : nested = nested_guard := nested_guard_correct
run_cmd ObservationSynthesis.discover [strategy] (mkIdent ``deep)
example : deep = deep_guard := deep_guard_correct
end GuardTest

namespace GuardTest
open Lean Meta Elab Command Sinter.Elab ObservationGuard

-- The rectangular table would have 216 cells. The 36 reachable ones
-- also exceed the basic selector limit, but fit in a guard family.
def coupled (x : Nat) := if x%12 == 3 then x%18+8 else x%18
run_cmd ObservationSynthesis.discover [strategy] (mkIdent ``coupled)
example : coupled = coupled_guard := coupled_guard_correct
#guard (List.range 150).all fun n => coupled n == coupled_guard n

-- Projection across different inputs is invalid, even when the
-- two moduli have a common factor.
def independent (x y : Nat) := if x%12 == 3 then y%18+8 else y%18
run_cmd liftTermElabM do
  let .defnInfo d ← getConstInfo ``independent | failure
  if (← observing? (plan d)).isSome then throwError "combined independent residues"
end GuardTest
