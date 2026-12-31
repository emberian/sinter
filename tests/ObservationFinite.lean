-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationFinite

set_option autoImplicit false
namespace FiniteTest
open Sinter.Core.Observation.Finite Sinter.Elab.ObservationFinite

-- The checker must refute both directions of a support mismatch.
#guard !(check (.member [0,2]) (.word 0 7 .done))
#guard !(check (.member [0,2]) (.point 0 .done))
#guard !(check (.member [0,2]) (.word 0 5 (.point 10000 .done)))
#guard check (.member [0,2]) (.word 0 5 .done)
#guard check (.neg (.member [0,2])) (.word 0 5 .done)

-- The optimizer can mix a point and a mask across a very large gap.
def denied : List Nat := [2,3,4,5,6,7,10,10,1000000000]
def accept (n : Nat) : Bool := !(denied.contains n) || [5,7].contains n
#guard let t := synthesize (.disj (.neg (.member denied)) (.member [5,7]))
  t.words == 1 && t.points == 1

inductive Mode where
  | first
  | second

def skip : Mode → List Nat
  | .first => [1,3]
  | .second => [2,4]

def active (m : Mode) (n : Nat) := [1,2,3,4].contains n && !(skip m).contains n

def cancel (n : Nat) := denied.contains n && !(denied.contains n)
synthesize_observation cancel as never
example : cancel = never := never_correct
#guard !(never 3) && !(never 12345)

end FiniteTest

-- The two clients exercise the public definitions. Only csimp may
-- select their generated implementations in the native differential.
def finiteEntry (n : Nat) : Nat :=
  let m := if n % 3 == 0 then FiniteTest.Mode.first else .second
  (if FiniteTest.accept n then 1 else 0) + (if FiniteTest.active m n then 2 else 0)

-- Supply only the entry, including a second traversal to check that
-- already registered replacements do not spawn more implementations.
synthesize_observations_for finiteEntry
synthesize_observations_for finiteEntry
open FiniteTest
example : accept = accept_finite := accept_finite_correct
example : active = active_finite := active_finite_correct
#guard accept_finite 7 && !accept_finite 10 && !accept_finite 1000000000 &&
  accept_finite (2^64 + 3)
#guard active_finite .first 4 && !active_finite .second 4 && active_finite .second 1

-- A syntactic list test can be an observation of something else entirely.
section
local instance : BEq Nat := ⟨fun _ _ => true⟩
def custom (n : Nat) : Bool := [1,2,3].contains n
synthesize_observations_for custom
run_cmd do
  let e ← Lean.getEnv
  if (Lean.Compiler.CSimp.ext.getState e).map.find? `custom |>.isSome then
    throwError "nonstandard membership should remain on its public path"
end
