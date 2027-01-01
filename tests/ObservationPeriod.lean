-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationPeriod
set_option autoImplicit false
namespace PeriodTest
open Lean Elab Command Meta Sinter.Elab.ObservationPeriod

def choose (x : Nat) :=
  let q := x/17
  if q%3 == 0 then 98 else if q%2 == 1 then 1 else 99

def scale (x : Nat) := 7*(x % 8) + 3*(x % 12) + 1
def mixed (x : Nat) := Nat.mod (Nat.div x 5) 6 + x % 8
def affine (x : Nat) := ((x%5)*7 + (x/3%9)*8) % 11
def shifts (x : Nat) := (x+2)%8 + (3*x+1)%7 + (x*5+3)%4 + (x*3)%2
def constant (_ : Nat) := 42
def underBinder (x : Nat) := ([1,2,3] : List Nat).foldl (fun i j => i + j*(x%3)) 0
def zeroModulus (x : Nat) := x%0

section
local instance : HMod Nat Nat Nat := ⟨fun x _ => x⟩
def counterfeit (x : Nat) := x % 3
end

def escape (x : Nat) := if x%2 == 0 then 8 else x

run_cmd liftTermElabM do
  for (name,want) in [(``choose,102),(``scale,24),(``mixed,120),(``constant,1),(``affine,135),
        (``underBinder,3),(``shifts,56)] do
    let .defnInfo d ← getConstInfo name | throwError "missing definition"
    let (p,pf) ← Sinter.Elab.ObservationPeriod.infer d.value (max want 128)
    unless p == want do throwError "period {p} for {name}"
    let ty ← withLocalDeclD `x (mkConst ``Nat) fun x => do
      let a := mkApp2 (mkConst ``Nat.mod) x (mkNatLit p)
      mkForallFVars #[x] (← mkEq (mkApp (mkConst name) a) (mkApp (mkConst name) x))
    let witness := name.appendAfter "_period"
    addDecl (.thmDecl {name := witness,levelParams := [],type := ty,value := pf})
    unless (← collectAxioms witness).all (fun ax => ax == ``propext || ax == ``Quot.sound) do
      throwError "unexpected axiom in {name}"
  for (name,cap) in [(``choose,101),(``scale,0),(``escape,128),(``counterfeit,128),
        (``zeroModulus,128),(``affine,128)] do
    let .defnInfo d ← getConstInfo name | throwError "missing definition"
    if (← observing? (Sinter.Elab.ObservationPeriod.infer d.value cap)).isSome then
      throwError "unexpected period for {name}"
#print axioms choose_period
end PeriodTest
