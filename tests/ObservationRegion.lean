-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationRegion

set_option autoImplicit false
namespace RegionTest
open Lean Meta Elab Command Sinter.Elab

inductive Tree where
  | leaf (v : Nat)
  | fork (l r : Tree)

/-- The outer input is fully dynamic. Build shape is visible only
    after opening the supplying function. -/
def build (v : Nat) : Nat → Tree
  | 0 => .leaf v
  | k+1 => .fork (build v k) (.leaf (k+v))

def read : Tree → Nat
  | .leaf x => x
  | .fork x y => read x + read y

def observe (n : Nat) := read (build n 9)
def underBinder (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [:n] do
    s := s + read (build (i%5) 7)
  return s

def openHeight (n : Nat) := read (build n n)
def excessive (n : Nat) := read (build n 65)
def higher (p : Nat → Nat) (n : Nat) := read (build (p n) 7)
opaque external : Nat → Nat
def opaqueLeaf (n : Nat) := read (build (external n) 7)

run_cmd liftTermElabM do
  for n in [``observe,``underBinder] do
    let .defnInfo d ← getConstInfo n | throwError "missing test client"
    let (v,h) ← ObservationRegion.plan d
    unless v.getUsedConstants.all (fun k => !(`RegionTest).isPrefixOf k) do
      throwError "tree computation survived: {v}"
    let name := n.appendAfter "_fast"
    addDecl (.defnDecl {name,type := d.type,value := v,levelParams := [],hints := .abbrev,safety := .safe})
    let type ← mkEq (mkConst n) (mkConst name)
    addDecl (.thmDecl {name := name.appendAfter "_link",levelParams := [],type,value := h})
  for n in [``openHeight,``excessive,``higher,``opaqueLeaf] do
    let .defnInfo d ← getConstInfo n | throwError "missing guard"
    if (← observing? (ObservationRegion.plan d)).isSome then
      throwError "unsafe or unbounded tree {n}"

example : observe = observe_fast := observe_fast_link
example (n : Nat) : observe_fast n = 10 * n + 36 := rfl
example : underBinder = underBinder_fast := underBinder_fast_link
example : underBinder_fast 3 = 87 := by decide +kernel
end RegionTest
