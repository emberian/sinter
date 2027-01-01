-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationShape

set_option autoImplicit false
namespace ShapeTest
open Lean Meta Elab Command Sinter.Elab

-- One branch has a different list shape and a genuinely symbolic field.
def encode (x : Nat) : List Nat :=
  if x < 17 then [x] else [x / 19, x % 19]

def digest : List Nat → Nat
  | [] => 0
  | n :: ns => n + 23 * digest ns

def run (x : Nat) := digest (encode x)
structure Packet where
  limit : Nat
  enabled : Bool

def Packet.fallback (p : Packet) := if p.enabled then 8 else 9
def Packet.checked (p : Packet) (i : Nat) :=
  Option.map (fun n => p.limit * n + p.fallback)
    (if i ≤ p.fallback then some (p.fallback - i) else none)
def get (x i : Nat) := (Packet.checked ⟨x,x % 2 == 0⟩ i).getD 1

-- Traversal of a dynamic list, an opaque operation and an open
-- callback must not turn into speculative computations.
opaque choose : Nat → Option Nat
def unknown (i : Nat) := (choose i).getD 7
def dynamic (i : Nat) := digest (List.range i)
def higher (f : Nat → Nat) (i : Nat) := digest (encode (f i))

run_cmd liftTermElabM do
  for src in [``run, ``get] do
    let .defnInfo d ← getConstInfo src | throwError "missing fixture"
    let (v,h) ← ObservationShape.plan d
    let dst := src.appendAfter "_direct"
    addDecl (.defnDecl {name := dst,type := d.type,value := v,levelParams := [],hints := .abbrev,safety := .safe})
    let type ← mkEq (mkConst src) (mkConst dst)
    addDecl (.thmDecl {name := dst.appendAfter "_correct",levelParams := [],type,value := h})
    for n in v.getUsedConstants do
      if [`List,`Option,`ShapeTest].contains n.getRoot then throwError "residual constructor dependency {n}"
  for src in [``unknown,``dynamic,``higher] do
    let .defnInfo d ← getConstInfo src | throwError "missing fixture"
    if (← observing? (ObservationShape.plan d)).isSome then throwError "unexpected alternate for {src}"

example : run = run_direct := run_direct_correct
example : get = get_direct := get_direct_correct
example : run_direct 16 = 16 ∧ run_direct 17 = 391 := by decide +kernel
example : get_direct 20 4 = 88 ∧ get_direct 21 10 = 1 := by decide +kernel
end ShapeTest

namespace ShapeTest
open Lean Meta Elab Command Sinter.Elab
-- The input is arbitrary. The shared discriminator bounds the first
-- arm. Division and remainder give independent bounds in the second.
def splitCode (x : Nat) :=
  let k := x % 2048
  if k ≤ 255 then [k] else [(k-256)/16 + 7, (k-256)%16 + 9]
def pack : List Nat → Nat
  | [] => 0
  | n :: ns => n % 256 + 256 * pack ns
def packed (x : Nat) := pack (splitCode x)

-- The inclusive upper bound 256 is insufficient to discard % 256.
def edge (x : Nat) := [x % 257]
def last (x : Nat) := pack (edge x)

run_cmd liftTermElabM do
  for (src,expected) in [(``packed,2), (``last,2)] do
    let .defnInfo d ← getConstInfo src | throwError "missing source"
    let (v,h) ← ObservationShape.plan d
    let terms ← IO.mkRef 0
    v.forEach fun t => do
      if t.isAppOfArity ``HMod.hMod 6 || t.isAppOfArity ``Nat.mod 2 then
        terms.modify (· + 1)
    unless (← terms.get) == expected do throwError "unexpected remainder count in {v}"
    let name := src.appendAfter "_scalar"
    addDecl (.defnDecl {name,type := d.type,value := v,levelParams := [],hints := .abbrev,safety := .safe})
    let type ← mkEq (mkConst src) (mkConst name)
    addDecl (.thmDecl {name := name.appendAfter "_law",levelParams := [],type,value := h})

example : packed = packed_scalar := packed_scalar_law
example : last = last_scalar := last_scalar_law
example : last_scalar 256 = 0 ∧ packed_scalar 255 = 255 ∧ packed_scalar 256 = 2311 := by decide +kernel
end ShapeTest
