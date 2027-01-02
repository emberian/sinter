-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationConcat

set_option autoImplicit false
set_option Elab.async false
namespace ConcatPayloadTest
open Lean Meta Elab Command Sinter.Elab

def names := #["A","β","abc",""]
structure Pair where
  left : Fin names.size
  right : Fin names.size

def decode (n : Nat) : Option Pair :=
  if n < 4 then none else
    let j := n - 4
    if h : j < 4 then some ⟨⟨j,h⟩,⟨n%4,Nat.mod_lt _ (by decide)⟩⟩ else none

def label (p : Pair) := names[p.left] ++ names[p.right]

def digest (n z : Nat) :=
  match decode n with
  | none => z
  | some p => (label p).foldl (fun h c => (h*17+c.toNat)%997) z

-- Do not expose a producer with a different operational implementation.
@[implemented_by decode] def replaced (n : Nat) : Option Pair := decode n

def other (n z : Nat) :=
  match replaced n with
  | none => z
  | some p => (label p).foldl (fun h c => (h*17+c.toNat)%997) z

run_cmd liftTermElabM do
  for (src,dst) in [(``digest,`ConcatPayloadTest.direct),(``other,`ConcatPayloadTest.retained)] do
    let .defnInfo d ← getConstInfo src | failure
    let (v,h) ← ObservationConcat.plan d
    if v.getUsedConstants.contains ``decode then throwError "unconsumed producer"
    if v.getUsedConstants.contains ``replaced != (src == ``other) then
      throwError "incorrect replacement handling"
    addAndCompile (.defnDecl {name := dst,type := d.type,levelParams := [],value := v,hints := .abbrev,safety := .safe})
    let type ← mkEq (mkConst src) (mkConst dst)
    addDecl (.thmDecl {name := dst.appendAfter "_correct",levelParams := [],type,value := h})

example : digest = direct := direct_correct
#guard (List.range 18).all fun n => digest n 9876 == direct n 9876 && other n 9876 == retained n 9876
end ConcatPayloadTest
