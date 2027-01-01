-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationConcat

set_option Elab.async false
namespace ConcatTest
open Lean Meta Elab Command Sinter.Elab

def combine (s t : String) := (s ++ t).push '✨'
def left (s t : String) (n : Nat) :=
  (combine s t).foldl (fun a c => a*17+c.toNat) n
def right (s t : String) (n : Nat) :=
  (combine s t).toList.foldr (fun c a => a*17+c.toNat) n
def listed (s t : String) (n : Nat) :=
  (s ++ t).toList.foldl (fun a c => a*17+c.toNat) n

def names := #["","π","aa","🙂"]
def fragment (i j : Fin names.size) := names[i] ++ names[j]
def rows (i j : Fin names.size) (n : Nat) :=
  (fragment i j).foldl (fun a c => (a*23+c.toNat)%13) n
def direct (i : Fin names.size) (n : Nat) :=
  names[i].foldl (fun a c => (a*23+c.toNat)%13) n
def viaLet (s t : String) :=
  let x := combine s t
  x.foldl (fun a c => a+c.toNat) 0
def other (i j : Fin names.size) (n : Nat) :=
  (fragment i j).foldl (fun a c => (a*23+c.toNat.succ)%13) n
def same (s : String) := s.foldl (fun a c => a+c.toNat) 0
def shared (s t : String) :=
  let x := s ++ t
  (x,x.foldl (fun a c => a+c.toNat) 0)
def plain (s t : String) := s ++ t
@[implemented_by plain] def externalProducer (s t : String) := s ++ t
def replaced (s t : String) :=
  (externalProducer s t).foldl (fun a c => a+c.toNat) 0
def callback (f : Nat → Char → Nat) (s t : String) := (s ++ t).foldl f 0

run_cmd liftTermElabM do
  for name in [``left,``right,``listed,``rows,``direct,``viaLet,``other] do
    let .defnInfo d ← getConstInfo name | throwError "missing source"
    let (v,pf) ← ObservationConcat.strategy.plan d
    if (v.find? fun e => [``fragment,``combine,``HAppend.hAppend,``String.push,``String.toList].any e.isConstOf).isSome then
      throwError "unconsumed producer in {name}"
    if [``rows,``direct].contains name && (v.find? fun e => e.isConstOf ``getElem || e.isConstOf ``String.foldl).isSome then
      throwError "string table retained"
    if name == ``other && !(v.find? fun e => e.isConstOf ``String.foldl).isSome then
      throwError "different callback treated as affine"
    let dst := name.appendAfter "_concat"
    addAndCompile (.defnDecl {name := dst, type := d.type, levelParams := [], value := v, hints := .abbrev, safety := .safe})
    let type ← mkEq (mkConst name) (mkConst dst)
    let link := dst.appendAfter "_link"
    addDecl (.thmDecl {name := link,type,levelParams := [],value := pf})
    for ax in ← collectAxioms link do
      unless [``propext,``Quot.sound].contains ax || (← collectAxioms name).contains ax do
        throwError "additional axiom {ax} for {name}"
  for name in [``same,``shared,``callback,``replaced] do
    let .defnInfo d ← getConstInfo name | throwError "missing control"
    if (← observing? (ObservationConcat.plan d)).isSome then
      throwError "unexpected candidate for {name}"

example : left = left_concat := left_concat_link
example : right = right_concat := right_concat_link
example : rows = rows_concat := rows_concat_link
#guard left "ψ" "한" 2 == left_concat "ψ" "한" 2
#guard right "ψ" "한" 2 == right_concat "ψ" "한" 2
#guard rows_concat ⟨0,by decide⟩ ⟨0,by decide⟩ 42 == 42
#guard rows_concat ⟨1,by decide⟩ ⟨3,by decide⟩ 19 == rows ⟨1,by decide⟩ ⟨3,by decide⟩ 19
#guard listed_concat "" "🌙" 0 == '🌙'.toNat
end ConcatTest
