-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationReplace

set_option autoImplicit false
namespace ReplaceTest

-- A character emitted by the first rule is input to the second.
def chain (s : String) := ((s.replace "a" "β").replace "β" "🤔").replace "!" ""
def expand (s : String) := s.replace "🤔" "🙃abc"
def emptyPattern (s : String) := s.replace "" "-"
def overlapping (s : String) := s.replace "aa" "b"
def dynamic (s p : String) := s.replace p ""
def alternate (s : String) :=
  letI : String.ToSlice String := ⟨fun _ => "other".toSlice⟩
  s.replace "t" "z"
@[instance_reducible] def redirect : String.ToSlice String := ⟨fun _ => "other".toSlice⟩
@[implemented_by redirect, instance_reducible] def alias : String.ToSlice String := inferInstance
def redirected (s : String) :=
  letI := alias
  s.replace "t" "z"

open Lean Meta Elab Command Sinter.Elab Sinter.Core.Observation in
run_cmd liftTermElabM do
  let g := ObservationReplace.strategy
  for name in [``chain,``expand] do
    let .defnInfo d ← getConstInfo name | failure
    unless g.candidate (← getEnv) d do throwError "missed {name}"
    let (v,h) ← g.plan d
    if (v.find? (·.isConstOf ``String.replace)).isSome then throwError "searcher survived in {name}"
    if name == ``chain then
      unless v.isLambda && v.bindingBody!.isAppOfArity ``Replace.filter 2 &&
          v.bindingBody!.appArg!.isBVar do throwError "expected a single traversal"
    let dst := name.appendAfter "Fast"
    let link := name.appendAfter "Link"
    Lean.addAndCompile (.defnDecl {
      name := dst, levelParams := [], type := d.type,
      value := v, hints := .abbrev, safety := .safe})
    let t ← mkEq (mkConst name) (mkConst dst)
    Lean.addDecl (.thmDecl {name := link, levelParams := [], type := t, value := h})
    for ax in ← collectAxioms link do
      unless ax == ``propext || ax == ``Quot.sound || (← collectAxioms name).contains ax do
        throwError "unexpected axiom {ax}"
  for name in [``emptyPattern,``overlapping,``dynamic,``alternate,``redirected] do
    let .defnInfo d ← getConstInfo name | failure
    if (← observing? (g.plan d)).isSome then throwError "unexpected substitution in {name}"

example : chain = chainFast := chainLink
example : expand = expandFast := expandLink
#guard chainFast "" == ""
#guard chainFast "!!aβa!!" == "🤔🤔🤔"
#guard chainFast "ᚠx🙂a x!β終" == "ᚠx🙂🤔 x🤔終"
#guard expandFast "k🤔🙂🤔" == "k🙃abc🙂🙃abc"
end ReplaceTest
