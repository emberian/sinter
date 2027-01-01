-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationAuto

set_option autoImplicit false
namespace LowercaseTest
open Lean Meta Elab Command Sinter.Elab

def normalize (s : String) : String :=
  s.toLower ++ s.toUpper ++ s.map (fun c => if c == 'x' then '猫' else 'y')

def entry (xs : List String) := xs.map normalize
optimize_observations entry as checked
example : entry = checked := checked_link

-- Transport function values without inspecting a particular string.
def callback (f : Char → Char) : String → String := String.map f
optimize_observations callback as direct
example : callback = direct := direct_link

def noChange (s : String) := s.push 'x'
run_cmd liftTermElabM do
  let hit ← ObservationAuto.optimize ``normalize `LowercaseTest.candidate
  unless hit.trials.any (fun t => t.strategy == "_stringMap" && t.candidate.isSome) do
    throwError "failed to transport string map"
  let .defnInfo d ← getConstInfo hit.cuts[0]!.2.1 | throwError "missing candidate"
  let names := d.value.getUsedConstants
  unless names.contains ``String.foldl && !names.contains ``String.toLower &&
      !names.contains ``String.toUpper && !names.contains ``String.map do
    throwError "expected a direct string fold"
  let .defnInfo miss ← getConstInfo ``noChange | unreachable!
  if ObservationLowercase.strategy.candidate (← getEnv) miss then
    throwError "ordinary string push should not trigger mapping"
  let cs := Compiler.CSimp.ext.getState (← getEnv)
  unless (cs.map.find? ``String.map).isNone do throwError "unexpected global rewrite"

#guard normalize "xÉ" == "xÉXÉ猫y"
#guard normalize "" == ""
end LowercaseTest
