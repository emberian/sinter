-- SPDX-License-Identifier: AGPL-3.0-only
-- Run with stock Lean. Print witnesses for the refusal independently of the
-- worker and the patched kernel. No declarations in FixedPrefix are changed.
import Lean
import Sinter.Ir.WfFast
import Sinter.Runtime.Allocator

open Lean Elab Command

#print axioms Sinter.Ir.WfFast.check
#print axioms Sinter.Runtime.runtimeFuncs

private def explain (root : Name) (targets : List Name) (proofs : Bool) : CommandElabM Unit := do
  let env := (← getEnv).checked.get
  let mut seen := ({} : NameSet).insert root
  let mut queue := #[(root, [root])]
  let mut remaining := targets
  let mut i := 0
  while i < queue.size && !remaining.isEmpty do
    let (n, path) := queue[i]!
    i := i + 1
    let some d := env.find? n | throwError "missing declaration {n}"
    if remaining.contains n then
      let kind ← match d with
        | .axiomInfo _ => pure "axiom"
        | .opaqueInfo _ => pure "opaque"
        | _ => throwError "expected a blocked declaration at {n}"
      logInfo m!"{kind} via {String.intercalate " → " (path.reverse.map toString)}"
      remaining := remaining.erase n
    if [`Nat.shiftLeft, `Nat.shiftRight, `Nat.land, `Nat.lor, `Nat.xor, `Nat.mod, `Nat.div].contains n then
      continue
    let deps := match d with
      | .axiomInfo _ | .opaqueInfo _ => ({} : NameSet)
      | .thmInfo v => if proofs then d.getUsedConstantsAsSet else v.type.getUsedConstantsAsSet
      | _ => d.getUsedConstantsAsSet
    for k in deps do
      if !seen.contains k then
        seen := seen.insert k
        queue := queue.push (k, k :: path)
  unless remaining.isEmpty do throwError "no path from {root} to {remaining}"

set_option maxHeartbeats 8000000 in
run_cmd do
  explain `Sinter.Runtime.runtimeFuncs [`propext] true
  explain `Sinter.Ir.WfFast.check [`Classical.choice, `Quot.sound] true
  -- A separate diagnostic, never a less restrictive admission mode.
  explain `Sinter.Ir.WfFast.check [`String.Internal.append, `System.Platform.getNumBits] false
