/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Prefix.Parts

/-! Check the numeric helpers in groups, so that the kernel can share
    the call table within each group. Give each long division loop
    its own conversion cache. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Runtime.BigNat
open Sinter.Ir

set_option maxRecDepth 131072
set_option maxHeartbeats 6400000

theorem arithmetic_wf :
    (SSA.funcs.toList.take 11).all (WfFast.check runtimeFuncs.toList) = true := by
  iterate 5
    refine checkParts _ _ 2 (by as_aux_lemma => decide +kernel) ?_
  decide +kernel

private theorem checkLarge (f : SinterFunc)
    (present : (WfFast.slices f f.decodeAllSlots).isSome = true)
    (ok : WfFast.checkSlices runtimeFuncs.toList f true
      (some ((WfFast.slices f f.decodeAllSlots).getD #[])) = true) :
    WfFast.check runtimeFuncs.toList f = true := by
  rw [WfFast.check]
  cases h : WfFast.slices f f.decodeAllSlots with
  | none => simp [h] at present
  | some ss => simpa only [h, Option.getD_some] using ok

theorem division_wf :
    ((SSA.funcs.toList.drop 11).take 2).all (WfFast.check runtimeFuncs.toList) = true := by
  change [SSA.proc .div, SSA.proc .mod].all (WfFast.check runtimeFuncs.toList) = true
  simp only [List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true]
  constructor
  all_goals
    refine checkLarge _ (by as_aux_lemma => decide +kernel) ?_
    simp only [WfFast.checkSlices,Bool.and_eq_true]
    refine ⟨?_, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · as_aux_lemma => decide +kernel
    · simp only [computeDomDefsFromSlices,domFixLoop_eq]
      as_aux_lemma => decide +kernel

theorem conversions_wf :
    ((SSA.funcs.toList.drop 13).take 11).all (WfFast.check runtimeFuncs.toList) = true := by
  iterate 5
    refine checkParts _ _ 2 (by as_aux_lemma => decide +kernel) ?_
  decide +kernel

theorem signed_wf :
    ((SSA.funcs.toList.drop 24).take 13).all (WfFast.check runtimeFuncs.toList) = true := by
  iterate 4
    refine checkParts _ _ 3 (by as_aux_lemma => decide +kernel) ?_
  decide +kernel

theorem modular_wf :
    (SSA.funcs.toList.drop 37).all (WfFast.check runtimeFuncs.toList) = true := by
  -- Reduce the exact ordered rows without evaluating a hash table in the kernel.
  delta WfFast.check WfFast.checkSlices Liveness.valid Liveness.inputs
  rw [show Liveness.solveLive = Liveness.solveList from funext fun b => funext fun n => funext fun s =>
    Liveness.solveLive_eq b n s]
  iterate 4
    refine checkParts _ _ 2 (by as_aux_lemma => decide +kernel) ?_
  decide +kernel

end Sinter.Runtime.BigNat
