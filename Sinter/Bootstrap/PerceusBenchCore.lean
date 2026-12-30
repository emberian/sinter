/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Bootstrap.PerceusBenchLink

/-! Check the exact split image and its per-function validation. The
well-formedness and execution witnesses can then share the checked image. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 6400000

namespace Sinter.Bootstrap.Perceus
open Sinter.Ir Sinter.Frontend

private def users := rbBeforeSplit.funcs.toList.drop rbRuntimeCount

local elab "rb_split_image" : term => do
  let m := checkedSpillFrom rbRuntimeCount rbBeforeSplit
  imageOf rbRuntimeCount m rbConcreteExports rbRuntimeCount

private def splitImage : Image := rb_split_image

def rbConcreteMod : SinterModule :=
  { rbBeforeSplit with funcs := ⟨rbBeforeSplit.funcs.toList.take rbRuntimeCount ++
      splitImage.rows.map ImageRow.unpack⟩ }

private def splitUsers := users.map (fun f => Sinter.Opt.ssaSpillSplit f)
private def splitExpected := splitImage.rows.map ImageRow.unpack

private theorem rbSpillImage0 : splitUsers[0]? = some splitExpected[0]! := by witness_refl

private theorem rbSpillImage1 : splitUsers[1]? = some splitExpected[1]! := by witness_refl

private theorem rbSpillImage2 : splitUsers[2]? = some splitExpected[2]! := by witness_refl

private theorem rbSpillImage3 : splitUsers[3]? = some splitExpected[3]! := by witness_refl

private theorem rbSpillImage4 : splitUsers[4]? = some splitExpected[4]! := by witness_refl

private theorem rbSpillImage5 : splitUsers[5]? = some splitExpected[5]! := by witness_refl

private theorem rbSpillImage6 : splitUsers[6]? = some splitExpected[6]! := by witness_refl

private theorem rbSpillImage :
    users.map (fun f => Sinter.Opt.ssaSpillSplit f) = splitImage.rows.map ImageRow.unpack := by
  refine Eq.trans (sevenRows splitUsers (by witness_refl) rbSpillImage0 rbSpillImage1 rbSpillImage2
    rbSpillImage3 rbSpillImage4 rbSpillImage5 rbSpillImage6) ?_
  witness_refl

private theorem rbSplitValid : Sinter.Opt.checkSsaSplit rbBeforeSplit rbConcreteMod = true := by
  unfold Sinter.Opt.checkSsaSplit Sinter.Opt.Split.valid
  rw [← WfFast.check_eq, ← WfFast.check_eq]
  refine Bool.and_eq_true_iff.mpr ⟨by decide +kernel, ?_⟩
  refine allParts _ _ 5 ?_ (allParts _ _ 5 ?_ (allParts _ _ 5 ?_ (allParts _ _ 5 ?_ (allParts _ _ 5 ?_ (allParts _ _ 1 ?_ (allParts _ _ 1 ?_ (allParts _ _ 1 ?_ (allParts _ _ 1 ?_ (allParts _ _ 1 ?_ ?_))))))))) <;> decide +kernel

private theorem rbSplit : checkedSpillFrom rbRuntimeCount rbBeforeSplit = rbConcreteMod := by
  apply checkedSpillFrom_eq
  · have e := rbSpillImage
    unfold users at e
    rw [e]
    rfl
  · decide +kernel
  · exact rbSplitValid

theorem rbCompiled_eq : rbCompiled = .ok (rbConcreteMod, rbConcreteExports) :=
  rbAtSpill.trans (congrArg (fun m => (Except.ok (m,rbConcreteExports) : Lowered)) rbSplit)

end Sinter.Bootstrap.Perceus
