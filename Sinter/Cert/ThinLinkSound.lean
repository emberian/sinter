/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.InstalledLink
import Sinter.Object.ThinLink

/-! Connect semantic rows to the final module recovered from the object
linker, with its actual runtime procedures and relocated call operands. -/

set_option autoImplicit false
namespace Sinter.Cert.LogicalRelation
open Sinter.Ir Sinter.Cert.CompositionalLink Sinter.Object

variable {abi : ThinLink.EntryABI} {inputs : List ByteArray} {entry : Sinter.Frontend.KName}
  {i : ThinLink.Image} {As : List Interface} {C : Language}

theorem thinLink_wf (link : ThinLink.linkMods abi inputs entry = some i) :
    checkModuleWf i.ir = true := by
  have native := (ThinLink.linkMods_certified link).1
  unfold ThinLink.Image.native at native
  split at native
  · rw [checkNativeModuleX64Parallel_eq] at native
    simp only [checkNativeModuleX64, Bool.and_eq_true] at native
    exact native.1.1.1
  · split at native
    · assumption
    · contradiction

theorem thinLink_sound
    (link : ThinLink.linkMods abi inputs entry = some i)
    (checked : ∀ A ∈ As, Verified C A)
    (wire : Compatible C (As.flatMap Interface.imports) (As.flatMap Interface.exports))
    (rows : checkInstalled i.ir (As.map Interface.component) = true) :
    checkModuleWf i.ir = true ∧
    ∀ s ∈ As.flatMap Interface.exports, Linked {C with machine := closedEnv i.ir} i.ir s :=
  ⟨thinLink_wf link, checkInstalled_sound checked wire rows⟩

end Sinter.Cert.LogicalRelation
