-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Anf
set_option autoImplicit false
set_option maxRecDepth 65536
set_option Elab.async false
namespace Sinter.Perceus.LocalCountTest
open Sinter.Ir

/-- Wrapping zero to UINT32_MAX excludes traced cells without a second comparison. -/
theorem retain_guard (h : UInt64) :
    (h - 1).toUInt32 < (stickyRc - 2).toUInt32 ↔
    0 < h.toUInt32.toNat ∧ h.toUInt32.toNat + 1 < stickyRc.toNat := by
  rw [UInt64.toUInt32_sub]
  change (h.toUInt32 - 1).toNat < 62 ↔ 0 < h.toUInt32.toNat ∧ h.toUInt32.toNat + 1 < 64
  by_cases hz : h.toUInt32.toNat = 0
  · rw [UInt32.toNat_sub, show (1 : UInt32).toNat = 1 from rfl,hz]
    decide
  · rw [UInt32.toNat_sub_of_le _ _ (by change 1 ≤ h.toUInt32.toNat; omega), show (1 : UInt32).toNat = 1 from rfl]
    omega

theorem retain_step (h : UInt64)
    (g : (h - 1).toUInt32 < (stickyRc - 2).toUInt32) :
    (h + 1).toUInt32.toNat = h.toUInt32.toNat + 1 ∧
    (h + 1).toUInt32.toNat < stickyRc.toNat := by
  have := (retain_guard h).mp g
  rw [UInt64.toUInt32_add,UInt32.toNat_add, show (1 : UInt64).toUInt32.toNat = 1 from rfl]
  rw [show stickyRc.toNat = 64 from rfl] at *
  omega

theorem release_step (h : UInt64) (g : (1 : UInt32) < h.toUInt32) :
    (h - 1).toUInt32.toNat + 1 = h.toUInt32.toNat ∧ 0 < (h - 1).toUInt32.toNat := by
  change 1 < h.toUInt32.toNat at g
  rw [UInt64.toUInt32_sub,UInt32.toNat_sub_of_le _ _ (by change 1 ≤ h.toUInt32.toNat; omega),
      show (1 : UInt64).toUInt32.toNat = 1 from rfl]
  omega

/-- Strip the callee table after lowering. A count requiring any runtime
    action must now fail, while the local path must still update the
    whole header without touching its tag or either field count. -/
private def isolated (dup : Bool) : SinterModule :=
  let ret := AnfExp.ret (.scalar 7)
  let d : AnfFunDecl := { name := "release", params := [(0,.owned)], body := if dup then .dup 0 ret else .drop 0 ret }
  let f := (LowerM.lowerWithOrigins false [] 40 d (dropFn := some 39)).2.1
  ⟨#[f],0,.empty⟩

private def run (dup : Bool) (rc : UInt32) : Option UInt64 := do
  let a : ArenaView := ⟨0,255,256,ByteArray.mk {toList := List.replicate 272 0}⟩
  let a := a.writeMasked .w64 128 0 (packSplitObjHdr rc 7 2 3)
  let .returned 15 ars _ ← evalModule 64 (isolated dup) [128] #[a] | none
  return ars[0]!.readMasked .w64 true 128 0

theorem tooth_late : run true 62 = some (packSplitObjHdr 63 7 2 3) ∧
    run true 63 = none ∧ run true 0xffffffff = none ∧ run true 0 = none ∧
    run false 2 = some (packSplitObjHdr 1 7 2 3) ∧ run false 1 = none ∧ run false 0 = none := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> as_aux_lemma => decide +kernel

#guard (evalModule 64 (isolated true) [126] #[]).any (· matches .returned 15 ..)
#guard (evalModule 64 (isolated false) [129] #[]).any (· matches .returned 15 ..)
end Sinter.Perceus.LocalCountTest
