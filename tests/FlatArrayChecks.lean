-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.AllocatorProofs

namespace Sinter.Runtime
open Sinter.Perceus Sinter.Ir

/-- The dynamic scan discriminator rejects the slab even when its owner
    count changes. The fixed scan has no first child, for every stride. -/
theorem flat_scan_guards (rc : UInt32) (stride : UInt8) (i : UInt64) :
    let h := packSplitObjHdr rc rawArrayObjTag 0 stride
    evalCmp .eq false (h >>> 32) arrayObjTag.toUInt64 = 0 ∧
    evalCmp .ult false i (scanLimit h) ≠ 1 := by
  dsimp only
  have tag := (unpack_packSplitObjHdr rc rawArrayObjTag 0 stride).2.1
  have ne : packSplitObjHdr rc rawArrayObjTag 0 stride >>> 32 ≠ arrayObjTag.toUInt64 := by
    intro bad
    unfold unpackObjTag at tag
    rw [bad] at tag
    exact (by decide : (arrayObjTag.toUInt64 &&& 0xffff).toUInt16 ≠ rawArrayObjTag) tag
  exact ⟨by simp [evalCmp,ne], fun bad => Nat.not_lt_zero i.toNat
    ((scan_guard_excludes_raw rc rawArrayObjTag 0 stride i).mp bad)⟩

/-- The complete last word, including all eight bytes, lies inside the
    allocated payload when the logical index and field checks hold. -/
theorem flat_slot_bound {i size cap stride field : Nat}
    (valid : i < size) (fits : size ≤ cap) (col : field < stride) :
    24 + (i * stride + field) * 8 + 8 ≤ 24 + cap * stride * 8 := by
  have h := Nat.mul_le_mul_right stride (show i + 1 ≤ cap by omega)
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

end Sinter.Runtime
