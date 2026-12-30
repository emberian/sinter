/- SPDX-License-Identifier: AGPL-3.0-only -/

/-! Little-endian access for SSA slots and heaps. Keep the same checked
    byte operations as Trjitt.FastByteSlab without its FFI or meta imports.
    Out-of-bounds reads yield zero and writes preserve the original slab. -/
set_option autoImplicit false
namespace Sinter.Ir.Slab

/-- Read a 16-bit little-endian integer at byte offset `off` (`0` if `off + 2 > b.size`). -/
@[inline] def baReadU16LE (b : @& ByteArray) (off : @& Nat) : UInt16 :=
  if off + 2 ≤ b.size then
    (b.get! off).toUInt16 ||| ((b.get! (off + 1)).toUInt16 <<< 8)
  else
    0

/-- Read a 32-bit little-endian integer at byte offset `off` (`0` if `off + 4 > b.size`). -/
@[inline] def baReadU32LE (b : @& ByteArray) (off : @& Nat) : UInt32 :=
  if off + 4 ≤ b.size then
    (b.get! off).toUInt32 |||
    ((b.get! (off + 1)).toUInt32 <<< 8) |||
    ((b.get! (off + 2)).toUInt32 <<< 16) |||
    ((b.get! (off + 3)).toUInt32 <<< 24)
  else
    0

/-- Read a 64-bit little-endian integer at byte offset `off` (`0` if `off + 8 > b.size`). -/
@[inline] def baReadU64LE (b : @& ByteArray) (off : @& Nat) : UInt64 :=
  if off + 8 ≤ b.size then
    (baReadU32LE b off).toUInt64 ||| ((baReadU32LE b (off + 4)).toUInt64 <<< 32)
  else
    0

/-- Write a 16-bit little-endian integer in place at byte offset `off` (unchanged if `off + 2 > b.size`). -/
@[inline] def baWriteU16LE (b : ByteArray) (off : @& Nat) (v : UInt16) : ByteArray :=
  if off + 2 ≤ b.size then
    let b := b.set! off v.toUInt8
    b.set! (off + 1) (v >>> 8).toUInt8
  else
    b

/-- Write a 32-bit little-endian integer in place at byte offset `off` (unchanged if `off + 4 > b.size`). -/
@[inline] def baWriteU32LE (b : ByteArray) (off : @& Nat) (v : UInt32) : ByteArray :=
  if off + 4 ≤ b.size then
    let b := b.set! off v.toUInt8
    let b := b.set! (off + 1) (v >>> 8).toUInt8
    let b := b.set! (off + 2) (v >>> 16).toUInt8
    b.set! (off + 3) (v >>> 24).toUInt8
  else
    b

/-- Write a 64-bit little-endian integer in place at byte offset `off` (unchanged if `off + 8 > b.size`). -/
@[inline] def baWriteU64LE (b : ByteArray) (off : @& Nat) (v : UInt64) : ByteArray :=
  if off + 8 ≤ b.size then
    let b := b.set! off v.toUInt8
    let b := b.set! (off + 1) (v >>> 8).toUInt8
    let b := b.set! (off + 2) (v >>> 16).toUInt8
    let b := b.set! (off + 3) (v >>> 24).toUInt8
    let b := b.set! (off + 4) (v >>> 32).toUInt8
    let b := b.set! (off + 5) (v >>> 40).toUInt8
    let b := b.set! (off + 6) (v >>> 48).toUInt8
    b.set! (off + 7) (v >>> 56).toUInt8
  else
    b

/-! ## Size, disjointness and round trips -/

@[simp] theorem baWriteU16LE_size (b : ByteArray) (off : Nat) (v : UInt16) :
    (baWriteU16LE b off v).size = b.size := by
  unfold baWriteU16LE
  split <;> simp [ByteArray.size_set!]

@[simp] theorem baWriteU32LE_size (b : ByteArray) (off : Nat) (v : UInt32) :
    (baWriteU32LE b off v).size = b.size := by
  unfold baWriteU32LE
  split <;> simp [ByteArray.size_set!]

@[simp] theorem baWriteU64LE_size (b : ByteArray) (off : Nat) (v : UInt64) :
    (baWriteU64LE b off v).size = b.size := by
  unfold baWriteU64LE
  split <;> simp [ByteArray.size_set!]

private theorem ba_get!_set!_self (b : ByteArray) (i : Nat) (v : UInt8) (hi : i < b.size) :
    (b.set! i v).get! i = v := by
  change (b.data.setIfInBounds i v)[i]! = v
  simp [Array.setIfInBounds, hi]

private theorem ba_get!_set!_ne (b : ByteArray) (i j : Nat) (v : UInt8) (hne : i ≠ j) :
    (b.set! i v).get! j = b.get! j := by
  change (b.data.setIfInBounds i v)[j]! = b.data[j]!
  by_cases hi : i < b.size
  · by_cases hj : j < b.size
    · simp [Array.setIfInBounds, hi, hj, hne]
    · have hsz : (b.data.setIfInBounds i v).size = b.data.size := Array.size_setIfInBounds
      have hj' : ¬ j < (b.data.setIfInBounds i v).size := by rw [hsz]; exact hj
      rw [getElem!_neg _ j hj', getElem!_neg _ j hj]
  · simp [Array.setIfInBounds, hi]

theorem baWriteU64LE_get!_out (b : ByteArray) (off j : Nat) (v : UInt64)
    (hout : j < off ∨ off + 8 ≤ j) :
    (baWriteU64LE b off v).get! j = b.get! j := by
  unfold baWriteU64LE
  split
  · dsimp only
    repeat rw [ba_get!_set!_ne _ _ _ _ (by omega)]
  · rfl

theorem baReadU64LE_write_disjoint (b : ByteArray) (off1 off2 : Nat) (v : UInt64)
    (hdisj : off1 + 8 ≤ off2 ∨ off2 + 8 ≤ off1) :
    baReadU64LE (baWriteU64LE b off1 v) off2 = baReadU64LE b off2 := by
  unfold baReadU64LE baReadU32LE
  rw [baWriteU64LE_size]
  split
  · have h1 : off2 + 4 ≤ b.size := by omega
    simp only [h1, ↓reduceIte]
    repeat rw [baWriteU64LE_get!_out b off1 _ v (by omega)]
  · rfl

set_option maxHeartbeats 1600000 in
theorem baReadU64LE_write_self (b : ByteArray) (off : Nat) (v : UInt64)
    (h : off + 8 ≤ b.size) :
    baReadU64LE (baWriteU64LE b off v) off = v := by
  unfold baReadU64LE baReadU32LE
  simp only [baWriteU64LE_size, h, show off + 4 ≤ b.size by omega, ↓reduceIte]
  simp (disch := (try simp only [ByteArray.size_set!]); omega) only
    [baWriteU64LE, h, ↓reduceIte, ba_get!_set!_ne, ba_get!_set!_self]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
             UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
             UInt64.toBitVec_toUInt8, UInt64.toBitVec_and, UInt64.toBitVec_shiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_setWidth]
  have : i < 8 ∨ 8 ≤ i ∧ i < 16 ∨ 16 ≤ i ∧ i < 24 ∨ 24 ≤ i ∧ i < 32 ∨
      32 ≤ i ∧ i < 40 ∨ 40 ≤ i ∧ i < 48 ∨ 48 ≤ i ∧ i < 56 ∨ 56 ≤ i := by omega
  rcases this with h|h|h|h|h|h|h|h <;>
    simp (disch := omega) [Nat.sub_sub, decide_eq_true, decide_eq_false, hi]

end Sinter.Ir.Slab
