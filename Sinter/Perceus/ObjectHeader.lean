/- SPDX-License-Identifier: AGPL-3.0-only -/
import Trjitt.AxiomGate

/-! The allocator and inline constructors share one header codec. -/
set_option autoImplicit false
namespace Sinter.Perceus

/-- Low-level header encoder. The last argument is the packed pair of counts. -/
@[inline] def packObjHdr (rc : UInt32) (tag : UInt16) (nfields : UInt16) : UInt64 :=
  rc.toUInt64 |||
  (tag.toUInt64 <<< 32) |||
  (nfields.toUInt64 <<< 48)

@[inline] def unpackObjRc      (hdr : UInt64) : UInt32 := (hdr &&& 0xFFFFFFFF).toUInt32
@[inline] def unpackObjTag     (hdr : UInt64) : UInt16 := ((hdr >>> 32) &&& 0xFFFF).toUInt16
@[inline] def unpackObjNFields (hdr : UInt64) : UInt16 := ((hdr >>> 48) &&& 0xFFFF).toUInt16

theorem unpack_packObjHdr (rc : UInt32) (tag : UInt16) (nfields : UInt16) :
    unpackObjRc (packObjHdr rc tag nfields) = rc ∧
    unpackObjTag (packObjHdr rc tag nfields) = tag ∧
    unpackObjNFields (packObjHdr rc tag nfields) = nfields := by
  have hshl (x y : UInt64) : (x <<< y).toNat = x.toNat * 2 ^ (y.toNat % 64) % 2 ^ 64 :=
    (UInt64.toNat_shiftLeft x y).trans (congrArg (· % 2 ^ 64) (Nat.shiftLeft_eq _ _))
  have hshr (x y : UInt64) : (x >>> y).toNat = x.toNat / 2 ^ (y.toNat % 64) :=
    (UInt64.toNat_shiftRight x y).trans (Nat.shiftRight_eq_div_pow _ _)
  have hrc := rc.toNat_lt
  have htg := tag.toNat_lt
  have hnf := nfields.toNat_lt
  have hhdr : (packObjHdr rc tag nfields).toNat =
      rc.toNat + tag.toNat * 2 ^ 32 + nfields.toNat * 2 ^ 48 := by
    unfold packObjHdr
    simp only [UInt64.toNat_or, hshl, UInt32.toNat_toUInt64, UInt16.toNat_toUInt64]
    rw [show (32 : UInt64).toNat % 64 = 32 from rfl,
        show (48 : UInt64).toNat % 64 = 48 from rfl,
        Nat.mod_eq_of_lt (by omega : tag.toNat * 2 ^ 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : nfields.toNat * 2 ^ 48 < 2 ^ 64)]
    have h1 : rc.toNat ||| tag.toNat * 2 ^ 32 = rc.toNat + tag.toNat * 2 ^ 32 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
    have h2 : (rc.toNat + tag.toNat * 2 ^ 32) ||| nfields.toNat * 2 ^ 48 =
        rc.toNat + tag.toNat * 2 ^ 32 + nfields.toNat * 2 ^ 48 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
    rw [h1, h2]
  have hm32 (x : Nat) : x &&& 4294967295 = x % 4294967296 := by
    change x &&& (2 ^ 32 - 1) = x % 2 ^ 32
    exact Nat.and_two_pow_sub_one_eq_mod x 32
  have hm16 (x : Nat) : x &&& 65535 = x % 65536 := by
    change x &&& (2 ^ 16 - 1) = x % 2 ^ 16
    exact Nat.and_two_pow_sub_one_eq_mod x 16
  refine ⟨?_, ?_, ?_⟩
  · apply UInt32.toNat_inj.mp
    unfold unpackObjRc
    rw [UInt64.toNat_toUInt32, UInt64.toNat_and, hhdr, show (0xFFFFFFFF : UInt64).toNat = 4294967295 from rfl, hm32]
    omega
  · apply UInt16.toNat_inj.mp
    unfold unpackObjTag
    rw [UInt64.toNat_toUInt16, UInt64.toNat_and, hshr, show (32 : UInt64).toNat % 64 = 32 from rfl, hhdr,
        show (0xFFFF : UInt64).toNat = 65535 from rfl, hm16]
    omega
  · apply UInt16.toNat_inj.mp
    unfold unpackObjNFields
    rw [UInt64.toNat_toUInt16, UInt64.toNat_and, hshr, show (48 : UInt64).toNat % 64 = 48 from rfl, hhdr,
        show (0xFFFF : UInt64).toNat = 65535 from rfl, hm16]
    omega

#trjitt_verify_axioms unpack_packObjHdr

/-- The two count bytes also form the layout argument to the runtime. -/
@[inline] def packCounts (scan raw : UInt8) : UInt16 :=
  (scan.toNat + 256 * raw.toNat).toUInt16

@[inline] def packSplitObjHdr (rc : UInt32) (tag : UInt16) (scan raw : UInt8) : UInt64 :=
  packObjHdr rc tag (packCounts scan raw)

@[inline] def unpackObjNumScanFields (hdr : UInt64) : UInt8 :=
  (unpackObjNFields hdr).toUInt8

@[inline] def unpackObjNumRawWords (hdr : UInt64) : UInt8 :=
  ((unpackObjNFields hdr).toNat / 256).toUInt8

@[inline] def unpackObjTotalFields (hdr : UInt64) : UInt16 :=
  (unpackObjNumScanFields hdr).toUInt16 + (unpackObjNumRawWords hdr).toUInt16

theorem unpack_packSplitObjHdr (rc : UInt32) (tag : UInt16) (scan raw : UInt8) :
    let hdr := packSplitObjHdr rc tag scan raw
    unpackObjRc hdr = rc ∧ unpackObjTag hdr = tag ∧
    unpackObjNumScanFields hdr = scan ∧ unpackObjNumRawWords hdr = raw ∧
    unpackObjTotalFields hdr = scan.toUInt16 + raw.toUInt16 := by
  obtain ⟨hr,ht,hn⟩ := unpack_packObjHdr rc tag (packCounts scan raw)
  have hscan := scan.toNat_lt
  have hraw := raw.toNat_lt
  have h : (packCounts scan raw).toNat = scan.toNat + 256 * raw.toNat := by
    change (scan.toNat + 256 * raw.toNat) % 65536 = _
    omega
  dsimp only [packSplitObjHdr, unpackObjTotalFields, unpackObjNumScanFields, unpackObjNumRawWords]
  rw [hn]
  have hs : (packCounts scan raw).toUInt8 = scan := by
    apply UInt8.toNat_inj.mp
    rw [UInt16.toNat_toUInt8, h]
    omega
  have hw : ((packCounts scan raw).toNat / 256).toUInt8 = raw := by
    apply UInt8.toNat_inj.mp
    rw [h]
    change ((scan.toNat + 256 * raw.toNat) / 256) % 256 = _
    omega
  exact ⟨hr, ht, hs, hw, by rw [hs, hw]⟩

theorem packSplitObjHdr_zero_raw (rc : UInt32) (tag : UInt16) (scan : UInt8) :
    packSplitObjHdr rc tag scan 0 = packObjHdr rc tag scan.toUInt16 := by
  unfold packSplitObjHdr
  congr 1
  apply UInt16.toNat_inj.mp
  rw [UInt8.toNat_toUInt16]
  have h := scan.toNat_lt
  change (scan.toNat + 256 * 0) % 65536 = _
  omega

#trjitt_verify_axioms unpack_packSplitObjHdr
#trjitt_verify_axioms packSplitObjHdr_zero_raw

end Sinter.Perceus
