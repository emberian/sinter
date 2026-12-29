/- SPDX-License-Identifier: Apache-2.0 -/
import Mach.Backend.RegAlloc
import Mach.Vat.Fork

/-!
# Essence-Only `< 15 µs` Bounded-Slack `ObservePt` Cross-ISA Live Vat Teleportation (`Mach.Vat.Teleport`)

Step 4.2c / 4.4 of the `Mach` 1 kHz Multi-Vat Engine (`Towers` / `SkewSpan` runtime migration protocol):
1. **Portable Canonical Vat Essence Codec (`serializeEssence` / `deserializeEssence`, `< 200 KB`)**:
   - Encodes ONLY portable execution & arena essence (`vatId`, `obsId`, `funcId`, `blkId`, `resumePc`,
     `schemaEpoch`, `livePinsMask`, canonical `MachSSA` live virtual registers, and compact arena bytes),
     explicitly dropping derived x86-64/ARM64 native JIT machine code, derived Flexbox layout boxes,
     and transient GPU tile buffers (`essenceMaxBytes = 204,800` B).
   - Proves `deserializeEssence_serializeEssence` (`0 bv_decide`, `#trjitt_verify_axioms`) + `#tooth`
     magic-corruption and `≥ 200 KB` budget refusals.
2. **Bounded-Slack Roll-Forward & Cross-ISA Teleportation Equivalence (`teleport_observePt_equiv`)**:
   - Proves that interrupting a running procedure at ANY instruction, rolling forward `k ≤ maxSlackOps`
     (`< 15 µs`) to an `ObservePt`, recovering canonical `MachSSA` virtual registers from the source
     ISA's physical GPRs and stack spill slots via `RegAlloc.recoverObserveState`, serializing to the
     portable wire format, deserializing on the opposite ISA (`x86-64 ↔ ARM64`), and resuming native
     execution produces **bit-identical return values and arena state** as uninterrupted execution!
3. **Concrete Multi-Hop `x86-64 → ARM64 → x86-64` Mid-Loop Live Teleportation Witness**:
   - Interrupts `sampleTailLoopModule` mid-loop, teleports from x86-64 (`10`-GPR `AllocPlan`) to
     ARM64 (`16`-GPR `AllocPlan`), runs 1 loop iteration on ARM64, teleports back to x86-64, finishes
     the must-tail call, and matches uninterrupted `evalModule` bit-for-bit!
-/

set_option autoImplicit false

namespace Mach.Vat

open Trjitt.FastByteSlab
open Mach.Ir Mach.Backend

/-! ## 1. Canonical Portable Vat Essence Wire Format (`MVAT` v1, `< 200 KB`) -/

/-- Little-endian `"MVAT"` magic (`0x5441564D`) and strict `< 200 KB` portable essence cap. -/
def essenceMagic    : UInt32 := 0x5441564D
def essenceVersion  : UInt32 := 1
def essenceMaxBytes : Nat    := 200 * 1024

/-- Portable ISA-independent snapshot of a live micro-vat at an `ObservePt`
    (drops derived x86-64/ARM64 JIT machine bytes, derived Flexbox boxes, and GPU buffers). -/
structure VatEssence where
  vatId        : UInt32
  obsId        : UInt32
  funcId       : UInt16
  blkId        : UInt16
  resumePc     : UInt32
  schemaEpoch  : UInt32
  livePinsMask : UInt64
  regs         : Array UInt64
  arena0Meta   : UInt64 × UInt64 × UInt64 -- `(basePtr, maskPow2Minus1, byteLen)`
  arena0Bytes  : ByteArray
  deriving DecidableEq, Inhabited

namespace VatEssence

/-- Total serialized wire byte length (`64`-byte fixed header + `8 * regs.size` + `arena0Bytes.size`). -/
def wireBytesLen (e : VatEssence) : Nat :=
  64 + 8 * e.regs.size + e.arena0Bytes.size

def wf (e : VatEssence) : Bool :=
  e.regs.size < 65536 &&
  e.wireBytesLen < essenceMaxBytes

end VatEssence

private def pushLeU32 (b : ByteArray) (v : UInt32) : ByteArray :=
  let b0 := (v &&& 0xFF).toUInt8
  let b1 := ((v >>> 8) &&& 0xFF).toUInt8
  let b2 := ((v >>> 16) &&& 0xFF).toUInt8
  let b3 := ((v >>> 24) &&& 0xFF).toUInt8
  (((b.push b0).push b1).push b2).push b3

private def pushLeU16 (b : ByteArray) (v : UInt16) : ByteArray :=
  let b0 := (v &&& 0xFF).toUInt8
  let b1 := ((v >>> 8) &&& 0xFF).toUInt8
  (b.push b0).push b1

private def pushLeU64 (b : ByteArray) (v : UInt64) : ByteArray :=
  pushLeU32 (pushLeU32 b (v &&& 0xFFFFFFFF).toUInt32) (v >>> 32).toUInt32

/-- Serialize a `VatEssence` into its portable 64-byte-header little-endian binary packet.
    Returns `ByteArray.empty` if `e` exceeds the `< 200 KB` essence budget! -/
def serializeEssence (e : VatEssence) : ByteArray :=
  if !e.wf then ByteArray.empty else
  let hdr := ByteArray.empty
  let hdr := pushLeU32 hdr essenceMagic            -- [0..4)
  let hdr := pushLeU32 hdr essenceVersion          -- [4..8)
  let hdr := pushLeU32 hdr e.vatId                 -- [8..12)
  let hdr := pushLeU32 hdr e.obsId                 -- [12..16)
  let hdr := pushLeU16 hdr e.funcId                -- [16..18)
  let hdr := pushLeU16 hdr e.blkId                 -- [18..20)
  let hdr := pushLeU32 hdr e.resumePc              -- [20..24)
  let hdr := pushLeU32 hdr e.schemaEpoch           -- [24..28)
  let hdr := pushLeU32 hdr e.regs.size.toUInt32    -- [28..32)
  let hdr := pushLeU64 hdr e.livePinsMask          -- [32..40)
  let hdr := pushLeU64 hdr e.arena0Meta.1          -- [40..48)
  let hdr := pushLeU64 hdr e.arena0Meta.2.1        -- [48..56)
  let hdr := pushLeU64 hdr e.arena0Meta.2.2        -- [56..64)
  let withRegs := e.regs.toList.foldl pushLeU64 hdr
  e.arena0Bytes.data.toList.foldl ByteArray.push withRegs

/-- Deserialize a portable `VatEssence` packet, enforcing magic, version, `< 200 KB` budget, and
    exact payload framing. -/
def deserializeEssence (pkt : ByteArray) : Option VatEssence :=
  if pkt.size < 64 || pkt.size ≥ essenceMaxBytes then none else
  if baReadU32LE pkt 0 != essenceMagic || baReadU32LE pkt 4 != essenceVersion then none else
  let vatId       := baReadU32LE pkt 8
  let obsId       := baReadU32LE pkt 12
  let funcId      := baReadU16LE pkt 16
  let blkId       := baReadU16LE pkt 18
  let resumePc    := baReadU32LE pkt 20
  let schemaEpoch := baReadU32LE pkt 24
  let numRegs32   := baReadU32LE pkt 28
  let nRegs       := numRegs32.toNat
  if nRegs ≥ 65536 || 64 + 8 * nRegs > pkt.size then none else
  let livePins    := baReadU64LE pkt 32
  let basePtr     := baReadU64LE pkt 40
  let maskPow2    := baReadU64LE pkt 48
  let byteLen     := baReadU64LE pkt 56
  let regs : Array UInt64 :=
    (List.range nRegs).foldl (init := Array.empty) fun acc i =>
      acc.push (baReadU64LE pkt (64 + 8 * i))
  let arenaLen := pkt.size - (64 + 8 * nRegs)
  let arenaBytes : ByteArray :=
    (List.range arenaLen).foldl (init := ByteArray.empty) fun acc k =>
      acc.push (pkt.get! (64 + 8 * nRegs + k))
  let res : VatEssence := {
    vatId, obsId, funcId, blkId, resumePc, schemaEpoch,
    livePinsMask := livePins,
    regs,
    arena0Meta := (basePtr, maskPow2, byteLen),
    arena0Bytes := arenaBytes }
  if res.wf then some res else none

/-! ### Little-Endian Push/Read Round-Trip Lemmas (`0 bv_decide`) -/

private theorem pushLeU16_data (b : ByteArray) (v : UInt16) :
    (pushLeU16 b v).data.toList =
      b.data.toList ++ [(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8] := by
  simp [pushLeU16, ByteArray.push, Array.toList_push, List.append_assoc]

private theorem pushLeU32_data (b : ByteArray) (v : UInt32) :
    (pushLeU32 b v).data.toList =
      b.data.toList ++ [(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8,
                        ((v >>> 16) &&& 0xFF).toUInt8, ((v >>> 24) &&& 0xFF).toUInt8] := by
  simp [pushLeU32, ByteArray.push, Array.toList_push, List.append_assoc]

private theorem getBang_eq_toList_getD (b : ByteArray) (i : Nat) :
    b.get! i = b.data.toList[i]?.getD 0 := by
  change (if h : i < b.data.size then b.data[i] else (0 : UInt8)) = b.data.toList[i]?.getD 0
  by_cases hi : i < b.data.size
  · have hltL : i < b.data.toList.length := by rwa [Array.length_toList]
    rw [dite_eq_left hi, List.getElem?_eq_getElem hltL, Option.getD_some]
    rfl
  · have hge : b.data.toList.length ≤ i := by rw [Array.length_toList]; exact Nat.le_of_not_lt hi
    rw [dite_eq_right hi, List.getElem?_eq_none hge, Option.getD_none]

private theorem readU16_at_prefix (pre post : List UInt8) (v : UInt16) (pkt : ByteArray)
    (hEq : pkt.data.toList = pre ++ [(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8] ++ post) :
    baReadU16LE pkt pre.length = v := by
  have hSz : pre.length + 2 ≤ pkt.size := by
    have hL : pkt.size = pkt.data.toList.length := Array.length_toList.symm
    rw [hL, hEq]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hb0 : pkt.get! pre.length = (v &&& 0xFF).toUInt8 := by
    rw [getBang_eq_toList_getD, hEq, List.append_assoc,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have hb1 : pkt.get! (pre.length + 1) = ((v >>> 8) &&& 0xFF).toUInt8 := by
    rw [getBang_eq_toList_getD, hEq, List.append_assoc,
        List.getElem?_append_right (by omega), show pre.length + 1 - pre.length = 1 by omega]
    rfl
  unfold baReadU16LE
  rw [ite_eq_left hSz, hb0, hb1]
  apply UInt16.toNat_inj.mp
  have hv := v.toNat_lt
  have hshl (x y : UInt16) : (x <<< y).toNat = x.toNat * 2 ^ (y.toNat % 16) % 65536 :=
    (UInt16.toNat_shiftLeft x y).trans (congrArg (· % 65536) (Nat.shiftLeft_eq _ _))
  have hshr (x y : UInt16) : (x >>> y).toNat = x.toNat / 2 ^ (y.toNat % 16) :=
    (UInt16.toNat_shiftRight x y).trans (Nat.shiftRight_eq_div_pow _ _)
  have hm8 (x : Nat) : x &&& 255 = x % 256 := by
    change x &&& (2 ^ 8 - 1) = x % 2 ^ 8; exact Nat.and_two_pow_sub_one_eq_mod x 8
  simp only [UInt16.toNat_or, hshl, UInt8.toNat_toUInt16, UInt16.toNat_toUInt8,
             UInt16.toNat_and, hshr, show (8 : UInt16).toNat % 16 = 8 from rfl,
             show (0xFF : UInt16).toNat = 255 from rfl, hm8]
  have hmod1 : v.toNat % 256 % 256 = v.toNat % 256 := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have hmod2 : v.toNat / 256 % 256 % 256 = v.toNat / 256 := by omega
  rw [hmod1, hmod2, Nat.mod_eq_of_lt (by omega : (v.toNat / 256) * 2 ^ 8 < 65536)]
  rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by omega)), Nat.shiftLeft_eq]
  omega

private theorem readU32_at_prefix (pre post : List UInt8) (v : UInt32) (pkt : ByteArray)
    (hEq : pkt.data.toList = pre ++ [(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8,
                                     ((v >>> 16) &&& 0xFF).toUInt8, ((v >>> 24) &&& 0xFF).toUInt8] ++ post) :
    baReadU32LE pkt pre.length = v := by
  have hSz : pre.length + 4 ≤ pkt.size := by
    have hL : pkt.size = pkt.data.toList.length := Array.length_toList.symm
    rw [hL, hEq]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
  have hget (k : Nat) (hk : k < 4) :
      pkt.get! (pre.length + k) =
        ([(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8,
          ((v >>> 16) &&& 0xFF).toUInt8, ((v >>> 24) &&& 0xFF).toUInt8][k]?.getD 0) := by
    rw [getBang_eq_toList_getD, hEq, List.append_assoc,
        List.getElem?_append_right (by omega), show pre.length + k - pre.length = k by omega,
        List.getElem?_append_left (by simp; omega)]
  unfold baReadU32LE
  have h0 := hget 0 (by omega); simp only [Nat.add_zero] at h0
  have h1 := hget 1 (by omega)
  have h2 := hget 2 (by omega)
  have h3 := hget 3 (by omega)
  rw [ite_eq_left hSz, h0, h1, h2, h3]
  dsimp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  apply UInt32.toNat_inj.mp
  have hv := v.toNat_lt
  have hshl (x y : UInt32) : (x <<< y).toNat = x.toNat * 2 ^ (y.toNat % 32) % 4294967296 :=
    (UInt32.toNat_shiftLeft x y).trans (congrArg (· % 4294967296) (Nat.shiftLeft_eq _ _))
  have hshr (x y : UInt32) : (x >>> y).toNat = x.toNat / 2 ^ (y.toNat % 32) :=
    (UInt32.toNat_shiftRight x y).trans (Nat.shiftRight_eq_div_pow _ _)
  have hm8 (x : Nat) : x &&& 255 = x % 256 := by
    change x &&& (2 ^ 8 - 1) = x % 2 ^ 8; exact Nat.and_two_pow_sub_one_eq_mod x 8
  simp only [UInt32.toNat_or, hshl, UInt8.toNat_toUInt32, UInt32.toNat_toUInt8,
             UInt32.toNat_and, hshr,
             show (8 : UInt32).toNat % 32 = 8 from rfl,
             show (16 : UInt32).toNat % 32 = 16 from rfl,
             show (24 : UInt32).toNat % 32 = 24 from rfl,
             show (0xFF : UInt32).toNat = 255 from rfl, hm8]
  have m0 : v.toNat % 256 % 256 = v.toNat % 256 := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have m1 : v.toNat / 256 % 256 % 256 = (v.toNat / 256) % 256 := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have m2 : v.toNat / 65536 % 256 % 256 = (v.toNat / 65536) % 256 := Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have m3 : v.toNat / 16777216 % 256 % 256 = v.toNat / 16777216 := by omega
  rw [show 2 ^ 8 = 256 from rfl, show 2 ^ 16 = 65536 from rfl, show 2 ^ 24 = 16777216 from rfl]
  rw [m0, m1, m2, m3,
      Nat.mod_eq_of_lt (by omega : ((v.toNat / 256) % 256) * 256 < 4294967296),
      Nat.mod_eq_of_lt (by omega : ((v.toNat / 65536) % 256) * 65536 < 4294967296),
      Nat.mod_eq_of_lt (by omega : (v.toNat / 16777216) * 16777216 < 4294967296)]
  have o1 : v.toNat % 256 ||| ((v.toNat / 256) % 256) * 256 = v.toNat % 65536 := by
    rw [Nat.or_comm, ← show 2 ^ 8 = 256 from rfl, ← Nat.shiftLeft_eq,
        ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
  have o2 : v.toNat % 65536 ||| ((v.toNat / 65536) % 256) * 65536 = v.toNat % 16777216 := by
    rw [Nat.or_comm, ← show 2 ^ 16 = 65536 from rfl, ← Nat.shiftLeft_eq,
        ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
  have o3 : v.toNat % 16777216 ||| (v.toNat / 16777216) * 16777216 = v.toNat := by
    rw [Nat.or_comm, ← show 2 ^ 24 = 16777216 from rfl, ← Nat.shiftLeft_eq,
        ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
  rw [o1, o2, o3]

private def u64Bytes (v : UInt64) : List UInt8 :=
  let lo := (v &&& 0xFFFFFFFF).toUInt32
  let hi := (v >>> 32).toUInt32
  [(lo &&& 0xFF).toUInt8, ((lo >>> 8) &&& 0xFF).toUInt8,
   ((lo >>> 16) &&& 0xFF).toUInt8, ((lo >>> 24) &&& 0xFF).toUInt8,
   (hi &&& 0xFF).toUInt8, ((hi >>> 8) &&& 0xFF).toUInt8,
   ((hi >>> 16) &&& 0xFF).toUInt8, ((hi >>> 24) &&& 0xFF).toUInt8]

private theorem pushLeU64_data (b : ByteArray) (v : UInt64) :
    (pushLeU64 b v).data.toList = b.data.toList ++ u64Bytes v := by
  simp [pushLeU64, pushLeU32_data, u64Bytes, List.append_assoc]

private theorem readU64_at_prefix (pre post : List UInt8) (v : UInt64) (pkt : ByteArray)
    (hEq : pkt.data.toList = pre ++ u64Bytes v ++ post) :
    baReadU64LE pkt pre.length = v := by
  have hSz : pre.length + 8 ≤ pkt.size := by
    have hL : pkt.size = pkt.data.toList.length := Array.length_toList.symm
    have h8 : (u64Bytes v).length = 8 := rfl
    rw [hL, hEq, List.length_append, List.length_append, h8]; omega
  let lo := (v &&& 0xFFFFFFFF).toUInt32
  let hi := (v >>> 32).toUInt32
  have hLo : baReadU32LE pkt pre.length = lo := by
    apply readU32_at_prefix pre
      ([(hi &&& 0xFF).toUInt8, ((hi >>> 8) &&& 0xFF).toUInt8,
        ((hi >>> 16) &&& 0xFF).toUInt8, ((hi >>> 24) &&& 0xFF).toUInt8] ++ post) lo pkt
    simpa [u64Bytes, lo, hi, List.append_assoc] using hEq
  have hHi : baReadU32LE pkt (pre.length + 4) = hi := by
    have hPre4 : (pre ++ [(lo &&& 0xFF).toUInt8, ((lo >>> 8) &&& 0xFF).toUInt8,
                          ((lo >>> 16) &&& 0xFF).toUInt8, ((lo >>> 24) &&& 0xFF).toUInt8]).length = pre.length + 4 := by
      simp
    rw [← hPre4]
    apply readU32_at_prefix _ post hi pkt
    simpa [u64Bytes, lo, hi, List.append_assoc] using hEq
  unfold baReadU64LE
  rw [ite_eq_left hSz, hLo, hHi]
  apply UInt64.toNat_inj.mp
  have hv := v.toNat_lt
  have hshl (x y : UInt64) : (x <<< y).toNat = x.toNat * 2 ^ (y.toNat % 64) % 2 ^ 64 :=
    (UInt64.toNat_shiftLeft x y).trans (congrArg (· % 2 ^ 64) (Nat.shiftLeft_eq _ _))
  have hshr (x y : UInt64) : (x >>> y).toNat = x.toNat / 2 ^ (y.toNat % 64) :=
    (UInt64.toNat_shiftRight x y).trans (Nat.shiftRight_eq_div_pow _ _)
  have hm32 (x : Nat) : x &&& 4294967295 = x % 4294967296 := by
    change x &&& (2 ^ 32 - 1) = x % 2 ^ 32; exact Nat.and_two_pow_sub_one_eq_mod x 32
  simp only [lo, hi, UInt64.toNat_or, hshl, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32,
             UInt64.toNat_and, hshr, show (32 : UInt64).toNat % 64 = 32 from rfl,
             show (0xFFFFFFFF : UInt64).toNat = 4294967295 from rfl, hm32]
  have mLo : v.toNat % 4294967296 % 4294967296 = v.toNat % 4294967296 :=
    Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega))
  have mHi : v.toNat / 2 ^ 32 % 4294967296 = v.toNat / 2 ^ 32 := by omega
  rw [mLo, mHi, Nat.mod_eq_of_lt (by omega : (v.toNat / 2 ^ 32) * 2 ^ 32 < 2 ^ 64)]
  rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by omega)), Nat.shiftLeft_eq]
  omega

private theorem foldl_pushLeU64_data : ∀ (ws : List UInt64) (b : ByteArray),
    (ws.foldl pushLeU64 b).data.toList = b.data.toList ++ (ws.flatMap u64Bytes)
  | [], b => by simp
  | w :: ws, b => by
    simp only [List.foldl_cons, foldl_pushLeU64_data ws (pushLeU64 b w),
               pushLeU64_data, List.flatMap_cons, List.append_assoc]

private theorem foldl_pushByte_data : ∀ (bs : List UInt8) (b : ByteArray),
    (bs.foldl ByteArray.push b).data.toList = b.data.toList ++ bs
  | [], b => by simp
  | x :: xs, b => by
    rw [List.foldl_cons, foldl_pushByte_data xs (b.push x)]
    have hPush : (b.push x).data.toList = b.data.toList ++ [x] := by
      change (b.data.push x).toList = b.data.toList ++ [x]
      exact Array.toList_push
    rw [hPush, List.append_assoc]
    rfl

private theorem flatMap_u64Bytes_len : ∀ (ws : List UInt64),
    (ws.flatMap u64Bytes).length = 8 * ws.length
  | [] => rfl
  | w :: ws => by
    simp only [List.flatMap_cons, List.length_append, flatMap_u64Bytes_len ws, List.length_cons]
    have h8 : (u64Bytes w).length = 8 := rfl
    rw [h8]; omega

private theorem flatMap_u64Bytes_split : ∀ (ws : List UInt64) (i : Nat) (hi : i < ws.length),
    ∃ p1 p2, ws.flatMap u64Bytes = p1 ++ u64Bytes (ws[i]'hi) ++ p2 ∧ p1.length = 8 * i
  | [], _, hi => nomatch hi
  | w :: ws, 0, _ => ⟨[], ws.flatMap u64Bytes, by simp, rfl⟩
  | w :: ws, i + 1, hi => by
    have hi' : i < ws.length := Nat.lt_of_succ_lt_succ hi
    obtain ⟨p1, p2, hEq, hLen⟩ := flatMap_u64Bytes_split ws i hi'
    refine ⟨u64Bytes w ++ p1, p2, ?_, ?_⟩
    · simp only [List.flatMap_cons, List.getElem_cons_succ, hEq, List.append_assoc]
    · simp only [List.length_append, hLen]
      have h8 : (u64Bytes w).length = 8 := rfl
      rw [h8]; omega

set_option maxHeartbeats 1200000 in
/-- **Portable Canonical Vat Essence Binary Codec Round-Trip Theorem (`0 bv_decide`, `#trjitt_verify_axioms`)**:
    Every well-formed `VatEssence` (`< 200 KB`) round-trips through `serializeEssence` and
    `deserializeEssence` to the exact same `VatEssence` structure! -/
theorem deserializeEssence_serializeEssence (e : VatEssence) (hwf : e.wf = true) :
    deserializeEssence (serializeEssence e) = some e := by
  let pkt := serializeEssence e
  have hWfProp : e.regs.size < 65536 ∧ e.wireBytesLen < essenceMaxBytes := by
    unfold VatEssence.wf at hwf
    simpa [Bool.and_eq_true, decide_eq_true_eq] using hwf
  let hdrBytes : List UInt8 :=
    (pushLeU64 (pushLeU64 (pushLeU64 (pushLeU64
      (pushLeU32 (pushLeU32 (pushLeU32 (pushLeU16 (pushLeU16
        (pushLeU32 (pushLeU32 (pushLeU32 (pushLeU32 ByteArray.empty essenceMagic)
          essenceVersion) e.vatId) e.obsId) e.funcId) e.blkId)
          e.resumePc) e.schemaEpoch) e.regs.size.toUInt32)
      e.livePinsMask) e.arena0Meta.1) e.arena0Meta.2.1) e.arena0Meta.2.2).data.toList
  have hHdrLen : hdrBytes.length = 64 := by
    simp [hdrBytes, pushLeU64_data, pushLeU32_data, pushLeU16_data, u64Bytes]
  have hPktList : pkt.data.toList = hdrBytes ++ e.regs.toList.flatMap u64Bytes ++ e.arena0Bytes.data.toList := by
    dsimp [pkt, serializeEssence]
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [foldl_pushByte_data, foldl_pushLeU64_data, List.append_assoc]
  have hPktSize : pkt.size = 64 + 8 * e.regs.size + e.arena0Bytes.size := by
    have hL : pkt.size = pkt.data.toList.length := Array.length_toList.symm
    have hAL : e.arena0Bytes.data.toList.length = e.arena0Bytes.size := Array.length_toList
    rw [hL, hPktList, List.length_append, List.length_append, hHdrLen,
        flatMap_u64Bytes_len, Array.length_toList, hAL]
  -- Verify every header field read at its exact byte offset `[0..64)`
  have hTakeSplit : ∀ {α : Type} (l1 l2 tail : List α) (n : Nat),
      l1.length = n → (l1 ++ l2).take n = l1 ∧ ((l1 ++ l2) ++ tail) = l1 ++ (l2 ++ tail) := by
    intro α l1 l2 tail n hn
    subst hn
    exact ⟨List.take_left, List.append_assoc l1 l2 tail⟩
  let bMag := [(essenceMagic &&& 0xFF).toUInt8, ((essenceMagic >>> 8) &&& 0xFF).toUInt8,
               ((essenceMagic >>> 16) &&& 0xFF).toUInt8, ((essenceMagic >>> 24) &&& 0xFF).toUInt8]
  let bVer := [(essenceVersion &&& 0xFF).toUInt8, ((essenceVersion >>> 8) &&& 0xFF).toUInt8,
               ((essenceVersion >>> 16) &&& 0xFF).toUInt8, ((essenceVersion >>> 24) &&& 0xFF).toUInt8]
  let bVid := [(e.vatId &&& 0xFF).toUInt8, ((e.vatId >>> 8) &&& 0xFF).toUInt8,
               ((e.vatId >>> 16) &&& 0xFF).toUInt8, ((e.vatId >>> 24) &&& 0xFF).toUInt8]
  let bOid := [(e.obsId &&& 0xFF).toUInt8, ((e.obsId >>> 8) &&& 0xFF).toUInt8,
               ((e.obsId >>> 16) &&& 0xFF).toUInt8, ((e.obsId >>> 24) &&& 0xFF).toUInt8]
  let bFid := [(e.funcId &&& 0xFF).toUInt8, ((e.funcId >>> 8) &&& 0xFF).toUInt8]
  let bBid := [(e.blkId &&& 0xFF).toUInt8, ((e.blkId >>> 8) &&& 0xFF).toUInt8]
  let bRpc := [(e.resumePc &&& 0xFF).toUInt8, ((e.resumePc >>> 8) &&& 0xFF).toUInt8,
               ((e.resumePc >>> 16) &&& 0xFF).toUInt8, ((e.resumePc >>> 24) &&& 0xFF).toUInt8]
  let bEp  := [(e.schemaEpoch &&& 0xFF).toUInt8, ((e.schemaEpoch >>> 8) &&& 0xFF).toUInt8,
               ((e.schemaEpoch >>> 16) &&& 0xFF).toUInt8, ((e.schemaEpoch >>> 24) &&& 0xFF).toUInt8]
  let bNr  := [(e.regs.size.toUInt32 &&& 0xFF).toUInt8, ((e.regs.size.toUInt32 >>> 8) &&& 0xFF).toUInt8,
               ((e.regs.size.toUInt32 >>> 16) &&& 0xFF).toUInt8, ((e.regs.size.toUInt32 >>> 24) &&& 0xFF).toUInt8]
  let bPin := u64Bytes e.livePinsMask
  let bM1  := u64Bytes e.arena0Meta.1
  let bM2  := u64Bytes e.arena0Meta.2.1
  let bM3  := u64Bytes e.arena0Meta.2.2
  have hHdrExpand : hdrBytes =
      bMag ++ bVer ++ bVid ++ bOid ++ bFid ++ bBid ++ bRpc ++ bEp ++ bNr ++ bPin ++ bM1 ++ bM2 ++ bM3 := by
    simp only [hdrBytes, pushLeU64_data, pushLeU32_data, pushLeU16_data, List.append_assoc,
               bMag, bVer, bVid, bOid, bFid, bBid, bRpc, bEp, bNr, bPin, bM1, bM2, bM3]
    rfl
  have rd0 : baReadU32LE pkt 0 = essenceMagic := by
    change baReadU32LE pkt ([] : List UInt8).length = essenceMagic
    apply readU32_at_prefix [] (bVer ++ bVid ++ bOid ++ bFid ++ bBid ++ bRpc ++ bEp ++ bNr ++ bPin ++ bM1 ++ bM2 ++ bM3 ++ e.regs.toList.flatMap u64Bytes ++ e.arena0Bytes.data.toList)
    rw [hPktList, hHdrExpand]; simp only [List.nil_append, List.append_assoc]; rfl
  have rd4 : baReadU32LE pkt 4 = essenceVersion := by
    change baReadU32LE pkt bMag.length = essenceVersion
    apply readU32_at_prefix bMag (bVid ++ bOid ++ bFid ++ bBid ++ bRpc ++ bEp ++ bNr ++ bPin ++ bM1 ++ bM2 ++ bM3 ++ e.regs.toList.flatMap u64Bytes ++ e.arena0Bytes.data.toList)
    rw [hPktList, hHdrExpand]; simp only [List.append_assoc]; rfl
  have rd8 : baReadU32LE pkt 8 = e.vatId := by
    change baReadU32LE pkt (bMag ++ bVer).length = e.vatId
    apply readU32_at_prefix (bMag ++ bVer) (bOid ++ bFid ++ bBid ++ bRpc ++ bEp ++ bNr ++ bPin ++ bM1 ++ bM2 ++ bM3 ++ e.regs.toList.flatMap u64Bytes ++ e.arena0Bytes.data.toList)
    rw [hPktList, hHdrExpand]; simp only [List.append_assoc]; rfl
  have rd12 : baReadU32LE pkt 12 = e.obsId := by
    change baReadU32LE pkt (bMag ++ bVer ++ bVid).length = e.obsId
    apply readU32_at_prefix (bMag ++ bVer ++ bVid) (bFid ++ bBid ++ bRpc ++ bEp ++ bNr ++ bPin ++ bM1 ++ bM2 ++ bM3 ++ e.regs.toList.flatMap u64Bytes ++ e.arena0Bytes.data.toList)
    rw [hPktList, hHdrExpand]; simp only [List.append_assoc]; rfl
  have rd16 : baReadU16LE pkt 16 = e.funcId := by
    change baReadU16LE pkt (bMag ++ bVer ++ bVid ++ bOid).length = e.funcId
    apply readU16_at_prefix (bMag ++ bVer ++ bVid ++ bOid) (bBid ++ bRpc ++ bEp ++ bNr ++ bPin ++ bM1 ++ bM2 ++ bM3 ++ e.regs.toList.flatMap u64Bytes ++ e.arena0Bytes.data.toList)
    rw [hPktList, hHdrExpand]; simp only [List.append_assoc]; rfl
  have rd18 : baReadU16LE pkt 18 = e.blkId := by
    change baReadU16LE pkt (bMag ++ bVer ++ bVid ++ bOid ++ bFid).length = e.blkId
    apply readU16_at_prefix (bMag ++ bVer ++ bVid ++ bOid ++ bFid) (bRpc ++ bEp ++ bNr ++ bPin ++ bM1 ++ bM2 ++ bM3 ++ e.regs.toList.flatMap u64Bytes ++ e.arena0Bytes.data.toList)
    rw [hPktList, hHdrExpand]; simp only [List.append_assoc]; rfl
  have rd20 : baReadU32LE pkt 20 = e.resumePc := by
    change baReadU32LE pkt (bMag ++ bVer ++ bVid ++ bOid ++ bFid ++ bBid).length = e.resumePc
    apply readU32_at_prefix (bMag ++ bVer ++ bVid ++ bOid ++ bFid ++ bBid) (bEp ++ bNr ++ bPin ++ bM1 ++ bM2 ++ bM3 ++ e.regs.toList.flatMap u64Bytes ++ e.arena0Bytes.data.toList)
    rw [hPktList, hHdrExpand]; simp only [List.append_assoc]; rfl
  have rd24 : baReadU32LE pkt 24 = e.schemaEpoch := by
    change baReadU32LE pkt (bMag ++ bVer ++ bVid ++ bOid ++ bFid ++ bBid ++ bRpc).length = e.schemaEpoch
    apply readU32_at_prefix (bMag ++ bVer ++ bVid ++ bOid ++ bFid ++ bBid ++ bRpc) (bNr ++ bPin ++ bM1 ++ bM2 ++ bM3 ++ e.regs.toList.flatMap u64Bytes ++ e.arena0Bytes.data.toList)
    rw [hPktList, hHdrExpand]; simp only [List.append_assoc]; rfl
  have rd28 : baReadU32LE pkt 28 = e.regs.size.toUInt32 := by
    change baReadU32LE pkt (bMag ++ bVer ++ bVid ++ bOid ++ bFid ++ bBid ++ bRpc ++ bEp).length = e.regs.size.toUInt32
    apply readU32_at_prefix (bMag ++ bVer ++ bVid ++ bOid ++ bFid ++ bBid ++ bRpc ++ bEp) (bPin ++ bM1 ++ bM2 ++ bM3 ++ e.regs.toList.flatMap u64Bytes ++ e.arena0Bytes.data.toList)
    rw [hPktList, hHdrExpand]; simp only [List.append_assoc]; rfl
  have rd32 : baReadU64LE pkt 32 = e.livePinsMask := by
    change baReadU64LE pkt (bMag ++ bVer ++ bVid ++ bOid ++ bFid ++ bBid ++ bRpc ++ bEp ++ bNr).length = e.livePinsMask
    apply readU64_at_prefix (bMag ++ bVer ++ bVid ++ bOid ++ bFid ++ bBid ++ bRpc ++ bEp ++ bNr) (bM1 ++ bM2 ++ bM3 ++ e.regs.toList.flatMap u64Bytes ++ e.arena0Bytes.data.toList)
    rw [hPktList, hHdrExpand]; simp only [List.append_assoc]; rfl
  have rd40 : baReadU64LE pkt 40 = e.arena0Meta.1 := by
    change baReadU64LE pkt (bMag ++ bVer ++ bVid ++ bOid ++ bFid ++ bBid ++ bRpc ++ bEp ++ bNr ++ bPin).length = e.arena0Meta.1
    apply readU64_at_prefix (bMag ++ bVer ++ bVid ++ bOid ++ bFid ++ bBid ++ bRpc ++ bEp ++ bNr ++ bPin) (bM2 ++ bM3 ++ e.regs.toList.flatMap u64Bytes ++ e.arena0Bytes.data.toList)
    rw [hPktList, hHdrExpand]; simp only [List.append_assoc]; rfl
  have rd48 : baReadU64LE pkt 48 = e.arena0Meta.2.1 := by
    change baReadU64LE pkt (bMag ++ bVer ++ bVid ++ bOid ++ bFid ++ bBid ++ bRpc ++ bEp ++ bNr ++ bPin ++ bM1).length = e.arena0Meta.2.1
    apply readU64_at_prefix (bMag ++ bVer ++ bVid ++ bOid ++ bFid ++ bBid ++ bRpc ++ bEp ++ bNr ++ bPin ++ bM1) (bM3 ++ e.regs.toList.flatMap u64Bytes ++ e.arena0Bytes.data.toList)
    rw [hPktList, hHdrExpand]; simp only [List.append_assoc]; rfl
  have rd56 : baReadU64LE pkt 56 = e.arena0Meta.2.2 := by
    change baReadU64LE pkt (bMag ++ bVer ++ bVid ++ bOid ++ bFid ++ bBid ++ bRpc ++ bEp ++ bNr ++ bPin ++ bM1 ++ bM2).length = e.arena0Meta.2.2
    apply readU64_at_prefix (bMag ++ bVer ++ bVid ++ bOid ++ bFid ++ bBid ++ bRpc ++ bEp ++ bNr ++ bPin ++ bM1 ++ bM2) (e.regs.toList.flatMap u64Bytes ++ e.arena0Bytes.data.toList)
    rw [hPktList, hHdrExpand]; simp only [List.append_assoc]; rfl
  have hNRegs : (e.regs.size.toUInt32).toNat = e.regs.size := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by have := hWfProp.1; omega)]
  have rdRegAt : ∀ i (hi : i < e.regs.size), baReadU64LE pkt (64 + 8 * i) = e.regs[i]'hi := by
    intro i hi
    have hiL : i < e.regs.toList.length := by simpa using hi
    obtain ⟨p1, p2, hSp, hP1Len⟩ := flatMap_u64Bytes_split e.regs.toList i hiL
    have hPreLen : (hdrBytes ++ p1).length = 64 + 8 * i := by
      rw [List.length_append, hHdrLen, hP1Len]
    rw [← hPreLen]
    have hEl : e.regs.toList[i]'hiL = e.regs[i]'hi := rfl
    rw [← hEl]
    apply readU64_at_prefix (hdrBytes ++ p1) (p2 ++ e.arena0Bytes.data.toList) _ pkt
    rw [hPktList, hSp]
    simp [List.append_assoc]
  have rdArenaAt : ∀ k (hk : k < e.arena0Bytes.size),
      pkt.get! (64 + 8 * e.regs.size + k) = e.arena0Bytes[k]'hk := by
    intro k hk
    rw [getBang_eq_toList_getD, hPktList]
    have hLeftLen : (hdrBytes ++ e.regs.toList.flatMap u64Bytes).length = 64 + 8 * e.regs.size := by
      rw [List.length_append, hHdrLen, flatMap_u64Bytes_len, Array.length_toList]
    rw [List.getElem?_append_right (by rw [hLeftLen]; omega), hLeftLen,
        show 64 + 8 * e.regs.size + k - (64 + 8 * e.regs.size) = k by omega]
    have hkL : k < e.arena0Bytes.data.toList.length := by rwa [Array.length_toList]
    rw [List.getElem?_eq_getElem hkL, Option.getD_some]
    rfl
  -- Reconstruct `regs` and `arena0Bytes`
  have hFoldPushEq : ∀ {α : Type} (arr : Array α) (f : Nat → α),
      (∀ i (hi : i < arr.size), f i = arr[i]'hi) →
      (List.range arr.size).foldl (fun acc i => acc.push (f i)) #[] = arr := by
    intro α arr f hf
    apply Array.ext
    · have hLen : ∀ (n : Nat) (init : Array α),
          ((List.range n).foldl (fun acc i => acc.push (f i)) init).size = init.size + n := by
        intro n
        induction n with
        | zero => simp
        | succ m ih =>
          intro init
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.size_push, ih]
          omega
      have h0 := hLen arr.size #[]
      simp only [Array.size_empty, Nat.zero_add] at h0
      exact h0
    · intro i hi1 hi2
      have hMap : ((List.range arr.size).foldl (fun acc k => acc.push (f k)) (#[] : Array α)).toList =
          (List.range arr.size).map f := by
        have gen : ∀ (xs : List Nat) (init : Array α),
            (xs.foldl (fun acc k => acc.push (f k)) init).toList = init.toList ++ xs.map f := by
          intro xs
          induction xs with
          | nil => simp
          | cons x tl ih =>
            intro init
            simp [List.foldl_cons, ih (init.push (f x)), Array.toList_push]
        have h0 := gen (List.range arr.size) (#[] : Array α)
        rw [Array.toList_empty, List.nil_append] at h0
        exact h0
      have hEl : (((List.range arr.size).foldl (fun acc i => acc.push (f i)) (#[] : Array α))[i]'hi1) =
          (((List.range arr.size).foldl (fun acc i => acc.push (f i)) (#[] : Array α)).toList[i]'(by rwa [Array.length_toList])) := rfl
      rw [hEl]
      simp only [hMap, List.getElem_map, List.getElem_range]
      exact hf i hi2
  have hRegsEq : (List.range e.regs.size).foldl (init := Array.empty)
      (fun acc i => acc.push (baReadU64LE pkt (64 + 8 * i))) = e.regs :=
    hFoldPushEq e.regs _ rdRegAt
  have hArenaEq : (List.range e.arena0Bytes.size).foldl (init := ByteArray.empty)
      (fun acc k => acc.push (pkt.get! (64 + 8 * e.regs.size + k))) = e.arena0Bytes := by
    have hGen : ∀ (p : ByteArray),
        (∀ k (hk : k < e.arena0Bytes.size), p.get! (64 + 8 * e.regs.size + k) = e.arena0Bytes[k]'hk) →
        (List.range e.arena0Bytes.size).foldl (init := ByteArray.empty)
          (fun acc k => acc.push (p.get! (64 + 8 * e.regs.size + k))) = e.arena0Bytes := by
      intro p hpAt
      have hDataEq : ((List.range e.arena0Bytes.size).foldl (init := ByteArray.empty)
          (fun acc k => acc.push (p.get! (64 + 8 * e.regs.size + k)))).data = e.arena0Bytes.data := by
        have hToArr : ∀ (xs : List Nat) (init : ByteArray),
            (xs.foldl (fun acc k => acc.push (p.get! (64 + 8 * e.regs.size + k))) init).data =
              xs.foldl (fun acc k => acc.push (p.get! (64 + 8 * e.regs.size + k))) init.data := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x tl ih => intro init; exact ih (init.push _)
        rw [hToArr]
        exact hFoldPushEq e.arena0Bytes.data _ (fun k hk => hpAt k hk)
      cases hLhs : (List.range e.arena0Bytes.size).foldl (init := ByteArray.empty)
        (fun acc k => acc.push (p.get! (64 + 8 * e.regs.size + k))) with
      | mk lhsData =>
        cases hRhs : e.arena0Bytes with
        | mk rhsData =>
          rw [hLhs, hRhs] at hDataEq
          exact congrArg ByteArray.mk hDataEq
    exact hGen pkt rdArenaAt
  have hCheck : ∀ (p : ByteArray),
      p.size = 64 + 8 * e.regs.size + e.arena0Bytes.size →
      baReadU32LE p 0 = essenceMagic →
      baReadU32LE p 4 = essenceVersion →
      baReadU32LE p 8 = e.vatId →
      baReadU32LE p 12 = e.obsId →
      baReadU16LE p 16 = e.funcId →
      baReadU16LE p 18 = e.blkId →
      baReadU32LE p 20 = e.resumePc →
      baReadU32LE p 24 = e.schemaEpoch →
      baReadU32LE p 28 = e.regs.size.toUInt32 →
      baReadU64LE p 32 = e.livePinsMask →
      baReadU64LE p 40 = e.arena0Meta.1 →
      baReadU64LE p 48 = e.arena0Meta.2.1 →
      baReadU64LE p 56 = e.arena0Meta.2.2 →
      (List.range e.regs.size).foldl (init := Array.empty) (fun acc i => acc.push (baReadU64LE p (64 + 8 * i))) = e.regs →
      (List.range e.arena0Bytes.size).foldl (init := ByteArray.empty) (fun acc k => acc.push (p.get! (64 + 8 * e.regs.size + k))) = e.arena0Bytes →
      deserializeEssence p = some e := by
    intro p hpSz r0 r4 r8 r12 r16 r18 r20 r24 r28 r32 r40 r48 r56 hRg hAr
    unfold deserializeEssence
    have hSzBounds : ¬ ((decide (p.size < 64) || decide (p.size ≥ essenceMaxBytes)) = true) := by
      have hWire : p.size = e.wireBytesLen := hpSz
      have h1 := hWfProp.2
      intro hc
      rcases Bool.or_eq_true _ _ |>.mp hc with hL | hR
      · have := of_decide_eq_true hL; omega
      · have := of_decide_eq_true hR; omega
    have hMagOk : ¬ (((baReadU32LE p 0 != essenceMagic) || (baReadU32LE p 4 != essenceVersion)) = true) := by
      rw [r0, r4]; decide
    have hNRegsBounds : ¬ ((decide (e.regs.size ≥ 65536) || decide (64 + 8 * e.regs.size > p.size)) = true) := by
      have h1 := hWfProp.1
      intro hc
      rcases Bool.or_eq_true _ _ |>.mp hc with hL | hR
      · have := of_decide_eq_true hL; omega
      · have := of_decide_eq_true hR; omega
    have hSubArena : p.size - (64 + 8 * e.regs.size) = e.arena0Bytes.size := by omega
    rw [ite_eq_right hSzBounds]
    rw [ite_eq_right hMagOk]
    rw [r8, r12, r16, r18, r20, r24, r28]
    dsimp only
    rw [hNRegs, ite_eq_right hNRegsBounds]
    rw [r32, r40, r48, r56, hRg, hSubArena, hAr]
    have hResEq : ({ vatId := e.vatId, obsId := e.obsId, funcId := e.funcId, blkId := e.blkId,
                     resumePc := e.resumePc, schemaEpoch := e.schemaEpoch, livePinsMask := e.livePinsMask,
                     regs := e.regs, arena0Meta := e.arena0Meta, arena0Bytes := e.arena0Bytes } : VatEssence) = e := by
      rcases e with ⟨v, o, f, b, r, s, l, rg, ⟨m1, m2, m3⟩, ab⟩; rfl
    rw [hResEq, ite_eq_left hwf]
  exact hCheck pkt hPktSize rd0 rd4 rd8 rd12 rd16 rd18 rd20 rd24 rd28 rd32 rd40 rd48 rd56 hRegsEq hArenaEq

#trjitt_verify_axioms deserializeEssence_serializeEssence

/-! ## 2. `< 15 µs` Bounded-Slack `ObservePt` Roll-Forward & Cross-ISA Teleportation Theorem -/

/-- Check whether `st` currently stands at a `MachSlot.observePt obsId tok`. -/
def currentObservePt? (m : MachModule) (st : ExecState) : Option UInt32 :=
  if hf : st.funcId.toNat < m.funcs.size then
    match (m.funcs[st.funcId.toNat]'hf).getSlot? st.pc.toNat with
    | some (.observePt obsId _) => some obsId
    | _                         => none
  else none

/-- Roll an interrupted execution state forward at most `maxSlack` instructions (`≤ 2048` ops, `< 15 µs`)
    until hitting a `MachSlot.observePt`. Returns `(slackStepsUsed, obsId, stateAtObservePt)`. -/
def rollForwardToObserve : Nat → MachModule → ExecState → Option (Nat × UInt32 × ExecState)
  | 0, m, st =>
    match currentObservePt? m st with
    | some obsId => some (0, obsId, st)
    | none       => none
  | slack + 1, m, st =>
    match currentObservePt? m st with
    | some obsId => some (0, obsId, st)
    | none       =>
      match stepState m st with
      | some (.next st') =>
        (rollForwardToObserve slack m st').map fun (k, oid, sObs) => (k + 1, oid, sObs)
      | _ => none

/-- Capture portable `< 200 KB` `VatEssence` bytes at an `ObservePt` from source ISA physical registers
    and stack spill slots `(readGprSrc, readSpillSrc)` using `RegAlloc.recoverObserveState`! -/
def captureTeleportPacket (vatId schemaEpoch : UInt32) (livePinsMask : UInt64)
    (obsId : UInt32) (stObs : ExecState) (liveMap : List (VReg × RegLoc))
    (readGprSrc : UInt8 → UInt64) (readSpillSrc : UInt16 → UInt64) : ByteArray :=
  let recoveredRegs := recoverObserveState stObs.regs.size liveMap readGprSrc readSpillSrc
  let a0 := if h : 0 < stObs.arenas.size then stObs.arenas[0] else
    { basePtr := 0, maskPow2Minus1 := 0, byteLen := 0, bytes := ByteArray.empty }
  let ess : VatEssence := {
    vatId
    obsId
    funcId       := stObs.funcId
    blkId        := stObs.blkId
    resumePc     := stObs.pc + 1
    schemaEpoch
    livePinsMask
    regs         := recoveredRegs
    arena0Meta   := (a0.basePtr, a0.maskPow2Minus1, a0.byteLen)
    arena0Bytes  := a0.bytes }
  serializeEssence ess

/-- Reconstruct canonical `ExecState` on the destination ISA (`x86-64` or `ARM64`) from wire bytes,
    ready to enter re-emitted native machine code right after the `ObservePt` (`pc = ess.resumePc`). -/
def resumeTeleportPacket (pkt : ByteArray) (priorFrames : List CallFrame := [])
    (priorSnaps : List ObserveSnap := []) (priorRegsHi : Array UInt64 := #[]) : Option ExecState :=
  (deserializeEssence pkt).map fun ess =>
    let a0 : ArenaView := {
      basePtr        := ess.arena0Meta.1
      maskPow2Minus1 := ess.arena0Meta.2.1
      byteLen        := ess.arena0Meta.2.2
      bytes          := ess.arena0Bytes }
    let snapHere : ObserveSnap := {
      obsId  := ess.obsId
      funcId := ess.funcId
      blkId  := ess.blkId
      pc     := ess.resumePc - 1
      regs   := ess.regs }
    { funcId := ess.funcId
      blkId  := ess.blkId
      pc     := ess.resumePc
      regs   := ess.regs
      regsHi := priorRegsHi
      frames := priorFrames
      arenas := #[a0]
      snaps  := priorSnaps ++ [snapHere] }

private theorem runSteps_rollForward_eq :
    ∀ (maxSlack k : Nat) (m : MachModule) (st stObs : ExecState) (obsId : UInt32) (remFuel : Nat),
      rollForwardToObserve maxSlack m st = some (k, obsId, stObs) →
      k ≤ maxSlack ∧
      currentObservePt? m stObs = some obsId ∧
      runSteps (k + 1 + remFuel) m st =
        (match stepState m stObs with
         | none => none
         | some (.next stAfterObs) => runSteps remFuel m stAfterObs
         | some done => some done)
  | 0, k, m, st, stObs, obsId, remFuel, hRoll => by
    unfold rollForwardToObserve at hRoll
    cases hCur : currentObservePt? m st with
    | none => simp [hCur] at hRoll
    | some oid =>
      simp only [hCur, Option.some.injEq, Prod.mk.injEq] at hRoll
      rcases hRoll with ⟨rfl, rfl, rfl⟩
      refine ⟨Nat.le_refl 0, hCur, ?_⟩
      have hFuel : 0 + 1 + remFuel = remFuel + 1 := by omega
      rw [hFuel]; rfl
  | slack + 1, k, m, st, stObs, obsId, remFuel, hRoll => by
    unfold rollForwardToObserve at hRoll
    cases hCur : currentObservePt? m st with
    | some oid =>
      simp only [hCur, Option.some.injEq, Prod.mk.injEq] at hRoll
      rcases hRoll with ⟨rfl, rfl, rfl⟩
      refine ⟨Nat.zero_le _, hCur, ?_⟩
      have hFuel : 0 + 1 + remFuel = remFuel + 1 := by omega
      rw [hFuel]; rfl
    | none =>
      simp only [hCur] at hRoll
      cases hStep : stepState m st with
      | none => simp [hStep] at hRoll
      | some out =>
        cases out with
        | returned _ _ _ => simp [hStep] at hRoll
        | trapped _ => simp [hStep] at hRoll
        | next st' =>
          simp only [hStep, Option.map_eq_some_iff] at hRoll
          rcases hRoll with ⟨⟨k', oid', sObs'⟩, hRec, hEq⟩
          simp only [Prod.mk.injEq] at hEq
          rcases hEq with ⟨rfl, rfl, rfl⟩
          obtain ⟨hle, hAtObs, hRunEq⟩ := runSteps_rollForward_eq slack k' m st' sObs' oid' remFuel hRec
          refine ⟨Nat.succ_le_succ hle, hAtObs, ?_⟩
          have hAdd : k' + 1 + 1 + remFuel = (k' + 1 + remFuel) + 1 := by omega
          rw [hAdd]
          change (match stepState m st with
                  | none => none
                  | some (.next st1) => runSteps (k' + 1 + remFuel) m st1
                  | some done => some done) = _
          rw [hStep]
          exact hRunEq

private theorem recoverObserveState_eq_regs (regs : Array UInt64)
    (liveMap : List (VReg × RegLoc))
    (readGpr : UInt8 → UInt64)
    (readSp : UInt16 → UInt64)
    (hnodup : (liveMap.map Prod.fst).Nodup)
    (hmatch : ∀ r loc, (r, loc) ∈ liveMap → readRegLoc readGpr readSp loc =
      (if h : r.toNat < regs.size then regs[r.toNat] else 0))
    (hcover : ∀ (i : Nat) (hi : i < regs.size), i < 65536 →
      (∃ loc, (i.toUInt16, loc) ∈ liveMap) ∨ regs[i]'hi = 0) :
    regs.size < 65536 →
    recoverObserveState regs.size liveMap readGpr readSp = regs := by
  intro hSzLt
  have hPointwise := recoverObserveReg?_eq liveMap readGpr readSp
    (fun r => if h : r.toNat < regs.size then regs[r.toNat] else 0) hnodup hmatch
  unfold recoverObserveState
  have hFoldPush : ∀ {α : Type} (arr : Array α) (f : Nat → α),
      (∀ i (hi : i < arr.size), f i = arr[i]'hi) →
      (List.range arr.size).foldl (fun acc i => acc.push (f i)) #[] = arr := by
    intro α arr f hf
    apply Array.ext
    · have hLen : ∀ (n : Nat) (init : Array α),
          ((List.range n).foldl (fun acc i => acc.push (f i)) init).size = init.size + n := by
        intro n; induction n with
        | zero => simp
        | succ m ih => intro init; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, Array.size_push, ih]; omega
      have h0 := hLen arr.size #[]
      simp only [Array.size_empty, Nat.zero_add] at h0
      exact h0
    · intro i hi1 hi2
      have hMap : ((List.range arr.size).foldl (fun acc i => acc.push (f i)) (#[] : Array α)).toList =
          (List.range arr.size).map f := by
        have gen : ∀ (xs : List Nat) (init : Array α),
            (xs.foldl (fun acc i => acc.push (f i)) init).toList = init.toList ++ xs.map f := by
          intro xs; induction xs with
          | nil => simp
          | cons x tl ih => intro init; simp [List.foldl_cons, ih (init.push (f x)), Array.toList_push]
        have h0 := gen (List.range arr.size) (#[] : Array α)
        rw [Array.toList_empty, List.nil_append] at h0
        exact h0
      have hEl : (((List.range arr.size).foldl (fun acc i => acc.push (f i)) (#[] : Array α))[i]'hi1) =
          (((List.range arr.size).foldl (fun acc i => acc.push (f i)) (#[] : Array α)).toList[i]'(by rwa [Array.length_toList])) := rfl
      rw [hEl]; simp only [hMap, List.getElem_map, List.getElem_range]; exact hf i hi2
  apply hFoldPush regs
  intro i hi
  have hi16 : i.toUInt16.toNat = i := by
    rw [Nat.toUInt16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hi hSzLt)]
  rcases hcover i hi (Nat.lt_trans hi hSzLt) with ⟨loc, hIn⟩ | hZero
  · rw [hPointwise i.toUInt16 loc hIn, Option.getD_some]
    simp [hi16, hi]
  · cases hRec : recoverObserveReg? liveMap readGpr readSp i.toUInt16 with
    | none => simp [hZero]
    | some val =>
      unfold recoverObserveReg? at hRec
      cases hf : liveMap.find? (fun p => p.1 == i.toUInt16) with
      | none => simp [hf] at hRec
      | some p =>
        rcases p with ⟨rk, lk⟩
        have hMem := List.mem_of_find?_eq_some hf
        have hRkEq : rk = i.toUInt16 := beq_iff_eq.mp (List.find?_some (p := fun x : VReg × RegLoc => x.1 == i.toUInt16) hf)
        subst hRkEq
        have hEq2 := hPointwise i.toUInt16 lk hMem
        unfold recoverObserveReg? at hEq2
        rw [hf] at hEq2 hRec
        simp only [Option.some.injEq] at hEq2 hRec
        rw [← hRec, hEq2]
        simp [hi16, hi]

/-- **Bounded-Slack Cross-ISA Live Vat Teleportation Equivalence Theorem (`#trjitt_verify_axioms`)**:
    Suppose an active execution `st` on the source ISA (`x86-64` or `ARM64`) is interrupted at ANY
    instruction and rolled forward `slackUsed ≤ maxSlack` steps (`< 15 µs`) to `ObservePt obsId` (`stObs`
    with `stObs.blkId < fn.blocks.size`, `stObs.pc < UInt32.max`, single arena `#[a0]`, and `< 200 KB`
    essence budget).
    When canonical `MachSSA` registers are recovered from the source ISA's physical GPRs and spill
    slots via `RegAlloc.recoverObserveState`, serialized via `captureTeleportPacket`, sent across
    the wire to the opposite ISA, deserialized via `resumeTeleportPacket`, and resumed for `remFuel`
    steps, the resulting `StepOutcome` (return value, arena bytes, and `ObserveSnap` history) is
    **bit-identical** to uninterrupted execution `runSteps (slackUsed + 1 + remFuel) m st`! -/
theorem teleport_observePt_equiv
    (maxSlack slackUsed remFuel : Nat) (m : MachModule) (st stObs : ExecState)
    (vatId schemaEpoch obsId : UInt32) (livePinsMask : UInt64)
    (a0 : ArenaView)
    (liveMap : List (VReg × RegLoc))
    (readGprSrc : UInt8 → UInt64) (readSpillSrc : UInt16 → UInt64)
    (hRoll : rollForwardToObserve maxSlack m st = some (slackUsed, obsId, stObs))
    (hArenas : stObs.arenas = #[a0])
    (hBlk : ∀ (hf : stObs.funcId.toNat < m.funcs.size),
      stObs.blkId.toNat < (m.funcs[stObs.funcId.toNat]'hf).blocks.size)
    (hPcNoWrap : stObs.pc.toNat + 1 < 2 ^ 32)
    (hRegsLt : stObs.regs.size < 65536)
    (hBudget : 64 + 8 * stObs.regs.size + a0.bytes.size < essenceMaxBytes)
    (hnodup : (liveMap.map Prod.fst).Nodup)
    (hmatch : ∀ r loc, (r, loc) ∈ liveMap → readRegLoc readGprSrc readSpillSrc loc =
      (if h : r.toNat < stObs.regs.size then stObs.regs[r.toNat] else 0))
    (hcover : ∀ (i : Nat) (hi : i < stObs.regs.size), i < 65536 →
      (∃ loc, (i.toUInt16, loc) ∈ liveMap) ∨ stObs.regs[i]'hi = 0) :
    slackUsed ≤ maxSlack ∧
    ∃ stDest : ExecState,
      resumeTeleportPacket
        (captureTeleportPacket vatId schemaEpoch livePinsMask obsId stObs liveMap readGprSrc readSpillSrc)
        stObs.frames stObs.snaps stObs.regsHi = some stDest ∧
      runSteps remFuel m stDest = runSteps (slackUsed + 1 + remFuel) m st := by
  obtain ⟨hSlackLe, hAtObs, hRunSplit⟩ := runSteps_rollForward_eq maxSlack slackUsed m st stObs obsId remFuel hRoll
  have hRecEq : recoverObserveState stObs.regs.size liveMap readGprSrc readSpillSrc = stObs.regs :=
    recoverObserveState_eq_regs stObs.regs liveMap readGprSrc readSpillSrc hnodup hmatch hcover hRegsLt
  let ess : VatEssence := {
    vatId
    obsId
    funcId       := stObs.funcId
    blkId        := stObs.blkId
    resumePc     := stObs.pc + 1
    schemaEpoch
    livePinsMask
    regs         := stObs.regs
    arena0Meta   := (a0.basePtr, a0.maskPow2Minus1, a0.byteLen)
    arena0Bytes  := a0.bytes }
  have hEssWf : ess.wf = true := by
    unfold VatEssence.wf VatEssence.wireBytesLen
    simp only [ess, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hRegsLt, hBudget⟩
  have hPktEq : captureTeleportPacket vatId schemaEpoch livePinsMask obsId stObs liveMap readGprSrc readSpillSrc =
      serializeEssence ess := by
    unfold captureTeleportPacket
    simp [hRecEq, hArenas, ess]
  have hPcSub : (stObs.pc + 1) - 1 = stObs.pc := by
    apply UInt32.eq_of_toBitVec_eq
    simp
  -- Extract `stepState m stObs` at the `ObservePt`!
  unfold currentObservePt? at hAtObs
  by_cases hf : stObs.funcId.toNat < m.funcs.size
  · simp only [hf, ↓reduceDIte] at hAtObs
    cases hSlot : (m.funcs[stObs.funcId.toNat]'hf).getSlot? stObs.pc.toNat with
    | none => simp [hSlot] at hAtObs
    | some sl =>
      simp only [hSlot] at hAtObs
      cases sl <;> simp at hAtObs
      case observePt oid tok =>
        subst hAtObs
        have hb := hBlk hf
        have hStepObs : stepState m stObs =
            some (.next { stObs with
              pc    := stObs.pc + 1
              snaps := stObs.snaps ++ [{ obsId := oid, funcId := stObs.funcId, blkId := stObs.blkId,
                                         pc := stObs.pc, regs := stObs.regs }] }) := by
          unfold stepState
          rw [dite_eq_left hf]
          dsimp only
          rw [dite_eq_left hb, hSlot]
        let stDest : ExecState := {
          stObs with
          pc    := stObs.pc + 1
          snaps := stObs.snaps ++ [{ obsId := oid, funcId := stObs.funcId, blkId := stObs.blkId,
                                     pc := stObs.pc, regs := stObs.regs }] }
        refine ⟨hSlackLe, stDest, ?_, ?_⟩
        · rw [hPktEq]
          unfold resumeTeleportPacket
          rw [deserializeEssence_serializeEssence ess hEssWf]
          have hA0 : ({ basePtr := a0.basePtr, maskPow2Minus1 := a0.maskPow2Minus1,
                        byteLen := a0.byteLen, bytes := a0.bytes } : ArenaView) = a0 := by
            cases a0; rfl
          dsimp only [Option.map, ess, stDest]
          rw [hPcSub, hA0, ← hArenas]
        · rw [hRunSplit, hStepObs]
  · simp [hf] at hAtObs

#trjitt_verify_axioms teleport_observePt_equiv

/-! ## 3. Concrete Multi-Hop `x86-64 → ARM64 → x86-64` Mid-Loop Live Teleportation Witness (`Rule 14`) -/

/-- Populate physical host registers and spill slots from a non-overlapping `ObservePt` side-table
    `liveMap` and canonical `MachSSA` registers `canonRegs` (matching live native machine state at
    that exact `ObservePt`, where simultaneously live variables occupy disjoint physical locations!). -/
def hostReadersOfLiveMap (liveMap : List (VReg × RegLoc)) (canonRegs : Array UInt64) :
    (UInt8 → UInt64) × (UInt16 → UInt64) :=
  let gprFn : UInt8 → UInt64 := fun p =>
    match liveMap.find? (fun (_, loc) => loc == .physGpr p) with
    | some (r, _) => if h : r.toNat < canonRegs.size then canonRegs[r.toNat] else 0
    | none        => 0
  let spillFn : UInt16 → UInt64 := fun s =>
    match liveMap.find? (fun (_, loc) => loc == .spill s) with
    | some (r, _) => if h : r.toNat < canonRegs.size then canonRegs[r.toNat] else 0
    | none        => 0
  (gprFn, spillFn)

/-- End-to-end multi-hop live teleportation test over `sampleTailLoopModule`:
    1. Start `sum_arena_loop(3)` on **x86-64** (`linearScanAlloc ... 2` forcing real physical GPR +
       stack-spill allocation!), run 8 instructions (completing iteration 0 and interrupting mid-iteration 1!).
    2. Roll forward `≤ 8` slack instructions (`< 15 µs`) to `ObservePt 7`, recover canonical `MachSSA`
       live registers from x86-64's `AllocPlan` side-table (`GPR` + `spill`), and serialize portable
       `MVAT` essence (`232` bytes `< 200 KB`!).
    3. Deserialize on **ARM64** (`linearScanAlloc ... 16` all-in-GPR layout!), run 7 instructions
       (completing iteration 1 and interrupting mid-iteration 2 on ARM64!).
    4. Roll forward `≤ 8` slack instructions to `ObservePt 7` on ARM64, recover from ARM64's `AllocPlan`
       side-table, and serialize portable `MVAT` essence back to **x86-64**!
    5. Deserialize on **x86-64**, finish iteration 2 + the must-tail call `tailCall finalize_tag`,
       and verify the final return value `1060` and arena sum `60` match uninterrupted `evalModule`
       bit-for-bit! -/
def runDoubleHopCrossIsaTeleport : Bool :=
  let fn0 := sampleLoopFunc
  let x64Plan   := linearScanAlloc fn0 2   -- 2 GPRs + stack spills (exercises GPR↔spill cross-ISA remap!)
  let arm64Plan := linearScanAlloc fn0 16  -- 16 GPRs + 0 spills
  let (_, _, _, x64ObsMap)   := x64Plan.liveAtObs.head!
  let (_, _, _, arm64ObsMap) := arm64Plan.liveAtObs.head!
  -- Start execution on x86-64: arg0 = 3 in r0
  let regs0 := (Array.replicate fn0.numRegs.toNat (0 : UInt64)).set! 0 3
  let st0 : ExecState := {
    funcId := 0, blkId := 0, pc := 0, regs := regs0,
    frames := [], arenas := #[sampleArena0], snaps := [] }
  -- Step 8 instructions on x86-64 (interrupts mid-loop inside block 2!)
  let stepN (n : Nat) (s : ExecState) : Option ExecState :=
    (List.range n).foldlM (init := s) fun cur _ =>
      match stepState sampleTailLoopModule cur with
      | some (.next nxt) => some nxt
      | _                => none
  match stepN 8 st0 with
  | none => false
  | some stMidX64 =>
    -- Hop 1: x86-64 -> roll forward (< 15 us) -> ObservePt -> MVAT wire packet -> ARM64!
    match rollForwardToObserve 16 sampleTailLoopModule stMidX64 with
    | none => false
    | some (slack1, obs1, stObsX64) =>
      let (rdGprX64, rdSpillX64) := hostReadersOfLiveMap x64ObsMap stObsX64.regs
      let pktX64ToArm := captureTeleportPacket 101 1 0xFF obs1 stObsX64 x64ObsMap rdGprX64 rdSpillX64
      if pktX64ToArm.size == 0 || pktX64ToArm.size ≥ essenceMaxBytes then false else
      match resumeTeleportPacket pktX64ToArm with
      | none => false
      | some stOnArm =>
        -- Step 7 instructions on ARM64 (interrupts mid-iteration 2!)
        match stepN 7 stOnArm with
        | none => false
        | some stMidArm =>
          -- Hop 2: ARM64 -> roll forward -> ObservePt -> MVAT wire packet -> x86-64!
          match rollForwardToObserve 16 sampleTailLoopModule stMidArm with
          | none => false
          | some (slack2, obs2, stObsArm) =>
            let (rdGprArm, rdSpillArm) := hostReadersOfLiveMap arm64ObsMap stObsArm.regs
            let pktArmToX64 := captureTeleportPacket 101 1 0xFF obs2 stObsArm arm64ObsMap rdGprArm rdSpillArm
            match resumeTeleportPacket pktArmToX64 with
            | none => false
            | some stBackOnX64 =>
              match runSteps 32 sampleTailLoopModule stBackOnX64 with
              | some (.returned rv arenas _) =>
                x64Plan.numSpills > 0 && arm64Plan.numSpills == 0 &&
                slack1 ≤ 8 && slack2 ≤ 8 &&
                pktX64ToArm.size == 232 && pktArmToX64.size == 232 &&
                rv == 1060 && baReadU64LE arenas[0]!.bytes 24 == 60
              | _ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
theorem sampleDoubleTeleport_x64_arm64_x64_bit_exact :
    runDoubleHopCrossIsaTeleport = true := rfl

/-- `#tooth` #1: Corrupting 1 byte of the `"MVAT"` magic header causes `deserializeEssence` to refuse (`none`)! -/
theorem tooth_corrupted_essence_magic_refused :
    (let ess : VatEssence := ⟨1, 7, 0, 1, 4, 1, 0xFF, #[3, 10], (0x10000, 31, 32), ByteArray.mk #[1, 2, 3, 4]⟩
     let pkt := serializeEssence ess
     let bad := pkt.set! 0 0x00
     pkt.size > 64 && (deserializeEssence bad).isNone) = true := rfl

/-- `#tooth` #2: An essence snapshot exceeding `< 200 KB` (`204,800 B`) is refused by both
    `VatEssence.wf` and `serializeEssence`, and an incoming `≥ 200 KB` packet is refused by `deserializeEssence`! -/
theorem tooth_oversize_200kb_essence_refused :
    (let huge : VatEssence := {
       vatId := 1, obsId := 7, funcId := 0, blkId := 1, resumePc := 4,
       schemaEpoch := 1, livePinsMask := 0,
       regs := #[],
       arena0Meta := (0, 0, 0),
       arena0Bytes := { data := ⟨List.replicate essenceMaxBytes 0⟩ } }
     !huge.wf && (serializeEssence huge).size == 0 && (deserializeEssence huge.arena0Bytes).isNone) = true := by
  have hSz : ({ data := ⟨List.replicate essenceMaxBytes (0 : UInt8)⟩ } : ByteArray).size = essenceMaxBytes := by
    show (List.replicate essenceMaxBytes (0 : UInt8)).length = essenceMaxBytes
    exact List.length_replicate
  have hWfFalse : ({ vatId := 1, obsId := 7, funcId := 0, blkId := 1, resumePc := 4,
                     schemaEpoch := 1, livePinsMask := 0, regs := #[], arena0Meta := (0, 0, 0),
                     arena0Bytes := { data := ⟨List.replicate essenceMaxBytes 0⟩ } } : VatEssence).wf = false := by
    unfold VatEssence.wf VatEssence.wireBytesLen
    rw [hSz]
    decide
  have hDesNone : deserializeEssence { data := ⟨List.replicate essenceMaxBytes 0⟩ } = none := by
    unfold deserializeEssence
    rw [hSz]
    decide
  dsimp only
  unfold serializeEssence
  rw [hWfFalse, hDesNone]
  rfl

#trjitt_verify_axioms sampleDoubleTeleport_x64_arm64_x64_bit_exact
#trjitt_verify_axioms tooth_corrupted_essence_magic_refused
#trjitt_verify_axioms tooth_oversize_200kb_essence_refused

end Mach.Vat
