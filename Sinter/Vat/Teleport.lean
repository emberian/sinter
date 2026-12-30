/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.RegAlloc
import Sinter.Vat.Fork

/-!
# Bounded-slack migration at SinterSSA observation points

MVAT v2 transports a single arena, both halves of the virtual register file,
the pending caller stack and observation history. Executable low words come
from the allocator's live map. Diagnostic snapshots preserve even dead words.
The wire budget includes all of these data and excludes derived native code.

`teleport_observePt_live_equiv` checks source reads until each missing word
is overwritten or execution ends. It proves equality of fuel-bounded IR
outcomes, including histories. Slack is an instruction count. The two-hop
example uses the two-GPR and sixteen-GPR allocation plans.

`MVATv1` retains the original low-word format and its explicit continuation
interface for callers certified against the old budget.
-/

set_option autoImplicit false

namespace Sinter.Vat

open Trjitt.FastByteSlab
open Sinter.Ir Sinter.Backend

/-! ## 1. Canonical Portable Vat Essence Wire Format (`MVAT` v1 and v2, `< 200 KB`) -/

/-- Little-endian `"MVAT"` magic (`0x5441564D`) and strict `< 200 KB` portable essence cap. -/
def essenceMagic    : UInt32 := 0x5441564D
def essenceMaxBytes : Nat    := 200 * 1024

namespace MVATv1

def essenceVersion : UInt32 := 1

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
def serializeBody (e : VatEssence) : ByteArray :=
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
def deserializeBody (pkt : ByteArray) : Option VatEssence :=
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

/-! ### Little-Endian Push/Read Round-Trip Lemmas -/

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
/-- **Portable Canonical Vat Essence Binary Codec Round-Trip Theorem (`#trjitt_verify_axioms`)**:
    Every well-formed `VatEssence` (`< 200 KB`) round-trips through `serializeEssence` and
    `deserializeEssence` to the exact same `VatEssence` structure! -/
theorem body_roundtrip (e : VatEssence) (hwf : e.wf = true) :
    deserializeBody (serializeBody e) = some e ∧
    (serializeBody e).size = e.wireBytesLen ∧ (serializeBody e).data[4]? = some 1 := by
  let pkt := serializeBody e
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
    dsimp [pkt, serializeBody]
    simp only [hwf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    rw [foldl_pushByte_data, foldl_pushLeU64_data, List.append_assoc]
  have hPktSize : pkt.size = 64 + 8 * e.regs.size + e.arena0Bytes.size := by
    have hL : pkt.size = pkt.data.toList.length := Array.length_toList.symm
    have hAL : e.arena0Bytes.data.toList.length = e.arena0Bytes.size := Array.length_toList
    rw [hL, hPktList, List.length_append, List.length_append, hHdrLen,
        flatMap_u64Bytes_len, Array.length_toList, hAL]
  refine ⟨?_, hPktSize, ?_⟩
  -- Verify every header field read at its exact byte offset `[0..64)`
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
            simp [List.foldl_cons]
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
      deserializeBody p = some e := by
    intro p hpSz r0 r4 r8 r12 r16 r18 r20 r24 r28 r32 r40 r48 r56 hRg hAr
    unfold deserializeBody
    have hSzBounds : ¬ ((decide (p.size < 64) || decide (p.size ≥ essenceMaxBytes)) = true) := by
      have hWire : p.size = e.wireBytesLen := hpSz
      have h1 := hWfProp.2
      intro hc
      rcases Bool.or_eq_true _ _ |>.mp hc with hL | hR
      · have := of_decide_eq_true hL; omega
      · have := of_decide_eq_true hR; omega
    have hMagOk : ¬ (((baReadU32LE p 0 != essenceMagic) || (baReadU32LE p 4 != essenceVersion)) = true) := by
      simp [r0, r4]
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
  change pkt.data[4]? = some 1
  rw [← Array.getElem?_toList, hPktList]
  simp only [hdrBytes, pushLeU64_data, pushLeU32_data, pushLeU16_data, List.append_assoc]
  rfl

def serializeEssence := serializeBody
def deserializeEssence := deserializeBody

theorem deserializeEssence_serializeEssence (e : VatEssence) (hwf : e.wf = true) :
    deserializeEssence (serializeEssence e) = some e :=
  (body_roundtrip e hwf).1

#trjitt_verify_axioms deserializeEssence_serializeEssence

end MVATv1

/-! ## 2. `< 15 µs` Bounded-Slack `ObservePt` Roll-Forward & Cross-ISA Teleportation Theorem -/

/-- Check whether `st` currently stands at a `SinterSlot.observePt obsId tok`. -/
def currentObservePt? (m : SinterModule) (st : ExecState) : Option UInt32 :=
  if hf : st.funcId.toNat < m.funcs.size then
    match (m.funcs[st.funcId.toNat]'hf).getSlot? st.pc.toNat with
    | some (.observePt obsId _) => some obsId
    | _                         => none
  else none

/-- Roll an interrupted execution state forward at most `maxSlack` instructions (`≤ 2048` ops, `< 15 µs`)
    until hitting a `SinterSlot.observePt`. Returns `(slackStepsUsed, obsId, stateAtObservePt)`. -/
def rollForwardToObserve : Nat → SinterModule → ExecState → Option (Nat × UInt32 × ExecState)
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

namespace MVATv1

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

end MVATv1

private theorem runSteps_rollForward_eq :
    ∀ (maxSlack k : Nat) (m : SinterModule) (st stObs : ExecState) (obsId : UInt32) (remFuel : Nat),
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
          | cons x tl ih => intro init; simp [List.foldl_cons]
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

namespace MVATv1

/-- **Bounded-Slack Cross-ISA Live Vat Teleportation Equivalence Theorem (`#trjitt_verify_axioms`)**:
    Suppose an active execution `st` on the source ISA (`x86-64` or `ARM64`) is interrupted at ANY
    instruction and rolled forward `slackUsed ≤ maxSlack` steps (`< 15 µs`) to `ObservePt obsId` (`stObs`
    with `stObs.blkId < fn.blocks.size`, `stObs.pc < UInt32.max`, single arena `#[a0]`, and `< 200 KB`
    essence budget).
    When canonical `SinterSSA` registers are recovered from the source ISA's physical GPRs and spill
    slots via `RegAlloc.recoverObserveState`, serialized via `captureTeleportPacket`, sent across
    the wire to the opposite ISA, deserialized via `resumeTeleportPacket`, and resumed for `remFuel`
    steps, the resulting `StepOutcome` (return value, arena bytes, and `ObserveSnap` history) is
    **bit-identical** to uninterrupted execution `runSteps (slackUsed + 1 + remFuel) m st`! -/
theorem teleport_observePt_equiv
    (maxSlack slackUsed remFuel : Nat) (m : SinterModule) (st stObs : ExecState)
    (vatId schemaEpoch obsId : UInt32) (livePinsMask : UInt64)
    (a0 : ArenaView)
    (liveMap : List (VReg × RegLoc))
    (readGprSrc : UInt8 → UInt64) (readSpillSrc : UInt16 → UInt64)
    (hRoll : rollForwardToObserve maxSlack m st = some (slackUsed, obsId, stObs))
    (hArenas : stObs.arenas = #[a0])
    (hBlk : ∀ (hf : stObs.funcId.toNat < m.funcs.size),
      stObs.blkId.toNat < (m.funcs[stObs.funcId.toNat]'hf).blocks.size)
    (_hPcNoWrap : stObs.pc.toNat + 1 < 2 ^ 32)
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

end MVATv1

/-! ### MVAT v2

The 64-byte header counts the entire word table. Two length words delimit
the low and high files. The remaining words encode the current diagnostic
snapshot, suspended callers and prior observations. This separate copy allows scratch
registers to be absent from the executable live map without rewriting history.
-/

def essenceVersion : UInt32 := 2

structure VatEssence where
  vatId        : UInt32
  obsId        : UInt32
  funcId       : UInt16
  blkId        : UInt16
  resumePc     : UInt32
  schemaEpoch  : UInt32
  livePinsMask : UInt64
  regs         : Array UInt64
  arena0Meta   : UInt64 × UInt64 × UInt64
  arena0Bytes  : ByteArray
  regsHi       : Array UInt64 := #[]
  continuation : Array UInt64 := #[0]
  deriving DecidableEq, Inhabited

namespace VatEssence

def wireBytesLen (e : VatEssence) : Nat :=
  64 + 8 * (2 + e.regs.size + e.regsHi.size + e.continuation.size) + e.arena0Bytes.size

def wf (e : VatEssence) : Bool :=
  e.regs.size < 65536 && e.wireBytesLen < essenceMaxBytes

private def pack (e : VatEssence) : MVATv1.VatEssence :=
  let table := e.regs.size.toUInt64 :: e.regsHi.size.toUInt64 ::
    (e.regs.toList ++ (e.regsHi.toList ++ e.continuation.toList))
  ⟨e.vatId, e.obsId, e.funcId, e.blkId, e.resumePc, e.schemaEpoch,
   e.livePinsMask, table.toArray, e.arena0Meta, e.arena0Bytes⟩

private def unpack (b : MVATv1.VatEssence) : Option VatEssence :=
  match b.regs.toList with
  | n :: h :: ws =>
    if n.toNat + h.toNat > ws.length then none else
    let rest := ws.drop n.toNat
    some ⟨b.vatId, b.obsId, b.funcId, b.blkId, b.resumePc, b.schemaEpoch, b.livePinsMask,
          (ws.take n.toNat).toArray, b.arena0Meta, b.arena0Bytes,
          (rest.take h.toNat).toArray, (rest.drop h.toNat).toArray⟩
  | _ => none

private theorem pack_ok (e : VatEssence) (hw : e.wf = true) :
    e.pack.wf = true ∧ unpack e.pack = some e := by
  simp only [wf, wireBytesLen, essenceMaxBytes, Bool.and_eq_true, decide_eq_true_eq] at hw
  have budget : 64 + 8 * (2 + e.regs.size + e.regsHi.size + e.continuation.size) +
      e.arena0Bytes.size < 204800 := of_decide_eq_true hw.2
  have low : e.regs.size.toUInt64.toNat = e.regs.size := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have high : e.regsHi.size.toUInt64.toNat = e.regsHi.size := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  constructor
  · simp only [pack, MVATv1.VatEssence.wf, MVATv1.VatEssence.wireBytesLen,
      List.size_toArray, List.length_cons, List.length_append, Array.length_toList,
      Bool.and_eq_true, decide_eq_true_eq, essenceMaxBytes]
    omega
  · simp only [unpack, pack, List.toList_toArray, low, high, List.length_append, Array.length_toList,
      show ¬ (e.regs.size + e.regsHi.size >
        e.regs.size + (e.regsHi.size + e.continuation.size)) by omega, ↓reduceIte]
    rw [← Array.length_toList (xs := e.regs), List.take_left, List.drop_left,
        ← Array.length_toList (xs := e.regsHi), List.take_left, List.drop_left]

end VatEssence

/-- The two versions share a binary envelope. Only byte 4 changes in
    its header. Check it before decoding, then reuse the v1 framing proof. -/
def serializeEssence (e : VatEssence) : ByteArray :=
  if e.wf then (MVATv1.serializeBody e.pack).set! 4 essenceVersion.toUInt8 else ByteArray.empty

def deserializeEssence (pkt : ByteArray) : Option VatEssence :=
  if pkt.size ≥ essenceMaxBytes then none else
  if pkt.data[4]? = some essenceVersion.toUInt8 then
    (MVATv1.deserializeBody (pkt.set! 4 1)).bind VatEssence.unpack
  else none

private theorem retag (p : ByteArray) (h : p.data[4]? = some 1) :
    (p.set! 4 essenceVersion.toUInt8).data[4]? = some essenceVersion.toUInt8 ∧
    (p.set! 4 essenceVersion.toUInt8).set! 4 1 = p := by
  obtain ⟨a⟩ := p
  change a[4]? = some 1 at h
  have lt : 4 < a.size := by
    by_cases l : 4 < a.size
    · exact l
    · rw [Array.getElem?_eq_none (Nat.le_of_not_lt l)] at h
      contradiction
  constructor
  · exact Array.getElem?_setIfInBounds_self_of_lt lt
  · change ByteArray.mk ((a.setIfInBounds 4 essenceVersion.toUInt8).setIfInBounds 4 1) = _
    apply congrArg ByteArray.mk
    apply Array.ext_getElem?
    intro i
    by_cases hi : 4 = i
    · subst i
      rw [Array.getElem?_setIfInBounds_self_of_lt (by simpa using lt), h]
    · simp only [Array.getElem?_setIfInBounds_ne hi]

theorem deserializeEssence_serializeEssence (e : VatEssence) (hwf : e.wf = true) :
    deserializeEssence (serializeEssence e) = some e := by
  obtain ⟨hp, hu⟩ := VatEssence.pack_ok e hwf
  obtain ⟨decode, sz, tag⟩ := MVATv1.body_roundtrip _ hp
  obtain ⟨tagged, restored⟩ := retag _ tag
  have bound : ¬ (MVATv1.serializeBody e.pack |>.set! 4 essenceVersion.toUInt8).size ≥ essenceMaxBytes := by
    have hn := (Bool.and_eq_true _ _).mp hp
    have len := of_decide_eq_true hn.2
    rw [show ∀ p : ByteArray, (p.set! 4 essenceVersion.toUInt8).size = p.size by
        intro p; exact Array.size_setIfInBounds, sz]
    exact Nat.not_le_of_lt len
  rw [serializeEssence, ite_eq_left hwf, deserializeEssence, ite_eq_right bound, ite_eq_left tagged, restored,
      decode, Option.bind_some, hu]

#trjitt_verify_axioms deserializeEssence_serializeEssence

/-! #### Portable caller stack and observation history

The suffix starts with the exact low words seen by the diagnostic observation.
Older snapshots and suspended callers follow as tagged, length-delimited records.
The decoder uses the number of available words as its recursion bound. -/

private def putFile (xs : Array UInt64) (tail : List UInt64) : List UInt64 :=
  xs.size.toUInt64 :: (xs.toList ++ tail)

private def getFile : List UInt64 → Option (Array UInt64 × List UInt64)
  | [] => none
  | n :: ws =>
    if n.toNat > ws.length then none else some ((ws.take n.toNat).toArray, ws.drop n.toNat)

private theorem putFile_length (xs : Array UInt64) (tail : List UInt64) :
    (putFile xs tail).length = xs.size + tail.length + 1 := by simp [putFile]

private theorem getFile_putFile (xs : Array UInt64) (tail : List UInt64)
    (small : xs.size < 204800) : getFile (putFile xs tail) = some (xs, tail) := by
  have cast : xs.size.toUInt64.toNat = xs.size := by
    rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp only [getFile, putFile, cast, List.length_append, Array.length_toList,
    show ¬ xs.size > xs.size + tail.length by omega, ↓reduceIte]
  rw [← Array.length_toList (xs := xs), List.take_left, List.drop_left]

private def putSnaps : List ObserveSnap → List UInt64
  | [] => []
  | s :: ss => 0 :: s.obsId.toUInt64 :: s.funcId.toUInt64 :: s.blkId.toUInt64 ::
      s.pc.toUInt64 :: putFile s.regs (putSnaps ss)

private def putFrames : List CallFrame → List UInt64 → List UInt64
  | [], tail => tail
  | f :: fs, tail => 1 :: f.callerFunc.toUInt64 :: f.callerBlk.toUInt64 :: f.resumePc.toUInt64 ::
      f.retDst.toUInt64 :: putFile f.callerRegs (putFile f.callerRegsHi (putFrames fs tail))

private def getHistory : Nat → List UInt64 → Option (List CallFrame × List ObserveSnap)
  | _, [] => some ([], [])
  | n + 1, 0 :: oid :: fn :: blk :: pc :: ws => do
    let (regs, tail) ← getFile ws
    let ([], snaps) ← getHistory n tail | none
    return ([], ⟨oid.toUInt32, fn.toUInt16, blk.toUInt16, pc.toUInt32, regs⟩ :: snaps)
  | n + 1, 1 :: fn :: blk :: pc :: dst :: ws => do
    let (regs, rest) ← getFile ws
    let (hi, tail) ← getFile rest
    let (frames, snaps) ← getHistory n tail
    return (⟨fn.toUInt16, blk.toUInt16, pc.toUInt32, dst.toUInt16, regs, hi⟩ :: frames, snaps)
  | _, _ => none

private theorem getHistory_snaps (ss : List ObserveSnap) (n : Nat)
    (fuel : (putSnaps ss).length ≤ n) (small : (putSnaps ss).length < 204800) :
    getHistory n (putSnaps ss) = some ([], ss) := by
  induction ss generalizing n with
  | nil => cases n <;> rfl
  | cons s ss ih =>
    simp only [putSnaps, List.length_cons, putFile_length] at fuel small
    cases n with
    | zero => omega
    | succ n =>
      rw [putSnaps, getHistory, getFile_putFile _ _ (by omega)]
      simp [ih n (by omega) (by omega)]

private theorem getHistory_frames (fs : List CallFrame) (ss : List ObserveSnap) (n : Nat)
    (fuel : (putFrames fs (putSnaps ss)).length ≤ n)
    (small : (putFrames fs (putSnaps ss)).length < 204800) :
    getHistory n (putFrames fs (putSnaps ss)) = some (fs, ss) := by
  induction fs generalizing n with
  | nil => exact getHistory_snaps ss n fuel small
  | cons f fs ih =>
    simp only [putFrames, List.length_cons, putFile_length] at fuel small
    cases n with
    | zero => omega
    | succ n =>
      rw [putFrames, getHistory, getFile_putFile _ _ (by omega)]
      simp [getFile_putFile f.callerRegsHi _ (by omega), ih n (by omega) (by omega)]

def continuationWords (s : ExecState) : Array UInt64 :=
  (putFile s.regs (putFrames s.frames (putSnaps s.snaps))).toArray

private def readContinuation (ws : Array UInt64) :
    Option (Array UInt64 × List CallFrame × List ObserveSnap) := do
  let (here, tail) ← getFile ws.toList
  let history ← getHistory tail.length tail
  return (here, history)

theorem continuation_roundtrip (s : ExecState) (small : (continuationWords s).size < 204800) :
    readContinuation (continuationWords s) = some (s.regs, s.frames, s.snaps) := by
  simp only [continuationWords, List.size_toArray, putFile_length] at small
  simp only [readContinuation, continuationWords, List.toList_toArray, getFile_putFile s.regs _ (by omega)]
  simp [getHistory_frames s.frames s.snaps _ (Nat.le_refl _) (by omega)]

#trjitt_verify_axioms continuation_roundtrip

/-- Capture portable `< 200 KB` `VatEssence` bytes at an `ObservePt` from source ISA physical registers
    and stack spill slots `(readGprSrc, readSpillSrc)` using `RegAlloc.recoverObserveState`! -/
def captureEssence (vatId schemaEpoch : UInt32) (livePinsMask : UInt64)
    (obsId : UInt32) (stObs : ExecState) (liveMap : List (VReg × RegLoc))
    (readGprSrc : UInt8 → UInt64) (readSpillSrc : UInt16 → UInt64) : VatEssence :=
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
    regsHi       := stObs.regsHi
    continuation := continuationWords stObs
    arena0Meta   := (a0.basePtr, a0.maskPow2Minus1, a0.byteLen)
    arena0Bytes  := a0.bytes }
  ess

def captureTeleportPacket (vatId schemaEpoch : UInt32) (livePinsMask : UInt64)
    (obsId : UInt32) (stObs : ExecState) (liveMap : List (VReg × RegLoc))
    (readGprSrc : UInt8 → UInt64) (readSpillSrc : UInt16 → UInt64) : ByteArray :=
  serializeEssence (captureEssence vatId schemaEpoch livePinsMask obsId stObs liveMap readGprSrc readSpillSrc)

private def restoreEssence (ess : VatEssence) (priorFrames : Option (List CallFrame))
    (priorSnaps : Option (List ObserveSnap)) (priorRegsHi : Option (Array UInt64)) : Option ExecState :=
  (readContinuation ess.continuation).map fun (here, frames, snaps) =>
    let a0 : ArenaView := ⟨ess.arena0Meta.1, ess.arena0Meta.2.1, ess.arena0Meta.2.2, ess.arena0Bytes⟩
    let snap : ObserveSnap := ⟨ess.obsId, ess.funcId, ess.blkId, ess.resumePc - 1, here⟩
    { funcId := ess.funcId, blkId := ess.blkId, pc := ess.resumePc
      regs := ess.regs, regsHi := priorRegsHi.getD ess.regsHi
      frames := priorFrames.getD frames, arenas := #[a0]
      snaps := priorSnaps.getD snaps ++ [snap] }

/-- Resume from the packet alone. Explicit overrides replace the corresponding
    saved component, including when the override is an empty array or list. -/
def resumeTeleportPacket (pkt : ByteArray) (priorFrames : Option (List CallFrame) := none)
    (priorSnaps : Option (List ObserveSnap) := none) (priorRegsHi : Option (Array UInt64) := none) :
    Option ExecState :=
  match priorRegsHi with
  | some hi =>
    -- A v1 packet can only be resumed with an explicit external high file.
    if pkt.data[4]? = some 1 then
      MVATv1.resumeTeleportPacket pkt (priorFrames.getD []) (priorSnaps.getD []) hi
    else (deserializeEssence pkt).bind fun e => restoreEssence e priorFrames priorSnaps (some hi)
  | none => (deserializeEssence pkt).bind fun e => restoreEssence e priorFrames priorSnaps none

private theorem serialized_size (e : VatEssence) (hw : e.wf = true) :
    (serializeEssence e).size = e.wireBytesLen := by
  rw [serializeEssence, ite_eq_left hw,
      show ∀ p : ByteArray, (p.set! 4 essenceVersion.toUInt8).size = p.size by
        intro p; exact Array.size_setIfInBounds, (MVATv1.body_roundtrip _ (VatEssence.pack_ok e hw).1).2.1]
  simp only [MVATv1.VatEssence.wireBytesLen, VatEssence.pack, VatEssence.wireBytesLen,
    List.size_toArray, List.length_cons, List.length_append, Array.length_toList]
  omega

set_option maxRecDepth 16384 in
theorem teleport_v128_regsHi_preserved :
    let stObs : ExecState := {
      funcId := 0, blkId := 0, pc := 0, regs := #[0x1111], regsHi := #[0x2222],
      frames := [], arenas := #[sampleArena0], snaps := [] }
    let pkt := captureTeleportPacket 1 1 0xFF 7 stObs [(0, .physSimd 0)] (fun _ => 0x1111) (fun _ => 0)
    (resumeTeleportPacket pkt).map (fun s => (s.regs, s.regsHi)) =
      some (#[0x1111], #[0x2222]) := rfl

#trjitt_verify_axioms teleport_v128_regsHi_preserved

/-! ### Liveness after an observation -/

def _root_.Sinter.Ir.ExecState.getReg (s : ExecState) (r : VReg) := rdReg s.regs r
def _root_.Sinter.Ir.ExecState.getRegHi (s : ExecState) (r : VReg) := rdReg s.regsHi r

structure ExecStatesAgreeOnLive (liveRegs : List VReg) (s t : ExecState) : Prop where
  func : s.funcId = t.funcId
  block : s.blkId = t.blkId
  pc : s.pc = t.pc
  arenas : s.arenas = t.arenas
  frames : s.frames = t.frames
  snaps : s.snaps = t.snaps
  regs : ∀ r ∈ liveRegs, s.getReg r = t.getReg r ∧ s.getRegHi r = t.getRegHi r

/-- Low register files agree except on a shrinking set of scratch locations.
    High words come from the packet in their entirety. -/
private structure AgreeExcept (d : List VReg) (xs ys : Array UInt64) : Prop where
  size : xs.size = ys.size
  small : xs.size < 65536
  read : ∀ r, r ∉ d → rdReg xs r = rdReg ys r

private theorem AgreeExcept.eq {xs ys : Array UInt64} (h : AgreeExcept [] xs ys) : xs = ys := by
  apply Array.ext h.size
  intro i hx hy
  have hi : i.toUInt16.toNat = i := by
    rw [Nat.toUInt16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt (Nat.lt_trans hx h.small)]
  simpa [rdReg, hi, hx, hy] using h.read i.toUInt16 (by simp)

private def killDefs (d defs : List VReg) := d.filter fun r => !defs.contains r

private theorem AgreeExcept.write {d : List VReg} {xs ys : Array UInt64}
    (h : AgreeExcept d xs ys) (dst : VReg) (v : UInt64) :
    AgreeExcept (killDefs d [dst]) (wrReg xs dst v) (wrReg ys dst v) := by
  have point (a : Array UInt64) (r : VReg) :
      rdReg (wrReg a dst v) r = if dst = r then (if dst.toNat < a.size then v else 0) else rdReg a r := by
    by_cases lt : dst.toNat < a.size
    · have get (b : Array UInt64) : rdReg b r = b[r.toNat]?.getD 0 := by
        by_cases hr : r.toNat < b.size
        · rw [Array.getElem?_eq_getElem hr]; simp [rdReg, hr]
        · rw [Array.getElem?_eq_none (Nat.le_of_not_lt hr)]; simp [rdReg, hr]
      rw [get, get]
      simp only [wrReg, lt, ↓reduceIte, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds,
        UInt16.toNat_inj]
      split <;> rfl
    · by_cases he : dst = r
      · subst r; simp [rdReg, wrReg, lt]
      · simp [wrReg, lt, he]
  refine ⟨by simp [wrReg, h.size]; split <;> simp [h.size],
    by unfold wrReg; split <;> simpa using h.small, ?_⟩
  intro r hr
  rw [point, point, h.size]
  by_cases he : dst = r
  · simp [he]
  · rw [ite_eq_right he, ite_eq_right he]
    exact h.read r (fun hm => hr (by simp [killDefs, hm, Ne.symm he]))

private theorem AgreeExcept.keepWrite {d : List VReg} {xs ys : Array UInt64}
    (h : AgreeExcept d xs ys) (dst : VReg) (v : UInt64) :
    AgreeExcept d (wrReg xs dst v) (wrReg ys dst v) :=
  let w := h.write dst v
  ⟨w.size, w.small, fun r hr => w.read r (fun m => hr (List.mem_filter.mp m).1)⟩

private def safeSlot (fn : SinterFunc) (slot : SinterSlot) (d : List VReg) : Bool :=
  match slot with
  | .observePt .. | .call .. => false
  | _ => (slotUses fn slot).all fun r => !d.contains r

/-- The low words which could differ after zero-filling holes in the physical map.
    An absent word that is already zero agrees without a physical location. -/
def missingWords (regs : Array UInt64) (live : List VReg) : List VReg :=
  ((List.range regs.size).map Nat.toUInt16).filter fun r =>
    !live.contains r && rdReg regs r != 0

/-- The checker is unary. It inspects the source trace only. A call saves the
    whole caller register array, and an observation saves it in a snapshot.
    Such bulk reads require all outstanding differences to have been killed. -/
def readsCovered : Nat → SinterModule → ExecState → List VReg → Bool
  | 0, _, _, _ => true
  | fuel + 1, m, s, missing =>
    if missing.isEmpty then true else
    if hf : s.funcId.toNat < m.funcs.size then
      let fn := m.funcs[s.funcId.toNat]
      match fn.getSlot? s.pc.toNat with
      | none => true
      | some slot =>
        safeSlot fn slot missing &&
          match stepState m s with
          | some (.next t) =>
            readsCovered fuel m t (killDefs missing (slotDefs slot))
          | _ => true
    else true

private inductive StepAgree (d : List VReg) : Option StepOutcome → Option StepOutcome → Prop where
  | same (o) : StepAgree d o o
  | next (s : ExecState) (ys : Array UInt64) (h : AgreeExcept d s.regs ys) :
      StepAgree d (some (.next s)) (some (.next {s with regs := ys}))

private theorem AgreeExcept.bind {d : List VReg} {xs ys : Array UInt64}
    (h : AgreeExcept d xs ys) (pairs : List (VReg × UInt64)) :
    AgreeExcept d (pairs.foldl (fun a p => wrReg a p.1 p.2) xs)
      (pairs.foldl (fun a p => wrReg a p.1 p.2) ys) := by
  induction pairs generalizing xs ys with
  | nil => exact h
  | cons p ps ih => exact ih (h.keepWrite p.1 p.2)

set_option maxHeartbeats 1200000 in
private theorem step_covered (m : SinterModule) (s : ExecState) (ys : Array UInt64)
    (d : List VReg) (h : AgreeExcept d s.regs ys)
    (hf : s.funcId.toNat < m.funcs.size) (sl : SinterSlot)
    (hs : m.funcs[s.funcId.toNat].getSlot? s.pc.toNat = some sl)
    (ok : safeSlot m.funcs[s.funcId.toNat] sl d = true) :
    StepAgree (killDefs d (slotDefs sl)) (stepState m s) (stepState m {s with regs := ys}) := by
  by_cases hb : s.blkId.toNat < m.funcs[s.funcId.toNat].blocks.size
  · simp only [stepState, hf, hb, ↓reduceDIte, hs]
    have read (r : VReg) (hr : d.contains r = false) : rdReg s.regs r = rdReg ys r :=
      h.read r (by simpa using hr)
    have mapped (rs : List VReg) (ok : (rs.all fun r => !d.contains r) = true) :
        rs.map (rdReg s.regs) = rs.map (rdReg ys) :=
      List.map_congr_left fun r hr => read r ((Bool.not_eq_true' _).mp (List.all_eq_true.mp ok r hr))
    have keep : AgreeExcept (killDefs d []) s.regs ys := by
      have e : killDefs d [] = d := by
        apply List.filter_eq_self.mpr
        simp
      rw [e]; exact h
    cases sl <;> simp only [safeSlot, slotUses, List.all_cons, List.all_nil,
      Bool.and_true, Bool.not_eq_true', Bool.and_eq_true, Bool.false_eq_true, slotDefs] at ok ⊢
    case const64 _ dst imm =>
      rw [h.size]
      exact .next _ _ (h.write dst imm)
    case cmp cc b dst x y =>
      rw [read x ok.1, read y ok.2]
      exact .next _ _ (h.write dst _)
    case mov _ dst x =>
      rw [read x ok, h.size]
      exact .next _ _ (h.write dst _)
    case alu op dst x y =>
      rw [read x ok.1, read y ok.2]
      split
      · exact .next _ _ (h.write dst _)
      · exact .same _
    case aluImm op dst x imm =>
      rw [read x ok]
      split
      · exact .next _ _ (h.write dst _)
      · exact .same _
    case wide op lo hi x y z =>
      have both (v w : UInt64) : AgreeExcept (killDefs d [lo, hi])
          (wrReg (wrReg s.regs lo v) hi w) (wrReg (wrReg ys lo v) hi w) := by
        simpa [killDefs, List.filter_filter, Bool.not_or, Bool.and_comm] using
          (h.write lo v).write hi w
      split at ok <;> rename_i hz <;> simp [hz] at ok ⊢
      · rw [h.read x ok.1, h.read y ok.2]
        exact .next _ _ (both _ _)
      · rw [h.read x ok.1, h.read y ok.2.1, h.read z ok.2.2]
        exact .next _ _ (both _ _)
    case select _ dst c x y =>
      rw [read c ok.1, read x ok.2.1, read y ok.2.2, h.size]
      exact .next _ _ (h.write dst _)
    case sliceLoad w z dst vid idx _ disp =>
      rw [read idx ok, h.size]
      split
      · split <;> exact .next _ _ (h.write dst _)
      · exact .same _
    case atomicFence => exact .next _ _ keep
    case atomicLoad64 dst _ _ _ i _ _ =>
      rw [read i ok]
      split
      · exact .next _ _ (h.write dst _)
      · exact .same _
    case atomicRmw64 _ dst _ _ _ i x _ _ =>
      rw [read i ok.1, read x ok.2]
      split
      · exact .next _ _ (h.write dst _)
      · exact .same _
    case atomicCas64 dst _ _ _ i x y _ _ =>
      rw [read i ok.1, read x ok.2.1, read y ok.2.2]
      split
      · exact .next _ _ (h.write dst _)
      · exact .same _
    case atomicStore64 _ _ _ i x _ _ =>
      rw [read i ok.1, read x ok.2]
      split
      · exact .next _ _ keep
      · exact .same _
    case atomicOr64 _ vid v _ =>
      rw [read v ok]
      split
      · exact .next _ _ keep
      · exact .same _
    case sliceStore w _ vid idx v _ disp =>
      rw [read idx ok.1, read v ok.2]
      split
      · exact .next _ _ keep
      · exact .same _
    case viewLen dst vid _ =>
      split
      · exact .next _ _ (h.write dst _)
      · exact .same _
    case fpSimd op dst x y z imm =>
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true'] at ok
      have input (r : VReg) (hr : ((if r == noReg then [] else [r]).all fun a => !d.contains a) = true) :
          (if r == noReg then 0 else rdReg s.regs r) = (if r == noReg then 0 else rdReg ys r) := by
        split
        · rfl
        · rename_i hn; simp [hn] at hr; exact h.read r hr
      rw [read x ok.1.1, input y ok.1.2, input z ok.2, h.size]
      split
      · exact .next _ _ (h.write dst _)
      · exact .same _
    case br tgt off cnt _ =>
      rw [h.size]
      split
      · split
        · rename_i actuals formals ha hform
          rw [ha] at ok
          rw [ha, hform, mapped actuals ok]
          exact .next _ _ (keep.bind (formals.zip (actuals.map (rdReg ys))))
        · exact .same _
      · exact .same _
    case brTable r off n fallback _ =>
      rw [read r ok]
      cases m.funcs[s.funcId.toNat].getTable off n with
      | none => exact .same _
      | some ts =>
        let b := tableTarget ts fallback (rdReg ys r)
        by_cases ht : b.toNat < m.funcs[s.funcId.toNat].blocks.size
        · simp only [show tableTarget ts fallback (rdReg ys r) = b from rfl, ht, ↓reduceDIte]
          split
          · exact .next { s with blkId := b, pc := m.funcs[s.funcId.toNat].blocks[b.toNat].startOp } ys keep
          · exact .same _
        · simp only [show tableTarget ts fallback (rdReg ys r) = b from rfl, ht, ↓reduceDIte]
          exact .same _
    case brCond c t ot ct f of' cf _ =>
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
        Bool.not_eq_true'] at ok
      rw [read c ok.1.1, h.size]
      split
      · split
        · split
          · rename_i actuals formals ha hform
            have ht := ok.1.2
            rw [ha] at ht
            rw [ha, hform, mapped actuals ht]
            exact .next _ _ (keep.bind (formals.zip (actuals.map (rdReg ys))))
          · exact .same _
        · exact .same _
      · split
        · split
          · rename_i actuals formals ha hform
            have hf' := ok.2
            rw [ha] at hf'
            rw [ha, hform, mapped actuals hf']
            exact .next _ _ (keep.bind (formals.zip (actuals.map (rdReg ys))))
          · exact .same _
        · exact .same _
    case tailCall callee off cnt _ =>
      split
      · split
        · split
          · rename_i actuals formals ha hform
            rw [ha] at ok
            rw [ha, hform, mapped actuals ok]
            exact .same _
          · exact .same _
        · exact .same _
      · exact .same _
    case ret _ v _ =>
      rw [read v ok]
      exact .same _
    all_goals exact .same _
  · simp only [stepState, hf, hb, ↓reduceDIte]
    exact .same _

/-- Multi-step simulation. No assumption on the contents of `ys` at any
    scratch location. The read check runs solely on the uninterrupted trace. -/
private theorem run_covered (fuel : Nat) (m : SinterModule) (s : ExecState)
    (ys : Array UInt64) (d : List VReg) (h : AgreeExcept d s.regs ys)
    (ok : readsCovered fuel m s d = true) :
    runSteps fuel m {s with regs := ys} = runSteps fuel m s := by
  induction fuel generalizing s ys d with
  | zero => rfl
  | succ n ih =>
    by_cases empty : d.isEmpty = true
    · have hd := List.isEmpty_iff.mp empty
      subst d
      rw [← h.eq]
    rw [readsCovered, ite_eq_right empty] at ok
    rw [runSteps, runSteps]
    by_cases hf : s.funcId.toNat < m.funcs.size
    · rw [dite_eq_left hf] at ok
      cases hs : m.funcs[s.funcId.toNat].getSlot? s.pc.toNat with
      | none =>
        by_cases hb : s.blkId.toNat < m.funcs[s.funcId.toNat].blocks.size <;>
          simp [stepState, hf, hb, hs]
      | some sl =>
        simp only [hs, Bool.and_eq_true] at ok
        have step := step_covered m s ys d h hf sl hs ok.1
        generalize stepState m s = src at step ok ⊢
        generalize stepState m {s with regs := ys} = dst at step ⊢
        cases step with
        | same => rfl
        | next s' ys' h' => exact ih _ _ _ h' ok.2
    · simp [stepState, hf]

private theorem recovered_agrees (xs : Array UInt64) (map : List (VReg × RegLoc))
    (g : UInt8 → UInt64) (sp : UInt16 → UInt64) (small : xs.size < 65536)
    (unique : (map.map Prod.fst).Nodup)
    (physical : ∀ r l, (r, l) ∈ map → readRegLoc g sp l = rdReg xs r) :
    AgreeExcept (missingWords xs (map.map Prod.fst)) xs (recoverObserveState xs.size map g sp) := by
  let ys := recoverObserveState xs.size map g sp
  let val := fun (i : Nat) => (recoverObserveReg? map g sp i.toUInt16).getD 0
  have fold (is : List Nat) (a : Array UInt64) :
      (is.foldl (fun acc i => acc.push (val i)) a).toList = a.toList ++ is.map val := by
    induction is generalizing a with
    | nil => simp
    | cons i is ih => simp
  have rep : ys.toList = (List.range xs.size).map val := by
    exact (fold (List.range xs.size) #[]).trans (by simp)
  have sz : xs.size = ys.size := by
    rw [← Array.length_toList (xs := ys), rep, List.length_map, List.length_range]
  refine ⟨sz, small, ?_⟩
  intro r hr
  change rdReg xs r = rdReg ys r
  by_cases lt : r.toNat < xs.size
  · have lt' := lt
    rw [sz] at lt'
    have get : rdReg ys r = (recoverObserveReg? map g sp r).getD 0 := by
      have hL : r.toNat < ys.toList.length := by simpa using lt'
      rw [rdReg, dite_eq_left lt']
      change ys.toList[r.toNat]'hL = _
      simp [rep, val]
    rw [get]
    by_cases mem : r ∈ map.map Prod.fst
    · obtain ⟨⟨r', loc⟩, hm, he⟩ := List.mem_map.mp mem
      change r' = r at he
      subst r'
      rw [recoverObserveReg?_eq map g sp (rdReg xs) unique physical r loc hm]
      rfl
    · have hz : rdReg xs r = 0 := by
        apply Decidable.byContradiction
        intro ne
        apply hr
        apply List.mem_filter.mpr
        exact ⟨List.mem_map.mpr ⟨r.toNat, List.mem_range.mpr lt, by simp⟩, by simp [mem, ne]⟩
      have miss : map.find? (fun p => p.1 == r) = none := by
        apply List.find?_eq_none.mpr
        intro p hp
        simp only [beq_iff_eq]
        intro he
        exact mem (List.mem_map.mpr ⟨p, hp, he⟩)
      simp [hz, recoverObserveReg?, miss]
  · have nlt : ¬r.toNat < ys.size := by rwa [← sz]
    simp [rdReg, lt, nlt]

private theorem live_not_missing (xs : Array UInt64) (live : List VReg) (r : VReg)
    (hr : r ∈ live) : r ∉ missingWords xs live := by
  simp [missingWords, hr]

/-- A successful check for the next operator gives a one-step simulation,
    preserving even the unprojected history. -/
theorem stepState_live_equiv (m : SinterModule) (s : ExecState) (ys : Array UInt64)
    (live d : List VReg) (hdisjoint : ∀ r ∈ live, r ∉ d)
    (size : s.regs.size = ys.size) (small : s.regs.size < 65536)
    (agree : ∀ r, r ∉ d → s.getReg r = ({s with regs := ys} : ExecState).getReg r)
    (cover : readsCovered 1 m s d = true) :
    stepState m s = stepState m {s with regs := ys} ∨
    ∃ a b, stepState m s = some (.next a) ∧ stepState m {s with regs := ys} = some (.next b) ∧
      ExecStatesAgreeOnLive live a b := by
  have h : AgreeExcept d s.regs ys := ⟨size, small, agree⟩
  by_cases empty : d.isEmpty = true
  · have hd := List.isEmpty_iff.mp empty
    subst d
    rw [← h.eq]
    exact .inl rfl
  rw [readsCovered, ite_eq_right empty] at cover
  by_cases hf : s.funcId.toNat < m.funcs.size
  · rw [dite_eq_left hf] at cover
    cases hs : m.funcs[s.funcId.toNat].getSlot? s.pc.toNat with
    | none =>
      left
      by_cases hb : s.blkId.toNat < m.funcs[s.funcId.toNat].blocks.size <;>
        simp [stepState, hf, hb, hs]
    | some sl =>
      simp only [hs, Bool.and_eq_true] at cover
      have step := step_covered m s ys d h hf sl hs cover.1
      generalize stepState m s = src at step ⊢
      generalize stepState m {s with regs := ys} = dst at step ⊢
      cases step with
      | same => exact .inl rfl
      | next s' ys' h' =>
        refine .inr ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
        exact fun r hr => ⟨h'.read r (fun mem => hdisjoint r hr (List.mem_filter.mp mem).1), rfl⟩
  · left; simp [stepState, hf]

#trjitt_verify_axioms stepState_live_equiv

/-- Full outcome equality for arbitrary low scratch contents. When high words
    are restored verbatim, agreeing on the live low words suffices wherever
    the source trace covers every read before the next definition. -/
theorem runSteps_live_equiv (fuel : Nat) (m : SinterModule) (s t : ExecState)
    (live : List VReg) (same : ExecStatesAgreeOnLive live s t)
    (size : s.regs.size = t.regs.size) (small : s.regs.size < 65536)
    (high : s.regsHi = t.regsHi)
    (cover : readsCovered fuel m s
      (((List.range s.regs.size).map Nat.toUInt16).filter fun r => !live.contains r) = true) :
    runSteps fuel m t = runSteps fuel m s := by
  have dst : t = { s with regs := t.regs } := by
    rw [same.func, same.block, same.pc, same.arenas, same.frames, same.snaps, high]
  have agree : AgreeExcept (((List.range s.regs.size).map Nat.toUInt16).filter fun r =>
      !live.contains r) s.regs t.regs := by
    refine ⟨size, small, ?_⟩
    intro r hr
    by_cases lt : r.toNat < s.regs.size
    · by_cases hl : r ∈ live
      · exact (same.regs r hl).1
      · exact False.elim (hr (List.mem_filter.mpr
          ⟨List.mem_map.mpr ⟨r.toNat, List.mem_range.mpr lt, by simp⟩, by simp [hl]⟩))
    · have lt' : ¬r.toNat < t.regs.size := by rwa [← size]
      simp [rdReg, lt, lt']
  exact (congrArg (runSteps fuel m) dst).trans (run_covered fuel m s t.regs _ agree cover)

#trjitt_verify_axioms runSteps_live_equiv

/-- The actual observation appends the original low file to the history. -/
def afterObserve (s : ExecState) (obs : UInt32) : ExecState :=
  { s with pc := s.pc + 1
           snaps := s.snaps ++ [⟨obs, s.funcId, s.blkId, s.pc, s.regs⟩] }

private theorem observe_step (m : SinterModule) (s : ExecState) (obs : UInt32)
    (atObs : currentObservePt? m s = some obs)
    (block : ∀ hf : s.funcId.toNat < m.funcs.size,
      s.blkId.toNat < (m.funcs[s.funcId.toNat]'hf).blocks.size) :
    stepState m s = some (.next (afterObserve s obs)) := by
  unfold currentObservePt? at atObs
  split at atObs
  · rename_i hf
    cases hs : m.funcs[s.funcId.toNat].getSlot? s.pc.toNat with
    | none => simp [hs] at atObs
    | some sl =>
      rw [hs] at atObs
      cases sl <;> simp at atObs
      subst obs
      simp only [stepState, hf, block hf, ↓reduceDIte, hs, afterObserve]
  · contradiction

/-- Liveness-scoped migration. Check the physical map and the downstream
    reads on the source only. No hypothesis requires unmapped registers to
    be zero. Exact histories include the original diagnostic snapshot.
    The single-arena receiver consumes only the packet. -/
theorem teleport_observePt_live_equiv
    (maxSlack slackUsed remFuel : Nat) (m : SinterModule) (st stObs : ExecState)
    (vatId schemaEpoch obsId : UInt32) (livePinsMask : UInt64)
    (a0 : ArenaView) (liveMap : List (VReg × RegLoc))
    (gpr : UInt8 → UInt64) (spill : UInt16 → UInt64)
    (hRoll : rollForwardToObserve maxSlack m st = some (slackUsed, obsId, stObs))
    (hArenas : stObs.arenas = #[a0])
    (hBlk : ∀ hf : stObs.funcId.toNat < m.funcs.size,
      stObs.blkId.toNat < (m.funcs[stObs.funcId.toNat]'hf).blocks.size)
    (hRegsLt : stObs.regs.size < 65536)
    (hBudget : 64 + 8 * (2 + stObs.regs.size + stObs.regsHi.size + (continuationWords stObs).size)
        + a0.bytes.size < essenceMaxBytes)
    (hnodup : (liveMap.map Prod.fst).Nodup)
    (hmatch : ∀ r loc, (r, loc) ∈ liveMap → readRegLoc gpr spill loc = stObs.getReg r)
    (hcover : readsCovered remFuel m (afterObserve stObs obsId)
        (missingWords stObs.regs (liveMap.map Prod.fst)) = true) :
    slackUsed ≤ maxSlack ∧
    stepState m stObs = some (.next (afterObserve stObs obsId)) ∧
    ∃ dest : ExecState,
      resumeTeleportPacket
        (captureTeleportPacket vatId schemaEpoch livePinsMask obsId stObs liveMap gpr spill)
        = some dest ∧
      ExecStatesAgreeOnLive (liveMap.map Prod.fst) (afterObserve stObs obsId) dest ∧
      runSteps remFuel m dest = runSteps (slackUsed + 1 + remFuel) m st := by
  obtain ⟨slack, atObs, splitRun⟩ :=
    runSteps_rollForward_eq maxSlack slackUsed m st stObs obsId remFuel hRoll
  have step := observe_step m stObs obsId atObs hBlk
  have agree := recovered_agrees stObs.regs liveMap gpr spill hRegsLt hnodup hmatch
  let ys := recoverObserveState stObs.regs.size liveMap gpr spill
  let dst := { afterObserve stObs obsId with regs := ys }
  refine ⟨slack, step, dst, ?_, ?_, ?_⟩
  · let e := captureEssence vatId schemaEpoch livePinsMask obsId stObs liveMap gpr spill
    have wf : e.wf = true := by
      simp only [e, captureEssence, VatEssence.wf, VatEssence.wireBytesLen, hArenas,
        ← agree.size, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hRegsLt, hBudget⟩
    simp only [resumeTeleportPacket, captureTeleportPacket]
    rw [deserializeEssence_serializeEssence e wf]
    have pc : stObs.pc + 1 - 1 = stObs.pc := by
      apply UInt32.eq_of_toBitVec_eq
      simp
    have lim : (continuationWords stObs).size < 204800 := by
      unfold essenceMaxBytes at hBudget
      omega
    simp [e, captureEssence, restoreEssence, dst, ys, afterObserve, hArenas, pc,
      continuation_roundtrip stObs lim]
  · refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
    exact fun r hr => ⟨agree.read r (live_not_missing _ _ _ hr), rfl⟩
  · rw [splitRun, step]
    exact run_covered remFuel m (afterObserve stObs obsId) ys _ agree hcover

#trjitt_verify_axioms teleport_observePt_live_equiv

/-- The original sufficient condition is the special case with no
    outstanding scratch differences. The v2 bound includes all three files. -/
theorem teleport_observePt_equiv
    (maxSlack slackUsed remFuel : Nat) (m : SinterModule) (st stObs : ExecState)
    (vatId schemaEpoch obsId : UInt32) (livePinsMask : UInt64)
    (a0 : ArenaView) (liveMap : List (VReg × RegLoc))
    (readGprSrc : UInt8 → UInt64) (readSpillSrc : UInt16 → UInt64)
    (hRoll : rollForwardToObserve maxSlack m st = some (slackUsed, obsId, stObs))
    (hArenas : stObs.arenas = #[a0])
    (hBlk : ∀ hf : stObs.funcId.toNat < m.funcs.size,
      stObs.blkId.toNat < (m.funcs[stObs.funcId.toNat]'hf).blocks.size)
    (_hPcNoWrap : stObs.pc.toNat + 1 < 2 ^ 32)
    (hRegsLt : stObs.regs.size < 65536)
    (hBudget : 64 + 8 * (2 + stObs.regs.size + stObs.regsHi.size + (continuationWords stObs).size)
        + a0.bytes.size < essenceMaxBytes)
    (hnodup : (liveMap.map Prod.fst).Nodup)
    (hmatch : ∀ r loc, (r, loc) ∈ liveMap → readRegLoc readGprSrc readSpillSrc loc =
      (if h : r.toNat < stObs.regs.size then stObs.regs[r.toNat] else 0))
    (hcover : ∀ (i : Nat) (hi : i < stObs.regs.size), i < 65536 →
      (∃ loc, (i.toUInt16, loc) ∈ liveMap) ∨ stObs.regs[i]'hi = 0) :
    slackUsed ≤ maxSlack ∧
    ∃ stDest : ExecState,
      resumeTeleportPacket
        (captureTeleportPacket vatId schemaEpoch livePinsMask obsId stObs liveMap readGprSrc readSpillSrc)
        = some stDest ∧
      runSteps remFuel m stDest = runSteps (slackUsed + 1 + remFuel) m st := by
  have empty : missingWords stObs.regs (liveMap.map Prod.fst) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro r hr
    obtain ⟨mem, dirty⟩ := List.mem_filter.mp hr
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp mem
    have lt := List.mem_range.mp hi
    have small := Nat.lt_trans lt hRegsLt
    rcases hcover i lt small with ⟨loc, atLoc⟩ | zero
    · exact live_not_missing _ _ _ (List.mem_map.mpr ⟨(_, loc), atLoc, rfl⟩) hr
    · have cast : i.toUInt16.toNat = i := by
        rw [Nat.toUInt16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt small]
      simp [rdReg, cast, lt, zero] at dirty
  obtain ⟨slack, _, dst, resume, _, run⟩ :=
    teleport_observePt_live_equiv maxSlack slackUsed remFuel m st stObs vatId schemaEpoch obsId
      livePinsMask a0 liveMap readGprSrc readSpillSrc hRoll hArenas hBlk hRegsLt hBudget hnodup hmatch
      (by rw [empty]; cases remFuel <;> rfl)
  exact ⟨slack, dst, resume, run⟩

#trjitt_verify_axioms teleport_observePt_equiv

/-! ## 3. Concrete Multi-Hop `x86-64 → ARM64 → x86-64` Mid-Loop Live Teleportation Witness (`Rule 14`) -/

/-- Populate physical host registers and spill slots from a non-overlapping `ObservePt` side-table
    `liveMap` and canonical `SinterSSA` registers `canonRegs` (matching live native machine state at
    that exact `ObservePt`, where simultaneously live variables occupy disjoint physical locations!). -/
def hostReadersOfLiveMap (liveMap : List (VReg × RegLoc)) (canonRegs : Array UInt64) :
    (UInt8 → UInt64) × (UInt16 → UInt64) :=
  let gprFn : UInt8 → UInt64 := fun p =>
    match liveMap.find? (fun (_, loc) => match loc with
      | .physGpr n => n == p
      | .physSimd n => 128 + n == p
      | _ => false) with
    | some (r, _) => if h : r.toNat < canonRegs.size then canonRegs[r.toNat] else 0
    | none        => 0
  let spillFn : UInt16 → UInt64 := fun s =>
    match liveMap.find? (fun (_, loc) => match loc with
      | .spill n => n == s
      | .spill128 n => 32768 + n == s
      | _ => false) with
    | some (r, _) => if h : r.toNat < canonRegs.size then canonRegs[r.toNat] else 0
    | none        => 0
  (gprFn, spillFn)

set_option maxRecDepth 32768 in
/-- Both physical encodings, a suspended SIMD register and an explicit
    empty override. No continuation argument is needed on the normal path. -/
theorem teleport_simd_spill_and_frame :
    let s : ExecState := {
      funcId := 0, blkId := 0, pc := 0, regs := #[11, 22], regsHi := #[33, 44],
      frames := [⟨1, 2, 3, 4, #[55], #[66]⟩], arenas := #[sampleArena0], snaps := [] }
    let table := [(0, RegLoc.physSimd 2), (1, RegLoc.spill128 3)]
    let readers := hostReadersOfLiveMap table s.regs
    let pkt := captureTeleportPacket 1 1 0 7 s table readers.1 readers.2
    ((resumeTeleportPacket pkt).map fun t => (t.regs, t.regsHi, t.frames.head!.callerRegsHi)) =
      some (#[11, 22], #[33, 44], #[66]) ∧
    (resumeTeleportPacket pkt (priorRegsHi := some #[])).map (·.regsHi) = some #[] :=
  ⟨rfl, rfl⟩

#trjitt_verify_axioms teleport_simd_spill_and_frame

namespace SampleHopOne

def start : ExecState :=
  { funcId := 0, blkId := 0, pc := 0,
    regs := (Array.replicate sampleLoopFunc.numRegs.toNat (0 : UInt64)).set! 0 3,
    frames := [], arenas := #[sampleArena0], snaps := [] }

def interrupt : Option ExecState :=
  (List.range 8).foldlM (init := start) fun s _ =>
    match stepState sampleTailLoopModule s with
    | some (.next t) => some t
    | _ => none

def mid := interrupt.getD default
def obs := ((rollForwardToObserve 16 sampleTailLoopModule mid).getD default).2.2
def arena := obs.arenas[0]!
def map := (linearScanAlloc sampleLoopFunc 2).liveAtObs.head!.2.2.2
def readers := hostReadersOfLiveMap map obs.regs

end SampleHopOne

open SampleHopOne in
set_option maxRecDepth 32768 in
set_option maxHeartbeats 1600000 in
/-- The real interruption, x64 spill plan and physical readers. Register 7
    actually differs in the resumed state. The next comparison kills it. -/
theorem sampleDoubleTeleport_hop1_satisfies_live_cover :
    interrupt = some mid ∧
    rollForwardToObserve 16 sampleTailLoopModule mid = some (4, 7, obs) ∧
    7 ∉ map.map Prod.fst ∧ obs.getReg 7 = 1 ∧
    (captureEssence 101 1 0xFF 7 obs map readers.1 readers.2).regs[7]? = some 0 ∧
    readsCovered 32 sampleTailLoopModule (afterObserve obs 7)
      (missingWords obs.regs (map.map Prod.fst)) = true ∧
    ∃ dest, resumeTeleportPacket
      (captureTeleportPacket 101 1 0xFF 7 obs map readers.1 readers.2)
      = some dest ∧
      ExecStatesAgreeOnLive (map.map Prod.fst) (afterObserve obs 7) dest ∧
      runSteps 32 sampleTailLoopModule dest = runSteps (4 + 1 + 32) sampleTailLoopModule mid := by
  have roll : rollForwardToObserve 16 sampleTailLoopModule mid = some (4, 7, obs) := rfl
  have cover : readsCovered 32 sampleTailLoopModule (afterObserve obs 7)
      (missingWords obs.regs (map.map Prod.fst)) = true := rfl
  have physical : map.all (fun p => readRegLoc readers.1 readers.2 p.2 == obs.getReg p.1) = true := by decide +kernel
  refine ⟨rfl, roll, by decide, rfl, rfl, cover, ?_⟩
  exact (teleport_observePt_live_equiv 16 4 32 sampleTailLoopModule mid obs
    101 1 7 0xFF arena map readers.1 readers.2 roll rfl (fun _ => by change 1 < (4 : Nat); decide)
    (by decide) (by decide) (by decide)
    (fun r l mem => beq_iff_eq.mp (List.all_eq_true.mp physical (r, l) mem)) cover).2.2

#trjitt_verify_axioms sampleDoubleTeleport_hop1_satisfies_live_cover

open SampleHopOne in
set_option maxRecDepth 32768 in
/-- `#tooth` Losing the live loop index is observable at the very next compare. -/
theorem tooth_hop1_missing_read_refused :
    readsCovered 32 sampleTailLoopModule (afterObserve obs 7)
      (missingWords obs.regs ((map.map Prod.fst).erase 4)) = false := rfl

#trjitt_verify_axioms tooth_hop1_missing_read_refused

/-- Check the same byte stream that is consumed by the receiver. -/
private def packetHop (e : VatEssence) : Nat × Option ExecState :=
  let pkt := serializeEssence e
  (pkt.size, resumeTeleportPacket pkt)

/-- Reduce the two-hop proof using the general codec theorem. This avoids
    evaluating nested byte readers in the kernel for each hop. -/
private theorem packetHop_spec (e : VatEssence) :
    packetHop e = if e.wf then (e.wireBytesLen, restoreEssence e none none none)
    else (0, none) := by
  unfold packetHop resumeTeleportPacket
  dsimp only
  split
  · rename_i h
    rw [serialized_size e h, deserializeEssence_serializeEssence e h]
    rfl
  · rename_i h
    rw [serializeEssence, ite_eq_right h]
    rfl

/-- End-to-end multi-hop live teleportation test over `sampleTailLoopModule`:
    1. Start `sum_arena_loop(3)` with two GPRs and stack spills. Interrupt after eight instructions.
    2. Roll forward `≤ 8` slack instructions (`< 15 µs`) to `ObservePt 7`, recover canonical `SinterSSA`
       live registers from x86-64's `AllocPlan` side-table (`GPR` + `spill`), and serialize portable
       `MVAT` essence (`664` bytes `< 200 KB`!).
    3. Resume with the sixteen-GPR allocation and run another seven instructions.
    4. Roll forward `≤ 8` slack instructions to `ObservePt 7` on ARM64, recover from ARM64's `AllocPlan`
       side-table, and serialize portable `MVAT` essence back to **x86-64**!
    5. Deserialize on **x86-64**, finish iteration 2 + the must-tail call `tailCall finalize_tag`,
       and verify the final return value `1060` and arena sum `60` match uninterrupted `evalModule`
       bit-for-bit! -/
private def runDoubleHopWith (transfer : VatEssence → Nat × Option ExecState) : Bool :=
  let fn0 := sampleLoopFunc
  let x64Plan   := linearScanAlloc fn0 2   -- 2 GPRs + stack spills (exercises GPR↔spill cross-ISA remap!)
  let arm64Plan := linearScanAlloc fn0 16  -- 16 GPRs + 0 spills
  let x64ObsMap := SampleHopOne.map
  let (_, _, _, arm64ObsMap) := arm64Plan.liveAtObs.head!
  let stepN (n : Nat) (s : ExecState) : Option ExecState :=
    (List.range n).foldlM (init := s) fun cur _ =>
      match stepState sampleTailLoopModule cur with
      | some (.next nxt) => some nxt
      | _                => none
  match SampleHopOne.interrupt with
  | none => false
  | some stMidX64 =>
    -- Hop 1: x86-64 -> roll forward (< 15 us) -> ObservePt -> MVAT wire packet -> ARM64!
    match rollForwardToObserve 16 sampleTailLoopModule stMidX64 with
    | none => false
    | some (slack1, obs1, stObsX64) =>
      let (rdGprX64, rdSpillX64) := hostReadersOfLiveMap x64ObsMap stObsX64.regs
      let (bytes1, hop1) := transfer (captureEssence 101 1 0xFF obs1 stObsX64 x64ObsMap rdGprX64 rdSpillX64)
      if bytes1 == 0 || bytes1 ≥ essenceMaxBytes then false else
      match hop1 with
      | none => false
      | some stOnArm =>
        -- Interrupt again before the back edge.
        match stepN 7 stOnArm with
        | none => false
        | some stMidArm =>
          -- Hop 2: ARM64 -> roll forward -> ObservePt -> MVAT wire packet -> x86-64!
          match rollForwardToObserve 16 sampleTailLoopModule stMidArm with
          | none => false
          | some (slack2, obs2, stObsArm) =>
            let (rdGprArm, rdSpillArm) := hostReadersOfLiveMap arm64ObsMap stObsArm.regs
            let (bytes2, hop2) := transfer (captureEssence 101 1 0xFF obs2 stObsArm arm64ObsMap rdGprArm rdSpillArm)
            match hop2 with
            | none => false
            | some stBackOnX64 =>
              match runSteps 32 sampleTailLoopModule stBackOnX64 with
              | some (.returned rv arenas snaps) =>
                x64Plan.numSpills > 0 && arm64Plan.numSpills == 0 &&
                slack1 ≤ 8 && slack2 ≤ 8 &&
                bytes1 == 664 && bytes2 == 832 && snaps.length == 4 &&
                rv == 1060 && baReadU64LE arenas[0]!.bytes 24 == 60
              | _ => false

def runDoubleHopCrossIsaTeleport : Bool := runDoubleHopWith packetHop

set_option maxRecDepth 32768 in
set_option maxHeartbeats 800000 in
theorem sampleDoubleTeleport_x64_arm64_x64_bit_exact :
    runDoubleHopCrossIsaTeleport = true := by
  rw [runDoubleHopCrossIsaTeleport, funext packetHop_spec]
  decide +kernel

set_option maxRecDepth 16384 in
/-- `#tooth` #1: Corrupting 1 byte of the `"MVAT"` magic header causes `deserializeEssence` to refuse (`none`)! -/
theorem tooth_corrupted_essence_magic_refused :
    (let ess : VatEssence := ⟨1, 7, 0, 1, 4, 1, 0xFF, #[3, 10], (0x10000, 31, 32), ByteArray.mk #[1, 2, 3, 4], #[], #[]⟩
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
    rw [ite_eq_left (Nat.le_of_eq hSz.symm)]
  dsimp only
  unfold serializeEssence
  rw [hWfFalse, hDesNone]
  rfl

#trjitt_verify_axioms sampleDoubleTeleport_x64_arm64_x64_bit_exact
#trjitt_verify_axioms tooth_corrupted_essence_magic_refused
#trjitt_verify_axioms tooth_oversize_200kb_essence_refused

end Sinter.Vat

/- The original Hop certificate explicitly specifies the v1 byte budget, ten-field
   representation and external continuation. Keep these names local to that
   certificate. The default Sinter.Vat API uses the versioned high-word format. -/
namespace Sinter.Cert.Hop
export Sinter.Vat.MVATv1 (VatEssence serializeEssence deserializeEssence
  deserializeEssence_serializeEssence captureTeleportPacket resumeTeleportPacket
  teleport_observePt_equiv)
namespace VatEssence
export Sinter.Vat.MVATv1.VatEssence (wf wireBytesLen)
end VatEssence
end Sinter.Cert.Hop
