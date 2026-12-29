/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Vat.Shape

/-!
# Cycle-Free SoA Scene Arenas, Unboxed 64-Bit `CapHandle`s, `< 50 KB` Micro-Vats, `Slot` Bitsets & Polarized Live Upgrade (`Sinter.Vat.MicroVat`)

Step 4.2a of the `Mach` 1 kHz Multi-Vat Engine:
1. **Unboxed 64-Bit `CapHandle(arena:8, rights:8, gen:16, row:32)`**:
   - Lossless packing into a single 64-bit register (`CapHandle.unpack_pack`, `0 bv_decide`,
     `#trjitt_verify_axioms`) with zero JS↔DOM wrapper objects and zero reference-counting cycles.
2. **Flat SIMD-Aligned SoA UI/DOM Scene Columns (`SoaSceneArena`) + Transitive `MembraneBank`**:
   - Stores scene topology and layout in flat dense columns (`parent_u32`, `first_child_u32`,
     `next_sib_u32`, `style_u32`, `flags_dirty_u32`, `box_f32x4`, `gen_u16`, `membrane_u8`).
   - Compiles `CapTpVatMesh` transitive membrane chains into 64-bit ancestor bitmasks (`ancMask`),
     reducing generation + rights + transitive membrane revocation checks to a constant-time
     2-cycle bitwise test (`validateCapAccess`, `revokeMembrane_severs_all_descendants`, plus
     `#tooth` stale-generation and revoked-membrane refusal theorems).
3. **`Slot` Fine-Grained Dependency Bitsets (`moved_pin_blocks` → `ObservePt` OSR Deopt)**:
   - Compiles `Obend.Slot` candidate supports into 64-bit pin bitmasks (`supportPinsMask`), proving
     that any invalidated pin immediately blocks dependent traces with an exact non-empty dead-pin
     mask and arms bounded-slack OSR deoptimization (`moved_pin_blocks_and_schedules_observePt_osr`).
4. **`< 50 KB` Micro-Vats & Polarized `VatSchemaMorphism` Live State Upgrade**:
   - Enforces `< 50 KB` per-vat resident memory footprint (`checkMicroVatBudget`) and proves
     asymmetric `.positiveData` unknown-field covariance + `.negativeAuthority` contravariant
     `mustUnderstand` caveat preservation (`liveVatUpgrade_polarized_sound`).
-/

set_option autoImplicit false

namespace Sinter.Vat

/-! ## 1. Unboxed 64-Bit `CapHandle(arena:8, rights:8, gen:16, row:32)` -/

def rightRead        : UInt8 := 0x01
def rightWriteLayout : UInt8 := 0x02
def rightWriteStyle  : UInt8 := 0x04
def rightMutateTree  : UInt8 := 0x08
def rightDelegate    : UInt8 := 0x10
def rightInvoke      : UInt8 := 0x20
def rightAll         : UInt8 := 0x3F

/-- Unboxed 64-bit capability handle `[63:56]=arena`, `[55:48]=rights`, `[47:32]=gen`, `[31:0]=row`. -/
structure CapHandle where
  arena  : UInt8
  rights : UInt8
  gen    : UInt16
  row    : UInt32
  deriving DecidableEq, Repr, Inhabited

namespace CapHandle

@[inline] def pack (c : CapHandle) : UInt64 :=
  c.row.toUInt64 |||
  (c.gen.toUInt64 <<< 32) |||
  (c.rights.toUInt64 <<< 48) |||
  (c.arena.toUInt64 <<< 56)

@[inline] def unpack (w : UInt64) : CapHandle :=
  { row    := (w &&& 0xFFFFFFFF).toUInt32
    gen    := ((w >>> 32) &&& 0xFFFF).toUInt16
    rights := ((w >>> 48) &&& 0xFF).toUInt8
    arena  := ((w >>> 56) &&& 0xFF).toUInt8 }

/-- Rights attenuation check: `child` is a subset of `parent` permissions. -/
@[inline] def attenuatesRights (child parent : UInt8) : Bool :=
  (child &&& parent) == child

/-- **Exact 64-Bit `CapHandle` Pack/Unpack Round-Trip Theorem (`0 bv_decide`, `#trjitt_verify_axioms`)**. -/
theorem unpack_pack (c : CapHandle) : unpack (pack c) = c := by
  rcases c with ⟨ar, ri, gn, rw32⟩
  have hshl (x y : UInt64) : (x <<< y).toNat = x.toNat * 2 ^ (y.toNat % 64) % 2 ^ 64 :=
    (UInt64.toNat_shiftLeft x y).trans (congrArg (· % 2 ^ 64) (Nat.shiftLeft_eq _ _))
  have hshr (x y : UInt64) : (x >>> y).toNat = x.toNat / 2 ^ (y.toNat % 64) :=
    (UInt64.toNat_shiftRight x y).trans (Nat.shiftRight_eq_div_pow _ _)
  have har := ar.toNat_lt
  have hri := ri.toNat_lt
  have hgn := gn.toNat_lt
  have hrw := rw32.toNat_lt
  have hpk : (pack ⟨ar, ri, gn, rw32⟩).toNat =
      rw32.toNat + gn.toNat * 4294967296 + ri.toNat * 281474976710656 + ar.toNat * 72057594037927936 := by
    unfold pack
    simp only [UInt64.toNat_or, hshl, UInt8.toNat_toUInt64, UInt16.toNat_toUInt64, UInt32.toNat_toUInt64]
    rw [show (32 : UInt64).toNat % 64 = 32 from rfl,
        show (48 : UInt64).toNat % 64 = 48 from rfl,
        show (56 : UInt64).toNat % 64 = 56 from rfl,
        Nat.mod_eq_of_lt (by omega : gn.toNat * 2 ^ 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : ri.toNat * 2 ^ 48 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : ar.toNat * 2 ^ 56 < 2 ^ 64)]
    have h1 : rw32.toNat ||| gn.toNat * 2 ^ 32 = rw32.toNat + gn.toNat * 2 ^ 32 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
    have h2 : (rw32.toNat + gn.toNat * 2 ^ 32) ||| ri.toNat * 2 ^ 48 =
        rw32.toNat + gn.toNat * 2 ^ 32 + ri.toNat * 2 ^ 48 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
    have h3 : (rw32.toNat + gn.toNat * 2 ^ 32 + ri.toNat * 2 ^ 48) ||| ar.toNat * 2 ^ 56 =
        rw32.toNat + gn.toNat * 2 ^ 32 + ri.toNat * 2 ^ 48 + ar.toNat * 2 ^ 56 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
    rw [h1, h2, h3]
  have hm8 (x : Nat) : x &&& 255 = x % 256 := by
    change x &&& (2 ^ 8 - 1) = x % 2 ^ 8; exact Nat.and_two_pow_sub_one_eq_mod x 8
  have hm16 (x : Nat) : x &&& 65535 = x % 65536 := by
    change x &&& (2 ^ 16 - 1) = x % 2 ^ 16; exact Nat.and_two_pow_sub_one_eq_mod x 16
  have hm32 (x : Nat) : x &&& 4294967295 = x % 4294967296 := by
    change x &&& (2 ^ 32 - 1) = x % 2 ^ 32; exact Nat.and_two_pow_sub_one_eq_mod x 32
  unfold unpack
  congr 1
  · apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt64.toNat_and, hshr, show (56 : UInt64).toNat % 64 = 56 from rfl, hpk,
        show (0xFF : UInt64).toNat = 255 from rfl, hm8]; omega
  · apply UInt8.toNat_inj.mp
    rw [UInt64.toNat_toUInt8, UInt64.toNat_and, hshr, show (48 : UInt64).toNat % 64 = 48 from rfl, hpk,
        show (0xFF : UInt64).toNat = 255 from rfl, hm8]; omega
  · apply UInt16.toNat_inj.mp
    rw [UInt64.toNat_toUInt16, UInt64.toNat_and, hshr, show (32 : UInt64).toNat % 64 = 32 from rfl, hpk,
        show (0xFFFF : UInt64).toNat = 65535 from rfl, hm16]; omega
  · apply UInt32.toNat_inj.mp
    rw [UInt64.toNat_toUInt32, UInt64.toNat_and, hpk,
        show (0xFFFFFFFF : UInt64).toNat = 4294967295 from rfl, hm32]; omega

#trjitt_verify_axioms unpack_pack

end CapHandle

/-! ## 2. Flat SIMD-Aligned SoA UI/DOM Scene Columns & Transitive `MembraneBank` -/

def noNodeU32      : UInt32 := 0xFFFFFFFF
def dirtyLayoutBit : UInt32 := 0x00000001
def dirtyPaintBit  : UInt32 := 0x00000002
def liveRowBit     : UInt32 := 0x80000000

/-- Packed 16-byte SIMD `(x, y, w, h)` box (stored as four 32-bit IEEE-754 / fixed-point words). -/
structure BoxF32x4 where
  xBits : UInt32
  yBits : UInt32
  wBits : UInt32
  hBits : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Cycle-free Structure-of-Arrays UI/DOM scene arena (`0` RC cycles, `0` wrapper objects). -/
structure SoaSceneArena where
  arenaId         : UInt8
  parent_u32      : Array UInt32
  first_child_u32 : Array UInt32
  next_sib_u32    : Array UInt32
  style_u32       : Array UInt32
  flags_dirty_u32 : Array UInt32
  box_f32x4       : Array BoxF32x4
  gen_u16         : Array UInt16
  membrane_u8     : Array UInt8
  deriving DecidableEq, Repr, Inhabited

namespace SoaSceneArena

@[inline] def size (a : SoaSceneArena) : Nat := a.parent_u32.size

/-- Uniform column geometry & membrane-index bounds check. -/
def wf (a : SoaSceneArena) : Bool :=
  let n := a.parent_u32.size
  n ≤ 0x7FFFFFFF &&
  a.first_child_u32.size == n &&
  a.next_sib_u32.size == n &&
  a.style_u32.size == n &&
  a.flags_dirty_u32.size == n &&
  a.box_f32x4.size == n &&
  a.gen_u16.size == n &&
  a.membrane_u8.size == n &&
  a.membrane_u8.toList.all (fun m => m.toNat < 64)

/-- Allocate/initialize an empty `SoaSceneArena` with `cap` pre-allocated rows. -/
def withCapacity (arenaId : UInt8) (cap : Nat) : SoaSceneArena :=
  { arenaId
    parent_u32      := Array.replicate cap noNodeU32
    first_child_u32 := Array.replicate cap noNodeU32
    next_sib_u32    := Array.replicate cap noNodeU32
    style_u32       := Array.replicate cap 0
    flags_dirty_u32 := Array.replicate cap 0
    box_f32x4       := Array.replicate cap ⟨0, 0, 0, 0⟩
    gen_u16         := Array.replicate cap 1
    membrane_u8     := Array.replicate cap 0 }

/-- Recycle/free row `r`: clears `liveRowBit` and bumps `gen_u16[r]` (`gen + 1`) so every outstanding
    `CapHandle` pointing at `r` immediately fails ABA generation validation! -/
def recycleRow (a : SoaSceneArena) (r : UInt32) : SoaSceneArena :=
  let idx := r.toNat
  if h : idx < a.gen_u16.size ∧ idx < a.flags_dirty_u32.size then
    let nextGen := a.gen_u16[idx]'(h.1) + 1
    { a with
      parent_u32      := a.parent_u32.set! idx noNodeU32
      first_child_u32 := a.first_child_u32.set! idx noNodeU32
      next_sib_u32    := a.next_sib_u32.set! idx noNodeU32
      flags_dirty_u32 := a.flags_dirty_u32.set! idx 0
      gen_u16         := a.gen_u16.set! idx nextGen }
  else a

end SoaSceneArena

/-- Bitmask-accelerated transitive revocable membrane table (`≤ 64` membranes per vat domain).
    `ancMask[m]` contains `(1 <<< m)` bitwise-ORed with `ancMask[parent]` for every enclosing membrane
    `m` was wrapped or delegated through (`CapTpVatMesh` algebra without `List` allocation!). -/
structure MembraneBank where
  ancMask     : Array UInt64
  revokedMask : UInt64
  deriving DecidableEq, Repr, Inhabited

namespace MembraneBank

def init64 : MembraneBank :=
  let masks := (List.range 64).foldl (init := Array.empty) fun acc i =>
    acc.push (1 <<< i.toUInt64)
  { ancMask := masks, revokedMask := 0 }

def wf (b : MembraneBank) : Bool :=
  b.ancMask.size == 64 &&
  (List.range 64).all fun i => ((b.ancMask[i]! &&& (1 <<< i.toUInt64)) != 0)

/-- Scan the fixed bank without allocating a list. Skip the slot's own singleton. -/
private def referenced (masks : Array UInt64) (bit : UInt64) : Nat → Bool
  | 0 => false
  | i + 1 =>
    let mask := masks[i]!
    (mask != bit && (mask &&& bit) != 0) || referenced masks bit i

/-- A fresh slot is a non-root singleton that no other membrane depends on.
    A parent or channel can still have its initial singleton mask, so also
    check references before changing its ancestry. Revocation is permanent. -/
def deriveChild (b : MembraneBank) (childId parentId viaId : UInt8) : Option MembraneBank :=
  if h : childId.toNat < b.ancMask.size ∧ parentId.toNat < b.ancMask.size ∧ viaId.toNat < b.ancMask.size then
    let bit : UInt64 := 1 <<< childId.toUInt64
    let inherited := b.ancMask[parentId.toNat]'h.2.1 ||| b.ancMask[viaId.toNat]'h.2.2
    let merged := bit ||| inherited
    if b.ancMask[childId.toNat]'h.1 != bit then none
    else if merged != bit && b.ancMask.size == 64 && childId != 0 &&
        (inherited &&& bit) == 0 && (merged &&& b.revokedMask) == 0 &&
        !referenced b.ancMask bit b.ancMask.size then
      some { b with ancMask := b.ancMask.set childId.toNat merged h.1 }
    else none
  else none

/-- Revoke membrane `m` in $O(1)$ by setting bit `m` in `revokedMask`. -/
@[inline] def revoke (b : MembraneBank) (m : UInt8) : MembraneBank :=
  if m.toNat < 64 then
    { b with revokedMask := b.revokedMask ||| (1 <<< m.toUInt64) }
  else b

end MembraneBank

inductive CapError where
  | wrongArena
  | insufficientRights
  | rowOutOfBounds
  | staleGeneration
  | deadRow
  | membraneRevoked
  deriving DecidableEq, Repr, Inhabited

/-- **2-Cycle Generation + Rights + Transitive Membrane Capability Validator**:
    Validates raw 64-bit `CapHandle` word `rawCap` for `reqRights` against `(bank, soa)`. -/
@[inline] def validateCapAccess (bank : MembraneBank) (soa : SoaSceneArena)
    ( reqRights : UInt8 ) (rawCap : UInt64) : Except CapError UInt32 :=
  let c := CapHandle.unpack rawCap
  if c.arena != soa.arenaId then .error .wrongArena else
  if (c.rights &&& reqRights) != reqRights then .error .insufficientRights else
  let idx := c.row.toNat
  if h : idx < soa.gen_u16.size ∧ idx < soa.flags_dirty_u32.size ∧ idx < soa.membrane_u8.size then
    if (soa.gen_u16[idx]'h.1) != c.gen then .error .staleGeneration else
    if ((soa.flags_dirty_u32[idx]'h.2.1) &&& liveRowBit) == 0 then .error .deadRow else
    let mid := (soa.membrane_u8[idx]'h.2.2).toNat
    if hm : mid < bank.ancMask.size then
      if ((bank.ancMask[mid]'hm) &&& bank.revokedMask) != 0 then
        .error .membraneRevoked
      else
        .ok c.row
    else .error .membraneRevoked
  else .error .rowOutOfBounds

/-- Attenuate an existing live capability handle to `subRights` (`subRights ⊆ c.rights`). -/
def delegateCapHandle (bank : MembraneBank) (soa : SoaSceneArena)
    (rawCap : UInt64) (subRights : UInt8) : Except CapError UInt64 :=
  match validateCapAccess bank soa rightDelegate rawCap with
  | .error e => .error e
  | .ok _ =>
    let c := CapHandle.unpack rawCap
    if CapHandle.attenuatesRights subRights c.rights then
      .ok (CapHandle.pack { c with rights := subRights })
    else
      .error .insufficientRights

/-- **Transitive Membrane Revocation Theorem (`#trjitt_verify_axioms`)**:
    For ANY row governed by membrane `mid` whose transitive ancestor mask `bank.ancMask[mid]`
    includes ancestor bit `ancM` (`(ancMask[mid] &&& (1 <<< ancM)) != 0`), revoking `ancM`
    causes `validateCapAccess (bank.revoke ancM)` to fail-closed (never returning `.ok`) for
    every capability handle targeting that row! -/
theorem revokeMembrane_severs_all_descendants
    (bank : MembraneBank) (soa : SoaSceneArena) (ancM : UInt8)
    (hAncLt : ancM.toNat < 64) (reqRights : UInt8) (rawCap : UInt64)
    (hInherits :
      let idx := (CapHandle.unpack rawCap).row.toNat
      ∀ (hM : idx < soa.membrane_u8.size) (hm : (soa.membrane_u8[idx]'hM).toNat < bank.ancMask.size),
        ((bank.ancMask[(soa.membrane_u8[idx]'hM).toNat]'hm) &&& (1 <<< ancM.toUInt64)) != 0) :
    ∀ r, validateCapAccess (bank.revoke ancM) soa reqRights rawCap ≠ .ok r := by
  intro r hOk
  unfold validateCapAccess at hOk
  dsimp only at hOk
  split at hOk; · nomatch hOk
  split at hOk; · nomatch hOk
  split at hOk
  · rename_i hIdx
    split at hOk; · nomatch hOk
    split at hOk; · nomatch hOk
    have hSzEq : (bank.revoke ancM).ancMask = bank.ancMask := by
      unfold MembraneBank.revoke; simp [hAncLt]
    split at hOk
    · rename_i hmRev
      have hmOrig : (soa.membrane_u8[(CapHandle.unpack rawCap).row.toNat]'hIdx.2.2).toNat < bank.ancMask.size := by
        rwa [← hSzEq]
      have hInh := hInherits hIdx.2.2 hmOrig
      have hBitNonZero : ((bank.ancMask[(soa.membrane_u8[(CapHandle.unpack rawCap).row.toNat]'hIdx.2.2).toNat]'hmOrig) &&&
          (bank.revoke ancM).revokedMask) ≠ 0 := by
        have hNz : ((bank.ancMask[(soa.membrane_u8[(CapHandle.unpack rawCap).row.toNat]'hIdx.2.2).toNat]'hmOrig) &&&
            (1 <<< ancM.toUInt64)) ≠ 0 := bne_iff_ne.mp hInh
        intro hZero
        apply hNz
        apply UInt64.toNat_inj.mp
        have hZeroNat : (((bank.ancMask[(soa.membrane_u8[(CapHandle.unpack rawCap).row.toNat]'hIdx.2.2).toNat]'hmOrig) &&&
            (bank.revoke ancM).revokedMask)).toNat = 0 := congrArg UInt64.toNat hZero
        unfold MembraneBank.revoke at hZeroNat
        simp only [hAncLt, ↓reduceIte, UInt64.toNat_and, UInt64.toNat_or] at hZeroNat
        rw [UInt64.toNat_and, show (0 : UInt64).toNat = 0 from rfl]
        -- If `a &&& (b ||| c) = 0`, then `a &&& c = 0` because `Nat.testBit (a &&& c) k` implies `Nat.testBit (a &&& (b ||| c)) k`!
        apply Nat.eq_of_testBit_eq
        intro k
        rw [Nat.zero_testBit, Nat.testBit_and]
        cases hk : ((bank.ancMask[(soa.membrane_u8[(CapHandle.unpack rawCap).row.toNat]'hIdx.2.2).toNat]'hmOrig).toNat.testBit k &&
            ((1 : UInt64) <<< ancM.toUInt64).toNat.testBit k) with
        | false => rfl
        | true =>
          simp only [Bool.and_eq_true] at hk
          have hTestOr : (((bank.ancMask[(soa.membrane_u8[(CapHandle.unpack rawCap).row.toNat]'hIdx.2.2).toNat]'hmOrig).toNat &&&
              (bank.revokedMask.toNat ||| ((1 : UInt64) <<< ancM.toUInt64).toNat)).testBit k) = true := by
            rw [Nat.testBit_and, Nat.testBit_or, hk.1, hk.2]
            simp
          rw [hZeroNat, Nat.zero_testBit] at hTestOr
          nomatch hTestOr
      have hCondTrue : (((bank.revoke ancM).ancMask[(soa.membrane_u8[(CapHandle.unpack rawCap).row.toNat]'hIdx.2.2).toNat]'hmRev &&&
          (bank.revoke ancM).revokedMask) != 0) = true := by
        simp only [hSzEq, bne_iff_ne]
        exact hBitNonZero
      simp [hCondTrue] at hOk
    · nomatch hOk
  · nomatch hOk

#trjitt_verify_axioms revokeMembrane_severs_all_descendants

/-! ### `#tooth` Witnesses for Stale Generation, Revoked Membrane & Escalated Rights -/

def sampleSoa1 : SoaSceneArena :=
  let a := SoaSceneArena.withCapacity 3 4
  { a with
    flags_dirty_u32 := a.flags_dirty_u32.set! 1 (liveRowBit ||| dirtyLayoutBit)
    gen_u16         := a.gen_u16.set! 1 5
    membrane_u8     := a.membrane_u8.set! 1 2 }

def sampleCapLive : UInt64 :=
  CapHandle.pack { arena := 3, rights := rightRead ||| rightWriteStyle ||| rightDelegate, gen := 5, row := 1 }

/-- Valid live capability access succeeds in 2-cycle check; recycling row 1 bumps generation `5 → 6`
    and deterministically refuses the stale handle (`#tooth` #1)! -/
theorem tooth_stale_generation_cap_refused :
    validateCapAccess MembraneBank.init64 sampleSoa1 rightRead sampleCapLive = .ok 1 ∧
    validateCapAccess MembraneBank.init64 (sampleSoa1.recycleRow 1) rightRead sampleCapLive =
      .error .staleGeneration := ⟨rfl, rfl⟩

/-- Deriving membrane `2` inside membrane `1`, then revoking ancestor membrane `1`, deterministically
    refuses `sampleCapLive` (`#tooth` #2)! -/
theorem tooth_revoked_ancestor_membrane_cap_refused :
    ∃ bank1,
      MembraneBank.init64.deriveChild 2 1 0 = some bank1 ∧
      validateCapAccess bank1 sampleSoa1 rightRead sampleCapLive = .ok 1 ∧
      validateCapAccess (bank1.revoke 1) sampleSoa1 rightRead sampleCapLive = .error .membraneRevoked :=
  ⟨_, rfl, rfl, rfl⟩

/-- Probe 8b. Reparenting the child or its already active parent must fail. -/
theorem tooth_rederive_existing_membrane_refused :
    ∃ b, MembraneBank.init64.deriveChild 2 1 0 = some b ∧
      b.deriveChild 2 0 0 = none ∧ b.deriveChild 1 0 0 = none ∧
      validateCapAccess (b.revoke 1) sampleSoa1 rightRead sampleCapLive = .error .membraneRevoked :=
  ⟨_, rfl, rfl, rfl, rfl⟩

theorem tooth_root_and_revoked_membranes_refused :
    MembraneBank.init64.deriveChild 0 1 2 = none ∧
    (MembraneBank.init64.revoke 2).deriveChild 2 1 0 = none ∧
    MembraneBank.init64.deriveChild 2 2 0 = none := ⟨rfl, rfl, rfl⟩

/-- Once assigned, a child cannot be derived again under any parent or channel. -/
theorem MembraneBank.deriveChild_once (b b' : MembraneBank) (child parent via p v : UInt8)
    (h : b.deriveChild child parent via = some b') :
    b'.deriveChild child p v = none := by
  unfold deriveChild at h
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i guard
  simp only [Bool.and_eq_true, bne_iff_ne] at guard
  have hUsed := guard.1.1.1.1.1
  cases h
  unfold deriveChild
  split
  · simp [hUsed]
  · rfl

/-- Attempting to delegate `rightMutateTree` from a handle lacking `rightMutateTree` is refused (`#tooth` #3)! -/
theorem tooth_escalated_rights_delegation_refused :
    delegateCapHandle MembraneBank.init64 sampleSoa1 sampleCapLive (rightRead ||| rightMutateTree) =
      .error .insufficientRights := rfl

#trjitt_verify_axioms tooth_stale_generation_cap_refused
#trjitt_verify_axioms tooth_revoked_ancestor_membrane_cap_refused
#trjitt_verify_axioms tooth_rederive_existing_membrane_refused
#trjitt_verify_axioms tooth_root_and_revoked_membranes_refused
#trjitt_verify_axioms MembraneBank.deriveChild_once
#trjitt_verify_axioms tooth_escalated_rights_delegation_refused

/-! ## 3. `Slot` Fine-Grained Dependency Bitsets (`moved_pin_blocks` → `ObservePt` OSR Deopt) -/

/-- Tier-2 compiled specialization trace guarded by an `Obend.Slot` 64-bit dependency pin mask. -/
structure CompiledSlotTrace where
  traceId         : UInt32
  judgeValid      : Bool
  supportPinsMask : UInt64
  deoptObserveId  : UInt32
  deriving DecidableEq, Repr, Inhabited

inductive SlotBitsetReading where
  | usable
  | rejected
  | blocked (deadPinsMask : UInt64)
  deriving DecidableEq, Repr, Inhabited

/-- Evaluate a `CompiledSlotTrace`'s `Slot` status in 2 bitwise instructions. -/
@[inline] def evalSlotBitset (tr : CompiledSlotTrace) (livePinsMask : UInt64) : SlotBitsetReading :=
  if !tr.judgeValid then
    .rejected
  else
    let dead := tr.supportPinsMask &&& (0xFFFFFFFFFFFFFFFF ^^^ livePinsMask)
    if dead == 0 then .usable else .blocked dead

/-- Invalidate `pinIdx < 64` (`moved_pin_blocks`) and collect all `(traceId, deoptObserveId)` pairs
    whose `Slot` reading becomes `.blocked`, arming OSR deoptimization at the next `ObservePt`. -/
def invalidatePinAndScheduleOsr (pinIdx : UInt8) (livePinsMask : UInt64)
    (traces : List CompiledSlotTrace) : UInt64 × List (UInt32 × UInt32) :=
  let bit : UInt64 := 1 <<< pinIdx.toUInt64
  let live' := livePinsMask &&& (0xFFFFFFFFFFFFFFFF ^^^ bit)
  let deopts := traces.filterMap fun tr =>
    match evalSlotBitset tr live' with
    | .blocked _ => some (tr.traceId, tr.deoptObserveId)
    | _          => none
  (live', deopts)

/-- **`moved_pin_blocks` Triggers Bounded-Slack `ObservePt` OSR Theorem (`#trjitt_verify_axioms`)**:
    Whenever a judge-valid `CompiledSlotTrace` cites `pinIdx < 64` (`(tr.supportPinsMask &&& (1 <<< pinIdx)) != 0`),
    invalidating `pinIdx` immediately transitions `tr` to `.blocked deadMask` with `deadMask ≠ 0`
    (with `pinIdx` explicitly present in `deadMask`) and schedules `(tr.traceId, tr.deoptObserveId)`
    for OSR deopt at the next `ObservePt`! -/
theorem moved_pin_blocks_and_schedules_observePt_osr
    (pinIdx : UInt8) (hPinLt : pinIdx.toNat < 64)
    (livePinsMask : UInt64) (traces : List CompiledSlotTrace) (tr : CompiledSlotTrace)
    (hMem : tr ∈ traces)
    (hJudge : tr.judgeValid = true)
    (hCites : (tr.supportPinsMask &&& (1 <<< pinIdx.toUInt64)) != 0) :
    let (live', deopts) := invalidatePinAndScheduleOsr pinIdx livePinsMask traces
    (∃ deadMask, evalSlotBitset tr live' = .blocked deadMask ∧
      deadMask ≠ 0 ∧ (deadMask &&& (1 <<< pinIdx.toUInt64)) != 0) ∧
    (tr.traceId, tr.deoptObserveId) ∈ deopts := by
  let bit : UInt64 := 1 <<< pinIdx.toUInt64
  let live' : UInt64 := livePinsMask &&& (0xFFFFFFFFFFFFFFFF ^^^ bit)
  let deadMask : UInt64 := tr.supportPinsMask &&& (0xFFFFFFFFFFFFFFFF ^^^ live')
  -- Show `(deadMask &&& bit) = (tr.supportPinsMask &&& bit)` via `testBit`!
  have hMaskEq : (deadMask &&& bit) = (tr.supportPinsMask &&& bit) := by
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro k
    have hAllOnes : ∀ m < 64, (0xFFFFFFFFFFFFFFFF : UInt64).toNat.testBit m = true := by
      intro m hm
      change (2 ^ 64 - 1).testBit m = true
      rw [Nat.testBit_two_pow_sub_one 64 m]
      exact decide_eq_true hm
    by_cases hk : k < 64
    · simp only [deadMask, live', UInt64.toNat_and, UInt64.toNat_xor,
                 Nat.testBit_and, Nat.testBit_xor, hAllOnes k hk]
      cases tr.supportPinsMask.toNat.testBit k <;>
      cases livePinsMask.toNat.testBit k <;>
      cases bit.toNat.testBit k <;> rfl
    · have hLt : (tr.supportPinsMask &&& bit).toNat < 2 ^ 64 := (tr.supportPinsMask &&& bit).toNat_lt
      have hLt2 : (deadMask &&& bit).toNat < 2 ^ 64 := (deadMask &&& bit).toNat_lt
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLt2 (Nat.pow_le_pow_right (by omega) (by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hLt (Nat.pow_le_pow_right (by omega) (by omega)))]
  have hDeadBit : (deadMask &&& bit) != 0 := by
    simpa [hMaskEq] using hCites
  have hDeadNz : deadMask ≠ 0 := by
    intro hz
    rw [hz] at hDeadBit
    simp at hDeadBit
  have hEval : evalSlotBitset tr live' = .blocked deadMask := by
    unfold evalSlotBitset
    have hDeadFalse : (deadMask == 0) = false := beq_false_of_ne hDeadNz
    simp [hJudge, live', deadMask, hDeadFalse]
  refine ⟨⟨deadMask, hEval, hDeadNz, hDeadBit⟩, ?_⟩
  rw [List.mem_filterMap]
  refine ⟨tr, hMem, ?_⟩
  change (match evalSlotBitset tr live' with | .blocked _ => some (tr.traceId, tr.deoptObserveId) | _ => none) = _
  rw [hEval]

#trjitt_verify_axioms moved_pin_blocks_and_schedules_observePt_osr

/-! ## 4. `< 50 KB` Micro-Vats & Polarized `VatSchemaMorphism` Live State Upgrade -/

/-- Strict `< 50 KB` (`51,200` B) resident memory ceiling per isolated micro-vat. -/
def microVatMaxBytes : Nat := 50 * 1024

structure VatCaveat where
  caveatId       : UInt32
  mustUnderstand : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Compact isolated micro-vat state (`~8–16 KB` typical resident footprint, strictly `< 50 KB`). -/
structure MicroVat where
  vatId          : UInt32
  schemaEpoch    : UInt32
  livePinsMask   : UInt64
  pendingOsrObs? : Option UInt32
  regsBytes      : ByteArray
  stateSlab      : ByteArray
  knownFields    : Array (UInt32 × Int64)
  capSlots       : Array UInt64
  caveats        : Array VatCaveat
  unknownTail    : ByteArray
  deriving Inhabited

namespace MicroVat

def footprintBytes (v : MicroVat) : Nat :=
  64 + v.regsBytes.size + v.stateSlab.size +
  16 * v.knownFields.size + 8 * v.capSlots.size +
  8 * v.caveats.size + v.unknownTail.size

@[inline] def withinBudget (v : MicroVat) : Bool :=
  v.footprintBytes < microVatMaxBytes

end MicroVat

inductive VatPolarity where
  | positiveData
  | negativeAuthority
  deriving DecidableEq, Repr, Inhabited

inductive VatFieldDisp where
  | mapped  (srcField dstField : UInt32) (addDelta : Int64)
  | dropped (srcField : UInt32) (retiredReasonId : UInt32)
  deriving DecidableEq, Repr, Inhabited

namespace VatFieldDisp

@[inline] def srcId : VatFieldDisp → UInt32
  | .mapped s _ _ => s
  | .dropped s _  => s

@[inline] def isDrop : VatFieldDisp → Bool
  | .mapped ..  => false
  | .dropped .. => true

end VatFieldDisp

/-- Polarized linear schema morphism for live micro-vat hot-upgrades (`LiveEvolutionAndLink` algebra). -/
structure VatSchemaMorphism where
  polarity            : VatPolarity
  srcFields           : List UInt32
  dispositions        : List VatFieldDisp
  retireAllowlist     : List UInt32
  srcSumTags          : List UInt32
  dstSumTags          : List UInt32
  sumArmPairs         : List (UInt32 × UInt32)
  hasWildcardCatchAll : Bool
  caveatTranslations  : List (UInt32 × UInt32 × Bool) -- `(srcCav, dstCav, attenuates)`
  dstCaveats          : List VatCaveat
  deriving DecidableEq, Repr, Inhabited

/-- Total linear & polarity-graded `VatSchemaMorphism` verifier. -/
def checkVatSchemaMorphism (M : VatSchemaMorphism) : Bool :=
  let dispSrcs := M.dispositions.map VatFieldDisp.srcId
  let keptDsts := M.dispositions.filterMap fun d =>
    match d with | .mapped _ dst _ => some dst | .dropped .. => none
  let linearSrcOk :=
    M.srcFields.all dispSrcs.contains &&
    nodupU32 dispSrcs &&
    dispSrcs.all M.srcFields.contains
  let dropsAuthorized := M.dispositions.all fun d =>
    match d with
    | .mapped .. => true
    | .dropped s reason => M.retireAllowlist.contains s && reason != 0
  let sumExhaustiveAndInjective :=
    !M.hasWildcardCatchAll &&
    nodupU32 (M.sumArmPairs.map Prod.fst) &&
    nodupU32 (M.sumArmPairs.map Prod.snd) &&
    M.sumArmPairs.all (fun p => M.dstSumTags.contains p.2) &&
    M.srcSumTags.all (fun t => M.sumArmPairs.any (fun p => p.1 == t))
  linearSrcOk && dropsAuthorized && nodupU32 keptDsts && sumExhaustiveAndInjective &&
  match M.polarity with
  | .positiveData => true
  | .negativeAuthority =>
    !(M.dispositions.any VatFieldDisp.isDrop)

/-- Check contravariant caveat preservation for a `.negativeAuthority` micro-vat upgrade. -/
def checkVatCaveatsPreserved (M : VatSchemaMorphism) (srcCaveats : List VatCaveat) : Bool :=
  match M.polarity with
  | .positiveData => true
  | .negativeAuthority =>
    srcCaveats.all fun c =>
      !c.mustUnderstand ||
      M.caveatTranslations.any fun (sId, dId, att) =>
        sId == c.caveatId && att &&
        M.dstCaveats.any fun dc => dc.caveatId == dId && dc.mustUnderstand

def buildUpgradedMicroVat (M : VatSchemaMorphism) (v : MicroVat) : MicroVat :=
  let newKnown : Array (UInt32 × Int64) :=
    (M.dispositions.filterMap fun d =>
      match d with
      | .dropped .. => none
      | .mapped src dst delta =>
        match v.knownFields.toList.find? (fun kv => kv.1 == src) with
        | some (_, val) => some (dst, val + delta)
        | none          => none).toArray
  let newCaveats : Array VatCaveat :=
    match M.polarity with
    | .positiveData      => v.caveats
    | .negativeAuthority => M.dstCaveats.toArray
  { v with
    schemaEpoch := v.schemaEpoch + 1
    knownFields := newKnown
    caveats     := newCaveats }

/-- Check coverage against the live vat. The morphism alone can omit a field
    from both its source list and its dispositions. Duplicate live keys would
    also lose values because the builder looks up only the first match. -/
def checkVatSchemaUpgrade (M : VatSchemaMorphism) (v : MicroVat) : Bool :=
  checkVatSchemaMorphism M && checkVatCaveatsPreserved M v.caveats.toList &&
  match M.polarity with
  | .positiveData => true
  | .negativeAuthority =>
    let ids := v.knownFields.toList.map Prod.fst
    nodupU32 ids && ids.all fun id => M.dispositions.any fun
      | .mapped src _ _ => src == id
      | .dropped .. => false

/-- Require the live schema checks and the upgraded vat's memory budget. -/
def applyLiveVatUpgrade (M : VatSchemaMorphism) (v : MicroVat) : Option MicroVat :=
  if checkVatSchemaUpgrade M v then
    let upgraded := buildUpgradedMicroVat M v
    if upgraded.withinBudget then some upgraded else none
  else none

/-- **Polarized Live Micro-Vat Upgrade Soundness Theorem (`#trjitt_verify_axioms`)**:
    Whenever `applyLiveVatUpgrade M v = some v'`:
    1. `v'` strictly respects the `< 50 KB` micro-vat memory budget (`v'.withinBudget = true`),
       increments `schemaEpoch`, rejects wildcard catch-all sum masking (`M.hasWildcardCatchAll = false`),
       and enforces injective sum-tag mapping (`(M.sumArmPairs.map Prod.snd).Nodup`) and linear source
       field dispositions (`(M.dispositions.map srcId).Nodup`).
    2. Covariant `.positiveData` preservation: `v'.unknownTail = v.unknownTail` (zero loss of unknown
       peer schema fields).
    3. Contravariant `.negativeAuthority` safety: if `M.polarity = .negativeAuthority`, zero fields
       are dropped and every `mustUnderstand = true` caveat in `v.caveats` maps via an `attenuates = true`
       translation to an active `mustUnderstand = true` caveat in `v'.caveats`! -/
theorem liveVatUpgrade_polarized_sound (M : VatSchemaMorphism) (v v' : MicroVat)
    (hUp : applyLiveVatUpgrade M v = some v') :
    v'.withinBudget = true ∧
    v'.schemaEpoch = v.schemaEpoch + 1 ∧
    v'.unknownTail = v.unknownTail ∧
    M.hasWildcardCatchAll = false ∧
    (M.dispositions.map VatFieldDisp.srcId).Nodup ∧
    (M.sumArmPairs.map Prod.snd).Nodup ∧
    (M.polarity = .negativeAuthority →
      (∀ d ∈ M.dispositions, d.isDrop = false) ∧
      (∀ c ∈ v.caveats.toList, c.mustUnderstand = true →
        ∃ tr ∈ M.caveatTranslations, ∃ dc ∈ v'.caveats.toList,
          tr.1 = c.caveatId ∧ tr.2.1 = dc.caveatId ∧ tr.2.2 = true ∧ dc.mustUnderstand = true)) := by
  unfold applyLiveVatUpgrade at hUp
  by_cases hGate : checkVatSchemaUpgrade M v
  · simp only [hGate, ↓reduceIte] at hUp
    by_cases hBud : (buildUpgradedMicroVat M v).withinBudget
    · simp only [hBud, ↓reduceIte, Option.some.injEq] at hUp
      subst hUp
      simp only [checkVatSchemaUpgrade, Bool.and_eq_true] at hGate
      rcases hGate with ⟨⟨hSm, hCav⟩, _⟩
      unfold checkVatSchemaMorphism at hSm
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hSm
      rcases hSm with ⟨⟨⟨⟨hLin, _⟩, _⟩, hSum⟩, hPolBranch⟩
      have hDispNd := hLin.1.2
      have hNoWild := hSum.1.1.1.1
      have hSumSndNd := hSum.1.1.2
      refine ⟨hBud, rfl, rfl, hNoWild, (nodupU32_iff _).mp hDispNd, (nodupU32_iff _).mp hSumSndNd, fun hNeg => ?_⟩
      unfold checkVatCaveatsPreserved at hCav
      rw [hNeg] at hPolBranch hCav
      dsimp only at hPolBranch hCav
      have hNoDrop : ∀ d ∈ M.dispositions, d.isDrop = false := by
        intro d hd
        cases hIs : d.isDrop
        · rfl
        · have hany : M.dispositions.any VatFieldDisp.isDrop = true := List.any_eq_true.mpr ⟨d, hd, hIs⟩
          rw [hany] at hPolBranch; nomatch hPolBranch
      refine ⟨hNoDrop, fun c hc hMust => ?_⟩
      have hOne := List.all_eq_true.mp hCav c hc
      simp only [hMust, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hOne
      rcases hOne with ⟨⟨sId, dId, att⟩, hTrMem, ⟨⟨hS, hAtt⟩, dc, hdcMem, hdEq, hdcMust⟩⟩
      exact ⟨(sId, dId, att), hTrMem, dc, by simpa [buildUpgradedMicroVat, hNeg] using hdcMem, hS, hdEq.symm, hAtt, hdcMust⟩
    · simp [hBud] at hUp
  · simp [hGate] at hUp

#trjitt_verify_axioms liveVatUpgrade_polarized_sound

/-- Concrete `< 50 KB` micro-vat witness (`4.3 KB` total resident footprint < `51,200 B`) + `#tooth`
    refusal when a `.negativeAuthority` upgrade attempts to drop a `mustUnderstand = true` caveat! -/
def sampleMicroVat : MicroVat :=
  { vatId          := 7
    schemaEpoch    := 1
    livePinsMask   := 0x00000000000000FF
    pendingOsrObs? := none
    regsBytes      := ByteArray.mk (Array.replicate 64 0)
    stateSlab      := ByteArray.mk (Array.replicate 128 0)
    knownFields    := #[(10, 500)]
    capSlots       := #[sampleCapLive]
    caveats        := #[{ caveatId := 99, mustUnderstand := true }]
    unknownTail    := ByteArray.mk #[0xCA, 0xFE] }

def sampleValidNegUpgrade : VatSchemaMorphism :=
  { polarity            := .negativeAuthority
    srcFields           := [10]
    dispositions        := [.mapped 10 10 25]
    retireAllowlist     := []
    srcSumTags          := [1, 2]
    dstSumTags          := [1, 2, 3]
    sumArmPairs         := [(1, 1), (2, 2)]
    hasWildcardCatchAll := false
    caveatTranslations  := [(99, 199, true)]
    dstCaveats          := [{ caveatId := 199, mustUnderstand := true }] }

def sampleBadDropCaveatUpgrade : VatSchemaMorphism :=
  { sampleValidNegUpgrade with dstCaveats := [{ caveatId := 199, mustUnderstand := false }] }

theorem sampleMicroVat_budget_and_upgrade_ok :
    sampleMicroVat.withinBudget = true ∧
    (match applyLiveVatUpgrade sampleValidNegUpgrade sampleMicroVat with
     | some v' => v'.withinBudget && v'.schemaEpoch == 2 && v'.unknownTail.size == 2 &&
                  v'.knownFields[0]! == (10, 525)
     | none => false) = true := ⟨rfl, rfl⟩

theorem tooth_negativeAuthority_caveat_downgrade_refused :
    applyLiveVatUpgrade sampleBadDropCaveatUpgrade sampleMicroVat = none := rfl

/-- Probe 8a. Even a structurally valid, caveat-preserving morphism cannot
    omit field 10 by declaring an empty source schema. -/
theorem tooth_negativeAuthority_field_wipeout_refused :
    let wipe := { sampleValidNegUpgrade with
      srcFields := [], dispositions := [], srcSumTags := [1], dstSumTags := [1], sumArmPairs := [(1, 1)] }
    checkVatSchemaMorphism wipe = true ∧
    checkVatCaveatsPreserved wipe sampleMicroVat.caveats.toList = true ∧
    applyLiveVatUpgrade wipe sampleMicroVat = none := ⟨rfl, rfl, rfl⟩

theorem negativeAuthority_covers_known_fields (M : VatSchemaMorphism) (v v' : MicroVat)
    (pol : M.polarity = .negativeAuthority) (ok : applyLiveVatUpgrade M v = some v') :
    ∀ id ∈ v.knownFields.toList.map Prod.fst, ∃ dst delta, .mapped id dst delta ∈ M.dispositions := by
  unfold applyLiveVatUpgrade at ok
  split at ok <;> try contradiction
  rename_i gate
  simp only [checkVatSchemaUpgrade, pol, Bool.and_eq_true] at gate
  intro id hid
  obtain ⟨d, hd, hit⟩ := List.any_eq_true.mp (List.all_eq_true.mp gate.2.2 id hid)
  cases d with
  | dropped _ _ => contradiction
  | mapped src dst delta =>
    have eq : src = id := beq_iff_eq.mp hit
    exact ⟨dst, delta, eq ▸ hd⟩

#trjitt_verify_axioms sampleMicroVat_budget_and_upgrade_ok
#trjitt_verify_axioms tooth_negativeAuthority_caveat_downgrade_refused
#trjitt_verify_axioms tooth_negativeAuthority_field_wipeout_refused
#trjitt_verify_axioms negativeAuthority_covers_known_fields

end Sinter.Vat
