/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.NativeLayout
import Sinter.Backend.HeapCall
import Sinter.Backend.RuntimeTemplate
import Sinter.Perceus.HeapProgram
import Sinter.Isa.FloatSimd

/-!
# Single-pass AArch64 Native Emitter & `LNSym` (`Arm`) Step Proofs (`Sinter.Backend.Arm64`)

Compiles `SinterModule` directly to standalone AAPCS64 / Apple Darwin ARM64 machine code (`ByteArray`):
1. **AAPCS64 + Apple Darwin Zero-C ABI**:
   - `x0`: pointer to `SinterArenaHdr` array (`{ base_ptr, mask, byte_len, pad }`, 32 B/arena),
     pinned in callee-saved `x19` throughout the procedure.
   - `x1..x7`: first seven scalar arguments. Additional words occupy 16-byte-aligned stack space.
   - `16` allocatable SSA GPRs: `x1..x12` (`0..11`) and `x20..x23` (`12..15`).
   - `4` dedicated scratch GPRs: `x0, x13, x14, x15` (**`x18` NEVER TOUCHED** for Apple Darwin XNU!).
   - Frame `x29` (`fp`), `x30` (`lr`), 16-byte-aligned `sp`; must-tail `tailCall` tears down the
     frame restoring `sp = sp₀`, `x29, x30`, `x19..x23` and executes `B imm26 calleeEntry` (`O(1)` stack).
2. **Branchless Power-of-Two Masked Memory (`sliceLoad` / `sliceStore`)**:
   Emits `and x13, x13, x14; add x15, x15, x13; ldr/str ..., [x15]` — zero conditional bounds branch.
3. **Pure-Kernel `LNSym` (`Arm.Decode.decode_raw_inst` & `Arm.Exec.stepi`) Theorems**:
   Proved directly against upstream `Arm.Exec`. Each public proof is audited by
   `sinter-check-env`.
-/

set_option autoImplicit false

namespace Sinter.Backend.Arm64

open Sinter.Ir Sinter.Backend

/-! ## 1. Architectural ARM64 Register Mapping (`0..30`, `31 = sp/xzr`, `18` Forbidden!) -/

abbrev AReg := UInt8

def x0  : AReg := 0
def x1  : AReg := 1
def x13 : AReg := 13
def x14 : AReg := 14
def x15 : AReg := 15
def x19 : AReg := 19 -- Pinned `arenas` table base pointer
def x20 : AReg := 20
def x21 : AReg := 21
def x22 : AReg := 22
def x23 : AReg := 23
def x29 : AReg := 29 -- FP
def x30 : AReg := 30 -- LR
def xsp : AReg := 31 -- SP / XZR depending on instruction class

/-- Map allocatable register index `0..15` to physical ARM64 GPR (`x1..x12, x20..x23` — `x18` untouched!). -/
def physGprOf (idx : UInt8) : AReg :=
  if idx < 12 then idx + 1
  else 20 + ((idx - 12) &&& 3)

theorem physGprOf_ne_x18 (idx : UInt8) : physGprOf idx ≠ 18 := by
  unfold physGprOf
  have h12 : (12 : UInt8).toNat = 12 := rfl
  have h3  : (3 : UInt8).toNat = 3 := rfl
  by_cases h : idx < 12
  · simp only [h, ↓reduceIte]
    intro heq
    have hlt : idx.toNat < 12 := by simpa [UInt8.lt_iff_toNat_lt, h12] using h
    have hn := congrArg UInt8.toNat heq
    rw [UInt8.toNat_add, show (1 : UInt8).toNat = 1 from rfl, show (18 : UInt8).toNat = 18 from rfl,
        Nat.mod_eq_of_lt (by omega)] at hn
    omega
  · simp only [h, ↓reduceIte]
    intro heq
    have hn := congrArg UInt8.toNat heq
    have hand : ((idx - 12) &&& 3).toNat ≤ 3 := by
      rw [UInt8.toNat_and, h3]; exact Nat.and_le_right
    rw [UInt8.toNat_add, show (20 : UInt8).toNat = 20 from rfl, show (18 : UInt8).toNat = 18 from rfl,
        Nat.mod_eq_of_lt (by omega)] at hn
    omega

/-- Incoming AAPCS64 scalar argument registers `a0..a6` (`x0` is `arenas`, `x1..x7` hold up to 7 C-ABI args!). -/
def abiArgReg (i : Nat) : AReg := (1 + (i % 7)).toUInt8

/-- Map allocatable NEON index `0..15` to caller-saved 128-bit `v0..v7, v16..v23`
    (skipping AAPCS64 callee-saved `v8..v15` and leaving `v28..v31` as dedicated scratch!). -/
@[inline] def physSimdOf (idx : UInt8) : AReg :=
  if idx < 8 then idx else 16 + ((idx - 8) &&& 7)

def v28 : AReg := 28
def v29 : AReg := 29
def v30 : AReg := 30
def v31 : AReg := 31

/-! ## 2. 32-Bit ARMv8-A Instruction Word Encoders -/

@[inline] private def rField (r : AReg) : UInt32 := (r &&& 31).toUInt32

/-- `ADD/SUB Xd/Wd, Xn/Wn, #imm12` (`op=0` add, `op=1` sub). -/
def encAddSubImm (is64 isSub : Bool) (rd rn : AReg) (imm12 : UInt32) : UInt32 :=
  let sf : UInt32 := if is64 then 0x80000000 else 0
  let op : UInt32 := if isSub then 0x40000000 else 0
  sf ||| op ||| (0x11000000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) ||| (rField rn <<< 5) ||| rField rd

/-- `MOV Xd, Xm` (`ORR Xd, XZR, Xm` for GPRs; `ADD Xd, Xn, #0` when involving `sp = 31`). -/
def encMov64 (rd rm : AReg) : Encoding :=
  if rd == rm then Encoding.nil
  else if rd == xsp || rm == xsp then
    Encoding.word (encAddSubImm true false rd rm 0)
  else
    Encoding.word ((0xAA0003E0 : UInt32) ||| (rField rm <<< 16) ||| rField rd)

/-- Materialize 64-bit immediate into `rd` via `MOVZ` + up to three `MOVK` words (4..16 bytes). -/
def encMovImm64 (rd : AReg) (imm : UInt64) : Encoding :=
  let h0 := (imm &&& 0xFFFF).toUInt32
  let h1 := ((imm >>> 16) &&& 0xFFFF).toUInt32
  let h2 := ((imm >>> 32) &&& 0xFFFF).toUInt32
  let h3 := ((imm >>> 48) &&& 0xFFFF).toUInt32
  let movz := Encoding.word ((0xD2800000 : UInt32) ||| (h0 <<< 5) ||| rField rd)
  let movk (hw : UInt32) (v : UInt32) : Encoding :=
    if v == 0 then Encoding.nil else Encoding.word ((0xF2800000 : UInt32) ||| (hw <<< 21) ||| (v <<< 5) ||| rField rd)
  movz ++ movk 1 h1 ++ movk 2 h2 ++ movk 3 h3

/-- `STP Xt1, Xt2, [Xn, #(simm7 * 8)]` (signed offset / pre-index / post-index). -/
def encStp64 (mode : UInt32) (rt1 rt2 rn : AReg) (byteOff : Int) : UInt32 :=
  -- mode: 2 = signed offset (0xA9000000), 3 = pre-index (0xA9800000), 1 = post-index (0xA8800000)
  let imm7 : UInt32 := (Int32.ofInt (byteOff / 8)).toUInt32 &&& 0x7F
  (0xA8000000 : UInt32) ||| ((mode &&& 3) <<< 23) ||| (imm7 <<< 15) |||
    (rField rt2 <<< 10) ||| (rField rn <<< 5) ||| rField rt1

def encLdp64 (mode : UInt32) (rt1 rt2 rn : AReg) (byteOff : Int) : UInt32 :=
  let imm7 : UInt32 := (Int32.ofInt (byteOff / 8)).toUInt32 &&& 0x7F
  (0xA8400000 : UInt32) ||| ((mode &&& 3) <<< 23) ||| (imm7 <<< 15) |||
    (rField rt2 <<< 10) ||| (rField rn <<< 5) ||| rField rt1

/-- Unsigned-offset 64-bit load/store `[Xn, #(uimm12 * 8)]`. -/
def encLdr64UOff (rt rn : AReg) (byteOff : Nat) : UInt32 :=
  let uimm12 : UInt32 := ((byteOff / 8) &&& 0xFFF).toUInt32
  (0xF9400000 : UInt32) ||| (uimm12 <<< 10) ||| (rField rn <<< 5) ||| rField rt

def encStr64UOff (rt rn : AReg) (byteOff : Nat) : UInt32 :=
  let uimm12 : UInt32 := ((byteOff / 8) &&& 0xFFF).toUInt32
  (0xF9000000 : UInt32) ||| (uimm12 <<< 10) ||| (rField rn <<< 5) ||| rField rt

/-- Register-offset load/store `[Xn, Xm]` (`LSL #0`, option `011`, `S=0`) for `w8..w64`. -/
def encLdrReg (w : MemWidth) (zext : Bool) (rt rn rm : AReg) : UInt32 :=
  let baseOpc : UInt32 :=
    match w, zext with
    | .w8,  true  => 0x38606800 -- LDRB Wt, [Xn, Xm]
    | .w8,  false => 0x38A06800 -- LDRSB Xt, [Xn, Xm]
    | .w16, true  => 0x78606800 -- LDRH Wt, [Xn, Xm]
    | .w16, false => 0x78A06800 -- LDRSH Xt, [Xn, Xm]
    | .w32, true  => 0xB8606800 -- LDR Wt, [Xn, Xm]
    | .w32, false => 0xB8A06800 -- LDRSW Xt, [Xn, Xm]
    | _, _        => 0xF8606800 -- LDR Xt, [Xn, Xm]
  baseOpc ||| (rField rm <<< 16) ||| (rField rn <<< 5) ||| rField rt

def encStrReg (w : MemWidth) (rt rn rm : AReg) : UInt32 :=
  let baseOpc : UInt32 :=
    match w with
    | .w8  => 0x38206800 -- STRB Wt, [Xn, Xm]
    | .w16 => 0x78206800 -- STRH Wt, [Xn, Xm]
    | .w32 => 0xB8206800 -- STR Wt, [Xn, Xm]
    | _    => 0xF8206800 -- STR Xt, [Xn, Xm]
  baseOpc ||| (rField rm <<< 16) ||| (rField rn <<< 5) ||| rField rt

/-- 3-register ALU words (`ADD, SUB, AND, ORR, EOR, MADD/MUL, LSLV, LSRV, ASRV, UDIV, SDIV`). -/
def encAddReg (is64 : Bool) (rd rn rm : AReg) : UInt32 :=
  (if is64 then (0x8B000000 : UInt32) else 0x0B000000) ||| (rField rm <<< 16) ||| (rField rn <<< 5) ||| rField rd

def encSubReg (is64 : Bool) (rd rn rm : AReg) : UInt32 :=
  (if is64 then (0xCB000000 : UInt32) else 0x4B000000) ||| (rField rm <<< 16) ||| (rField rn <<< 5) ||| rField rd

/-- Non-flag-setting ADD/SUB SP, SP, Xm, UXTX #0. Bit 21 selects the extended
    form where Rn and Rd can address SP. Bits 15:13 select the full 64-bit operand. -/
def encAddSubSpExt (isSub : Bool) (rm : AReg) : UInt32 :=
  (if isSub then (0xCB2063FF : UInt32) else 0x8B2063FF) ||| (rField rm <<< 16)

def encCmpReg (is64 : Bool) (rn rm : AReg) : UInt32 :=
  (if is64 then (0xEB00001F : UInt32) else 0x6B00001F) ||| (rField rm <<< 16) ||| (rField rn <<< 5)

def encAndReg (is64 : Bool) (rd rn rm : AReg) : UInt32 :=
  (if is64 then (0x8A000000 : UInt32) else 0x0A000000) ||| (rField rm <<< 16) ||| (rField rn <<< 5) ||| rField rd

def encOrrReg (is64 : Bool) (rd rn rm : AReg) : UInt32 :=
  (if is64 then (0xAA000000 : UInt32) else 0x2A000000) ||| (rField rm <<< 16) ||| (rField rn <<< 5) ||| rField rd

def encEorReg (is64 : Bool) (rd rn rm : AReg) : UInt32 :=
  (if is64 then (0xCA000000 : UInt32) else 0x4A000000) ||| (rField rm <<< 16) ||| (rField rn <<< 5) ||| rField rd

def encMulReg (is64 : Bool) (rd rn rm : AReg) : UInt32 :=
  -- MADD Xd, Xn, Xm, XZR
  (if is64 then (0x9B007C00 : UInt32) else 0x1B007C00) ||| (rField rm <<< 16) ||| (rField rn <<< 5) ||| rField rd

def encShiftVar (is64 : Bool) (op2 : UInt32) (rd rn rm : AReg) : UInt32 :=
  -- op2: 0=LSLV (0x2000), 1=LSRV (0x2400), 2=ASRV (0x2800)
  (if is64 then (0x9AC00000 : UInt32) else 0x1AC00000) ||| op2 ||| (rField rm <<< 16) ||| (rField rn <<< 5) ||| rField rd

def encDivReg (is64 signed : Bool) (rd rn rm : AReg) : UInt32 :=
  (if is64 then (0x9AC00000 : UInt32) else 0x1AC00000) ||| (if signed then (0x0C00 : UInt32) else 0x0800) |||
    (rField rm <<< 16) ||| (rField rn <<< 5) ||| rField rd

def encMsubReg (is64 : Bool) (rd rn rm ra : AReg) : UInt32 :=
  (if is64 then (0x9B008000 : UInt32) else 0x1B008000) ||| (rField rm <<< 16) |||
    (rField ra <<< 10) ||| (rField rn <<< 5) ||| rField rd

/-- AArch64 condition field for CMP consumers. -/
def armCondCode : CmpCond → UInt32
  | .eq  => 0x0 -- EQ
  | .ne  => 0x1 -- NE
  | .ult => 0x3 -- CC/LO
  | .ule => 0x9 -- LS
  | .ugt => 0x8 -- HI
  | .uge => 0x2 -- CS/HS
  | .slt => 0xB -- LT
  | .sle => 0xD -- LE
  | .sgt => 0xC -- GT
  | .sge => 0xA -- GE

def encCsel64 (rd rn rm : AReg) (condCode : UInt32) : UInt32 :=
  (0x9A800000 : UInt32) ||| (rField rm <<< 16) ||| ((condCode &&& 15) <<< 12) ||| (rField rn <<< 5) ||| rField rd

/-- MOVZ preserves NZCV. X13 is dead after the compare or carry operation.
    The pinned conditional-select executor supports CSEL but rejects CSINC. -/
def materializeCond (rd : AReg) (condCode : UInt32) : Encoding :=
  encMovImm64 x13 1 ++ Encoding.word (encCsel64 rd x13 xsp condCode)

def encCset64 (rd : AReg) (cc : CmpCond) : Encoding :=
  materializeCond rd (armCondCode cc)

def encFcsel (double : Bool) (rd rn rm : AReg) (cc : UInt32) : UInt32 :=
  (if double then 0x1E600C00 else 0x1E200C00 : UInt32) ||| (rField rm <<< 16) |||
    ((cc &&& 15) <<< 12) ||| (rField rn <<< 5) ||| rField rd

/-- Unconditional branch `B imm26`, call `BL imm26`, `CBZ Xt, imm19`, `RET`, `BRK #1`. -/
def encB (byteDisp : Int) : UInt32 :=
  let imm26 := (Int32.ofInt (byteDisp / 4)).toUInt32 &&& 0x03FFFFFF
  (0x14000000 : UInt32) ||| imm26

def encBl (byteDisp : Int) : UInt32 :=
  let imm26 := (Int32.ofInt (byteDisp / 4)).toUInt32 &&& 0x03FFFFFF
  (0x94000000 : UInt32) ||| imm26

def encCbz64 (rt : AReg) (byteDisp : Int) : UInt32 :=
  let imm19 := (Int32.ofInt (byteDisp / 4)).toUInt32 &&& 0x7FFFF
  (0xB4000000 : UInt32) ||| (imm19 <<< 5) ||| rField rt

def encRet : UInt32 := 0xD65F03C0
def encBrk : UInt32 := 0xD4200020

/-- 128-bit NEON unsigned-offset & register-offset memory loads/stores + vector moves. -/
def encLdr128UOff (vt rn : AReg) (byteOff : Nat) : UInt32 :=
  (0x3DC00000 : UInt32) ||| ((((byteOff / 16) &&& 0xFFF).toUInt32) <<< 10) ||| (rField rn <<< 5) ||| rField vt

def encStr128UOff (vt rn : AReg) (byteOff : Nat) : UInt32 :=
  (0x3D800000 : UInt32) ||| ((((byteOff / 16) &&& 0xFFF).toUInt32) <<< 10) ||| (rField rn <<< 5) ||| rField vt

def encLdr128Reg (vt rn rm : AReg) : UInt32 :=
  (0x3CE06800 : UInt32) ||| (rField rm <<< 16) ||| (rField rn <<< 5) ||| rField vt

def encStr128Reg (vt rn rm : AReg) : UInt32 :=
  (0x3CA06800 : UInt32) ||| (rField rm <<< 16) ||| (rField rn <<< 5) ||| rField vt

def encMovSimd16B (vd vm : AReg) : Encoding :=
  if vd == vm then Encoding.nil
  else Encoding.word ((0x4EA01C00 : UInt32) ||| (rField vm <<< 16) ||| (rField vm <<< 5) ||| rField vd)

def encFmovDFromX (vd xn : AReg) : UInt32 :=
  (0x9E670000 : UInt32) ||| (rField xn <<< 5) ||| rField vd

def encFmovXFromD (xd vn : AReg) : UInt32 :=
  (0x9E660000 : UInt32) ||| (rField vn <<< 5) ||| rField xd

def encFmovSFromW (vd wn : AReg) : UInt32 :=
  (0x1E270000 : UInt32) ||| (rField wn <<< 5) ||| rField vd

def encFmovWFromS (wd vn : AReg) : UInt32 :=
  (0x1E260000 : UInt32) ||| (rField vn <<< 5) ||| rField wd

/-- Immediate-offset slice transfers. The address is already computed and
    the scaled offset fits in twelve bits. LNSym implements GPR byte, W and
    X transfers, plus SIMD H and Q transfers. H28 keeps halfword accesses
    single and exact-width. FMOV copies bits without conversion. -/
def sliceTransfer (w : MemWidth) (store zext : Bool) (rt rn : AReg)
    (off : Nat := 0) : Encoding :=
  let op := fun (base : UInt32) (r : AReg) => Encoding.word
    (base ||| ((off / w.bytes).toUInt32 <<< 10) ||| (rField rn <<< 5) ||| rField r)
  let extend := fun (bits : UInt32) =>
    if store || zext then Encoding.nil else
      -- SBFM Xt, Xt, #0, #(bits-1) (SXTB, SXTH or SXTW)
      Encoding.word ((0x93400000 : UInt32) ||| ((bits - 1) <<< 10) ||| (rField rt <<< 5) ||| rField rt)
  match w with
  | .w8 => op (if store then 0x39000000 else 0x39400000) rt ++ extend 8
  | .w16 =>
    if store then Encoding.word (encFmovSFromW v28 rt) ++ op 0x7d000000 v28
    else op 0x7d400000 v28 ++ Encoding.word (encFmovWFromS rt v28) ++ extend 16
  | .w32 => op (if store then 0xb9000000 else 0xb9400000) rt ++ extend 32
  | .w64 => Encoding.word (if store then encStr64UOff rt rn off else encLdr64UOff rt rn off)
  | .w128 => Encoding.word (if store then encStr128UOff rt rn off else encLdr128UOff rt rn off)

/-! ## 3. Stack Frame & Per-Slot Deterministic ARM64 Machine Templates -/

/-- Frame layout (`16 B`-aligned):
    `[sp + 0..15]`: `x29, x30`
    `[sp + 16..31]`: `x19, x20`
    `[sp + 32..47]`: `x21, x22`
    `[sp + 48..63]`: `x23, pad`
    `[sp + 64 + 8*s]`: 64-bit spill slot `s`, followed by 16-byte-aligned 128-bit spill slots. -/
def frameBytes (numSpills : UInt16) (numSpill128 : UInt16 := 0) : Nat :=
  let raw := 64 + 8 * numSpills.toNat
  let aligned := if raw % 16 == 0 then raw else raw + 8
  aligned + 16 * numSpill128.toNat

@[inline] def spillByteOff (s : UInt16) : Nat :=
  64 + 8 * s.toNat

@[inline] def spill128ByteOff (numSpills s128 : UInt16) : Nat :=
  let raw := 64 + 8 * numSpills.toNat
  let base := if raw % 16 == 0 then raw else raw + 8
  base + 16 * s128.toNat

/-- Check each assigned slot, including sparse plans supplied by alternative
    allocators. X29-relative word accesses have 12 scaled bits. The low
    half of a vector can also be read by a word load in `loadVRegInto`,
    so its aligned start must fit the same range. The incoming/outgoing
    argument area has a separate large-offset sequence in `stackWord`. -/
def frameEncodable (plan : AllocPlan) : Bool :=
  plan.locs.all fun
    | .spill s => s < plan.numSpills && spillByteOff s < 32768
    | .spill128 s => s < plan.numSpill128 && spill128ByteOff plan.numSpills s < 32768
    | _ => true

def loadVRegInto (plan : AllocPlan) (r : VReg) (dst : AReg) : Encoding :=
  match plan.locOf r with
  | .physGpr p  => encMov64 dst (physGprOf p)
  | .spill s    => Encoding.word (encLdr64UOff dst x29 (spillByteOff s))
  | .physSimd p => Encoding.word (encFmovXFromD dst (physSimdOf p))
  | .spill128 s => Encoding.word (encLdr64UOff dst x29 (spill128ByteOff plan.numSpills s))
  | .erased     => encMovImm64 dst 0

def storeFromIntoVReg (plan : AllocPlan) (src : AReg) (r : VReg) : Encoding :=
  match plan.locOf r with
  | .physGpr p  => encMov64 (physGprOf p) src
  | .spill s    => Encoding.word (encStr64UOff src x29 (spillByteOff s))
  | .physSimd p => Encoding.word (encFmovDFromX (physSimdOf p) src)
  | .spill128 s => Encoding.word (encFmovDFromX v31 src) ++ Encoding.word (encStr128UOff v31 x29 (spill128ByteOff plan.numSpills s))
  | .erased     => Encoding.nil

def loadSimdInto (plan : AllocPlan) (r : VReg) (dstV : AReg) : Encoding :=
  match plan.locOf r with
  | .physSimd p => encMovSimd16B dstV (physSimdOf p)
  | .spill128 s => Encoding.word (encLdr128UOff dstV x29 (spill128ByteOff plan.numSpills s))
  | .physGpr p  => Encoding.word (encFmovDFromX dstV (physGprOf p))
  | .spill s    => Encoding.word (encLdr64UOff x13 x29 (spillByteOff s)) ++ Encoding.word (encFmovDFromX dstV x13)
  | .erased     => Encoding.word ((0x6E201C00 : UInt32) ||| (rField dstV <<< 16) ||| (rField dstV <<< 5) ||| rField dstV)

def storeSimdFrom (plan : AllocPlan) (srcV : AReg) (r : VReg) : Encoding :=
  match plan.locOf r with
  | .physSimd p => encMovSimd16B (physSimdOf p) srcV
  | .spill128 s => Encoding.word (encStr128UOff srcV x29 (spill128ByteOff plan.numSpills s))
  | .physGpr p  => Encoding.word (encFmovXFromD (physGprOf p) srcV)
  | .spill s    => Encoding.word (encFmovXFromD x13 srcV) ++ Encoding.word (encStr64UOff x13 x29 (spillByteOff s))
  | .erased     => Encoding.nil

private def copyGpr (srcPlan dstPlan : AllocPlan) (a f : VReg) : Encoding :=
  match srcPlan.locOf a, dstPlan.locOf f with
  | .physGpr p, _ => storeFromIntoVReg dstPlan (physGprOf p) f
  | _, .physGpr p => loadVRegInto srcPlan a (physGprOf p)
  | _, _ => loadVRegInto srcPlan a x13 ++ storeFromIntoVReg dstPlan x13 f

private def copySimd (srcPlan dstPlan : AllocPlan) (a f : VReg) : Encoding :=
  match srcPlan.locOf a, dstPlan.locOf f with
  | .physSimd p, _ => storeSimdFrom dstPlan (physSimdOf p) f
  | _, .physSimd p => loadSimdInto srcPlan a (physSimdOf p)
  | _, _ => loadSimdInto srcPlan a v31 ++ storeSimdFrom dstPlan v31 f

/-- Rotate block arguments through `x14` and `v30`. Spill-to-spill copies
    use `x13` and `v31`, so a saved cycle value survives intervening moves. -/
def emitParallelMoves (srcPlan dstPlan : AllocPlan) (actuals formals : List VReg) : Encoding :=
  let gprBytes := (scheduleParallelMoves srcPlan dstPlan actuals formals false).encode fun
    | .copy a f => copyGpr srcPlan dstPlan a f
    | .save a => loadVRegInto srcPlan a x14
    | .restore f => storeFromIntoVReg dstPlan x14 f
  let simdBytes := (scheduleParallelMoves srcPlan dstPlan actuals formals true).encode fun
    | .copy a f => copySimd srcPlan dstPlan a f
    | .save a => loadSimdInto srcPlan a v30
    | .restore f => storeSimdFrom dstPlan v30 f
  gprBytes ++ simdBytes

/-- Save/restore an explicit list of volatile allocation indices (`0..11`), updating SP
    once in each direction and using XZR (register 31) for an odd final partner. -/
private def emitCallerSavesList (regs : List AReg) : Encoding × Encoding :=
  let pairs := (regs.length + 1) / 2
  let bytes : Int := (16 * pairs : Nat)
  (List.range pairs).foldr (init := (Encoding.nil, Encoding.nil)) fun i (save, restore) =>
    let lo := physGprOf (regs[2 * i]?.getD 0)
    let hi := match regs[2 * i + 1]? with
      | some p => physGprOf p
      | none   => xsp
    let off : Int := (16 * i : Nat)
    let stp := if i == 0 then encStp64 3 lo hi xsp (-bytes) else encStp64 2 lo hi xsp off
    let ldp := if i == 0 then encLdp64 1 lo hi xsp bytes else encLdp64 2 lo hi xsp off
    (Encoding.word stp ++ save, restore ++ Encoding.word ldp)

/-- Only the first twelve allocation indices are volatile. Update SP once
    in each direction, using XZR (register 31) for an odd final partner. -/
private def emitCallerSaves (plan : AllocPlan) : Encoding × Encoding :=
  emitCallerSavesList ((List.range (min 12 plan.numPhysUsed.toNat)).map Nat.toUInt8)

/-- Per-call-site volatile GPR saves: only save volatile physical GPRs (`0..11`) that hold
    a value actually live across this `.call` (`tokOut`). Falls back to `emitCallerSaves plan`
    if `fn` does not record `tokOut` (e.g. standalone slot tests). -/
private def emitCallerSavesForCall (live : TreeScan.RegRows) (plan : AllocPlan) (tokOut : VReg) :
    Encoding × Encoding :=
  match live[tokOut.toNat]? with
  | none => emitCallerSaves plan
  | some liveAcross =>
    emitCallerSavesList (liveColors plan liveAcross .physGpr ((List.range 12).map Nat.toUInt8))

/-- Save and restore 128-bit NEON registers (`v0..v7, v16..v23` are caller-saved in AAPCS64)
    in 16-byte-aligned chunks (`0` bytes when empty). -/
private def emitCallerSimdSavesList (regs : List AReg) : Encoding × Encoding :=
  if regs.isEmpty then (Encoding.nil, Encoding.nil) else
  let bytes : Nat := 16 * regs.length
  let save := Encoding.word (encAddSubImm true true xsp xsp bytes.toUInt32) ++
    (regs.zipIdx.encode fun (p, i) => Encoding.word (encStr128UOff (physSimdOf p) xsp (16 * i)))
  let restore :=
    (regs.zipIdx.encode fun (p, i) => Encoding.word (encLdr128UOff (physSimdOf p) xsp (16 * i))) ++
    Encoding.word (encAddSubImm true false xsp xsp bytes.toUInt32)
  (save, restore)

/-- Per-call-site volatile NEON saves for every `physSimd` register live across `.call` (`tokOut`). -/
def emitCallerSimdSavesForCall (live : TreeScan.RegRows) (plan : AllocPlan) (tokOut : VReg) :
    Encoding × Encoding :=
  let bank := (List.range 16).map Nat.toUInt8
  let regs := match live[tokOut.toNat]? with
    | none => bank.filter fun p => plan.locs.contains (.physSimd p)
    | some liveAcross => liveColors plan liveAcross .physSimd bank
  emitCallerSimdSavesList regs

/-- X1..X7 are allocation indices 0..6. Schedule the GPR copies against
    those locations before loading spills or moving values out of SIMD. -/
private def emitCallRegs (plan : AllocPlan) (actuals : List VReg) (heap := false) : Encoding :=
  let (regs, loads) := (actuals.take 7).zipIdx.partition fun (a, _) =>
    match plan.locOf a with
    | .physGpr _ => true
    | _ => false
  let dst := { plan with locs := ((List.range 7).map fun i => RegLoc.physGpr i.toUInt8).toArray }
  let moves := scheduleParallelMoves plan dst (regs.map Prod.fst) (regs.map (·.2.toUInt16)) false
  let copies := moves.encode fun
    | .copy a i => loadVRegInto plan a (abiArgReg i.toNat)
    | .save a => loadVRegInto plan a x13
    | .restore i => encMov64 (abiArgReg i.toNat) x13
  copies ++ (loads.encode fun (a, i) => loadVRegInto plan a (abiArgReg i)) ++ if heap then Encoding.nil else encMov64 x0 x19

def emitSubSp (fb : Nat) : Encoding :=
  if fb ≤ 4080 then Encoding.word (encAddSubImm true true xsp xsp fb.toUInt32)
  else encMovImm64 x13 fb.toUInt64 ++ Encoding.word (encAddSubSpExt true x13)

def emitAddSp (fb : Nat) : Encoding :=
  if fb ≤ 4080 then Encoding.word (encAddSubImm true false xsp xsp fb.toUInt32)
  else encMovImm64 x13 fb.toUInt64 ++ Encoding.word (encAddSubSpExt false x13)

/-- A missing destination denotes the cycle scratch X13. The source is
    always an architectural register, even for SIMD and spill destinations. -/
abbrev EntryMove := AReg × Option VReg

def entryMoves (plan : AllocPlan) (args : List VReg) : List EntryMove :=
  let ins := args.zipIdx
  let stores := ins.filterMap fun (f,i) =>
    match plan.locOf f with
    | .physGpr _ | .erased => none
    | _ => some (abiArgReg i, some f)
  let regs := ins.filter fun (f,_) => match plan.locOf f with | .physGpr _ => true | _ => false
  let bank := { plan with locs := ((List.range 7).map fun i => RegLoc.physGpr i.toUInt8).toArray }
  let moves := scheduleParallelMoves bank plan (regs.map (·.2.toUInt16)) (regs.map Prod.fst) false
  stores ++ moves.map fun
    | .copy a f => (abiArgReg a.toNat, some f)
    | .save a => (abiArgReg a.toNat, none)
    | .restore f => (x13, some f)

def entryBytes (plan : AllocPlan) : EntryMove → Encoding
  | (src, some d) => storeFromIntoVReg plan src d
  | (src, none) => encMov64 x13 src

/-- Replay the provenance of each parameter. This also checks the
    scheduler when the allocation in the certificate is non-canonical. -/
structure Origins where
  reg : BitVec 5 → BitVec 5
  value : VReg → Option (BitVec 5)

def initialOrigins (plan : AllocPlan) : Origins :=
  ⟨id, fun v => match plan.locOf v with
    | .physGpr p => some (BitVec.ofNat 5 (physGprOf p).toNat)
    | _ => none⟩

def transfer (plan : AllocPlan) (o : Origins) (m : EntryMove) : Origins :=
  let v := o.reg (BitVec.ofNat 5 m.1.toNat)
  let write := fun d r => if r = d then v else o.reg r
  match m.2 with
  | none => ⟨write 13#5, o.value⟩
  | some d =>
    let reg := match plan.locOf d with
      | .physGpr p => write (BitVec.ofNat 5 (physGprOf p).toNat)
      | _ => o.reg
    ⟨reg, fun r => if plan.locOf r = plan.locOf d then some v else o.value r⟩

def entryValid (plan : AllocPlan) (args : List VReg) : Bool :=
  let args := args.take 7
  let moves := entryMoves plan args
  let out := moves.foldl (transfer plan) (initialOrigins plan)
  frameEncodable plan && moves.length ≤ 14 && moves.all (fun m => m.1.toNat < 31) &&
    args.zipIdx.all fun (r,i) =>
      plan.locOf r == .erased || out.value r == some (BitVec.ofNat 5 (i+1))

def saveOffset (r : AReg) : Nat :=
  if r == x29 then 0 else if r == x30 then 8 else 16 + 8 * (r.toNat - 19)

def saveReg (r : AReg) := Encoding.word (encStr64UOff r xsp (saveOffset r))
def restoreReg (r : AReg) := Encoding.word (encLdr64UOff r xsp (saveOffset r))

def calleeRegs (plan : AllocPlan) :=
  (savedGprs plan [12,13,14,15]).map physGprOf

def spills (plan : AllocPlan) : Bool := plan.numSpills != 0 || plan.numSpill128 != 0

def frameRegs (fn : SinterFunc) (plan : AllocPlan) (heap : Bool)
    (table := usesTable fn) (calls := hasCalls fn) : List AReg :=
  (if spills plan then [x29] else []) ++ (if calls then [x30] else []) ++
    (if !heap && table then [x19] else []) ++ calleeRegs plan

def frameSetup (fn : SinterFunc) (plan : AllocPlan) (heap : Bool)
    (table := usesTable fn) (calls := hasCalls fn) : Encoding :=
  let rs := frameRegs fn plan heap table calls
  (if rs.isEmpty then Encoding.nil else emitSubSp (frameBytes plan.numSpills plan.numSpill128)) ++
    rs.encode saveReg ++ (if spills plan then encMov64 x29 xsp else Encoding.nil) ++
    (if !heap && table then encMov64 x19 x0 else Encoding.nil)

/-- Work relative to the original SP, including for large spill frames.
    The extra address register is independent of the value scratch X13. -/
private def stackWord (store : Bool) (off : Nat) : Encoding :=
  if off < 32768 then
    Encoding.word (if store then encStr64UOff x13 xsp off else encLdr64UOff x13 xsp off)
  else
    -- Shifted-register ADD interprets register 31 as XZR. Copy SP first.
    encMovImm64 x14 off.toUInt64 ++ encMov64 x15 xsp ++
    Encoding.word (encAddReg true x14 x15 x14) ++ sliceTransfer .w64 store true x13 x14

private def stackStart (fn : SinterFunc) (plan : AllocPlan) (heap : Bool)
    (table := usesTable fn) (calls := hasCalls fn) : Nat :=
  if (frameRegs fn plan heap table calls).isEmpty then 0
  else frameBytes plan.numSpills plan.numSpill128

def incoming (fn : SinterFunc) (plan : AllocPlan) (heap := false)
    (table := usesTable fn) (calls := hasCalls fn) :=
  let args := entryFormals fn
  let regs := (entryMoves plan (args.take 7)).encode (entryBytes plan)
  let first := stackStart fn plan heap table calls
  regs ++ (args.drop 7).zipIdx.encode fun (r,i) =>
    if plan.locOf r == .erased then Encoding.nil else
    stackWord false (first + 8*i) ++ storeFromIntoVReg plan x13 r

private def outgoing (plan : AllocPlan) (args : List VReg) (first : Nat) :=
  (args.drop 7).zipIdx.encode fun (r,i) =>
    loadVRegInto plan r x13 ++ stackWord true (first + 8*i)

private def stackSize (arity : Nat) := 16 * ((arity - 7 + 1) / 2)

def emitPrologue (fn : SinterFunc) (plan : AllocPlan) : Encoding :=
  frameSetup fn plan false ++ incoming fn plan

def emitFrameTeardown (fn : SinterFunc) (plan : AllocPlan) (heap : Bool)
    (table := usesTable fn) (calls := hasCalls fn) : Encoding :=
  let rs := frameRegs fn plan heap table calls
  rs.encode restoreReg ++
    (if rs.isEmpty then Encoding.nil else emitAddSp (frameBytes plan.numSpills plan.numSpill128))

def flow (fn : SinterFunc) (plan : AllocPlan) (heap : Bool) :=
  branchInfo fn (heap && (incoming fn plan).isEmpty)

/-- Branchless ARM64 NEON NaN canonicalization for `v28` (`0x7FC00000` 4S or `0x7FF8000000000000` 2D):
    `v30 := FCMEQ(v28, v28)` (all-1s where non-NaN, 0 where NaN); `v31 := DUP(canonNan)`; `BSL v30, v28, v31`; `v28 := v30`! -/
def emitCanonNanArm64 (is64 : Bool) : Encoding :=
  let fcmeq := if is64 then (0x4E60E400 : UInt32) else (0x4E20E400 : UInt32)
  let dupCanon :=
    if is64 then encMovImm64 x13 0x7FF8000000000000 ++ Encoding.word ((0x4E080C00 : UInt32) ||| (rField x13 <<< 5) ||| rField v31) -- DUP V31.2D, X13
    else encMovImm64 x13 0x7FC00000 ++ Encoding.word ((0x4E040C00 : UInt32) ||| (rField x13 <<< 5) ||| rField v31)                 -- DUP V31.4S, W13
  Encoding.word (fcmeq ||| (rField v28 <<< 16) ||| (rField v28 <<< 5) ||| rField v30) ++
  dupCanon ++
  Encoding.word ((0x6E601C00 : UInt32) ||| (rField v31 <<< 16) ||| (rField v28 <<< 5) ||| rField v30) ++ -- BSL V30.16B, V28.16B, V31.16B
  encMovSimd16B v28 v30

def gprInput (plan : AllocPlan) (r : VReg) (scratch : AReg) : Encoding × AReg :=
  match plan.locOf r with
  | .physGpr p => (Encoding.nil, physGprOf p)
  | _ => (loadVRegInto plan r scratch, scratch)

def gprOutput (plan : AllocPlan) (r : VReg) : AReg × Encoding :=
  match plan.locOf r with
  | .physGpr p => (physGprOf p, Encoding.nil)
  | _ => (x0, storeFromIntoVReg plan x0 r)

/-- Emit 4-byte-aligned ARMv8-A FP & NEON instructions for `SinterSlot.fpSimd`. -/
def emitFpSimdArm64 (plan : AllocPlan) (opCode : UInt8) (dst s1 s2 s3 : VReg) (imm32 : UInt32) : Encoding :=
  match Sinter.Isa.FloatSimd.FpSimdOp.ofCode? opCode with
  | none => Encoding.word encBrk
  | some op =>
    let neon3 (base : UInt32) (vd vn vm : AReg) : Encoding :=
      Encoding.word (base ||| (rField vm <<< 16) ||| (rField vn <<< 5) ||| rField vd)
    let raw (base : UInt32) (unary : Bool) : Encoding :=
      let input (r : VReg) (tmp : AReg) : Encoding × AReg := match plan.locOf r with
        | .physSimd p => (Encoding.nil, physSimdOf p)
        | _ => (loadSimdInto plan r tmp, tmp)
      let (la, a) := input s1 v28
      let (lb, b) := if unary then (Encoding.nil, 0) else input s2 v29
      let (d, store) : AReg × Encoding := match plan.locOf dst with
        | .physSimd p => (physSimdOf p, Encoding.nil)
        | _ => (v28, storeSimdFrom plan v28 dst)
      la ++ lb ++ neon3 base d a b ++ store
    let fcmpScalar (is64 : Bool) (armCc : UInt32) : Encoding :=
      let fcmpOpc : UInt32 := if is64 then 0x1E602000 else 0x1E202000
      loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++
      Encoding.word (fcmpOpc ||| (rField v29 <<< 16) ||| (rField v28 <<< 5)) ++
      materializeCond x0 armCc ++
      storeFromIntoVReg plan x0 dst
    match op with
    | .f32FromBitsI32 => loadVRegInto plan s1 x0 ++ Encoding.word (encFmovSFromW v28 x0) ++ storeSimdFrom plan v28 dst
    | .i32FromBitsF32 => loadSimdInto plan s1 v28 ++ Encoding.word (encFmovWFromS x0 v28) ++ storeFromIntoVReg plan x0 dst
    | .f64FromBitsI64 => loadVRegInto plan s1 x0 ++ Encoding.word (encFmovDFromX v28 x0) ++ storeSimdFrom plan v28 dst
    | .i64FromBitsF64 => loadSimdInto plan s1 v28 ++ Encoding.word (encFmovXFromD x0 v28) ++ storeFromIntoVReg plan x0 dst
    | .f32Add => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x1E202800 v28 v28 v29 ++ emitCanonNanArm64 false ++ storeSimdFrom plan v28 dst
    | .f32Sub => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x1E203800 v28 v28 v29 ++ emitCanonNanArm64 false ++ storeSimdFrom plan v28 dst
    | .f32Mul => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x1E200800 v28 v28 v29 ++ emitCanonNanArm64 false ++ storeSimdFrom plan v28 dst
    | .f32Div => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x1E201800 v28 v28 v29 ++ emitCanonNanArm64 false ++ storeSimdFrom plan v28 dst
    | .f32Min => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x1E205800 v28 v28 v29 ++ emitCanonNanArm64 false ++ storeSimdFrom plan v28 dst
    | .f32Max => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x1E204800 v28 v28 v29 ++ emitCanonNanArm64 false ++ storeSimdFrom plan v28 dst
    | .f32Copysign =>
      loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++
      Encoding.word (encFmovWFromS x13 v28) ++ Encoding.word (encFmovWFromS x14 v29) ++
      encMovImm64 x15 0x7FFFFFFF ++ Encoding.word (encAndReg false x13 x13 x15) ++
      encMovImm64 x15 0x80000000 ++ Encoding.word (encAndReg false x14 x14 x15) ++
      Encoding.word (encOrrReg false x0 x13 x14) ++ Encoding.word (encFmovSFromW v28 x0) ++ storeSimdFrom plan v28 dst
    | .f32Abs  => loadSimdInto plan s1 v28 ++ Encoding.word ((0x1E20C000 : UInt32) ||| (rField v28 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .f32Neg  => loadSimdInto plan s1 v28 ++ Encoding.word ((0x1E214000 : UInt32) ||| (rField v28 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .f32Sqrt => loadSimdInto plan s1 v28 ++ Encoding.word ((0x1E21C000 : UInt32) ||| (rField v28 <<< 5) ||| rField v28) ++ emitCanonNanArm64 false ++ storeSimdFrom plan v28 dst
    | .f32Eq => fcmpScalar false 0x0 -- EQ
    | .f32Ne => fcmpScalar false 0x1 -- NE
    | .f32Lt => fcmpScalar false 0x4 -- MI (`N=1`: strictly less and not unordered!)
    | .f32Le => fcmpScalar false 0x9 -- LS (`C=0 | Z=1`? In ARM64 FCMP: unordered sets NZCV=0011 -> C=1,V=1! Less sets 1000, Eq sets 0110 -> `LS` is `C=0 || Z=1` = Less or Equal, FALSE on Unordered!)
    | .f32Gt => fcmpScalar false 0xC -- GT (`Z=0 & N=V`: Greater sets 0010 -> Z=0, N=0=V; Unordered sets 0011 -> N=0 != V=1 -> FALSE!)
    | .f32Ge => fcmpScalar false 0xA -- GE (`N=V`: Greater 0010 & Equal 0110 have N=0=V; Less 1000 & Unordered 0011 have N!=V -> FALSE!)
    | .f32ConvertSI32 => loadVRegInto plan s1 x13 ++ Encoding.word ((0x1E220000 : UInt32) ||| (rField x13 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .f32ConvertUI32 => loadVRegInto plan s1 x13 ++ Encoding.word ((0x1E230000 : UInt32) ||| (rField x13 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .f32FmaRaw | .f64FmaRaw =>
      let base : UInt32 := if op == .f32FmaRaw then 0x1F000000 else 0x1F400000
      loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ loadSimdInto plan s3 v30 ++
        Encoding.word (base ||| (rField v29 <<< 16) ||| (rField v30 <<< 10) |||
          (rField v28 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .f32AddRaw => raw 0x1E202800 false
    | .f32SubRaw => raw 0x1E203800 false
    | .f32MulRaw => raw 0x1E200800 false
    | .f32DivRaw => raw 0x1E201800 false
    | .f32SqrtRaw => raw 0x1E21C000 true
    | .f32PromoteRaw => raw 0x1E22C000 true
    | .f64DemoteRaw => raw 0x1E624000 true
    | .f64AddRaw => raw 0x1E602800 false
    | .f64SubRaw => raw 0x1E603800 false
    | .f64MulRaw => raw 0x1E600800 false
    | .f64DivRaw => raw 0x1E601800 false
    | .f64SqrtRaw => raw 0x1E61C000 true
    | .f64NegRaw => raw 0x1E614000 true
    | .f64Add => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x1E602800 v28 v28 v29 ++ emitCanonNanArm64 true ++ storeSimdFrom plan v28 dst
    | .f64Sub => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x1E603800 v28 v28 v29 ++ emitCanonNanArm64 true ++ storeSimdFrom plan v28 dst
    | .f64Mul => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x1E600800 v28 v28 v29 ++ emitCanonNanArm64 true ++ storeSimdFrom plan v28 dst
    | .f64Div => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x1E601800 v28 v28 v29 ++ emitCanonNanArm64 true ++ storeSimdFrom plan v28 dst
    | .f64Min => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x1E605800 v28 v28 v29 ++ emitCanonNanArm64 true ++ storeSimdFrom plan v28 dst
    | .f64Max => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x1E604800 v28 v28 v29 ++ emitCanonNanArm64 true ++ storeSimdFrom plan v28 dst
    | .f64Copysign =>
      loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++
      Encoding.word (encFmovXFromD x13 v28) ++ Encoding.word (encFmovXFromD x14 v29) ++
      encMovImm64 x15 0x7FFFFFFFFFFFFFFF ++ Encoding.word (encAndReg true x13 x13 x15) ++
      encMovImm64 x15 0x8000000000000000 ++ Encoding.word (encAndReg true x14 x14 x15) ++
      Encoding.word (encOrrReg true x0 x13 x14) ++ Encoding.word (encFmovDFromX v28 x0) ++ storeSimdFrom plan v28 dst
    | .f64Abs  => loadSimdInto plan s1 v28 ++ Encoding.word ((0x1E60C000 : UInt32) ||| (rField v28 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .f64Neg  => loadSimdInto plan s1 v28 ++ Encoding.word ((0x1E614000 : UInt32) ||| (rField v28 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .f64Sqrt => loadSimdInto plan s1 v28 ++ Encoding.word ((0x1E61C000 : UInt32) ||| (rField v28 <<< 5) ||| rField v28) ++ emitCanonNanArm64 true ++ storeSimdFrom plan v28 dst
    | .f64Eq => fcmpScalar true 0x0 | .f64Ne => fcmpScalar true 0x1 | .f64Lt => fcmpScalar true 0x4
    | .f64Le => fcmpScalar true 0x9 | .f64Gt => fcmpScalar true 0xC | .f64Ge => fcmpScalar true 0xA
    | .f64ConvertSI32 => loadVRegInto plan s1 x13 ++ Encoding.word ((0x1E620000 : UInt32) ||| (rField x13 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .f64ConvertUI32 => loadVRegInto plan s1 x13 ++ Encoding.word ((0x1E630000 : UInt32) ||| (rField x13 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .f64ConvertSI64 => loadVRegInto plan s1 x13 ++ Encoding.word ((0x9E620000 : UInt32) ||| (rField x13 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .f64ConvertUI64 => loadVRegInto plan s1 x13 ++ Encoding.word ((0x9E630000 : UInt32) ||| (rField x13 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .f64PromoteF32  => loadSimdInto plan s1 v28 ++ Encoding.word ((0x1E22C000 : UInt32) ||| (rField v28 <<< 5) ||| rField v28) ++ emitCanonNanArm64 true ++ storeSimdFrom plan v28 dst
    | .f32DemoteF64   => loadSimdInto plan s1 v28 ++ Encoding.word ((0x1E624000 : UInt32) ||| (rField v28 <<< 5) ||| rField v28) ++ emitCanonNanArm64 false ++ storeSimdFrom plan v28 dst
    | .v128FromPair64 =>
      loadVRegInto plan s1 x13 ++ loadVRegInto plan s2 x14 ++
      Encoding.word ((0x4E081C00 : UInt32) ||| (rField x13 <<< 5) ||| rField v28) ++ -- INS V28.D[0], X13
      Encoding.word ((0x4E181C00 : UInt32) ||| (rField x14 <<< 5) ||| rField v28) ++ -- INS V28.D[1], X14
      storeSimdFrom plan v28 dst
    | .v128Extract64 =>
      let imm5 : UInt32 := if (imm32 &&& 1) == 0 then 0x08 else 0x18
      loadSimdInto plan s1 v28 ++
      Encoding.word ((0x4E003C00 : UInt32) ||| (imm5 <<< 16) ||| (rField v28 <<< 5) ||| rField x0) ++ -- UMOV X0, V28.D[lane]
      storeFromIntoVReg plan x0 dst
    | .f64x2ExtractLane =>
      let imm5 : UInt32 := if (imm32 &&& 1) == 0 then 0x08 else 0x18
      loadSimdInto plan s1 v28 ++
      Encoding.word ((0x4E003C00 : UInt32) ||| (imm5 <<< 16) ||| (rField v28 <<< 5) ||| rField x0) ++
      Encoding.word (encFmovDFromX v28 x0) ++ storeSimdFrom plan v28 dst
    | .v128Extract32 =>
      let imm5 : UInt32 := (((imm32 &&& 3) <<< 1) ||| 1) <<< 2 -- 4, 12, 20, 28 -> bits[20:16]
      loadSimdInto plan s1 v28 ++
      Encoding.word ((0x0E003C00 : UInt32) ||| (imm5 <<< 16) ||| (rField v28 <<< 5) ||| rField x0) ++ -- UMOV W0, V28.S[lane]
      storeFromIntoVReg plan x0 dst
    | .f32x4ExtractLane =>
      let imm5 : UInt32 := (((imm32 &&& 3) <<< 1) ||| 1) <<< 2
      loadSimdInto plan s1 v28 ++
      Encoding.word ((0x0E003C00 : UInt32) ||| (imm5 <<< 16) ||| (rField v28 <<< 5) ||| rField x0) ++
      Encoding.word (encFmovSFromW v28 x0) ++ storeSimdFrom plan v28 dst
    | .v128Extract8U =>
      let imm5 : UInt32 := ((imm32 &&& 15) <<< 1) ||| 1
      loadSimdInto plan s1 v28 ++
      Encoding.word ((0x0E003C00 : UInt32) ||| (imm5 <<< 16) ||| (rField v28 <<< 5) ||| rField x0) ++ -- UMOV W0, V28.B[lane]
      storeFromIntoVReg plan x0 dst
    | .v128Replace64 =>
      let imm5 : UInt32 := if (imm32 &&& 1) == 0 then 0x08 else 0x18
      loadSimdInto plan s1 v28 ++ loadVRegInto plan s2 x13 ++
      Encoding.word ((0x4E001C00 : UInt32) ||| (imm5 <<< 16) ||| (rField x13 <<< 5) ||| rField v28) ++
      storeSimdFrom plan v28 dst
    | .f64x2ReplaceLane =>
      let imm5 : UInt32 := if (imm32 &&& 1) == 0 then 0x08 else 0x18
      loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++
      Encoding.word (encFmovXFromD x13 v29) ++
      Encoding.word ((0x4E001C00 : UInt32) ||| (imm5 <<< 16) ||| (rField x13 <<< 5) ||| rField v28) ++
      storeSimdFrom plan v28 dst
    | .v128Replace32 =>
      let imm5 : UInt32 := (((imm32 &&& 3) <<< 1) ||| 1) <<< 2
      loadSimdInto plan s1 v28 ++ loadVRegInto plan s2 x13 ++
      Encoding.word ((0x4E001C00 : UInt32) ||| (imm5 <<< 16) ||| (rField x13 <<< 5) ||| rField v28) ++
      storeSimdFrom plan v28 dst
    | .f32x4ReplaceLane =>
      let imm5 : UInt32 := (((imm32 &&& 3) <<< 1) ||| 1) <<< 2
      loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++
      Encoding.word (encFmovWFromS x13 v29) ++
      Encoding.word ((0x4E001C00 : UInt32) ||| (imm5 <<< 16) ||| (rField x13 <<< 5) ||| rField v28) ++
      storeSimdFrom plan v28 dst
    | .v128And    => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4E201C00 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .v128Or     => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4EA01C00 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .v128Xor    => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x6E201C00 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .v128AndNot => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4E601C00 v28 v28 v29 ++ storeSimdFrom plan v28 dst -- BIC V28.16B, V28.16B, V29.16B
    | .v128Not    => loadSimdInto plan s1 v28 ++ Encoding.word ((0x6E205800 : UInt32) ||| (rField v28 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .v128Bitselect =>
      loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ loadSimdInto plan s3 v30 ++
      neon3 0x6E601C00 v30 v28 v29 ++ storeSimdFrom plan v30 dst -- BSL V30.16B, V28.16B, V29.16B
    | .v128AnyTrue =>
      loadSimdInto plan s1 v28 ++
      Encoding.word ((0x4E083C00 : UInt32) ||| (rField v28 <<< 5) ||| rField x13) ++
      Encoding.word ((0x4E183C00 : UInt32) ||| (rField v28 <<< 5) ||| rField x14) ++
      Encoding.word (encOrrReg true x13 x13 x14) ++
      Encoding.word (encCmpReg true x13 xsp) ++ encCset64 x0 .ne ++ storeFromIntoVReg plan x0 dst
    | .i8x16Add     => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4E208400 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .i8x16Sub     => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x6E208400 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .i8x16Eq      => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x6E208C00 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .i8x16Swizzle => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4E000000 v28 v28 v29 ++ storeSimdFrom plan v28 dst -- TBL V28.16B, {V28.16B}, V29.16B!
    | .i8x16Splat   => loadVRegInto plan s1 x13 ++ Encoding.word ((0x4E010C00 : UInt32) ||| (rField x13 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .i8x16Bitmask =>
      -- Standard 6-insn ARM64 NEON `i8x16.bitmask` (`USHR V28.16B, V28.16B, #7`; weight `[1,2,4,8,16,32,64,128]` * `USHL`; `ADDV B28` lo & hi)!
      loadSimdInto plan s1 v28 ++
      Encoding.word ((0x6F090400 : UInt32) ||| (rField v28 <<< 5) ||| rField v28) ++ -- USHR V28.16B, V28.16B, #7 (0/1 in each byte!)
      encMovImm64 x13 0x0706050403020100 ++
      Encoding.word ((0x4E080C00 : UInt32) ||| (rField x13 <<< 5) ||| rField v29) ++ -- DUP V29.2D, X13
      neon3 0x6E204400 v28 v28 v29 ++                                         -- USHL V28.16B, V28.16B, V29.16B
      Encoding.word ((0x0E31B800 : UInt32) ||| (rField v28 <<< 5) ||| rField v30) ++ -- ADDV B30, V28.8B (low 8 bits!)
      Encoding.word ((0x4E183C00 : UInt32) ||| (rField v28 <<< 5) ||| rField x14) ++ -- UMOV X14, V28.D[1]
      Encoding.word (encFmovDFromX v28 x14) ++
      Encoding.word ((0x0E31B800 : UInt32) ||| (rField v28 <<< 5) ||| rField v31) ++ -- ADDV B31, V28.8B (high 8 bits!)
      Encoding.word ((0x0E013C00 : UInt32) ||| (rField v30 <<< 5) ||| rField x13) ++ -- UMOV W13, V30.B[0]
      Encoding.word ((0x0E013C00 : UInt32) ||| (rField v31 <<< 5) ||| rField x14) ++ -- UMOV W14, V31.B[0]
      encMovImm64 x15 8 ++ Encoding.word (encShiftVar true 0x2000 x14 x14 x15) ++
      Encoding.word (encOrrReg true x0 x13 x14) ++ storeFromIntoVReg plan x0 dst
    | .i16x8Add   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4E608400 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .i16x8Sub   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x6E608400 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .i16x8Mul   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4E609C00 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .i16x8Splat => loadVRegInto plan s1 x13 ++ Encoding.word ((0x4E020C00 : UInt32) ||| (rField x13 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .i32x4Add   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4EA08400 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .i32x4Sub   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x6EA08400 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .i32x4Mul   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4EA09C00 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .i32x4Eq    => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x6EA08C00 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .i32x4Shl =>
      loadSimdInto plan s1 v28 ++ loadVRegInto plan s2 x13 ++ encMovImm64 x14 31 ++
      Encoding.word (encAndReg true x13 x13 x14) ++
      Encoding.word ((0x4E040C00 : UInt32) ||| (rField x13 <<< 5) ||| rField v29) ++ -- DUP V29.4S, W13
      neon3 0x6EA04400 v28 v28 v29 ++ storeSimdFrom plan v28 dst               -- USHL V28.4S, V28.4S, V29.4S
    | .i32x4ShrU =>
      loadSimdInto plan s1 v28 ++ loadVRegInto plan s2 x13 ++ encMovImm64 x14 31 ++
      Encoding.word (encAndReg true x13 x13 x14) ++ Encoding.word (encSubReg false x13 xsp x13) ++ -- NEG W13 (`USHL` with negative shift = right shift!)
      Encoding.word ((0x4E040C00 : UInt32) ||| (rField x13 <<< 5) ||| rField v29) ++
      neon3 0x6EA04400 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .i32x4ShrS =>
      loadSimdInto plan s1 v28 ++ loadVRegInto plan s2 x13 ++ encMovImm64 x14 31 ++
      Encoding.word (encAndReg true x13 x13 x14) ++ Encoding.word (encSubReg false x13 xsp x13) ++
      Encoding.word ((0x4E040C00 : UInt32) ||| (rField x13 <<< 5) ||| rField v29) ++
      neon3 0x4EA04400 v28 v28 v29 ++ storeSimdFrom plan v28 dst               -- SSHL V28.4S, V28.4S, V29.4S
    | .i32x4Splat => loadVRegInto plan s1 x13 ++ Encoding.word ((0x4E040C00 : UInt32) ||| (rField x13 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .f32x4Splat => loadSimdInto plan s1 v28 ++ Encoding.word ((0x4E040400 : UInt32) ||| (rField v28 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst -- DUP V28.4S, V28.S[0]
    | .i64x2Add   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4EE08400 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .i64x2Sub   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x6EE08400 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .i64x2Mul =>
      loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++
      Encoding.word ((0x4E083C00 : UInt32) ||| (rField v28 <<< 5) ||| rField x13) ++
      Encoding.word ((0x4E083C00 : UInt32) ||| (rField v29 <<< 5) ||| rField x14) ++
      Encoding.word (encMulReg true x13 x13 x14) ++
      Encoding.word ((0x4E183C00 : UInt32) ||| (rField v28 <<< 5) ||| rField x14) ++
      Encoding.word ((0x4E183C00 : UInt32) ||| (rField v29 <<< 5) ||| rField x15) ++
      Encoding.word (encMulReg true x14 x14 x15) ++
      Encoding.word ((0x4E081C00 : UInt32) ||| (rField x13 <<< 5) ||| rField v28) ++
      Encoding.word ((0x4E181C00 : UInt32) ||| (rField x14 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .i64x2Shl =>
      loadSimdInto plan s1 v28 ++ loadVRegInto plan s2 x13 ++ encMovImm64 x14 63 ++
      Encoding.word (encAndReg true x13 x13 x14) ++
      Encoding.word ((0x4E080C00 : UInt32) ||| (rField x13 <<< 5) ||| rField v29) ++
      neon3 0x6EE04400 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .i64x2ShrU =>
      loadSimdInto plan s1 v28 ++ loadVRegInto plan s2 x13 ++ encMovImm64 x14 63 ++
      Encoding.word (encAndReg true x13 x13 x14) ++ Encoding.word (encSubReg true x13 xsp x13) ++
      Encoding.word ((0x4E080C00 : UInt32) ||| (rField x13 <<< 5) ||| rField v29) ++
      neon3 0x6EE04400 v28 v28 v29 ++ storeSimdFrom plan v28 dst
    | .i64x2Splat => loadVRegInto plan s1 x13 ++ Encoding.word ((0x4E080C00 : UInt32) ||| (rField x13 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .f64x2Splat => loadSimdInto plan s1 v28 ++ Encoding.word ((0x4E080400 : UInt32) ||| (rField v28 <<< 5) ||| rField v28) ++ storeSimdFrom plan v28 dst
    | .f32x4Add   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4E20D400 v28 v28 v29 ++ emitCanonNanArm64 false ++ storeSimdFrom plan v28 dst
    | .f32x4Sub   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4EA0D400 v28 v28 v29 ++ emitCanonNanArm64 false ++ storeSimdFrom plan v28 dst
    | .f32x4Mul   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x6E20DC00 v28 v28 v29 ++ emitCanonNanArm64 false ++ storeSimdFrom plan v28 dst
    | .f32x4Div   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x6E20FC00 v28 v28 v29 ++ emitCanonNanArm64 false ++ storeSimdFrom plan v28 dst
    | .f32x4Min   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4EA0F400 v28 v28 v29 ++ emitCanonNanArm64 false ++ storeSimdFrom plan v28 dst
    | .f32x4Max   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4E20F400 v28 v28 v29 ++ emitCanonNanArm64 false ++ storeSimdFrom plan v28 dst
    | .f64x2Add   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4E60D400 v28 v28 v29 ++ emitCanonNanArm64 true ++ storeSimdFrom plan v28 dst
    | .f64x2Sub   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4EE0D400 v28 v28 v29 ++ emitCanonNanArm64 true ++ storeSimdFrom plan v28 dst
    | .f64x2Mul   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x6E60DC00 v28 v28 v29 ++ emitCanonNanArm64 true ++ storeSimdFrom plan v28 dst
    | .f64x2Div   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x6E60FC00 v28 v28 v29 ++ emitCanonNanArm64 true ++ storeSimdFrom plan v28 dst
    | .f64x2Min   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4EE0F400 v28 v28 v29 ++ emitCanonNanArm64 true ++ storeSimdFrom plan v28 dst
    | .f64x2Max   => loadSimdInto plan s1 v28 ++ loadSimdInto plan s2 v29 ++ neon3 0x4E60F400 v28 v28 v29 ++ emitCanonNanArm64 true ++ storeSimdFrom plan v28 dst

/-- X13 = (idx + zeroExtend(disp)) & view.mask, X15 = view.base.
    ADD reads the allocated source directly, including for the large
    displacement case where X14 holds the materialized constant. -/
def emitSliceAddress (plan : AllocPlan) (vid : UInt16) (idx : VReg) (disp : UInt32) :
    Encoding :=
  let vOff := 32 * vid.toNat
  let (pre, src) := gprInput plan idx x13
  let sum :=
    if disp == 0 then encMov64 x13 src
    else if disp < 4096 then Encoding.word (encAddSubImm true false x13 src disp)
    else encMovImm64 x14 disp.toUInt64 ++ Encoding.word (encAddReg true x13 src x14)
  pre ++ sum ++ Encoding.word (encLdr64UOff x14 x19 (vOff + 8)) ++
  Encoding.word (encAndReg true x13 x13 x14) ++ Encoding.word (encLdr64UOff x15 x19 vOff)

def atomicAddress (p : AllocPlan) (v i : UInt16) (d : UInt32) : Encoding :=
  emitSliceAddress p v i d ++ encMovImm64 x14 0xfffffffffffffff8 ++
    Encoding.word (encAndReg true x13 x13 x14) ++ Encoding.word (encAddReg true x13 x15 x13)

-- x13 address, x0 old, x14 operand, x15 expected/new. IP1 (x17) is free
-- between calls (x16 = heapBase in heap mode, x18 reserved on Darwin)
-- and must be distinct from both data and address.
def exclusiveLoad (o : MemOrder) : UInt32 :=
  match o with
  | .acquire | .acqRel | .seqCst => 0xc85ffda0
  | _ => 0xc85f7da0

def exclusiveStore (o : MemOrder) (rt : AReg) : UInt32 :=
  let base : UInt32 := match o with
    | .release | .acqRel | .seqCst => 0xc811fda0
    | _ => 0xc8117da0
  base ||| rField rt

def rmwWord : AtomicRmwOp → UInt32
  | .add64 => encAddReg true x15 x0 x14
  | .sub64 => encSubReg true x15 x0 x14
  | .or64 => encOrrReg true x15 x0 x14
  | .and64 => encAndReg true x15 x0 x14
  | .xor64 => encEorReg true x15 x0 x14
  | .xchg64 => encOrrReg true x15 xsp x14

private def emitCall? (heap : Bool) (live : TreeScan.RegRows) (fn : SinterFunc) (plan : AllocPlan)
    (funcOffs : Array Nat) (curOff : Nat) (retTy : ValTy) (dst tokOut calleeId aOff : UInt16)
    (aCnt : UInt8) : Option Encoding :=
    let actuals := (fn.getArgs aOff aCnt).getD []
    let (saveCaller, restoreCaller) := emitCallerSavesForCall live plan tokOut
    let (saveSimd, restoreSimd) := emitCallerSimdSavesForCall live plan tokOut
    let size := stackSize actuals.length
    let push := if size == 0 then Encoding.nil else emitSubSp size ++ outgoing plan actuals 0
    let pop := if size == 0 then Encoding.nil else emitAddSp size
    let prep := saveCaller ++ saveSimd ++ push ++ emitCallRegs plan actuals heap
    let call := match funcOffs[calleeId.toNat]? with
      | some dest => Encoding.word (encBl ((dest : Int) - (curOff + prep.length : Nat)))
      | none => Encoding.fix (.func calleeId.toNat) (.imm26 (encBl 0))
    let isSimdRet := retTy == .f32 || retTy == .f64 || retTy == .v128
    let retSave := if isSimdRet && !restoreSimd.isEmpty then encMovSimd16B v28 0 else Encoding.nil
    let storeRet :=
      if isSimdRet then
        storeSimdFrom plan (if restoreSimd.isEmpty then 0 else v28) dst
      else
        storeFromIntoVReg plan x0 dst
    some (prep ++ call ++ pop ++ retSave ++ restoreSimd ++ restoreCaller ++ storeRet)

/-- Emit 4-byte-aligned ARM64 machine words for a non-terminator `SinterSlot` (`0` bytes for `observePt`!).
    Returns `none` on unsupported `aluImm` opcodes, unknown `fpSimd` opcodes,
    unlowered `shape*` ops, or terminators — zero silent wrong-code or empty-byte wildcards. -/
def emitBodySlotWith? (live : TreeScan.RegRows) (fn : SinterFunc) (plan : AllocPlan) (funcOffs : Array Nat) (curOff : Nat)
    (s : SinterSlot) : Option Encoding :=
  match s with
  | .const64 _ dst imm =>
    some <|
    match plan.locOf dst with
    | .physGpr p  => encMovImm64 (physGprOf p) imm
    | .spill sl   => encMovImm64 x0 imm ++ Encoding.word (encStr64UOff x0 x29 (spillByteOff sl))
    | .physSimd p => encMovImm64 x0 imm ++ Encoding.word (encFmovDFromX (physSimdOf p) x0)
    | .spill128 sl => encMovImm64 x0 imm ++ Encoding.word (encFmovDFromX v31 x0) ++ Encoding.word (encStr128UOff v31 x29 (spill128ByteOff plan.numSpills sl))
    | .erased     => Encoding.nil
  | .mov ty dst src =>
    some <|
    if ty == .f32 || ty == .f64 || ty == .v128 then
      copySimd plan plan src dst
    else
      copyGpr plan plan src dst
  | .alu op dst s1 s2 =>
    let loadIn := loadVRegInto plan s1 x13 ++ loadVRegInto plan s2 x14
    let body : Encoding :=
      match op with
      | .add64  => Encoding.word (encAddReg true  x0 x13 x14)
      | .sub64  => Encoding.word (encSubReg true  x0 x13 x14)
      | .and64  => Encoding.word (encAndReg true  x0 x13 x14)
      | .or64   => Encoding.word (encOrrReg true  x0 x13 x14)
      | .xor64  => Encoding.word (encEorReg true  x0 x13 x14)
      | .mul64  => Encoding.word (encMulReg true  x0 x13 x14)
      | .shl64  => Encoding.word (encShiftVar true 0x2000 x0 x13 x14)
      | .lshr64 => Encoding.word (encShiftVar true 0x2400 x0 x13 x14)
      | .ashr64 => Encoding.word (encShiftVar true 0x2800 x0 x13 x14)
      | .add32  => Encoding.word (encAddReg false x0 x13 x14)
      | .sub32  => Encoding.word (encSubReg false x0 x13 x14)
      | .and32  => Encoding.word (encAndReg false x0 x13 x14)
      | .or32   => Encoding.word (encOrrReg false x0 x13 x14)
      | .xor32  => Encoding.word (encEorReg false x0 x13 x14)
      | .mul32  => Encoding.word (encMulReg false x0 x13 x14)
      | .shl32  => Encoding.word (encShiftVar false 0x2000 x0 x13 x14)
      | .lshr32 => Encoding.word (encShiftVar false 0x2400 x0 x13 x14)
      | .ashr32 => Encoding.word (encShiftVar false 0x2800 x0 x13 x14)
      | .udiv64 => Encoding.word (encDivReg true  false x0 x13 x14)
      | .urem64 => Encoding.word (encDivReg true  false x15 x13 x14) ++ Encoding.word (encMsubReg true x0 x15 x14 x13)
      | .sdiv64 => Encoding.word (encDivReg true  true  x0 x13 x14)
      | .srem64 => Encoding.word (encDivReg true  true  x15 x13 x14) ++ Encoding.word (encMsubReg true x0 x15 x14 x13)
      | .udiv32 => Encoding.word (encDivReg false false x0 x13 x14)
      | .urem32 => Encoding.word (encDivReg false false x15 x13 x14) ++ Encoding.word (encMsubReg false x0 x15 x14 x13)
      | .sdiv32 => Encoding.word (encDivReg false true  x0 x13 x14)
      | .srem32 => Encoding.word (encDivReg false true  x15 x13 x14) ++ Encoding.word (encMsubReg false x0 x15 x14 x13)
      | .clz64    => Encoding.word ((0xDAC01000 : UInt32) ||| (rField x13 <<< 5) ||| rField x0) -- CLZ X0, X13
      | .blsr64   => Encoding.word (encAddSubImm true true x0 x13 1) ++ Encoding.word (encAndReg true x0 x13 x0)
      | .ctz64    => Encoding.word ((0xDAC00000 : UInt32) ||| (rField x13 <<< 5) ||| rField x0) ++ -- RBIT X0, X13; CLZ X0, X0
                     Encoding.word ((0xDAC01000 : UInt32) ||| (rField x0 <<< 5) ||| rField x0)
      | .popcnt64 =>
        Encoding.word (encFmovDFromX v28 x13) ++
        Encoding.word ((0x0E205800 : UInt32) ||| (rField v28 <<< 5) ||| rField v28) ++ -- CNT.8B V28, V28
        Encoding.word ((0x0E31B800 : UInt32) ||| (rField v28 <<< 5) ||| rField v28) ++ -- ADDV.8B B28, V28
        Encoding.word ((0x0E013C00 : UInt32) ||| (rField v28 <<< 5) ||| rField x0)     -- UMOV.B W0, V28[0]
      | .clz32    => Encoding.word ((0x5AC01000 : UInt32) ||| (rField x13 <<< 5) ||| rField x0)
      | .ctz32    => Encoding.word ((0x5AC00000 : UInt32) ||| (rField x13 <<< 5) ||| rField x0) ++
                     Encoding.word ((0x5AC01000 : UInt32) ||| (rField x0 <<< 5) ||| rField x0)
      | .popcnt32 =>
        Encoding.word (encFmovSFromW v28 x13) ++
        Encoding.word ((0x0E205800 : UInt32) ||| (rField v28 <<< 5) ||| rField v28) ++ -- CNT.8B V28, V28 (high 32 bits 0 from FMOV S28, W13!)
        Encoding.word ((0x0E31B800 : UInt32) ||| (rField v28 <<< 5) ||| rField v28) ++ -- ADDV.8B B28, V28
        Encoding.word ((0x0E013C00 : UInt32) ||| (rField v28 <<< 5) ||| rField x0)
      | .bswap64  => Encoding.word ((0xDAC00C00 : UInt32) ||| (rField x13 <<< 5) ||| rField x0) -- REV X0, X13
      | .bswap32  => Encoding.word ((0x5AC00800 : UInt32) ||| (rField x13 <<< 5) ||| rField x0) -- REV W0, W13
      | .bswap16  => Encoding.word ((0x5AC00400 : UInt32) ||| (rField x13 <<< 5) ||| rField x0) ++
                     Encoding.word ((0x53003C00 : UInt32) ||| (rField x0 <<< 5) ||| rField x0)  -- REV16 W0, W13; UXTH W0, W0
      | .zext8    => Encoding.word ((0x53001C00 : UInt32) ||| (rField x13 <<< 5) ||| rField x0) -- UXTB W0, W13
      | .zext16   => Encoding.word ((0x53003C00 : UInt32) ||| (rField x13 <<< 5) ||| rField x0) -- UXTH W0, W13
      | .zext32   => Encoding.word (encOrrReg false x0 xsp x13)                      -- MOV W0, W13
      | .sext8    => Encoding.word ((0x93401C00 : UInt32) ||| (rField x13 <<< 5) ||| rField x0) -- SXTB X0, W13
      | .sext16   => Encoding.word ((0x93403C00 : UInt32) ||| (rField x13 <<< 5) ||| rField x0) -- SXTH X0, W13
      | .sext32   => Encoding.word ((0x93407C00 : UInt32) ||| (rField x13 <<< 5) ||| rField x0) -- SXTW X0, W13
    some (loadIn ++ body ++ storeFromIntoVReg plan x0 dst)
  | .aluImm op dst s1 imm32 =>
    if !aluOpSupportsImm op then none else
    let imm64 := UInt64.ofBitVec ((Int32.ofBitVec imm32.toBitVec).toBitVec.signExtend 64)
    let loadIn := loadVRegInto plan s1 x13 ++ encMovImm64 x14 imm64
    let body? : Option Encoding :=
      match op with
      | .add64  => some (Encoding.word (encAddReg true  x0 x13 x14))
      | .sub64  => some (Encoding.word (encSubReg true  x0 x13 x14))
      | .and64  => some (Encoding.word (encAndReg true  x0 x13 x14))
      | .or64   => some (Encoding.word (encOrrReg true  x0 x13 x14))
      | .xor64  => some (Encoding.word (encEorReg true  x0 x13 x14))
      | .mul64  => some (Encoding.word (encMulReg true  x0 x13 x14))
      | .shl64  => some (Encoding.word (encShiftVar true 0x2000 x0 x13 x14))
      | .lshr64 => some (Encoding.word (encShiftVar true 0x2400 x0 x13 x14))
      | .ashr64 => some (Encoding.word (encShiftVar true 0x2800 x0 x13 x14))
      | .add32  => some (Encoding.word (encAddReg false x0 x13 x14))
      | .sub32  => some (Encoding.word (encSubReg false x0 x13 x14))
      | .and32  => some (Encoding.word (encAndReg false x0 x13 x14))
      | .or32   => some (Encoding.word (encOrrReg false x0 x13 x14))
      | .xor32  => some (Encoding.word (encEorReg false x0 x13 x14))
      | .mul32  => some (Encoding.word (encMulReg false x0 x13 x14))
      | .shl32  => some (Encoding.word (encShiftVar false 0x2000 x0 x13 x14))
      | .lshr32 => some (Encoding.word (encShiftVar false 0x2400 x0 x13 x14))
      | .ashr32 => some (Encoding.word (encShiftVar false 0x2800 x0 x13 x14))
      | .udiv64 | .urem64 | .sdiv64 | .srem64
      | .udiv32 | .urem32 | .sdiv32 | .srem32
      | .blsr64 | .clz64 | .ctz64 | .popcnt64 | .clz32 | .ctz32 | .popcnt32
      | .bswap64 | .bswap32 | .bswap16
      | .zext8 | .zext16 | .zext32 | .sext8 | .sext16 | .sext32 => none
    body?.map fun body => loadIn ++ body ++ storeFromIntoVReg plan x0 dst
  | .wide op dLo dHi s1 s2 s3 =>
    let loadAB := loadVRegInto plan s1 x13 ++ loadVRegInto plan s2 x14
    let loadC  := if s3 == noReg then encMovImm64 x15 0 else loadVRegInto plan s3 x15
    let body : Encoding :=
      match op with
      | .addCarry64 =>
        encMovImm64 x0 1 ++
        Encoding.word (encAndReg true x15 x15 x0) ++
        Encoding.word (encCmpReg true x15 x0) ++
        Encoding.word ((0xBA000000 : UInt32) ||| (rField x14 <<< 16) ||| (rField x13 <<< 5) ||| rField x0) ++ -- ADCS X0, X13, X14
        encCset64 x15 .uge
      | .subBorrow64 =>
        encMovImm64 x0 1 ++
        Encoding.word (encAndReg true x15 x15 x0) ++
        encMovImm64 x0 0 ++
        Encoding.word (encCmpReg true x0 x15) ++
        Encoding.word ((0xFA000000 : UInt32) ||| (rField x14 <<< 16) ||| (rField x13 <<< 5) ||| rField x0) ++ -- SBCS X0, X13, X14
        encCset64 x15 .ult
      | .udiv128 =>
        -- AArch64 UDIV has no double-width dividend. Keep X15:X13
        -- in registers, with IP1 counting down. On shift overflow the
        -- carry already says to subtract, so skip the low comparison.
        Encoding.word (encCmpReg true x15 x14) ++
        Encoding.word 0x54000063 ++ -- b.lo +12
        Encoding.word 0x92800000 ++ -- movn x0, #0
        Encoding.word (encB 48) ++
        encMovImm64 17 64 ++
        Encoding.word (encAddReg true x13 x13 x13 ||| 0x20000000) ++
        Encoding.word 0xBA0F01EF ++ -- adcs x15, x15, x15
        Encoding.word 0x54000042 ++ -- b.cs +8
        Encoding.word (encCmpReg true x15 x14) ++
        Encoding.word (encSubReg true x0 x15 x14) ++
        Encoding.word (encCsel64 x15 x0 x15 2) ++
        Encoding.word 0x9A1F01AD ++ -- adc x13, x13, xzr
        Encoding.word (encAddSubImm true true 17 17 1) ++
        Encoding.word (encCbz64 17 (-32) ||| 0x01000000) ++
        encMov64 x0 x13
      | .umulWide64 =>
        Encoding.word (encMulReg true x0 x13 x14) ++
        Encoding.word ((0x9BC07C00 : UInt32) ||| (rField x14 <<< 16) ||| (rField x13 <<< 5) ||| rField x15) -- UMULH X13, X14
      | .smulWide64 =>
        Encoding.word (encMulReg true x0 x13 x14) ++
        Encoding.word ((0x9B407C00 : UInt32) ||| (rField x14 <<< 16) ||| (rField x13 <<< 5) ||| rField x15) -- SMULH X13, X14
    some (loadAB ++ loadC ++ body ++ storeFromIntoVReg plan x0 dLo ++ storeFromIntoVReg plan x15 dHi)
  | .cmp cc is32 dst s1 s2 =>
    let (lhs, rn) := gprInput plan s1 x13
    let (rhs, rm) := gprInput plan s2 x14
    let (rd, wb) := gprOutput plan dst
    some (lhs ++ rhs ++ Encoding.word (encCmpReg (!is32) rn rm) ++ encCset64 rd cc ++ wb)
  | .select ty dst cond vt vf =>
    some <|
    if ty == .f32 || ty == .f64 then
      loadSimdInto plan vf v28 ++ loadSimdInto plan vt v29 ++ loadVRegInto plan cond x15 ++
      Encoding.word (encCmpReg true x15 xsp) ++
      Encoding.word (encFcsel (ty == .f64) v28 v29 v28 1) ++ storeSimdFrom plan v28 dst
    else if ty == .v128 then
      loadSimdInto plan vf v28 ++
      loadSimdInto plan vt v29 ++
      loadVRegInto plan cond x15 ++
      Encoding.word (encCbz64 x15 8) ++
      encMovSimd16B v28 v29 ++
      storeSimdFrom plan v28 dst
    else
      let (yes, rn) := gprInput plan vt x13
      let (no, rm) := gprInput plan vf x14
      let (test, rc) := gprInput plan cond x15
      let (rd, wb) := gprOutput plan dst
      yes ++ no ++ test ++ Encoding.word (encCmpReg true rc xsp) ++
      Encoding.word (encCsel64 rd rn rm 0x1) ++ wb
  | .sliceLoad w zext dst vid idx _ disp =>
    if vid >= 1024 then none else
    some <|
    let addr := emitSliceAddress plan vid idx disp ++ Encoding.word (encAddReg true x15 x15 x13)
    if w == .w128 then
      addr ++ sliceTransfer w false zext v28 x15 ++ storeSimdFrom plan v28 dst
    else
      let (rd, wb) := gprOutput plan dst
      addr ++ sliceTransfer w false zext rd x15 ++ wb
  | .sliceStore w _ vid idx valReg _ disp =>
    if vid >= 1024 then none else
    some <|
    let pre := emitSliceAddress plan vid idx disp
    let add := Encoding.word (encAddReg true x15 x15 x13)
    if w == .w128 then
      -- Finish the address before loadSimdInto can reuse X13.
      pre ++ add ++ loadSimdInto plan valReg v28 ++ sliceTransfer w true false v28 x15
    else
      let (valBytes, rt) := gprInput plan valReg x0
      pre ++ valBytes ++ add ++ sliceTransfer w true false rt x15
  | .atomicLoad64 dst _ o vid i _ d =>
    if vid >= 1024 then none else
    some (atomicAddress plan vid i d ++
      Encoding.word (if o == .relaxed then encLdr64UOff x0 x13 0 else 0xc8dffda0) ++
      storeFromIntoVReg plan x0 dst)
  | .atomicStore64 _ o vid i x _ d =>
    if vid >= 1024 then none else
    some (atomicAddress plan vid i d ++ loadVRegInto plan x x0 ++
      Encoding.word (if o == .relaxed then encStr64UOff x0 x13 0 else 0xc89ffda0))
  | .atomicCas64 dst _ o vid i x y _ d =>
    if vid >= 1024 then none else
    some (atomicAddress plan vid i d ++ loadVRegInto plan x x15 ++ loadVRegInto plan y x14 ++
      Encoding.word (exclusiveLoad o) ++ Encoding.word (encCmpReg true x0 x15) ++
      Encoding.word 0x54000061 ++ -- b.ne +12, clear reservation on mismatch
      Encoding.word (exclusiveStore o x14) ++ Encoding.word 0x35ffff91 ++ -- cbnz w17, -16
      Encoding.word 0xd5033f5f ++ storeFromIntoVReg plan x0 dst)
  | .atomicRmw64 op dst _ o vid i x _ d =>
    if vid >= 1024 then none else
    some (atomicAddress plan vid i d ++ loadVRegInto plan x x14 ++
      Encoding.word (exclusiveLoad o) ++ Encoding.word (rmwWord op) ++
      Encoding.word (exclusiveStore o x15) ++ Encoding.word 0x35ffffb1 ++ -- cbnz w17, -12
      storeFromIntoVReg plan x0 dst)
  | .atomicFence .. => some (Encoding.word 0xd5033bbf)
  | .atomicOr64 _ vid val _ =>
    if vid >= 1024 then none else
    some (loadVRegInto plan val x14 ++ Encoding.word (encLdr64UOff x13 x19 (32 * vid.toNat)) ++
      Encoding.word 0xC85FFDAF ++                 -- retry: ldaxr x15, [x13]
      Encoding.word (encOrrReg true x15 x15 x14) ++
      Encoding.word 0xC800FDAF ++                 -- stlxr w0, x15, [x13]
      Encoding.word 0x35FFFFA0)                   -- cbnz w0, retry
  | .viewLen dst vid _ =>
    if vid >= 1024 then none else
    let vOff := 32 * vid.toNat
    some (Encoding.word (encLdr64UOff x0 x19 (vOff + 16)) ++ storeFromIntoVReg plan x0 dst)
  | .observePt _ _ =>
    some Encoding.nil
  | .call retTy dst tokOut calleeId aOff aCnt _ =>
    emitCall? false live fn plan funcOffs curOff retTy dst tokOut calleeId aOff aCnt
  | .fpSimd opCode dst s1 s2 s3 imm32 =>
    if (Sinter.Isa.FloatSimd.FpSimdOp.ofCode? opCode).isNone then none
    else some (emitFpSimdArm64 plan opCode dst s1 s2 s3 imm32)
  | .shapeGuard .. | .shapeLoad .. | .shapeStore ..
  | .br .. | .brCond .. | .brTable .. | .tailCall .. | .ret .. | .trap .. => none

def emitBodySlot? (fn : SinterFunc) (plan : AllocPlan) (funcOffs : Array Nat) (curOff : Nat)
    (s : SinterSlot) : Option Encoding :=
  emitBodySlotWith? (callLiveTable fn) fn plan funcOffs curOff s

def emitBodySlot (fn : SinterFunc) (plan : AllocPlan) (funcOffs : Array Nat) (curOff : Nat)
    (s : SinterSlot) : Encoding :=
  (emitBodySlot? fn plan funcOffs curOff s).getD Encoding.nil

/-- Use a local inverted branch and B for functions large enough to
    exceed the imm19 range. All short displacements are checked again. -/
def emitTermSlot? (fn : SinterFunc) (plan : AllocPlan) (funcOffs blkOffs : Array Nat) (curOff : Nat)
    (s : SinterSlot) (bi : Nat := 0) (info : BranchInfo := {}) (heap := false)
    (teardown := emitFrameTeardown fn plan heap) (emitFor : Option Nat := none)
    (table := usesTable fn) (calls := hasCalls fn) :
    Option Encoding :=
  let fi := emitFor.getD 0
  let jump := fun (t : UInt16) (pc : Int) =>
    match blkOffs[t.toNat]? with
    | some dest => Encoding.word (encB ((dest : Int) - pc))
    | none => Encoding.fix (.block fi t.toNat) (.imm26 (encB 0))
  match s with
  | .brTable r off n d _ => do
    -- B.LO skips the far default branch. ADR resolves to the first table
    -- word. LDRSW sign extends the selected displacement before ADD/BR.
    let cmp := if n < 4096 then Encoding.word ((0xF10001BF : UInt32) ||| (n.toUInt32 <<< 10))
      else encMovImm64 x14 n.toUInt64 ++ Encoding.word (encCmpReg true x13 x14)
    let pre := loadVRegInto plan r x13 ++ cmp ++ Encoding.word 0x54000043
    let pc := curOff + pre.length
    let miss ← match emitFor with
      | some f => some (Encoding.fix (.block f d.toNat) (.imm26 (encB 0)))
      | none => do
        let delta := ((← blkOffs[d.toNat]?) : Int) - pc
        guard (-134217728 ≤ delta && delta < 134217728 && delta % 4 == 0)
        pure (Encoding.word (encB delta))
    let dispatch := Encoding.word 0x1000008E ++ Encoding.word 0xB8AD79CD ++
      Encoding.word (encAddReg true x13 x14 x13) ++ Encoding.word 0xD61F01A0
    let words ← Encoding.table fn blkOffs (pc + 4 + dispatch.length) off n emitFor
    return pre ++ miss ++ dispatch ++ words
  | .br tgt aOff aCnt _ =>
    let actuals := (fn.getArgs aOff aCnt).getD []
    let formals := if h : tgt.toNat < fn.blocks.size then
      (fn.getArgs fn.blocks[tgt.toNat].paramsOff fn.blocks[tgt.toNat].paramsCnt).getD [] else []
    let moves := emitParallelMoves plan plan actuals formals
    let tgt := info.redirect tgt
    if info.falls bi tgt then some moves else
    let pc : Int := (curOff + moves.length : Nat)
    some (moves ++ jump tgt pc)
  | .brCond c t toff tn f foff fnn _ =>
    let moves := fun (t o : UInt16) (n : UInt8) =>
      let formals := if h : t.toNat < fn.blocks.size then
        (fn.getArgs fn.blocks[t.toNat].paramsOff fn.blocks[t.toNat].paramsCnt).getD [] else []
      emitParallelMoves plan plan ((fn.getArgs o n).getD []) formals
    let tm := moves t toff tn
    let fm := moves f foff fnn
    let t := info.redirect t
    let f := info.redirect f
    let (head, test) := match info.atReg c with
      | .zeroBranch input small equal =>
        let (pre,r) := gprInput plan input x13
        (pre, fun (inv : Bool) (d : Int) =>
          (encCbz64 r d ^^^ (if small then 0x80000000 else 0)) |||
            (if inv == equal then 0x01000000 else 0))
      | .flags cc _ => (Encoding.nil, fun (inv : Bool) (d : Int) =>
        let cond := armCondCode cc ^^^ (if inv then 1 else 0)
        ((0x54000000 : UInt32) ||| (((Int32.ofInt (d / 4)).toUInt32 &&& 0x7ffff) <<< 5) ||| cond))
      | _ =>
        let (pre,r) := gprInput plan c x13
        (pre, fun inv d => (encCbz64 r d ||| if inv then 0 else 0x01000000))
    let base := curOff + head.length
    let flip := info.falls bi t || (!tm.isEmpty && fm.isEmpty && !info.falls bi f)
    let (a, am, b, bm) := if flip then (f,fm,t,tm) else (t,tm,f,fm)
    let target := fun (r : UInt16) => ((blkOffs[r.toNat]?.getD 0 : Nat) : Int)
    let d := target a - base
    let direct := am.isEmpty && fn.numOps.toNat < 4096 && fn.argsSlab.size < 16384
    let first := if direct then
        if a.toNat < blkOffs.size then Encoding.word (test flip d)
        else Encoding.fix (.block fi a.toNat) (.imm19 (test flip 0))
      else
        Encoding.word (test (!flip) (8 + am.length : Nat)) ++ am ++ jump a (base + 4 + am.length : Nat)
    let last := if info.falls bi b then Encoding.nil else
      jump b (base + first.length + bm.length : Nat)
    if direct && a.toNat < blkOffs.size && (d < -1048576 || d ≥ 1048576) then none
    else some (head ++ first ++ bm ++ last)
  | .tailCall calleeId aOff aCnt _ =>
    if aCnt > 7 && aCnt > fn.arity then none else
    let actuals := (fn.getArgs aOff aCnt).getD []
    let stack := if aCnt ≤ 7 then Encoding.nil else
      outgoing plan actuals (stackStart fn plan heap table calls)
    let prep := stack ++ emitCallRegs plan actuals heap ++ teardown
    let bPc : Int := (curOff + prep.length : Nat)
    let jump := match funcOffs[calleeId.toNat]? with
      | some dest => Encoding.word (encB ((dest : Int) - bPc))
      | none => Encoding.fix (.func calleeId.toNat) (.imm26 (encB 0))
    some (prep ++ jump)
  | .ret retTy valReg _ =>
    let loadRet :=
      if retTy == .f32 || retTy == .f64 || retTy == .v128 then
        loadSimdInto plan valReg 0 ++ Encoding.word (encFmovXFromD x0 0)
      else
        loadVRegInto plan valReg x0
    if bi == 1 && info.delayed.isSome then some (Encoding.word encRet)
    else some (loadRet ++ teardown ++ Encoding.word encRet)
  | .trap n =>
    if n == 11 && (info.pads[bi]?).join.isSome then some Encoding.nil
    else some (Encoding.word encBrk)
  | .const64 .. | .mov .. | .alu .. | .aluImm .. | .wide .. | .cmp .. | .select ..
  | .atomicLoad64 .. | .atomicStore64 .. | .atomicCas64 .. | .atomicRmw64 .. | .atomicFence ..
  | .sliceLoad .. | .sliceStore .. | .atomicOr64 .. | .viewLen .. | .observePt .. | .call ..
  | .fpSimd .. | .shapeGuard .. | .shapeLoad .. | .shapeStore .. => none

def emitTermSlot (fn : SinterFunc) (plan : AllocPlan) (funcOffs blkOffs : Array Nat) (curOff : Nat)
    (s : SinterSlot) : Encoding :=
  (emitTermSlot? fn plan funcOffs blkOffs curOff s).getD (Encoding.word encBrk)

/-! ## 4. Single-pass ARM64 Module Emitter + Witness (`Arm64ModWitness`) -/

structure Arm64FuncWitness where
  alloc    : AllocPlan
  entryOff : Nat
  blkOffs  : Array Nat
  deriving Repr, Inhabited

structure Arm64ModWitness where
  funcs        : Array Arm64FuncWitness
  observeTable : Array ObserveEntry
  deriving Repr, Inhabited

/-- Direct BL/B targets are inside one flat image with no veneers or PLT.
    Reserve IP0 across those edges. Public entries initialize it from view 0,
    while X19 continues to pin the complete table for other views. -/
def heapBase : AReg := 16
def heapEntry : Encoding :=
  Encoding.word (encStp64 3 x19 x30 xsp (-16)) ++ encMov64 x19 x0 ++
  Encoding.word (encLdr64UOff heapBase x0 0) ++ Encoding.word (encBl 12) ++
  Encoding.word (encLdp64 1 x19 x30 xsp 16) ++ Encoding.word encRet

/-- The public bridge saves X19/LR and calls the internal entry. Copy
    any incoming stack words below the saved pair for that call. -/
def heapEntryFor (arity : UInt8) : Encoding :=
  if arity ≤ 7 then heapEntry else
  let size := stackSize arity.toNat
  let copy := (List.range (arity.toNat - 7)).encode fun i =>
    stackWord false (size + 16 + 8*i) ++ stackWord true (8*i)
  let pop := emitAddSp size
  Encoding.word (encStp64 3 x19 x30 xsp (-16)) ++ encMov64 x19 x0 ++
  Encoding.word (encLdr64UOff heapBase x0 0) ++ emitSubSp size ++ copy ++
  Encoding.word (encBl (12 + pop.length : Nat)) ++ pop ++
  Encoding.word (encLdp64 1 x19 x30 xsp 16) ++ Encoding.word encRet

def heapTargets (m : SinterModule) (entries : Array Nat) :=
  (entries.toList.zip m.funcs.toList).map (fun (pc,fn) => pc + (heapEntryFor fn.arity).length) |>.toArray

def heapPrologue (fn : SinterFunc) (plan : AllocPlan) :=
  heapEntryFor fn.arity ++ if (flow fn plan true).delayed.isSome then Encoding.nil
    else frameSetup fn plan true ++ incoming fn plan true

private def heapMov (w : MemWidth) (store zext : Bool) (reg index : AReg) (disp : UInt32) : Encoding :=
  let access := fun i off =>
    Encoding.word (encAddReg true x13 heapBase i) ++ sliceTransfer w store zext reg x13 off
  if disp.toNat % w.bytes == 0 && disp.toNat / w.bytes < 4096 then
    access index disp.toNat
  else
    -- An unaligned or large displacement must participate in the byte sum.
    let adjust := if disp < 4096 then Encoding.word (encAddSubImm true false x13 index disp)
      else encMovImm64 x14 disp.toUInt64 ++ Encoding.word (encAddReg true x13 index x14)
    adjust ++ access x13 0

-- TST, CMP and CBZ all branch to the result move. The count is the
-- low word. CMN detects overflow before any write to the full header.
def retainWord (plan : AllocPlan) (arg dst : VReg) : Encoding :=
  let (pre,x) := gprInput plan arg x13
  -- Keep the address in X15 across the update. A spilled argument lives
  -- in X13 until the result move, including on the counted path.
  let update := Encoding.word (encAddReg true x15 heapBase x) ++
    Encoding.word (encLdr64UOff x14 x15 0) ++
    Encoding.word 0x340000CE ++ Encoding.word 0x310005DF ++ Encoding.word 0x54000041 ++
    Encoding.word encBrk ++ Encoding.word (encAddSubImm true false x14 x14 1) ++
    Encoding.word (encStr64UOff x14 x15 0)
  pre ++ Encoding.word ((0xF240001F : UInt32) ||| (rField x <<< 5)) ++
    Encoding.word ((0x54000001 : UInt32) ||| (((update.length + 12) / 4).toUInt32 <<< 5)) ++
    Encoding.word (encAddSubImm true true xsp x 128 ||| 0x20000000) ++
    Encoding.word ((0x54000003 : UInt32) ||| (((update.length + 4) / 4).toUInt32 <<< 5)) ++
    update ++ storeFromIntoVReg plan x dst

def heapBodySlotWith? (live : TreeScan.RegRows) (fn : SinterFunc) (plan : AllocPlan) (offs : Array Nat)
    (pc : Nat) (sl : SinterSlot) : Option Encoding :=
  let masked := fun _ : Unit => emitBodySlotWith? live fn plan offs pc sl
  match sl with
  | .call retTy dst tokOut calleeId aOff aCnt _ =>
    emitCall? true live fn plan offs pc retTy dst tokOut calleeId aOff aCnt
  | .sliceLoad w zext dst vid idx _ disp =>
    if !Perceus.directAccess w vid disp then masked () else
    let (pre, ri) := gprInput plan idx x13
    let (rd, wb) := gprOutput plan dst
    some (pre ++ heapMov w false zext rd ri disp ++ wb)
  | .sliceStore w _ vid idx val _ disp =>
    if !Perceus.directAccess w vid disp then masked () else
    let (pre, ri) := gprInput plan idx x13
    let (src, rs) := gprInput plan val x0
    some (pre ++ src ++ heapMov w true false rs ri disp)
  | .atomicCas64 .. | .atomicRmw64 .. =>
    -- STXR uses w16 for its status, so restore the private base on exit.
    (masked ()).map (· ++ Encoding.word (encLdr64UOff heapBase x19 0))
  | _ => masked ()

def heapBodySlot? (fn : SinterFunc) (plan : AllocPlan) (offs : Array Nat)
    (pc : Nat) (sl : SinterSlot) : Option Encoding :=
  heapBodySlotWith? (callLiveTable fn) fn plan offs pc sl

/-- Both transfers use the same captured arena-relative base. Offset
    mode has no writeback, including when the second result aliases it. -/
private def heapPair (plan : AllocPlan) (store : Bool) (i a b : VReg) (d : UInt32) :
    Option Encoding := do
  let .physGpr base := plan.locOf i | none
  let .physGpr x := plan.locOf a | none
  let .physGpr y := plan.locOf b | none
  let op := if store then encStp64 else encLdp64
  return Encoding.word (encAddReg true x13 heapBase (physGprOf base)) ++
    Encoding.word (op 2 (physGprOf x) (physGprOf y) x13 d.toNat)

def shiftedWord (sub : Bool) (dst x y : AReg) (k : UInt32) :=
  (if sub then encSubReg true dst x y else encAddReg true dst x y) ||| (k <<< 10)

def multiplyWord (sub : Bool) (dst a b c : AReg) : UInt32 :=
  (if sub then 0x9B008000 else 0x9B000000 : UInt32) ||| (rField c <<< 16) |||
    (rField a <<< 10) ||| (rField b <<< 5) ||| rField dst

private def fuse (plan : AllocPlan) (info : BranchInfo) : Core.Isle.Fusion → Option Encoding
  | .shift op a b _ d k none =>
    let (lhs,x) := gprInput plan a x13
    let (rhs,y) := gprInput plan b x14
    let (dst,wb) := gprOutput plan d
    some (lhs ++ rhs ++ Encoding.word (shiftedWord (op == .sub) dst x y k) ++ wb)
  | .mac op a b c _ d =>
    let (acc,x) := gprInput plan a x13
    let (lhs,y) := gprInput plan b x14
    let (rhs,z) := gprInput plan c x15
    let (dst,wb) := gprOutput plan d
    some (acc ++ lhs ++ rhs ++ Encoding.word (multiplyWord (op == .sub) dst x y z) ++ wb)
  | .extract a _ d k w =>
    let (pre,x) := gprInput plan a x13
    let (dst,wb) := gprOutput plan d
    some (pre ++ Encoding.word ((0xD3400000 : UInt32) ||| (k <<< 16) ||| ((k+w-1) <<< 10) |||
      (rField x <<< 5) ||| rField dst) ++ wb)
  | .test a mask _ _ d cc => do
    let (pre,x) := gprInput plan a x13
    let tst ← match mask with
      | .reg b =>
        let (rhs,y) := gprInput plan b x14
        some (rhs ++ Encoding.word (encAndReg true xsp x y ||| 0x60000000))
      | .imm n => (Core.Isle.Fusion.lowWidth n).map fun (w : UInt32) =>
        Encoding.word ((0xF240001F : UInt32) ||| ((w-1) <<< 10) ||| (rField x <<< 5))
    if let .flags .. := info.atReg d then return pre ++ tst
    let (dst,wb) := gprOutput plan d
    return pre ++ tst ++ encCset64 dst cc ++ wb
  | _ => none

/-- ZIP1 gathers the low doublewords. Use scalar DUP for the results,
so that writing an f64 also clears its upper half. All four inputs are
consumed before either allocated destination is changed. -/
def emitPacked (plan : AllocPlan) (p : Core.Packed.Pair) : Encoding :=
  let gather (d : AReg) (x y : VReg) :=
    let input (r : VReg) (tmp : AReg) : Encoding × AReg := match plan.locOf r with
      | .physSimd i => (Encoding.nil,physSimdOf i)
      | _ => (loadSimdInto plan r tmp,tmp)
    let (a,u) := input x d
    let (b,v) := input y v30
    a ++ b ++ Encoding.word ((0x4EC03800 : UInt32) ||| (rField v <<< 16) ||| (rField u <<< 5) ||| rField d)
  let extract (dst : VReg) (lane : UInt32) :=
    let (d,post) := match plan.locOf dst with
      | .physSimd i => (physSimdOf i,Encoding.nil)
      | _ => (v29,storeSimdFrom plan v29 dst)
    Encoding.word ((0x5E080400 : UInt32) ||| (lane <<< 20) ||| (rField v28 <<< 5) ||| rField d) ++ post
  let base : UInt32 := match p.op with
    | .add => 0x4EE08400 | .sub => 0x6EE08400
    | .xor => 0x6E201C00 | .and => 0x4E201C00 | .or => 0x4EA01C00
    | .fadd _ => 0x4E60D400 | .fsub _ => 0x4EE0D400
    | .fmul _ => 0x6E60DC00 | .fdiv _ => 0x6E60FC00
  let square := p.lo.x == p.lo.y && p.hi.x == p.hi.y
  let rhs := if square then v28 else v29
  gather v28 p.lo.x p.hi.x ++ (if square then Encoding.nil else gather v29 p.lo.y p.hi.y) ++
    Encoding.word (base ||| (rField rhs <<< 16) ||| (rField v28 <<< 5) ||| rField v28) ++
    (if p.op.floating && !p.op.raw then emitCanonNanArm64 true else Encoding.nil) ++
    extract p.lo.dst 0 ++ extract p.hi.dst 1

/-- Three-register operations can overwrite a dying input. A W destination
    also performs the required zero extension, even for a shift by zero. -/
private def allocatedBinary (op : AluOp) (dst lhs rhs : AReg) : Option UInt32 :=
  match op with
  | .add64 | .add32 => some (encAddReg (op == .add64) dst lhs rhs)
  | .sub64 | .sub32 => some (encSubReg (op == .sub64) dst lhs rhs)
  | .and64 | .and32 => some (encAndReg (op == .and64) dst lhs rhs)
  | .or64 | .or32 => some (encOrrReg (op == .or64) dst lhs rhs)
  | .xor64 | .xor32 => some (encEorReg (op == .xor64) dst lhs rhs)
  | .mul64 | .mul32 => some (encMulReg (op == .mul64) dst lhs rhs)
  | .shl64 | .shl32 => some (encShiftVar (op == .shl64) 0x2000 dst lhs rhs)
  | .lshr64 | .lshr32 => some (encShiftVar (op == .lshr64) 0x2400 dst lhs rhs)
  | .ashr64 | .ashr32 => some (encShiftVar (op == .ashr64) 0x2800 dst lhs rhs)
  | _ => none

/-- SSA immediates are sign-extended from 32 bits. Negative add/sub can
    reverse the operation, including for multiples of 4096. Use the
    architectural shifted immediate only for an exact 12-bit payload.
    The ordinary scalar graph checker recognizes the original ADD/SUB
    literal and register patterns. Restrict new immediate aliases to
    the heap path until that checker can recover them. -/
private def allocatedImmediate (heap : Bool) (op : AluOp) (dst src : AReg) (n : UInt32) : Option Encoding := do
  match op with
  | .add64 | .sub64 | .add32 | .sub32 =>
    let wide := op == .add64 || op == .sub64
    let neg := n ≥ 0x80000000
    let sub := (op == .sub64 || op == .sub32) != decide neg
    let mag := if neg then 0 - n else n
    if mag < 4096 && (heap || (wide && !decide neg)) then
      return Encoding.word (encAddSubImm wide sub dst src mag)
    if heap && mag < 0x1000000 && (mag &&& 4095) == 0 then
      return Encoding.word (encAddSubImm wide sub dst src (mag >>> 12) ||| 0x00400000)
  | .shl64 | .shl32 | .lshr64 | .lshr32 | .ashr64 | .ashr32 =>
    -- UBFM and SBFM aliases. Mask counts as in LSLV, LSRV and ASRV.
    let wide := op == .shl64 || op == .lshr64 || op == .ashr64
    let left := op == .shl64 || op == .shl32
    let signed := op == .ashr64 || op == .ashr32
    let mask : UInt32 := if wide then 63 else 31
    let k := n &&& mask
    let rot := if left then (0 - k) &&& mask else k
    let last := if left then mask - k else mask
    let base : UInt32 := if wide then 0x93400000 else 0x13000000
    let opc := if signed then base else base ||| 0x40000000
    if heap || (wide && !signed) then
      return Encoding.word (opc ||| (rot <<< 16) ||| (last <<< 10) ||| (rField src <<< 5) ||| rField dst)
  | .or64 =>
    if n == 1 then return Encoding.word ((0xB2400000 : UInt32) ||| (rField src <<< 5) ||| rField dst)
  | _ => pure ()
  let word ← allocatedBinary op dst src x14
  let imm := UInt64.ofBitVec (n.toBitVec.signExtend 64)
  return encMovImm64 x14 imm ++ Encoding.word word

def bodyWithFrame (heap : Bool) (image : Option SinterModule) (live : TreeScan.RegRows) (fn : SinterFunc) (plan : AllocPlan)
    (offs : Array Nat) (info : BranchInfo) (delayedSetup : Encoding) : Nat → SinterSlot → Option Encoding :=
  let normal := if heap then fun pc sl =>
      let fallback := fun _ : Unit => heapBodySlotWith? live fn plan offs pc sl
      match sl with
      | .call .i64 dst _ id off 1 _ =>
        if image.any (isRetain · id) then
          match fn.getArgs off 1 with
          | some [arg] => some (retainWord plan arg dst)
          | _ => none
        else fallback ()
      | _ => fallback ()
    else emitBodySlotWith? live fn plan offs
  if !heap && fn.blocks.size == 1 then normal else
  fun pc sl => do
    let delayed := info.delayed.any fun r => (slotDefs sl).head? == some r
    let setup := if delayed then delayedSetup else Encoding.nil
    let (setup,reload) := match sl with
      | .call _ _ tok .. =>
        match info.cuts[tok.toNat]? with
        | some c =>
          (setup ++ (emitCallerSavesList c.save).1, (emitCallerSavesList c.reload).2)
        | none => (setup,Encoding.nil)
      | _ => (setup,Encoding.nil)
    match windowOp info.aWindows sl with
    | .packed p => return setup ++ emitPacked plan p
    | .skip => return setup
    | .emit f => return setup ++ (← fuse plan info f)
    | .keep => pure ()
    let bytes ← match sl with
    | .sliceLoad .w64 _ d 0 i _ off =>
      match info.atReg d with
      | .paired b => heapPair plan false i d b off
      | .consumed => some Encoding.nil
      | _ => normal (pc + setup.length) sl
    | .sliceStore .w64 t 0 i a _ off =>
      match info.atReg t with
      | .paired b => heapPair plan true i a b off
      | .consumed => some Encoding.nil
      | _ => normal (pc + setup.length) sl
    | .const64 _ d n =>
      match info.atReg d with
      | .omit => some Encoding.nil
      | .result => some (encMovImm64 x0 n)
      | _ => normal (pc + setup.length) sl
    | .wide .umulWide64 lo hi a b _ =>
      let (lhs,x) := gprInput plan a x13
      let (rhs,y) := gprInput plan b x14
      let high := fun dst => Encoding.word ((0x9BC07C00 : UInt32) |||
        (rField y <<< 16) ||| (rField x <<< 5) ||| rField dst)
      if plan.locOf lo == .erased then
        let (dst,wb) := gprOutput plan hi
        some (lhs ++ rhs ++ high dst ++ wb)
      else
        -- A result can alias a dying input. Read both products before
        -- writing either allocated destination.
        some (lhs ++ rhs ++ Encoding.word (encMulReg true x0 x y) ++ high x15 ++
          storeFromIntoVReg plan x0 lo ++ storeFromIntoVReg plan x15 hi)
    | .cmp cc is32 d a b =>
      match info.atReg d with
      | .zeroBranch .. | .omit => some Encoding.nil
      | .immediate n =>
        let (pre,x) := gprInput plan a x13
        let (dst,wb) := gprOutput plan d
        some (pre ++ Encoding.word (encAddSubImm (!is32) true xsp x n.toUInt32 ||| 0x20000000) ++
          encCset64 dst cc ++ wb)
      | .flags _ imm =>
        let (pre, lhs) := gprInput plan a x13
        match imm with
        | some n =>
          let op : UInt32 := if is32 then 0x7100001F else 0xF100001F
          some (pre ++ Encoding.word (op ||| (n.toUInt32 <<< 10) ||| (rField lhs <<< 5)))
        | none =>
          let (rhs, r) := gprInput plan b x14
          some (pre ++ rhs ++ Encoding.word (encCmpReg (!is32) lhs r))
      | _ => normal (pc + setup.length) sl
    | .aluImm .and64 d a 1 =>
      if let .oddOrBelow n := info.atReg d then
        let (pre,x) := gprInput plan a x13
        -- TST x,#1 then CCMP x,x14,#0,EQ makes LO true for odd words.
        some (pre ++ encMovImm64 x14 n ++
          Encoding.word ((0xF240001F : UInt32) ||| (rField x <<< 5)) ++
          Encoding.word ((0xFA4E0000 : UInt32) ||| (rField x <<< 5)))
      else if info.atReg d == .flags .ne none then
        let (pre,r) := gprInput plan a x13
        some (pre ++ Encoding.word ((0xF240001F : UInt32) ||| (rField r <<< 5)))
      else
        let (pre,r) := gprInput plan a x13
        let (dst,wb) := gprOutput plan d
        some (pre ++ Encoding.word ((0x92400000 : UInt32) ||| (rField r <<< 5) ||| rField dst) ++ wb)
    | .aluImm op d a n =>
      match info.atReg d with
      | .tag =>
        let (pre,r) := gprInput plan a x13
        let (dst,wb) := gprOutput plan d
        some (pre ++ Encoding.word ((0xD37FF800 : UInt32) ||| (rField r <<< 5) ||| rField dst) ++
          Encoding.word ((0xB2400000 : UInt32) ||| (rField dst <<< 5) ||| rField dst) ++ wb)
      | .copy => some (copyGpr plan plan a d)
      | .omit | .flags .. => some Encoding.nil
      | _ => match plan.locOf a, plan.locOf d with
        | .physGpr ra, .physGpr rd =>
          allocatedImmediate heap op (physGprOf rd) (physGprOf ra) n <|> normal (pc + setup.length) sl
        | _, _ => normal (pc + setup.length) sl
    | .select .i64 d _ a b =>
      match info.atReg d with
      | .selectFlags cc =>
        let (yes,x) := gprInput plan a x13
        let (no,y) := gprInput plan b x14
        let (dst,wb) := gprOutput plan d
        some (yes ++ no ++ Encoding.word (encCsel64 dst x y (armCondCode cc)) ++ wb)
      | _ => normal (pc + setup.length) sl
    | .alu op d a b =>
      if op == .or64 && info.atReg d == .flags .ult none then some Encoding.nil
      else if op == .and64 && info.atReg d == .flags .ne none then
        let (lhs,x) := gprInput plan a x13
        let (rhs,y) := gprInput plan b x14
        some (lhs ++ rhs ++ Encoding.word (encAndReg true xsp x y ||| 0x60000000))
      else
      match plan.locOf a, plan.locOf b, plan.locOf d with
      | .physGpr ra, .physGpr rb, .physGpr rd =>
        (allocatedBinary op (physGprOf rd) (physGprOf ra) (physGprOf rb)).map Encoding.word <|>
          normal (pc + setup.length) sl
      | _, _, _ => normal (pc + setup.length) sl
    | _ => normal (pc + setup.length) sl
    return setup ++ bytes ++ reload

def bodyTemplate (heap : Bool) (live : TreeScan.RegRows) (fn : SinterFunc) (plan : AllocPlan)
    (offs : Array Nat) (info : BranchInfo) :=
  bodyWithFrame heap none live fn plan offs info (frameSetup fn plan heap)

def allocateDecl (fn : SinterFunc) (d : DecodedFunc) (_heap : Bool) : AllocPlan :=
  TreeScan.allocateWith fn d.flow d.points 16 16 [12,13,14,15]

private def prepare (fn : SinterFunc) (d : DecodedFunc) (heap : Bool)
    (plan := allocateDecl fn d heap) : PreparedFunc :=
  let setup := frameSetup fn plan heap d.usesTable d.hasCalls
  let teardown := emitFrameTeardown fn plan heap d.usesTable d.hasCalls
  let info := branchInfoWith fn (heap && (incoming fn plan heap d.usesTable d.hasCalls).isEmpty) d.flow.bodies
    (if heap then some (true,plan) else none)
  let (info,rows) := info.splitCalls heap fn d.flow.bodies plan ((List.range 12).map Nat.toUInt8) d.callLiveByTok
  { toDecodedFunc := {d with callLiveByTok := rows}, plan, info, setup, teardown }

def physical (a : AllocPlan) : RegLoc → PhysLoc
  | .physGpr p => .gpr (physGprOf p)
  | .physSimd p => .simd (physSimdOf p)
  | .spill s => .stackSlot (Int32.ofInt (spillByteOff s : Int))
  | .spill128 s => .stackSlot (Int32.ofInt (spill128ByteOff a.numSpills s : Int))
  | .erased => .constVal 0

/-- Emit each block once, then resolve the fixed-width fields. Internal
heap calls enter after the public bridge. Observations use absolute PCs. -/
private def emitImage (heap : Bool) (m : SinterModule) (decoded : Array DecodedFunc)
    (seed : NativeImage Arm64FuncWitness)
    (port : Option (Nat × Encoding) := none)
    (plans : Array PreparedFunc := #[]) (callees : SinterModule := m) : Option (NativeImage Arm64FuncWitness) := do
  let nf := m.funcs.size
  let start := seed.funcs.size
  guard (decoded.size + start == nf)
  guard (seed.funcs.all fun w => frameEncodable w.alloc)
  -- Reserve one buffer including the prefix. Writers record fixup PCs
  -- directly in module coordinates, including table displacements.
  let capacity := decoded.foldl (fun n d => n + d.blocks.foldl (fun k b => k + 16 * b.size) 32) seed.buf.size
  let mut buf := (CodeBuf.empty capacity).put seed.buf.bytes
  let mut obs := seed.buf.obs
  let mut funcs := seed.funcs
  let mut targets := seed.targets
  let mut blocks := seed.blocks
  for fi in [start:nf] do
    let fn ← m.funcs[fi]?
    let p ← match plans[fi-start]? with
      | some ready => pure ready
      | none => do pure (prepare fn (← decoded[fi-start]?) heap)
    guard (entryValid p.plan (entryFormals fn))
    let entry := buf.size
    if let some (i,bytes) := port then
      if i == fi then
        targets := targets.push entry
        funcs := funcs.push ⟨p.plan,entry,#[]⟩
        blocks := blocks.push #[]
        buf := bytes.write buf
        continue
    if heap then
      buf := (heapEntryFor fn.arity).write buf
    targets := targets.push buf.size
    let order := Opt.CodeLayout.placement fn p.flow p.points
      (Opt.CodeLayout.slowCalls callees (Opt.CodeLayout.deps (some p.flow.bodies)))
    let p := {p with info := Cert.placedInfo fn order p.info}
    if p.info.delayed.isNone then
      buf := p.setup.write buf
      buf := (incoming fn p.plan heap p.usesTable p.hasCalls).write buf
    let body := bodyWithFrame heap (some callees) p.callLiveByTok fn p.plan #[] p.info p.setup
    let mut points := Cert.placedObservations p.plan order
    let mut offsets := Array.emptyWithCapacity p.blocks.size
    for bi in order.ids.toList do
      let slots ← p.blocks[bi]?
      offsets := offsets.push buf.size
      for k in List.range (slots.size - 1) do
        let sl ← slots[k]?
        if let .observePt id _ := sl then
          guard (bi < 65536 && buf.size < 4294967296)
          let (_,_,pc,live) :: rest := points | none
          let row : ObserveEntry := ⟨id, bi.toUInt16, pc, buf.size.toUInt32,
            (live.map fun (r,loc) => (r, physical p.plan loc)).toArray⟩
          obs := obs.push row
          points := rest
        else
          let bytes ← body buf.size sl
          buf := bytes.write buf
      let term ← slots.back?
      let bytes ← emitTermSlot? fn p.plan #[] #[] buf.size term bi p.info heap p.teardown (some fi) p.usesTable p.hasCalls
      buf := bytes.write buf
    -- All fixups and certificates are keyed by logical block ID.
    offsets := order.labels offsets
    guard (buf.size - entry ≤ 134217728)
    funcs := funcs.push ⟨p.plan, entry, offsets⟩
    blocks := blocks.push offsets
  return ⟨{buf with obs},funcs,targets,blocks⟩

private def finishImage (m : SinterModule) (policy : Option FoldPolicy) (img : NativeImage Arm64FuncWitness) : Option (ByteArray × Arm64ModWitness) := do
  let img ← match policy with
    | some p => img.foldIdenticalProcs m p (·.entryOff) fun w pc bs =>
        { w with entryOff := pc, blkOffs := bs }
    | none => some img
  let out ← img.buf.resolve img.targets img.blocks
  return (out.bytes, ⟨img.funcs,out.obs⟩)

private def emitDecoded (heap : Bool) (m : SinterModule) (decoded : Array DecodedFunc) :
    Option (ByteArray × Arm64ModWitness) := do
  finishImage m none (← emitImage heap m decoded {})

/-- Give the Darwin process procedure a real slot in the call table. -/
def emitProcessArm64 (m : SinterModule) (_wf : checkModuleWf m = true)
    (port : List UInt8) (i : Nat) : Option (ByteArray × Arm64ModWitness) := do
  let f ← m.funcs[i]?
  guard (f.name == "mach_process" && f.arity == 3 && !port.isEmpty && port.length % 4 == 0)
  finishImage m none (← emitImage false m (← m.funcs.mapM decodeNative) {}
    (some (i,port.encode Encoding.one)))

/-- Use the same local emitter when allocation has already been timed separately. -/
def plannedTemplate (heap : Bool) (m : SinterModule) (fn : SinterFunc) (d : DecodedFunc)
    (plan : AllocPlan) : Option (RuntimeTemplate Arm64FuncWitness) := do
  (← emitImage heap { funcs := #[fn], entryFunc := 0 } #[d] {}
    (plans := #[prepare fn d heap plan]) (callees := m)).template

/-- Emit a locally resolved stencil using the actual linked image to
    decide whether a retain call may be inlined. -/
def declTemplate (heap : Bool) (m : SinterModule) (fn : SinterFunc) (d : DecodedFunc) :
    Option (RuntimeTemplate Arm64FuncWitness) := do
  (← emitImage heap { funcs := #[fn], entryFunc := 0 } #[d] {} (callees := m)).template

/-- One process-port stencil at its original ordinal. -/
def portTemplate (heap : Bool) (m : SinterModule) (fn : SinterFunc) (d : DecodedFunc)
    (text : List UInt8) (plan := allocateDecl fn d heap) :
    Option (RuntimeTemplate Arm64FuncWitness) := do
  guard (fn.name == "mach_process" && fn.arity == 3 && !text.isEmpty && text.length % 4 == 0)
  let body := text.encode Encoding.one
  (← emitImage heap { funcs := #[fn], entryFunc := 0 } #[d] {} (some (0,body))
    (plans := #[prepare fn d heap plan]) (callees := m)).template

def runtimeTemplate (heap : Bool) (fn : SinterFunc) (d : DecodedFunc) :
    Option (RuntimeTemplate Arm64FuncWitness) := do
  -- A template contains one function, but its calls still use unpruned
  -- runtime ordinals. Inspect that image for the same retain inlining
  -- decision that fresh emission makes after relocation.
  (← emitImage heap { funcs := #[fn], entryFunc := 0 } #[d] {}
    (callees := { funcs := Runtime.runtimeFuncs, entryFunc := 0 })).template

/-- Prepare user functions lazily for this ISA. Even an unchanged job
    lays out every user block and resolves the complete call graph. -/
def prepareSpliced (src : SinterModule ⊕ Perceus.HeapProgram) (users : Array DecodedFunc)
    (policy : FoldPolicy := {}) :
    NativeImage Arm64FuncWitness → Option (ByteArray × Arm64ModWitness) :=
  let m := src.elim id (·.ir)
  let plans := Thunk.mk fun _ =>
    users.mapIdx fun i d => prepare m.funcs[m.funcs.size - users.size + i]! d src.isRight
  fun seed => do
    guard (users.size + seed.funcs.size == m.funcs.size)
    finishImage m (if src.isRight then some {policy with fixed := seed.funcs.size} else none)
      (← emitImage src.isRight m users seed (plans := plans.get))

/-- A shared decode must come from this exact input. Heap addressing is
available only through the lowering pipeline's provenance witness. -/
def emitPrepared (src : SinterModule ⊕ Perceus.HeapProgram)
    (_wf : checkModuleWf (src.elim id (·.ir)) = true)
    (d : { d : Array DecodedFunc // (src.elim id (·.ir)).funcs.mapM decodeNative = some d })
    (policy : FoldPolicy := {}) : Option (ByteArray × Arm64ModWitness) := do
  let m : SinterModule := src.elim id Perceus.HeapProgram.ir
  finishImage m (if src.isRight then some policy else none) (← emitImage src.isRight m d.val {})

private def emitWith (heap : Bool) (m : SinterModule) := do
  let d := (← m.funcs.toList.mapM decodeNative).toArray
  emitDecoded heap m d

end Sinter.Backend.Arm64

namespace Sinter.Cert
open Sinter.Ir Sinter.Backend Sinter.Backend.Arm64

def offsetsArm64 (heap : Bool) (ir : SinterModule) (w : Arm64ModWitness) : Array Nat :=
  let entries := (w.funcs.toList.map (·.entryOff)).toArray
  if heap then Arm64.heapTargets ir entries else entries

-- An explicit argument keeps table construction outside the specialized fold worker.
@[noinline] def stepArm64Cached (offsets : Array Nat) (fetch : Nat → SinterFunc → ReplayData)
    (heap : Bool) (ir : SinterModule) (w : Arm64ModWitness) : NativeLayout → Nat → Option NativeLayout :=
  fun l fi => withReplay ir fetch fi fun fn data => do
    let fw ← w.funcs[fi]?
    let a := fw.alloc
    let table := data.table
    let calls := data.calls
    let order := Opt.CodeLayout.placement fn data.flow data.points
      (Opt.CodeLayout.slowCalls ir (Opt.CodeLayout.deps data.slices))
    let live := indexCallLive fn.numRegs.toNat data.points.calls
    let info := if heap then
        branchInfoWith fn (Arm64.incoming fn a true table calls).isEmpty
          (data.slices.getD #[]) (some (true,a))
      else if fn.blocks.size == 1 then ({} : BranchInfo) else
      branchInfoWith fn (heap && (Arm64.incoming fn a false table calls).isEmpty) (data.slices.getD #[])
    let (info,live) := info.splitCalls heap fn (data.slices.getD #[]) a ((List.range 12).map Nat.toUInt8) live
    let info := placedInfo fn order info
    let setup := Arm64.frameSetup fn a heap table calls
    let teardown := Arm64.emitFrameTeardown fn a heap table calls
    guard (Arm64.entryValid a (entryFormals fn))
    let prologue := if heap then Arm64.heapEntryFor fn.arity ++
        (if info.delayed.isSome then Encoding.nil else setup ++ Arm64.incoming fn a true table calls)
      else setup ++ Arm64.incoming fn a false table calls
    (if heap then layoutPrivate else @layoutFunc) fn {
      order, plan := a, entry := fw.entryOff, offsets := fw.blkOffs, alignment := 4
      prologue
      body := Arm64.bodyWithFrame heap (some ir) live fn a offsets info setup
      term := fun bi off sl => Arm64.emitTermSlot? fn a offsets fw.blkOffs off sl bi info heap teardown none table calls
      physical := fun
        | .physGpr p => .gpr (Arm64.physGprOf p)
        | .physSimd p => .simd (Arm64.physSimdOf p)
        | .spill s => .stackSlot (Int32.ofInt (Arm64.spillByteOff s : Int))
        | .spill128 s => .stackSlot (Int32.ofInt (Arm64.spill128ByteOff a.numSpills s : Int))
        | .erased => .constVal 0 } l data.slices

@[inline] def stepArm64With (heap : Bool) (ir : SinterModule) (w : Arm64ModWitness) :=
  stepArm64Cached (offsetsArm64 heap ir w) (fun _ => replayData) heap ir w

@[inline] def layoutArm64Step (ir : SinterModule) (w : Arm64ModWitness) :=
  stepArm64With false ir w

def layoutArm64 (ir : SinterModule) (w : Arm64ModWitness) : Option NativeLayout :=
  (List.range ir.funcs.size).foldlM (layoutArm64Step ir w) {}

@[inline] def layoutHeapArm64Step (p : Perceus.HeapProgram) (w : Arm64ModWitness) :=
  stepArm64With true p.ir w

def layoutHeapArm64 (p : Perceus.HeapProgram) (w : Arm64ModWitness) : Option NativeLayout :=
  (List.range p.ir.funcs.size).foldlM (layoutHeapArm64Step p w) {}

end Sinter.Cert

namespace Sinter.Backend.Arm64
open Sinter.Ir Sinter.Backend Sinter.Cert

def plans (m : SinterModule) : Array AllocPlan :=
  (m.funcs.toList.map (fun f => linearScanAlloc f 16 16)).toArray

private def sizingWith (m : SinterModule) (fn : SinterFunc) (p : AllocPlan) (d : DecodedFunc) : Sizing :=
  let order := Opt.CodeLayout.placement fn d.flow d.points
    (Opt.CodeLayout.slowCalls m (Opt.CodeLayout.deps (some d.flow.bodies)))
  let info := placedInfo fn order (branchInfoWith fn false d.flow.bodies)
  let setup := frameSetup fn p false d.usesTable d.hasCalls
  let teardown := emitFrameTeardown fn p false d.usesTable d.hasCalls
  { order, setup := setup.length + (incoming fn p false d.usesTable d.hasCalls).length
    body := bodyWithFrame false none d.callLiveByTok fn p #[] info setup
    term := fun bi _ pc sl => do
      let bytes ← emitTermSlot? fn p #[] #[] pc sl bi info false teardown (some 0)
        d.usesTable d.hasCalls
      return (bytes,false,false) }

def sizing := sizingWith {funcs := #[], entryFunc := 0}

def witnesses (m : SinterModule) (ps : Array AllocPlan) (rows : Array AddressRow) :
    Array Arm64FuncWitness :=
  ((List.range m.funcs.size).map fun i =>
    let r := rows[i]!
    (⟨ps[i]!,r.entry,r.offsets⟩ : Arm64FuncWitness)).toArray

def emitOrdinary (m : SinterModule) : Option (ByteArray × Arm64ModWitness) := do
  let ps := plans m
  let rows ← measure m ps (sizingWith m) 134217727
  let fs := witnesses m ps rows
  let l ← layoutArm64 m ⟨fs,#[]⟩
  return (l.text, ⟨fs,l.obsRev.reverse.toArray⟩)

/-- The executable support test includes representability of every displacement. -/
def supportedModule (m : SinterModule) := (emitOrdinary m).isSome

def emitSupported (m : SinterModule) (_wf : checkModuleWf m = true)
    (supported : supportedModule m = true) :=
  (emitOrdinary m).get supported

def emitModuleArm64OfWf (m : SinterModule) (_wf : checkModuleWf m = true) :=
  emitOrdinary m

def emitModuleArm64 (m : SinterModule) : Option (ByteArray × Arm64ModWitness) :=
  if h : checkModuleWfFast m then emitModuleArm64OfWf m ((congrFun checkModuleWf_eq_fast m).trans h) else none

theorem emitSupported_eq (m : SinterModule) (wf : checkModuleWf m = true)
    (supported : supportedModule m = true) :
    emitModuleArm64 m = some (emitSupported m wf supported) := by
  simp only [emitModuleArm64, emitModuleArm64OfWf, ← checkModuleWf_eq_fast, wf, ↓reduceDIte, emitSupported]
  exact (Option.some_get supported).symm

def emitHeapArm64 (p : Perceus.HeapProgram) : Option (ByteArray × Arm64ModWitness) :=
  if checkModuleWfFast p.ir then emitWith true p.ir else none

/-- Read X3 before the spill overwrites it, swap X1 and X2, and pad the
    caller save with XZR. The field offset uses ADD X13, X3, #40 directly. -/
theorem call_register_shuffle_and_field_offset :
    let plan : AllocPlan :=
      { numPhysUsed := 3, numSpills := 1, liveAtObs := [],
        locs := #[.physGpr 0, .physGpr 1, .physGpr 2, .spill 0] }
    (emitCallRegs plan [1, 0, 3, 2]).view = (
      encMov64 4 3 ++ encMov64 x13 2 ++ encMov64 2 1 ++ encMov64 1 x13 ++
      Encoding.word (encLdr64UOff 3 x29 64) ++ encMov64 x0 x19).view ∧
    Prod.map Encoding.view Encoding.view (emitCallerSaves plan) = Prod.map Encoding.view Encoding.view
      (Encoding.word (encStp64 3 1 2 xsp (-32)) ++ Encoding.word (encStp64 2 3 31 xsp 16),
       Encoding.word (encLdp64 2 3 31 xsp 16) ++ Encoding.word (encLdp64 1 1 2 xsp 32)) ∧
    (emitSliceAddress plan 0 2 40).view = (
      Encoding.word 0x9100A06D ++ Encoding.word (encLdr64UOff x14 x19 8) ++
      Encoding.word (encAndReg true x13 x13 x14) ++ Encoding.word (encLdr64UOff x15 x19 0)).view := by decide +kernel

/-- When call-crossing values fit in callee-saved GPRs (`12..15` = `x20..x23`) and leaf values
    use caller-saved GPRs (`0..11`), per-call-site volatile saves shrink to `0` STP/LDPs. -/
theorem call_crossing_zero_caller_saves_arm64 :
    let plan := linearScanAlloc sampleCallAndMovFunc 16 16
    Prod.map Encoding.view Encoding.view (emitCallerSavesForCall (callLiveTable sampleCallAndMovFunc) plan 6) = ([], []) := by decide +kernel

/-- Universal AAPCS64 16-byte stack-alignment theorem: `frameBytes` is always divisible by 16
    for every spill-slot and 128-bit spill-slot count. -/
theorem frameBytes_mod16 (numSpills numSpill128 : UInt16) :
    frameBytes numSpills numSpill128 % 16 = 0 := by
  unfold frameBytes
  simp only [beq_iff_eq]
  split <;> omega

end Sinter.Backend.Arm64
