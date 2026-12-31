/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.SinterSsa
import Sinter.Isa.FloatSimd

/-!
# `SinterSSA` Operational Semantics, Spatial Confinement & Must-Tail Invariants (`Sinter.Ir.Sem`)

Defines the reference operational semantics of `SinterSSA` over explicit bounded arena views
`(basePtr, maskPow2Minus1, byteLen, bytes)` and proves:
1. **`maskedAddr_in_bounds`**: Branchless power-of-two index masking
   `((idx + disp) & mask)` confines **every** 1/2/4/8/16-byte load and store strictly within
   `[0, view.bytes.size)` for **all** untrusted 64-bit indices `idx`, with zero reliance on
   conditional branches or OS `SIGSEGV` delivery.
2. **`stepState_tailCall_stack_depth`**: Must-tail calls (`tailCall`)
   replace the top activation frame in place, executing arbitrarily deep tail-call chains in
   constant stack space (`frames'.length = frames.length`).
3. **Inhabited multi-step execution witness (`sampleTailLoopModule_eval`)**: Multi-block
   looping + tail-calling + masked-memory `SinterModule` satisfying `checkModuleWf = true` and
   stepping cleanly to a concrete non-trivial result.
-/

set_option autoImplicit false

namespace Sinter.Ir

open Sinter.Ir.Slab

/-! ## 1. Bounded Power-of-Two Arena Views & Branchless Spatial SFI -/

/-- Explicit bounded linear-memory / arena slice view:
    `maskPow2Minus1 = 2^k - 1` and `bytes.size ≥ (maskPow2Minus1 + 1) + 16` (16-byte guard tail
    so unaligned accesses up to `w128` at `idx & mask` never cross `bytes.size`). -/
structure ArenaView where
  basePtr        : UInt64
  maskPow2Minus1 : UInt64
  byteLen        : UInt64
  bytes          : ByteArray
  deriving Inhabited

namespace ArenaView

/-- Boolean well-formedness predicate for an arena view. -/
@[inline] def wf (v : ArenaView) : Bool :=
  let m := v.maskPow2Minus1
  m < 0x80000000 &&
  (((m + 1) &&& m) == 0) &&
  (m.toNat + 16 ≤ v.bytes.size) &&
  (v.byteLen.toNat ≤ m.toNat + 1)

/-- Branchless power-of-two masked byte offset `((idx + disp) & mask)`. -/
@[inline] def maskedOff (v : ArenaView) (idx : UInt64) (disp : UInt32) : Nat :=
  ((idx + disp.toUInt64) &&& v.maskPow2Minus1).toNat

/-- **Spectre-v1-Clean Spatial Confinement Theorem:**
    For EVERY 64-bit `idx`, `disp`, and `w : MemWidth` (`1..16` bytes), the branchless masked
    address `v.maskedOff idx disp` plus `w.bytes` lies strictly inside `v.bytes.size`. -/
theorem maskedOff_in_bounds (v : ArenaView) (hwf : v.wf = true)
    (idx : UInt64) (disp : UInt32) (w : MemWidth) :
    v.maskedOff idx disp + w.bytes ≤ v.bytes.size := by
  unfold wf at hwf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
  have hcap : v.maskPow2Minus1.toNat + 16 ≤ v.bytes.size := hwf.1.2
  have hw : w.bytes ≤ 16 := w.bytes_le_16
  unfold maskedOff
  rw [UInt64.toNat_and]
  have hand : ((idx + disp.toUInt64).toNat &&& v.maskPow2Minus1.toNat) ≤ v.maskPow2Minus1.toNat :=
    Nat.and_le_right
  omega

/-- Negative `#tooth` witness: an arena without the 16-byte multi-word guard tail or non-pow2 mask is refused. -/
theorem tooth_non_pow2_mask_refused :
    (ArenaView.wf { basePtr := 0x1000, maskPow2Minus1 := 100, byteLen := 64,
                    bytes := ByteArray.mk (Array.replicate 256 0) }) = false := rfl

/-- Read `1, 2, 4, 8` bytes little-endian at `v.maskedOff idx disp`. -/
def readMasked (v : ArenaView) (w : MemWidth) (zext : Bool) (idx : UInt64) (disp : UInt32) : UInt64 :=
  let off := v.maskedOff idx disp
  match w with
  | .w8 =>
    let b := (v.bytes.get! off).toUInt64
    if zext then b else (Int8.ofBitVec b.toUInt8.toBitVec).toInt64.toUInt64
  | .w16 =>
    let u := baReadU16LE v.bytes off
    if zext then u.toUInt64 else (Int16.ofBitVec u.toBitVec).toInt64.toUInt64
  | .w32 =>
    let u := baReadU32LE v.bytes off
    if zext then u.toUInt64 else (Int32.ofBitVec u.toBitVec).toInt64.toUInt64
  | .w64 | .w128 =>
    baReadU64LE v.bytes off

/-- Write `1, 2, 4, 8` bytes little-endian at `v.maskedOff idx disp`. -/
def writeMasked (v : ArenaView) (w : MemWidth) (idx : UInt64) (disp : UInt32) (val : UInt64) : ArenaView :=
  let off := v.maskedOff idx disp
  let b' :=
    match w with
    | .w8  => if off < v.bytes.size then v.bytes.set! off val.toUInt8 else v.bytes
    | .w16 => baWriteU16LE v.bytes off val.toUInt16
    | .w32 => baWriteU32LE v.bytes off val.toUInt32
    | .w64 | .w128 => baWriteU64LE v.bytes off val
  { v with bytes := b' }

/-- Add the displacement before masking. Arena bases must be word aligned. -/
def atomicIndex (i : UInt64) (disp : UInt32) : UInt64 :=
  (i + disp.toUInt64) &&& 0xfffffffffffffff8

/-- One linearization point, with no intermediate state visible to another vat. -/
def atomicOr64 (v : ArenaView) (bits : UInt64) : ArenaView :=
  v.writeMasked .w64 0 0 (v.readMasked .w64 true 0 0 ||| bits)

theorem writeMasked_preserves_wf (v : ArenaView) (hwf : v.wf = true)
    (w : MemWidth) (idx : UInt64) (disp : UInt32) (val : UInt64) :
    (v.writeMasked w idx disp val).wf = true := by
  have hsz : (v.writeMasked w idx disp val).bytes.size = v.bytes.size := by
    unfold writeMasked
    cases w
    · dsimp only; split <;> simp [ByteArray.size_set!]
    · simp [baWriteU16LE_size]
    · simp [baWriteU32LE_size]
    · simp [baWriteU64LE_size]
    · simp [baWriteU64LE_size]
  unfold wf at hwf ⊢
  rw [hsz]
  exact hwf

/-- Read `128`-bit vector `(lo64, hi64)` little-endian at `v.maskedOff idx disp`. -/
def readMasked128 (v : ArenaView) (idx : UInt64) (disp : UInt32) : UInt64 × UInt64 :=
  let off := v.maskedOff idx disp
  (baReadU64LE v.bytes off, baReadU64LE v.bytes (off + 8))

/-- Write `128`-bit vector `(lo64, hi64)` little-endian at `v.maskedOff idx disp`. -/
def writeMasked128 (v : ArenaView) (idx : UInt64) (disp : UInt32) (lo hi : UInt64) : ArenaView :=
  let off := v.maskedOff idx disp
  let b1 := baWriteU64LE v.bytes off lo
  let b2 := baWriteU64LE b1 (off + 8) hi
  { v with bytes := b2 }

theorem writeMasked128_preserves_wf (v : ArenaView) (hwf : v.wf = true)
    (idx : UInt64) (disp : UInt32) (lo hi : UInt64) :
    (v.writeMasked128 idx disp lo hi).wf = true := by
  have hsz : (v.writeMasked128 idx disp lo hi).bytes.size = v.bytes.size := by
    simp [writeMasked128, baWriteU64LE_size]
  unfold wf at hwf ⊢
  rw [hsz]
  exact hwf

end ArenaView

/-! ## 2. Pure-Kernel `AluOp`, `WideOp`, and `CmpCond` Evaluation -/

def evalBitPopcnt64 (x : UInt64) : UInt64 :=
  ((List.range 64).foldl (fun acc i => acc + ((x >>> i.toUInt64) &&& 1)) 0)

def evalBitClz64 (x : UInt64) : UInt64 :=
  match (List.range 64).find? (fun i => ((x >>> (63 - i).toUInt64) &&& 1) == 1) with
  | some i => i.toUInt64
  | none   => 64

def evalBitCtz64 (x : UInt64) : UInt64 :=
  match (List.range 64).find? (fun i => ((x >>> i.toUInt64) &&& 1) == 1) with
  | some i => i.toUInt64
  | none   => 64

def evalBswap64 (x : UInt64) : UInt64 :=
  ((x &&& 0x00000000000000FF) <<< 56) |||
  ((x &&& 0x000000000000FF00) <<< 40) |||
  ((x &&& 0x0000000000FF0000) <<< 24) |||
  ((x &&& 0x00000000FF000000) <<< 8)  |||
  ((x &&& 0x000000FF00000000) >>> 8)  |||
  ((x &&& 0x0000FF0000000000) >>> 24) |||
  ((x &&& 0x00FF000000000000) >>> 40) |||
  ((x &&& 0xFF00000000000000) >>> 56)

def evalBswap32 (x : UInt32) : UInt64 :=
  (((x &&& 0x000000FF) <<< 24) |||
   ((x &&& 0x0000FF00) <<< 8)  |||
   ((x &&& 0x00FF0000) >>> 8)  |||
   ((x &&& 0xFF000000) >>> 24)).toUInt64

def evalAlu (op : AluOp) (a b : UInt64) : Option UInt64 :=
  match op with
  | .add64  => some (a + b)
  | .sub64  => some (a - b)
  | .and64  => some (a &&& b)
  | .or64   => some (a ||| b)
  | .xor64  => some (a ^^^ b)
  | .mul64  => some (a * b)
  | .shl64  => some (a <<< (b &&& 63))
  | .lshr64 => some (a >>> (b &&& 63))
  | .ashr64 => some (UInt64.ofBitVec (a.toBitVec.sshiftRight (b &&& 63).toNat))
  | .add32  => some (a.toUInt32 + b.toUInt32).toUInt64
  | .sub32  => some (a.toUInt32 - b.toUInt32).toUInt64
  | .and32  => some (a.toUInt32 &&& b.toUInt32).toUInt64
  | .or32   => some (a.toUInt32 ||| b.toUInt32).toUInt64
  | .xor32  => some (a.toUInt32 ^^^ b.toUInt32).toUInt64
  | .mul32  => some (a.toUInt32 * b.toUInt32).toUInt64
  | .shl32  => some (a.toUInt32 <<< (b.toUInt32 &&& 31)).toUInt64
  | .lshr32 => some (a.toUInt32 >>> (b.toUInt32 &&& 31)).toUInt64
  | .ashr32 => some (UInt32.ofBitVec (a.toUInt32.toBitVec.sshiftRight (b.toUInt32 &&& 31).toNat)).toUInt64
  | .udiv64 => if b == 0 then none else some (a / b)
  | .urem64 => if b == 0 then none else some (a % b)
  | .sdiv64 =>
    if b == 0 || (a == 0x8000000000000000 && b == 0xFFFFFFFFFFFFFFFF) then none
    else some (UInt64.ofBitVec (a.toBitVec.sdiv b.toBitVec))
  | .srem64 =>
    if b == 0 || (a == 0x8000000000000000 && b == 0xFFFFFFFFFFFFFFFF) then none
    else some (UInt64.ofBitVec (a.toBitVec.srem b.toBitVec))
  | .udiv32 => if b.toUInt32 == 0 then none else some (a.toUInt32 / b.toUInt32).toUInt64
  | .urem32 => if b.toUInt32 == 0 then none else some (a.toUInt32 % b.toUInt32).toUInt64
  | .sdiv32 =>
    let a32 := a.toUInt32
    let b32 := b.toUInt32
    if b32 == 0 || (a32 == 0x80000000 && b32 == 0xFFFFFFFF) then none
    else some (UInt32.ofBitVec (a32.toBitVec.sdiv b32.toBitVec)).toUInt64
  | .srem32 =>
    let a32 := a.toUInt32
    let b32 := b.toUInt32
    if b32 == 0 || (a32 == 0x80000000 && b32 == 0xFFFFFFFF) then none
    else some (UInt32.ofBitVec (a32.toBitVec.srem b32.toBitVec)).toUInt64
  | .clz64    => some (evalBitClz64 a)
  | .blsr64   => some (a &&& (a - 1))
  | .ctz64    => some (evalBitCtz64 a)
  | .popcnt64 => some (evalBitPopcnt64 a)
  | .clz32    =>
    let z := evalBitClz64 (a.toUInt32.toUInt64 <<< 32)
    some (if z > 32 then 32 else z)
  | .ctz32    =>
    let z := evalBitCtz64 (a.toUInt32.toUInt64 ||| 0x100000000)
    some z
  | .popcnt32 => some (evalBitPopcnt64 a.toUInt32.toUInt64)
  | .bswap64  => some (evalBswap64 a)
  | .bswap32  => some (evalBswap32 a.toUInt32)
  | .bswap16  => some (((a &&& 0xFF) <<< 8) ||| ((a >>> 8) &&& 0xFF))
  | .zext8    => some (a &&& 0xFF)
  | .zext16   => some (a &&& 0xFFFF)
  | .zext32   => some (a &&& 0xFFFFFFFF)
  | .sext8    => some (UInt64.ofBitVec ((a.toUInt8.toBitVec).signExtend 64))
  | .sext16   => some (UInt64.ofBitVec ((a.toUInt16.toBitVec).signExtend 64))
  | .sext32   => some (UInt64.ofBitVec ((a.toUInt32.toBitVec).signExtend 64))

def evalWide (op : WideOp) (a b c : UInt64) : UInt64 × UInt64 :=
  match op with
  | .addCarry64 =>
    let cin := c &&& 1
    let sum : Nat := a.toNat + b.toNat + cin.toNat
    (UInt64.ofNat sum, UInt64.ofNat (sum / 2 ^ 64))
  | .subBorrow64 =>
    let bin := c &&& 1
    let borrow : UInt64 := if a.toNat < b.toNat + bin.toNat then 1 else 0
    (a - b - bin, borrow)
  | .umulWide64 =>
    let prod : Nat := a.toNat * b.toNat
    (UInt64.ofNat prod, UInt64.ofNat (prod / 2 ^ 64))
  | .udiv128 =>
    if c.toNat < b.toNat then
      let num := a.toNat + 2^64 * c.toNat
      (UInt64.ofNat (num / b.toNat), UInt64.ofNat (num % b.toNat))
    else (0xffffffffffffffff, c)
  | .smulWide64 =>
    let prod : BitVec 128 := a.toBitVec.signExtend 128 * b.toBitVec.signExtend 128
    (UInt64.ofBitVec (prod.setWidth 64), UInt64.ofBitVec ((prod >>> 64).setWidth 64))

def evalCmp (cc : CmpCond) (is32 : Bool) (a b : UInt64) : UInt64 :=
  let res : Bool :=
    if is32 then
      let x := a.toUInt32
      let y := b.toUInt32
      match cc with
      | .eq  => x == y
      | .ne  => x != y
      | .ult => x < y
      | .ule => x ≤ y
      | .ugt => y < x
      | .uge => y ≤ x
      | .slt => x.toBitVec.slt y.toBitVec
      | .sle => x.toBitVec.sle y.toBitVec
      | .sgt => y.toBitVec.slt x.toBitVec
      | .sge => y.toBitVec.sle x.toBitVec
    else
      match cc with
      | .eq  => a == b
      | .ne  => a != b
      | .ult => a < b
      | .ule => a ≤ b
      | .ugt => b < a
      | .uge => b ≤ a
      | .slt => a.toBitVec.slt b.toBitVec
      | .sle => a.toBitVec.sle b.toBitVec
      | .sgt => b.toBitVec.slt a.toBitVec
      | .sge => b.toBitVec.sle a.toBitVec
  if res then 1 else 0

/-! ## 3. Small-Step & Fuel-Bounded `SinterModule` Semantics -/

/-- Canonical snapshot recorded at an `ObservePt` (sufficient to teleport or resume execution). -/
structure ObserveSnap where
  obsId  : UInt32
  funcId : UInt16
  blkId  : UInt16
  pc     : UInt32
  regs   : Array UInt64
  deriving Repr, Inhabited

/-- Suspended caller continuation frame (created ONLY by `call`, NEVER by `tailCall`). -/
structure CallFrame where
  callerFunc   : UInt16
  callerBlk    : UInt16
  resumePc     : UInt32
  retDst       : VReg
  callerRegs   : Array UInt64
  callerRegsHi : Array UInt64 := #[]
  deriving Repr, Inhabited

/-- Live execution state of a `SinterModule` (`regsHi` carries high 64 bits `[127:64]` of `v128` SSA registers). -/
structure ExecState where
  funcId : UInt16
  blkId  : UInt16
  pc     : UInt32
  regs   : Array UInt64
  regsHi : Array UInt64 := #[]
  frames : List CallFrame
  arenas : Array ArenaView
  snaps  : List ObserveSnap
  deriving Inhabited

inductive StepOutcome where
  | next     (st : ExecState)
  | returned (retVal : UInt64) (arenas : Array ArenaView) (snaps : List ObserveSnap)
  | trapped  (code : UInt32) (arenas : Array ArenaView) (snaps : List ObserveSnap)

@[inline] def rdReg (regs : Array UInt64) (r : VReg) : UInt64 :=
  if h : r.toNat < regs.size then regs[r.toNat] else 0

@[inline] def wrReg (regs : Array UInt64) (r : VReg) (v : UInt64) : Array UInt64 :=
  if r.toNat < regs.size then regs.set! r.toNat v else regs

theorem wrReg_size (regs : Array UInt64) (r : VReg) (v : UInt64) :
    (wrReg regs r v).size = regs.size := by
  unfold wrReg
  split <;> simp

@[inline] def wrRegHi (numRegs : Nat) (regsHi : Array UInt64) (r : VReg) (v : UInt64) : Array UInt64 :=
  let padded := if regsHi.size < numRegs then regsHi ++ Array.replicate (numRegs - regsHi.size) 0 else regsHi
  if r.toNat < padded.size then padded.set! r.toNat v else padded

def bindParams (regs : Array UInt64) (formals : List VReg) (vals : List UInt64) : Array UInt64 :=
  (formals.zip vals).foldl (fun acc (f, v) => wrReg acc f v) regs

def bindParamsHi (numRegs : Nat) (regsHi : Array UInt64) (formals : List VReg) (valsHi : List UInt64) : Array UInt64 :=
  (formals.zip valsHi).foldl (fun acc (f, v) => wrRegHi numRegs acc f v) regsHi

def tableTarget (targets : List UInt16) (fallback : UInt16) (index : UInt64) : UInt16 :=
  targets[index.toNat]?.getD fallback

theorem tableTarget_in_bounds (ts : List UInt16) (d : UInt16) (i : UInt64)
    (h : i.toNat < ts.length) : tableTarget ts d i = ts[i.toNat] := by
  simp [tableTarget, h]

theorem tableTarget_out_of_bounds (ts : List UInt16) (d : UInt16) (i : UInt64)
    (h : ts.length ≤ i.toNat) : tableTarget ts d i = d := by
  simp [tableTarget, List.getElem?_eq_none h]

/-- The instruction semantics is shared by the interpreter, indexed
    replay, and structured regions. Only the instruction source varies. -/
def stepWith (fetch : SinterFunc → Nat → Option SinterSlot) (m : SinterModule) (st : ExecState) : Option StepOutcome :=
  if hf : st.funcId.toNat < m.funcs.size then
    if hb : st.blkId.toNat < (m.funcs[st.funcId.toNat]).blocks.size then
      match fetch m.funcs[st.funcId.toNat] st.pc.toNat with
      | none => none
      | some slot =>
        match slot with
        | .const64 _ dst imm =>
          some (.next { st with pc := st.pc + 1, regs := wrReg st.regs dst imm,
                                regsHi := wrRegHi st.regs.size st.regsHi dst 0 })
        | .mov _ dst src =>
          some (.next { st with pc := st.pc + 1,
                                regs := wrReg st.regs dst (rdReg st.regs src),
                                regsHi := wrRegHi st.regs.size st.regsHi dst (rdReg st.regsHi src) })
        | .alu op dst s1 s2 =>
          match evalAlu op (rdReg st.regs s1) (rdReg st.regs s2) with
          | some v => some (.next { st with pc := st.pc + 1, regs := wrReg st.regs dst v })
          | none   => some (.trapped 1 st.arenas st.snaps)
        | .aluImm op dst s1 imm32 =>
          let imm64 := UInt64.ofBitVec ((Int32.ofBitVec imm32.toBitVec).toBitVec.signExtend 64)
          match evalAlu op (rdReg st.regs s1) imm64 with
          | some v => some (.next { st with pc := st.pc + 1, regs := wrReg st.regs dst v })
          | none   => some (.trapped 1 st.arenas st.snaps)
        | .wide op dLo dHi s1 s2 s3 =>
          let c := if s3 == noReg then 0 else rdReg st.regs s3
          let (lo, hi) := evalWide op (rdReg st.regs s1) (rdReg st.regs s2) c
          let r1 := wrReg st.regs dLo lo
          some (.next { st with pc := st.pc + 1, regs := wrReg r1 dHi hi })
        | .cmp cc is32 dst s1 s2 =>
          let v := evalCmp cc is32 (rdReg st.regs s1) (rdReg st.regs s2)
          some (.next { st with pc := st.pc + 1, regs := wrReg st.regs dst v })
        | .select _ dst cond vt vf =>
          let takeT := rdReg st.regs cond != 0
          let vLo := if takeT then rdReg st.regs vt else rdReg st.regs vf
          let vHi := if takeT then rdReg st.regsHi vt else rdReg st.regsHi vf
          some (.next { st with pc := st.pc + 1,
                                regs := wrReg st.regs dst vLo,
                                regsHi := wrRegHi st.regs.size st.regsHi dst vHi })
        | .sliceLoad w zext dst vid idx _ disp =>
          if hv : vid.toNat < st.arenas.size then
            if w == .w128 then
              let (lo, hi) := st.arenas[vid.toNat].readMasked128 (rdReg st.regs idx) disp
              some (.next { st with pc := st.pc + 1,
                                    regs := wrReg st.regs dst lo,
                                    regsHi := wrRegHi st.regs.size st.regsHi dst hi })
            else
              let val := st.arenas[vid.toNat].readMasked w zext (rdReg st.regs idx) disp
              some (.next { st with pc := st.pc + 1, regs := wrReg st.regs dst val,
                                    regsHi := wrRegHi st.regs.size st.regsHi dst 0 })
          else some (.trapped 2 st.arenas st.snaps)
        | .sliceStore w _ vid idx valReg _ disp =>
          if hv : vid.toNat < st.arenas.size then
            let view' :=
              if w == .w128 then
                st.arenas[vid.toNat].writeMasked128 (rdReg st.regs idx) disp
                  (rdReg st.regs valReg) (rdReg st.regsHi valReg)
              else
                st.arenas[vid.toNat].writeMasked w (rdReg st.regs idx) disp (rdReg st.regs valReg)
            some (.next { st with pc := st.pc + 1, arenas := st.arenas.set! vid.toNat view' })
          else some (.trapped 2 st.arenas st.snaps)
        | .atomicLoad64 d _ _ vid i _ off =>
          if hv : vid.toNat < st.arenas.size then
            let idx := ArenaView.atomicIndex (rdReg st.regs i) off
            let old := st.arenas[vid.toNat].readMasked .w64 true idx 0
            some (.next { st with pc := st.pc + 1, regs := wrReg st.regs d old })
          else some (.trapped 2 st.arenas st.snaps)
        | .atomicStore64 _ _ vid i x _ off =>
          if hv : vid.toNat < st.arenas.size then
            let idx := ArenaView.atomicIndex (rdReg st.regs i) off
            let v := st.arenas[vid.toNat].writeMasked .w64 idx 0 (rdReg st.regs x)
            some (.next { st with pc := st.pc + 1, arenas := st.arenas.set! vid.toNat v })
          else some (.trapped 2 st.arenas st.snaps)
        | .atomicCas64 d _ _ vid i x y _ off =>
          if hv : vid.toNat < st.arenas.size then
            let idx := ArenaView.atomicIndex (rdReg st.regs i) off
            let v := st.arenas[vid.toNat]
            let old := v.readMasked .w64 true idx 0
            let a := if old == rdReg st.regs x then
                st.arenas.set! vid.toNat (v.writeMasked .w64 idx 0 (rdReg st.regs y))
              else st.arenas
            some (.next { st with pc := st.pc + 1, regs := wrReg st.regs d old, arenas := a })
          else some (.trapped 2 st.arenas st.snaps)
        | .atomicRmw64 op d _ _ vid i x _ off =>
          if hv : vid.toNat < st.arenas.size then
            let idx := ArenaView.atomicIndex (rdReg st.regs i) off
            let v := st.arenas[vid.toNat]
            let old := v.readMasked .w64 true idx 0
            let next := v.writeMasked .w64 idx 0 (op.apply old (rdReg st.regs x))
            some (.next { st with pc := st.pc + 1, regs := wrReg st.regs d old,
                                  arenas := st.arenas.set! vid.toNat next })
          else some (.trapped 2 st.arenas st.snaps)
        | .atomicFence .. => some (.next { st with pc := st.pc + 1 })
        | .atomicOr64 _ vid val _ =>
          if hv : vid.toNat < st.arenas.size then
            let v := st.arenas[vid.toNat].atomicOr64 (rdReg st.regs val)
            some (.next { st with pc := st.pc + 1, arenas := st.arenas.set! vid.toNat v })
          else some (.trapped 2 st.arenas st.snaps)
        | .viewLen dst vid _ =>
          if hv : vid.toNat < st.arenas.size then
            some (.next { st with pc := st.pc + 1, regs := wrReg st.regs dst st.arenas[vid.toNat].byteLen })
          else some (.trapped 2 st.arenas st.snaps)
        | .observePt obsId _ =>
          let snap : ObserveSnap := { obsId, funcId := st.funcId, blkId := st.blkId, pc := st.pc, regs := st.regs }
          some (.next { st with pc := st.pc + 1, snaps := st.snaps ++ [snap] })
        | .call _ dst _ calleeId aOff aCnt _ =>
          if hc : calleeId.toNat < m.funcs.size then
            let callee := m.funcs[calleeId.toNat]
            if callee.blocks.size > 0 then
              let entry := callee.blocks[0]!
              match (m.funcs[st.funcId.toNat]).getArgs aOff aCnt, callee.getArgs entry.paramsOff entry.paramsCnt with
              | some actuals, some formals =>
                let argVals := actuals.map (rdReg st.regs)
                let argValsHi := actuals.map (rdReg st.regsHi)
                let calleeRegs := bindParams (Array.replicate callee.numRegs.toNat 0) formals argVals
                let calleeRegsHi := bindParamsHi callee.numRegs.toNat (Array.replicate callee.numRegs.toNat 0) formals argValsHi
                let fr : CallFrame := {
                  callerFunc := st.funcId, callerBlk := st.blkId,
                  resumePc := st.pc + 1, retDst := dst,
                  callerRegs := st.regs, callerRegsHi := st.regsHi }
                some (.next { st with
                  funcId := calleeId, blkId := 0, pc := entry.startOp,
                  regs := calleeRegs, regsHi := calleeRegsHi, frames := fr :: st.frames })
              | _, _ => none
            else none
          else none
        | .fpSimd opCode dst s1 s2 s3 imm32 =>
          let aLo := rdReg st.regs s1
          let aHi := rdReg st.regsHi s1
          let bLo := if s2 == noReg then 0 else rdReg st.regs s2
          let bHi := if s2 == noReg then 0 else rdReg st.regsHi s2
          let cLo := if s3 == noReg then 0 else rdReg st.regs s3
          let cHi := if s3 == noReg then 0 else rdReg st.regsHi s3
          match Sinter.Isa.FloatSimd.evalFpSimdCode opCode aLo aHi bLo bHi cLo cHi imm32 with
          | some (dLo, dHi) =>
            some (.next { st with pc := st.pc + 1,
                                  regs := wrReg st.regs dst dLo,
                                  regsHi := wrRegHi st.regs.size st.regsHi dst dHi })
          | none => some (.trapped 3 st.arenas st.snaps)
        | .br tgt aOff aCnt _ =>
          if ht : tgt.toNat < (m.funcs[st.funcId.toNat]).blocks.size then
            let tb := (m.funcs[st.funcId.toNat]).blocks[tgt.toNat]
            match (m.funcs[st.funcId.toNat]).getArgs aOff aCnt, (m.funcs[st.funcId.toNat]).getArgs tb.paramsOff tb.paramsCnt with
            | some actuals, some formals =>
              let vals := actuals.map (rdReg st.regs)
              let valsHi := actuals.map (rdReg st.regsHi)
              some (.next { st with blkId := tgt, pc := tb.startOp,
                                    regs := bindParams st.regs formals vals,
                                    regsHi := bindParamsHi st.regs.size st.regsHi formals valsHi })
            | _, _ => none
          else none
        | .brTable r off count fallback _ =>
          match (m.funcs[st.funcId.toNat]).getTable off count with
          | none => none
          | some ts =>
            let tgt := tableTarget ts fallback (rdReg st.regs r)
            if ht : tgt.toNat < (m.funcs[st.funcId.toNat]).blocks.size then
              let b := (m.funcs[st.funcId.toNat]).blocks[tgt.toNat]
              if b.paramsCnt == 0 then some (.next { st with blkId := tgt, pc := b.startOp })
              else none
            else none
        | .brCond cond tb tOff tCnt fb fOff fCnt _ =>
          let takeTrue := rdReg st.regs cond != 0
          let (tgt, aOff, aCnt) := if takeTrue then (tb, tOff, tCnt) else (fb, fOff, fCnt)
          if ht : tgt.toNat < (m.funcs[st.funcId.toNat]).blocks.size then
            let blkT := (m.funcs[st.funcId.toNat]).blocks[tgt.toNat]
            match (m.funcs[st.funcId.toNat]).getArgs aOff aCnt, (m.funcs[st.funcId.toNat]).getArgs blkT.paramsOff blkT.paramsCnt with
            | some actuals, some formals =>
              let vals := actuals.map (rdReg st.regs)
              let valsHi := actuals.map (rdReg st.regsHi)
              some (.next { st with blkId := tgt, pc := blkT.startOp,
                                    regs := bindParams st.regs formals vals,
                                    regsHi := bindParamsHi st.regs.size st.regsHi formals valsHi })
            | _, _ => none
          else none
        | .tailCall calleeId aOff aCnt _ =>
          if hc : calleeId.toNat < m.funcs.size then
            let callee := m.funcs[calleeId.toNat]
            if hcb : 0 < callee.blocks.size then
              let entry := callee.blocks[0]
              match (m.funcs[st.funcId.toNat]).getArgs aOff aCnt, callee.getArgs entry.paramsOff entry.paramsCnt with
              | some actuals, some formals =>
                let argVals := actuals.map (rdReg st.regs)
                let argValsHi := actuals.map (rdReg st.regsHi)
                let calleeRegs := bindParams (Array.replicate callee.numRegs.toNat 0) formals argVals
                let calleeRegsHi := bindParamsHi callee.numRegs.toNat (Array.replicate callee.numRegs.toNat 0) formals argValsHi
                -- MUST-TAIL: `st.frames` is UNCHANGED (zero stack growth)!
                some (.next { st with
                  funcId := calleeId, blkId := 0, pc := entry.startOp,
                  regs := calleeRegs, regsHi := calleeRegsHi })
              | _, _ => none
            else none
          else none
        | .ret _ valReg _ =>
          let rv := rdReg st.regs valReg
          let rvHi := rdReg st.regsHi valReg
          match st.frames with
          | [] => some (.returned rv st.arenas st.snaps)
          | fr :: rest =>
            -- wrReg_size lets the old bank die before the update.
            let restored := wrReg fr.callerRegs fr.retDst rv
            some (.next { st with
              funcId := fr.callerFunc, blkId := fr.callerBlk, pc := fr.resumePc,
              regs := restored,
              regsHi := wrRegHi restored.size fr.callerRegsHi fr.retDst rvHi,
              frames := rest })
        | .trap code =>
          some (.trapped code st.arenas st.snaps)
        | _ => none
    else none
  else none

/-- Single small-step transition of `SinterModule`. -/
def stepState := stepWith SinterFunc.getSlot?

/-- **Must-Tail Constant-Stack Theorem:**
    Whenever `st` stands at a `tailCall` slot and `stepState m st = some (.next st')`,
    `st'.frames = st.frames` (strictly zero stack-frame growth). -/
theorem stepState_tailCall_frames_eq (m : SinterModule) (st st' : ExecState)
    {calleeId aOff : UInt16} {aCnt : UInt8} {tokIn : VReg}
    (hf : st.funcId.toNat < m.funcs.size)
    (hb : st.blkId.toNat < m.funcs[st.funcId.toNat].blocks.size)
    (hslot : m.funcs[st.funcId.toNat].getSlot? st.pc.toNat = some (.tailCall calleeId aOff aCnt tokIn))
    (hstep : stepState m st = some (.next st')) :
    st'.frames = st.frames := by
  unfold stepState stepWith at hstep
  simp only [hf, hb, ↓reduceDIte, hslot] at hstep
  split at hstep
  · split at hstep
    · split at hstep
      · injection hstep with h1
        injection h1 with h2
        rw [← h2]
      · contradiction
    · contradiction
  · contradiction

/-- **All-Steps Arena Well-Formedness Preservation Theorem:**
    Every transition of `stepState` preserves `ArenaView.wf` across all arenas. -/
theorem stepState_preserves_arenas_wf (m : SinterModule) (st st' : ExecState)
    (hwf : ∀ i (hi : i < st.arenas.size), st.arenas[i].wf = true)
    (hstep : stepState m st = some (.next st')) :
    ∀ i (hi : i < st'.arenas.size), st'.arenas[i].wf = true := by
  have heq : st'.arenas = st.arenas ∨
      (∃ (vid : UInt16) (hv : vid.toNat < st.arenas.size) (v' : ArenaView),
        v'.wf = true ∧ st'.arenas = st.arenas.set! vid.toNat v') := by
    unfold stepState stepWith at hstep
    by_cases hf : st.funcId.toNat < m.funcs.size
    · rw [dite_eq_left hf] at hstep
      by_cases hb : st.blkId.toNat < (m.funcs[st.funcId.toNat]).blocks.size
      · rw [dite_eq_left hb] at hstep
        cases hslot : (m.funcs[st.funcId.toNat]).getSlot? st.pc.toNat with
        | none => rw [hslot] at hstep; nomatch hstep
        | some slot =>
          rw [hslot] at hstep
          dsimp only at hstep
          cases slot <;> dsimp only at hstep
          case const64 | mov | wide | cmp | select | observePt | atomicFence =>
            injection hstep with h1; injection h1 with h2; subst h2; exact Or.inl rfl
          case alu | aluImm =>
            cases hEv : evalAlu _ _ _ <;> rw [hEv] at hstep
            · nomatch hstep
            · injection hstep with h1; injection h1 with h2; subst h2; exact Or.inl rfl
          case fpSimd =>
            cases hFp : Sinter.Isa.FloatSimd.evalFpSimdCode _ _ _ _ _ _ _ _ <;> rw [hFp] at hstep
            · nomatch hstep
            · rcases ‹_ × _› with ⟨_, _⟩
              injection hstep with h1; injection h1 with h2; subst h2; exact Or.inl rfl
          case sliceLoad w _ _ vid _ _ _ =>
            by_cases hv : vid.toNat < st.arenas.size
            · rw [dite_eq_left hv] at hstep
              cases hw : (w == .w128) <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at hstep
              · injection hstep with h1; injection h1 with h2; subst h2; exact Or.inl rfl
              · injection hstep with h1; injection h1 with h2; subst h2; exact Or.inl rfl
            · rw [dite_eq_right hv] at hstep; nomatch hstep
          case atomicCas64 _ _ _ vid _ _ _ _ _ =>
            by_cases hv : vid.toNat < st.arenas.size
            · rw [dite_eq_left hv] at hstep
              injection hstep with h1; injection h1 with h2; subst h2
              dsimp only
              split
              · exact Or.inr ⟨vid, hv, _, ArenaView.writeMasked_preserves_wf _ (hwf vid.toNat hv) _ _ _ _, rfl⟩
              · exact Or.inl rfl
            · rw [dite_eq_right hv] at hstep; nomatch hstep
          case atomicOr64 _ vid val _ | atomicStore64 _ _ vid _ _ _ _ | atomicRmw64 _ _ _ _ vid _ _ _ _ =>
            by_cases hv : vid.toNat < st.arenas.size
            · rw [dite_eq_left hv] at hstep
              injection hstep with h1; injection h1 with h2; subst h2
              exact Or.inr ⟨vid, hv, _, ArenaView.writeMasked_preserves_wf _ (hwf vid.toNat hv) _ _ _ _, rfl⟩
            · rw [dite_eq_right hv] at hstep; nomatch hstep
          case viewLen _ vid _ | atomicLoad64 _ _ _ vid _ _ _ =>
            by_cases hv : vid.toNat < st.arenas.size
            · rw [dite_eq_left hv] at hstep
              injection hstep with h1; injection h1 with h2; subst h2; exact Or.inl rfl
            · rw [dite_eq_right hv] at hstep; nomatch hstep
          case sliceStore w _ vid idx valReg _ disp =>
            by_cases hv : vid.toNat < st.arenas.size
            · rw [dite_eq_left hv] at hstep
              injection hstep with h1; injection h1 with h2; subst h2
              refine Or.inr ⟨vid, hv, _, ?_, rfl⟩
              by_cases hw128 : w == .w128
              · simp [hw128, ArenaView.writeMasked128_preserves_wf _ (hwf vid.toNat hv)]
              · simp [hw128, ArenaView.writeMasked_preserves_wf _ (hwf vid.toNat hv)]
            · rw [dite_eq_right hv] at hstep; nomatch hstep
          case call _ _ _ calleeId aOff aCnt _ =>
            by_cases hc : calleeId.toNat < m.funcs.size
            · rw [dite_eq_left hc] at hstep
              by_cases hcb : (m.funcs[calleeId.toNat]).blocks.size > 0
              · rw [ite_eq_left hcb] at hstep
                cases hA1 : (m.funcs[st.funcId.toNat]).getArgs aOff aCnt <;>
                cases hA2 : (m.funcs[calleeId.toNat]).getArgs _ _ <;>
                rw [hA1, hA2] at hstep
                · nomatch hstep
                · nomatch hstep
                · nomatch hstep
                · injection hstep with h1; injection h1 with h2; subst h2; exact Or.inl rfl
              · rw [ite_eq_right hcb] at hstep; nomatch hstep
            · rw [dite_eq_right hc] at hstep; nomatch hstep
          case br tgt aOff aCnt _ =>
            by_cases ht : tgt.toNat < (m.funcs[st.funcId.toNat]).blocks.size
            · rw [dite_eq_left ht] at hstep
              cases hA1 : (m.funcs[st.funcId.toNat]).getArgs aOff aCnt <;>
              cases hA2 : (m.funcs[st.funcId.toNat]).getArgs _ _ <;>
              rw [hA1, hA2] at hstep
              · nomatch hstep
              · nomatch hstep
              · nomatch hstep
              · injection hstep with h1; injection h1 with h2; subst h2; exact Or.inl rfl
            · rw [dite_eq_right ht] at hstep; nomatch hstep
          case brTable =>
            split at hstep
            · contradiction
            · split at hstep
              · split at hstep
                · injection hstep with h1; injection h1 with h2; subst h2; exact Or.inl rfl
                · contradiction
              · contradiction
          case brCond cond tb tOff tCnt fb fOff fCnt _ =>
            cases hC : (rdReg st.regs cond != 0) <;> simp only [hC, Bool.false_eq_true, ↓reduceIte] at hstep
            · by_cases ht : fb.toNat < (m.funcs[st.funcId.toNat]).blocks.size
              · rw [dite_eq_left ht] at hstep
                cases hA1 : (m.funcs[st.funcId.toNat]).getArgs fOff fCnt <;>
                cases hA2 : (m.funcs[st.funcId.toNat]).getArgs _ _ <;>
                rw [hA1, hA2] at hstep
                · nomatch hstep
                · nomatch hstep
                · nomatch hstep
                · injection hstep with h1; injection h1 with h2; subst h2; exact Or.inl rfl
              · rw [dite_eq_right ht] at hstep; nomatch hstep
            · by_cases ht : tb.toNat < (m.funcs[st.funcId.toNat]).blocks.size
              · rw [dite_eq_left ht] at hstep
                cases hA1 : (m.funcs[st.funcId.toNat]).getArgs tOff tCnt <;>
                cases hA2 : (m.funcs[st.funcId.toNat]).getArgs _ _ <;>
                rw [hA1, hA2] at hstep
                · nomatch hstep
                · nomatch hstep
                · nomatch hstep
                · injection hstep with h1; injection h1 with h2; subst h2; exact Or.inl rfl
              · rw [dite_eq_right ht] at hstep; nomatch hstep
          case tailCall calleeId aOff aCnt _ =>
            by_cases hc : calleeId.toNat < m.funcs.size
            · rw [dite_eq_left hc] at hstep
              by_cases hcb : 0 < (m.funcs[calleeId.toNat]).blocks.size
              · rw [dite_eq_left hcb] at hstep
                cases hA1 : (m.funcs[st.funcId.toNat]).getArgs aOff aCnt <;>
                cases hA2 : (m.funcs[calleeId.toNat]).getArgs _ _ <;>
                rw [hA1, hA2] at hstep
                · nomatch hstep
                · nomatch hstep
                · nomatch hstep
                · injection hstep with h1; injection h1 with h2; subst h2; exact Or.inl rfl
              · rw [dite_eq_right hcb] at hstep; nomatch hstep
            · rw [dite_eq_right hc] at hstep; nomatch hstep
          case ret _ _ _ =>
            cases hF : st.frames <;> rw [hF] at hstep
            · nomatch hstep
            · injection hstep with h1; injection h1 with h2; subst h2; exact Or.inl rfl
          case trap | shapeGuard | shapeLoad | shapeStore =>
            nomatch hstep
      · rw [dite_eq_right hb] at hstep; nomatch hstep
    · rw [dite_eq_right hf] at hstep; nomatch hstep
  rcases heq with hsame | ⟨vid, hv, v', hvWf, hsetEq⟩
  · rw [hsame]; exact hwf
  · rw [hsetEq]
    intro i hi
    simp only [Array.size_set!] at hi
    by_cases hvi : vid.toNat = i
    · subst hvi
      have hget : (st.arenas.set! vid.toNat v')[vid.toNat]'(by simp [hv]) = v' := by
        change (st.arenas.setIfInBounds vid.toNat _)[vid.toNat]'(by simp [hv]) = _
        simp [Array.getElem_setIfInBounds, hv]
      rw [hget]
      exact hvWf
    · have hget : (st.arenas.set! vid.toNat v')[i]'(by simp [hi]) = st.arenas[i]'hi := by
        change (st.arenas.setIfInBounds vid.toNat _)[i]'(by simp [hi]) = _
        exact Array.getElem_setIfInBounds_ne hi hvi
      rw [hget]
      exact hwf i hi

/-- Fuel-bounded module evaluator from entry procedure `m.entryFunc`. -/
def runSteps (fuel : Nat) (m : SinterModule) (st : ExecState) : Option (StepOutcome) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match stepState m st with
    | none => none
    | some (.next st') => runSteps fuel' m st'
    | some done => some done

def evalModule (fuel : Nat) (m : SinterModule) (args : List UInt64) (arenas : Array ArenaView) :
    Option StepOutcome :=
  if hf : m.entryFunc.toNat < m.funcs.size then
    let fn := m.funcs[m.entryFunc.toNat]
    if hb : 0 < fn.blocks.size then
      let b0 := fn.blocks[0]
      match fn.getArgs b0.paramsOff b0.paramsCnt with
      | some formals =>
        if formals.length == args.length then
          let regs0 := bindParams (Array.replicate fn.numRegs.toNat 0) formals args
          runSteps fuel m {
            funcId := m.entryFunc, blkId := 0, pc := b0.startOp,
            regs := regs0, frames := [], arenas, snaps := [] }
        else none
      | none => none
    else none
  else none

/-! ## 4. Concrete Inhabited Multi-Step Execution Witness (`Rule 14`) -/

/-- Two-procedure inhabited module:
    - `proc 0` (`sum_arena_loop`): loops over `n` 64-bit words in `view 0` with an `ObservePt` on
      every loop iteration, accumulates their sum + writes running total to `view 0` (`tok → tok'`),
      and at `i == n` performs a must-tail call (`tailCall`) to `proc 1` (`finalize_tag`)!
    - `proc 1` (`finalize_tag`): adds `1000` and returns. -/
def sampleLoopFunc : SinterFunc :=
  SinterFunc.ofSlots "sum_arena_loop" 1 .i64
    #[.i64, .tok, .i64, .i64,
      .i64, .i64, .tok, .i64,
      .tok, .i64, .i64, .i64, .tok, .i64,
      .tok]
    #[{ startOp := 0,  endOp := 3,  paramsOff := 0, paramsCnt := 1, tokParam := 1 },
      { startOp := 3,  endOp := 6,  paramsOff := 3, paramsCnt := 2, tokParam := 6 },
      { startOp := 6,  endOp := 12, paramsOff := 5, paramsCnt := 0, tokParam := 8 },
      { startOp := 12, endOp := 13, paramsOff := 5, paramsCnt := 0, tokParam := 14 }]
    #[.const64 .i64 2 0,
      .const64 .i64 3 0,
      .br 1 1 2 1,
      .observePt 7 6,
      .cmp .ult false 7 4 0,
      .brCond 7 2 5 0 3 5 0 6,
      .aluImm .shl64 9 4 3,
      .sliceLoad .w64 true 10 0 9 8 0,
      .alu .add64 11 5 10,
      .sliceStore .w64 12 0 2 11 8 24,
      .aluImm .add64 13 4 1,
      .br 1 5 2 12,
      .tailCall 1 7 1 14]
    #[0, 2, 3, 4, 5, 13, 11, 5]

def sampleFinalizeFunc : SinterFunc :=
  SinterFunc.ofSlots "finalize_tag" 1 .i64
    #[.i64, .tok, .i64]
    #[{ startOp := 0, endOp := 2, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.aluImm .add64 2 0 1000,
      .ret .i64 2 1]
    #[0]

def sampleTailLoopModule : SinterModule :=
  { funcs := #[sampleLoopFunc, sampleFinalizeFunc], entryFunc := 0 }

def sampleArena0 : ArenaView :=
  let b := ByteArray.mk { toList := List.replicate 48 0 }
  let b := baWriteU64LE b 0 10
  let b := baWriteU64LE b 8 20
  let b := baWriteU64LE b 16 30
  { basePtr := 0x10000, maskPow2Minus1 := 31, byteLen := 32, bytes := b }

set_option maxRecDepth 4096 in
theorem sampleTailLoopModule_wf :
    checkModuleWf sampleTailLoopModule = true := rfl

set_option maxRecDepth 4096 in
theorem sampleArena0_wf :
    sampleArena0.wf = true := rfl

set_option maxRecDepth 8192 in
/-- Multi-step inhabited evaluation witness: sums `[10, 20, 30] = 60`, stores `60` at offset `24`,
    records `4` loop-header `ObservePt` snapshots, tail-calls `finalize_tag` (`60 + 1000 = 1060`),
    and returns `1060`! -/
theorem sampleTailLoopModule_eval :
    (match evalModule 48 sampleTailLoopModule [3] #[sampleArena0] with
     | some (.returned rv arenas snaps) =>
       rv == 1060 && baReadU64LE arenas[0]!.bytes 24 == 60 && snaps.length == 4
     | _ => false) = true := rfl

end Sinter.Ir
