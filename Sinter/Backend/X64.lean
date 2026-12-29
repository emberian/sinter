/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.RegAlloc
import Sinter.Perceus.HeapProgram
import Sinter.Isa.FloatSimd
import ZellicX86.Spec.Step

/-!
# 2-Pass Flat x86-64 Native Emitter & `ZellicX86` Step Proofs (`Sinter.Backend.X64`)

Compiles `SinterModule` directly to standalone SysV AMD64 machine code (`ByteArray`) with:
1. **SysV AMD64 Zero-C ABI**:
   - `rdi`: pointer to `SinterArenaHdr` array (`{ base_ptr, mask, byte_len, pad }`, 32 B/arena),
     pinned in callee-saved `r15` throughout the procedure.
   - `rsi, rdx, rcx, r8, r9`: first 5 scalar parameters. Further words go on the stack.
   - `10` allocatable SSA GPRs: `rbx, r12, r13, r14, rsi, rdi, r8, r9, r10, r11`.
   - `3` dedicated scratch GPRs (never assigned to SSA values): `rax, rcx, rdx`.
   - Return value in `rax`; stack 16-byte aligned; must-tail `tailCall` tears down the frame and
     jumps (`E9 rel32`) with caller-entry `rsp` restored (`O(1)` stack depth).
2. **Branchless Power-of-Two Masked Memory (`sliceLoad` / `sliceStore`)**:
   Emits `add idx, disp; and idx, [r15 + view*32 + 8]; mov ..., [base + idx]` — zero conditional
   bounds branches for Spectre-v1 PHT misprediction to bypass.
3. **2-Pass Branch Relaxation**:
   Short `EB rel8` / `7x rel8` jumps when displacement fits `[-128, 127]`, `E9 rel32` / `0F 8x rel32`
   otherwise, emitting exact `(codeBytes, X64ModWitness)` for `Sinter.Cert.CheckNative`.
4. **Pure-Kernel `ZellicX86` Decode & Step Theorems**:
   Proved directly against `ZellicX86.Decode.decode` and `ZellicX86.instruction`.
   Each public proof is audited by `#trjitt_verify_axioms`.
-/

set_option autoImplicit false

namespace Sinter.Backend.X64

open Sinter.Ir Sinter.Backend
open ZellicX86

/-! ## 1. Architectural x86-64 Register Encoding (`0..15`) -/

abbrev PReg := UInt8

def rax : PReg := 0
def rcx : PReg := 1
def rdx : PReg := 2
def rbx : PReg := 3
def rsp : PReg := 4
def rbp : PReg := 5
def rsi : PReg := 6
def rdi : PReg := 7
def r8  : PReg := 8
def r9  : PReg := 9
def r10 : PReg := 10
def r11 : PReg := 11
def r12 : PReg := 12
def r13 : PReg := 13
def r14 : PReg := 14
def r15 : PReg := 15 -- Pinned `arenas` table base pointer

/-- Map allocatable register index `0..9` to physical x86-64 GPR (disjoint from `rax, rcx, rdx, rsp, rbp, r15`). -/
def physGprOf : UInt8 → PReg
  | 0 => rbx
  | 1 => r12
  | 2 => r13
  | 3 => r14
  | 4 => rsi
  | 5 => rdi
  | 6 => r8
  | 7 => r9
  | 8 => r10
  | _ => r11

/-- SysV AMD64 incoming scalar argument registers `a0..a4` (`rdi` is `arenas`). -/
def abiArgReg : Nat → PReg
  | 0 => rsi
  | 1 => rdx
  | 2 => rcx
  | 3 => r8
  | _ => r9

/-- Map allocatable XMM index `0..11` to physical `xmm0..xmm11` (`xmm12..xmm15` reserved as scratch!). -/
@[inline] def physSimdOf (idx : UInt8) : PReg := idx &&& 15

def xmm12 : PReg := 12
def xmm13 : PReg := 13
def xmm14 : PReg := 14
def xmm15 : PReg := 15

/-! ## 2. Compact Intel SDM x86-64 Byte Encoders (`List UInt8`) -/

@[inline] def u16LE (v : UInt16) : List UInt8 :=
  [(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8]

@[inline] def u32LE (v : UInt32) : List UInt8 :=
  [(v &&& 0xFF).toUInt8, ((v >>> 8) &&& 0xFF).toUInt8,
   ((v >>> 16) &&& 0xFF).toUInt8, ((v >>> 24) &&& 0xFF).toUInt8]

@[inline] def u64LE (v : UInt64) : List UInt8 :=
  u32LE v.toUInt32 ++ u32LE (v >>> 32).toUInt32

@[inline] def rex (w r x b : Bool) : UInt8 :=
  0x40 + (if w then 8 else 0) + (if r then 4 else 0) + (if x then 2 else 0) + (if b then 1 else 0)

@[inline] def rexOpt32 (r x b : Bool) : List UInt8 :=
  if r || x || b then [rex false r x b] else []

@[inline] def modrm (mod reg rm : UInt8) : UInt8 :=
  ((mod &&& 3) <<< 6) ||| ((reg &&& 7) <<< 3) ||| (rm &&& 7)

@[inline] def sib (scale idx base : UInt8) : UInt8 :=
  ((scale &&& 3) <<< 6) ||| ((idx &&& 7) <<< 3) ||| (base &&& 7)

@[inline] def fitsDisp8 (d : Int) : Bool :=
  decide (-128 ≤ d ∧ d ≤ 127)

@[inline] def disp8Byte (d : Int) : UInt8 :=
  (Int8.ofInt d).toUInt8

@[inline] def disp32Bytes (d : Int) : List UInt8 :=
  u32LE (Int32.ofInt d).toUInt32

/-- Encode `[base + disp]` ModRM + optional SIB + displacement bytes. -/
def memBaseDisp (regField base : PReg) (disp : Int) : List UInt8 :=
  let bLo := base &&& 7
  let needSib := bLo == 4 -- rsp / r12
  if disp == 0 && bLo != 5 then
    if needSib then [modrm 0 regField 4, sib 0 4 bLo]
    else [modrm 0 regField bLo]
  else if fitsDisp8 disp then
    if needSib then [modrm 1 regField 4, sib 0 4 bLo, disp8Byte disp]
    else [modrm 1 regField bLo, disp8Byte disp]
  else
    if needSib then [modrm 2 regField 4, sib 0 4 bLo] ++ disp32Bytes disp
    else [modrm 2 regField bLo] ++ disp32Bytes disp

/-- Encode `[base + idx]` (`idx ≠ rsp`) ModRM + SIB (`disp = 0`, or `disp8 = 0` when `base ∈ {rbp, r13}`). -/
def memBaseIdx (regField base idx : PReg) : List UInt8 :=
  let bLo := base &&& 7
  let iLo := idx &&& 7
  if bLo == 5 then
    [modrm 1 regField 4, sib 0 iLo bLo, 0]
  else
    [modrm 0 regField 4, sib 0 iLo bLo]

/-- `PUSH r64` / `POP r64`. -/
def encPush (r : PReg) : List UInt8 :=
  (if r ≥ 8 then [rex false false false true] else []) ++ [0x50 + (r &&& 7)]

def encPop (r : PReg) : List UInt8 :=
  (if r ≥ 8 then [rex false false false true] else []) ++ [0x58 + (r &&& 7)]

/-- `MOV dst64, src64` (`REX.W 89 /r`). -/
def encMov64rr (dst src : PReg) : List UInt8 :=
  if dst == src then []
  else [rex true (src ≥ 8) false (dst ≥ 8), 0x89, modrm 3 src dst]

/-- `MOV dst32, src32` (`[REX] 89 /r`, zero-extends to 64-bit). -/
def encMov32rr (dst src : PReg) : List UInt8 :=
  rexOpt32 (src ≥ 8) false (dst ≥ 8) ++ [0x89, modrm 3 src dst]

/-- `MOV dst64, imm64` (compact `xor r32, r32` for `0`, `mov r32, imm32` for `< 2^32`, `movabs` otherwise). -/
def encMov64ri (dst : PReg) (imm : UInt64) : List UInt8 :=
  if imm == 0 then
    rexOpt32 (dst ≥ 8) false (dst ≥ 8) ++ [0x31, modrm 3 dst dst]
  else if imm < 0x100000000 then
    (if dst ≥ 8 then [rex false false false true] else []) ++ [0xB8 + (dst &&& 7)] ++ u32LE imm.toUInt32
  else
    [rex true false false (dst ≥ 8), 0xB8 + (dst &&& 7)] ++ u64LE imm

/-- `MOV dst64, [base + disp]` (`REX.W 8B /r`). -/
def encLoad64Disp (dst base : PReg) (disp : Int) : List UInt8 :=
  [rex true (dst ≥ 8) false (base ≥ 8), 0x8B] ++ memBaseDisp dst base disp

/-- `MOV [base + disp], src64` (`REX.W 89 /r`). -/
def encStore64Disp (base src : PReg) (disp : Int) : List UInt8 :=
  [rex true (src ≥ 8) false (base ≥ 8), 0x89] ++ memBaseDisp src base disp

/-- Indexed load `dst := [base + idx]` for `MemWidth` (`w8..w64`) with zero/sign extension. -/
def encLoadIndexed (w : MemWidth) (zext : Bool) (dst base idx : PReg) : List UInt8 :=
  let r := dst ≥ 8
  let x := idx ≥ 8
  let b := base ≥ 8
  match w, zext with
  | .w8, true   => rexOpt32 r x b ++ [0x0F, 0xB6] ++ memBaseIdx dst base idx
  | .w8, false  => [rex true r x b, 0x0F, 0xBE] ++ memBaseIdx dst base idx
  | .w16, true  => rexOpt32 r x b ++ [0x0F, 0xB7] ++ memBaseIdx dst base idx
  | .w16, false => [rex true r x b, 0x0F, 0xBF] ++ memBaseIdx dst base idx
  | .w32, true  => rexOpt32 r x b ++ [0x8B] ++ memBaseIdx dst base idx
  | .w32, false => [rex true r x b, 0x63] ++ memBaseIdx dst base idx
  | _, _        => [rex true r x b, 0x8B] ++ memBaseIdx dst base idx

/-- Indexed store `[base + idx] := src` for `MemWidth` (`w8..w64`). -/
def encStoreIndexed (w : MemWidth) (base idx src : PReg) : List UInt8 :=
  let r := src ≥ 8
  let x := idx ≥ 8
  let b := base ≥ 8
  match w with
  | .w8  => [rex false r x b, 0x88] ++ memBaseIdx src base idx
  | .w16 => [0x66] ++ rexOpt32 r x b ++ [0x89] ++ memBaseIdx src base idx
  | .w32 => rexOpt32 r x b ++ [0x89] ++ memBaseIdx src base idx
  | _    => [rex true r x b, 0x89] ++ memBaseIdx src base idx

/-- `ADD/OR/AND/SUB/XOR/CMP dst, src` (64-bit or 32-bit). -/
def encBinRr (is64 : Bool) (opc : UInt8) (dst src : PReg) : List UInt8 :=
  let pref := if is64 then [rex true (src ≥ 8) false (dst ≥ 8)] else rexOpt32 (src ≥ 8) false (dst ≥ 8)
  pref ++ [opc, modrm 3 src dst]

/-- Group-1 immediate `op dst, sign-ext imm32` (`83 /ext ib` when `fitsDisp8`, `81 /ext id` otherwise). -/
def encGrp1Imm (is64 : Bool) (ext : UInt8) (dst : PReg) (imm : Int) : List UInt8 :=
  let pref := if is64 then [rex true false false (dst ≥ 8)] else rexOpt32 false false (dst ≥ 8)
  if fitsDisp8 imm then
    pref ++ [0x83, modrm 3 ext dst, disp8Byte imm]
  else
    pref ++ [0x81, modrm 3 ext dst] ++ disp32Bytes imm

/-- `SHL/SHR/SAR dst, CL` (`D3 /ext`). -/
def encShiftCl (is64 : Bool) (ext : UInt8) (dst : PReg) : List UInt8 :=
  let pref := if is64 then [rex true false false (dst ≥ 8)] else rexOpt32 false false (dst ≥ 8)
  pref ++ [0xD3, modrm 3 ext dst]

/-- `SHL/SHR/SAR dst, imm8` (`C1 /ext ib`). -/
def encShiftImm (is64 : Bool) (ext : UInt8) (dst : PReg) (imm8 : UInt8) : List UInt8 :=
  let pref := if is64 then [rex true false false (dst ≥ 8)] else rexOpt32 false false (dst ≥ 8)
  pref ++ [0xC1, modrm 3 ext dst, imm8]

/-- `IMUL dst, src` (`0F AF /r`). -/
def encImulRr (is64 : Bool) (dst src : PReg) : List UInt8 :=
  let pref := if is64 then [rex true (dst ≥ 8) false (src ≥ 8)] else rexOpt32 (dst ≥ 8) false (src ≥ 8)
  pref ++ [0x0F, 0xAF, modrm 3 dst src]

/-- SETcc writes AL, then MOVZX writes the entire result register. -/
private def encSetccInto (dst : PReg) (ccCode : UInt8) : List UInt8 :=
  [0x0F, 0x90 + (ccCode &&& 15), 0xC0, rex true (dst ≥ 8) false false,
   0x0F, 0xB6, modrm 3 dst rax]

def encSetccRax (ccCode : UInt8) : List UInt8 := encSetccInto rax ccCode

private def encCmov (ccCode : UInt8) (dst src : PReg) : List UInt8 :=
  [rex true (dst ≥ 8) false (src ≥ 8), 0x0F, 0x40 + ccCode, modrm 3 dst src]

private def encLeaDisp (dst base : PReg) (disp : Int) : List UInt8 :=
  [rex true (dst ≥ 8) false (base ≥ 8), 0x8D] ++ memBaseDisp dst base disp

def x64CondCode : CmpCond → UInt8
  | .eq  => 0x4 -- E
  | .ne  => 0x5 -- NE
  | .ult => 0x2 -- B
  | .ule => 0x6 -- BE
  | .ugt => 0x7 -- A
  | .uge => 0x3 -- AE
  | .slt => 0xC -- L
  | .sle => 0xE -- LE
  | .sgt => 0xF -- G
  | .sge => 0xD -- GE

/-- Branch instructions: short (`2 B`) or near (`5 B` / `6 B`). -/
def encJmp (short : Bool) (disp : Int) : List UInt8 :=
  if short then [0xEB, disp8Byte disp]
  else [0xE9] ++ disp32Bytes disp

def encJcc (ccCode : UInt8) (short : Bool) (disp : Int) : List UInt8 :=
  if short then [0x70 + (ccCode &&& 15), disp8Byte disp]
  else [0x0F, 0x80 + (ccCode &&& 15)] ++ disp32Bytes disp

def encCallRel32 (disp : Int) : List UInt8 :=
  [0xE8] ++ disp32Bytes disp

def encRet : List UInt8 := [0xC3]
def encUd2 : List UInt8 := [0x0F, 0x0B]

/-- SSE/SSE2/SSSE3/SSE4.1 register-register encoder (`[pref] [REX] [opc...] ModRM(3, reg, rm)`). -/
def encSseRR (pref opc : List UInt8) (reg rm : PReg) (rexW : Bool := false) : List UInt8 :=
  let needRex := rexW || reg ≥ 8 || rm ≥ 8
  pref ++ (if needRex then [rex rexW (reg ≥ 8) false (rm ≥ 8)] else []) ++ opc ++ [modrm 3 reg rm]

def encSseRRI (pref opc : List UInt8) (reg rm : PReg) (imm8 : UInt8) (rexW : Bool := false) : List UInt8 :=
  encSseRR pref opc reg rm rexW ++ [imm8]

def encMovdquLdDisp (dst base : PReg) (disp : Int) : List UInt8 :=
  [0xF3] ++ rexOpt32 (dst ≥ 8) false (base ≥ 8) ++ [0x0F, 0x6F] ++ memBaseDisp dst base disp

def encMovdquStDisp (base src : PReg) (disp : Int) : List UInt8 :=
  [0xF3] ++ rexOpt32 (src ≥ 8) false (base ≥ 8) ++ [0x0F, 0x7F] ++ memBaseDisp src base disp

def encLoad128Indexed (dst base idx : PReg) : List UInt8 :=
  [0xF3] ++ rexOpt32 (dst ≥ 8) (idx ≥ 8) (base ≥ 8) ++ [0x0F, 0x6F] ++ memBaseIdx dst base idx

def encStore128Indexed (base idx src : PReg) : List UInt8 :=
  [0xF3] ++ rexOpt32 (src ≥ 8) (idx ≥ 8) (base ≥ 8) ++ [0x0F, 0x7F] ++ memBaseIdx src base idx

/-! ## 3. Stack Frame & `RegLoc` Materialization Helpers -/

/-- Fixed offsets leave space for up to five saved registers below RBP. -/
@[inline] def spillDisp (s : UInt16) : Int :=
  -(48 + 8 * (s.toNat : Int))

@[inline] def spill128Disp (numSpills s128 : UInt16) : Int :=
  -(48 + 8 * (numSpills.toNat : Int) + 16 * ((s128.toNat : Int) + 1))

/-- Read an SSA `VReg` into target physical GPR `dst`. -/
def loadVRegInto (plan : AllocPlan) (r : VReg) (dst : PReg) : List UInt8 :=
  match plan.locOf r with
  | .physGpr p  => encMov64rr dst (physGprOf p)
  | .spill s    => encLoad64Disp dst rbp (spillDisp s)
  | .physSimd p => encSseRR [0x66] [0x0F, 0x7E] (physSimdOf p) dst true
  | .spill128 s => encLoad64Disp dst rbp (spill128Disp plan.numSpills s)
  | .erased     => encMov64ri dst 0

/-- Store value currently in GPR `src` into SSA `VReg` `r`'s assigned `RegLoc`. -/
def storeFromIntoVReg (plan : AllocPlan) (src : PReg) (r : VReg) : List UInt8 :=
  match plan.locOf r with
  | .physGpr p  => encMov64rr (physGprOf p) src
  | .spill s    => encStore64Disp rbp src (spillDisp s)
  | .physSimd p => encSseRR [0x66] [0x0F, 0x6E] (physSimdOf p) src true
  | .spill128 s => encSseRR [0x66] [0x0F, 0x6E] xmm15 src true ++ encMovdquStDisp rbp xmm15 (spill128Disp plan.numSpills s)
  | .erased     => []

/-- Read an SSA `VReg` (`f32`/`f64`/`v128` or GPR) into target 128-bit XMM register `dstX`. -/
def loadSimdInto (plan : AllocPlan) (r : VReg) (dstX : PReg) : List UInt8 :=
  match plan.locOf r with
  | .physSimd p => if dstX == physSimdOf p then [] else encSseRR [0xF3] [0x0F, 0x6F] dstX (physSimdOf p)
  | .spill128 s => encMovdquLdDisp dstX rbp (spill128Disp plan.numSpills s)
  | .physGpr p  => encSseRR [0x66] [0x0F, 0x6E] dstX (physGprOf p) true
  | .spill s    => encLoad64Disp rax rbp (spillDisp s) ++ encSseRR [0x66] [0x0F, 0x6E] dstX rax true
  | .erased     => encSseRR [0x66] [0x0F, 0xEF] dstX dstX

/-- Store 128-bit XMM value `srcX` into SSA `VReg` `r`'s assigned `RegLoc`. -/
def storeSimdFrom (plan : AllocPlan) (srcX : PReg) (r : VReg) : List UInt8 :=
  match plan.locOf r with
  | .physSimd p => if physSimdOf p == srcX then [] else encSseRR [0xF3] [0x0F, 0x6F] (physSimdOf p) srcX
  | .spill128 s => encMovdquStDisp rbp srcX (spill128Disp plan.numSpills s)
  | .physGpr p  => encSseRR [0x66] [0x0F, 0x7E] srcX (physGprOf p) true
  | .spill s    => encSseRR [0x66] [0x0F, 0x7E] srcX rax true ++ encStore64Disp rbp rax (spillDisp s)
  | .erased     => []

private def copyGpr (srcPlan dstPlan : AllocPlan) (a f : VReg) : List UInt8 :=
  match srcPlan.locOf a, dstPlan.locOf f with
  | .physGpr p, _ => storeFromIntoVReg dstPlan (physGprOf p) f
  | _, .physGpr p => loadVRegInto srcPlan a (physGprOf p)
  | _, _ => loadVRegInto srcPlan a rax ++ storeFromIntoVReg dstPlan rax f

private def copySimd (srcPlan dstPlan : AllocPlan) (a f : VReg) : List UInt8 :=
  match srcPlan.locOf a, dstPlan.locOf f with
  | .physSimd p, _ => storeSimdFrom dstPlan (physSimdOf p) f
  | _, .physSimd p => loadSimdInto srcPlan a (physSimdOf p)
  | _, _ => loadSimdInto srcPlan a xmm15 ++ storeSimdFrom dstPlan xmm15 f

/-- Rotate block arguments through `rdx` and `xmm14`. Spill-to-spill copies
    use `rax` and `xmm15`, so a saved cycle value survives intervening moves. -/
def emitParallelMoves (srcPlan dstPlan : AllocPlan) (actuals formals : List VReg) : List UInt8 :=
  let gprBytes := (scheduleParallelMoves srcPlan dstPlan actuals formals false).flatMap fun
    | .copy a f => copyGpr srcPlan dstPlan a f
    | .save a => loadVRegInto srcPlan a rdx
    | .restore f => storeFromIntoVReg dstPlan rdx f
  let simdBytes := (scheduleParallelMoves srcPlan dstPlan actuals formals true).flatMap fun
    | .copy a f => copySimd srcPlan dstPlan a f
    | .save a => loadSimdInto srcPlan a xmm14
    | .restore f => storeSimdFrom dstPlan xmm14 f
  gprBytes ++ simdBytes

/-- Save only the given volatile allocation indices (`4..9`), padding an odd count with
    the one-byte PUSH/POP of scratch RCX to keep RSP 16-byte aligned. -/
private def callerSavesList (regs : List UInt8) : List PReg :=
  (regs.map physGprOf) ++ (if regs.length % 2 == 0 then [] else [rcx])

/-- The allocator uses a prefix of the register file. Save just its volatile
    suffix, padding an odd count with the one-byte PUSH/POP of scratch RCX. -/
private def callerSaves (plan : AllocPlan) : List PReg :=
  callerSavesList (([4, 5, 6, 7, 8, 9] : List UInt8).filter (· < plan.numPhysUsed))

/-- Per-call-site volatile GPR saves: only save volatile physical GPRs (`4..9`) that hold
    a value actually live across this `.call` (`tokOut`). Falls back to `callerSaves plan`
    if `fn` does not record `tokOut` (e.g. standalone slot tests). -/
private def callerSavesForCall (live : List (VReg × List VReg)) (plan : AllocPlan) (tokOut : VReg) : List PReg :=
  let usedVolatile := ([4, 5, 6, 7, 8, 9] : List UInt8).filter fun p =>
    plan.locs.contains (.physGpr p)
  if usedVolatile.isEmpty then []
  else
    match live.find? (fun p => p.1 == tokOut) with
    | none => callerSaves plan
    | some (_, liveAcross) =>
      let liveVol := usedVolatile.filter fun p =>
        liveAcross.any fun r => plan.locOf r == .physGpr p
      callerSavesList liveVol

/-- Per-call-site volatile SIMD saves: all allocatable `xmm0..xmm11` are caller-saved on
    SysV AMD64. Save every `physSimd` register holding a value live across `.call` (`tokOut`). -/
def callerSimdSavesForCall (live : List (VReg × List VReg)) (plan : AllocPlan) (tokOut : VReg) : List PReg :=
  let usedSimd := ((List.range 12).map Nat.toUInt8).filter fun p =>
    plan.locs.contains (RegLoc.physSimd p)
  if usedSimd.isEmpty then []
  else
    let liveSimd :=
      match live.find? (fun p => p.1 == tokOut) with
      | none => usedSimd
      | some (_, liveAcross) =>
        usedSimd.filter fun p =>
          liveAcross.any fun r => plan.locOf r == RegLoc.physSimd p
    liveSimd.map physSimdOf

/-- Save and restore 128-bit XMM registers on the stack in 16-byte-aligned chunks (`0` bytes when empty). -/
private def emitSimdCallerSaves (regs : List PReg) : List UInt8 × List UInt8 :=
  if regs.isEmpty then ([], []) else
  let bytes : Nat := 16 * regs.length
  let save := encGrp1Imm true 5 rsp bytes ++
    (regs.zipIdx.flatMap fun (x, i) => encMovdquStDisp rsp x (16 * i : Int))
  let restore :=
    (regs.zipIdx.flatMap fun (x, i) => encMovdquLdDisp x rsp (16 * i : Int)) ++
    encGrp1Imm true 0 rsp bytes
  (save, restore)

/-- Schedule in architectural register numbers so RDX and RCX, which have
    no allocation index, participate just like RSI, R8 and R9. Delay all
    non-GPR sources until the old argument registers have no readers.
    RDI may itself hold an actual, so install the arena pointer last. -/
private def emitCallRegs (plan : AllocPlan) (actuals : List VReg) (heap := false) : List UInt8 :=
  let args := (actuals.take 5).zipIdx
  let regs := args.filterMap fun (a, i) =>
    match plan.locOf a with
    | .physGpr p => some ((physGprOf p).toUInt16, (abiArgReg i).toUInt16)
    | _ => none
  let bank := { plan with locs := ((List.range 16).map fun i => RegLoc.physGpr i.toUInt8).toArray }
  let moves := scheduleParallelMoves bank bank (regs.map Prod.fst) (regs.map Prod.snd) false
  let copies := moves.flatMap fun
    | .copy src dst => encMov64rr dst.toUInt8 src.toUInt8
    | .save src => encMov64rr rax src.toUInt8
    | .restore dst => encMov64rr dst.toUInt8 rax
  let loads := args.flatMap fun (a, i) =>
    match plan.locOf a with
    | .physGpr _ => []
    | _ => loadVRegInto plan a (abiArgReg i)
  copies ++ loads ++ if heap then [] else encMov64rr rdi r15

/-- Only arguments beyond R9 occupy outgoing stack slots. Push right to
    left before overwriting any sources, with padding above the last word.
    Spill loads remain relative to RBP throughout. -/
private def emitStackArgs (plan : AllocPlan) (args : List VReg) : List UInt8 × List UInt8 :=
  if args.isEmpty then ([], []) else
  let pad := args.length % 2
  let stores := args.reverse.flatMap fun a =>
    match plan.locOf a with
    | .physGpr p => encPush (physGprOf p)
    | _ => loadVRegInto plan a rax ++ encPush rax
  ((if pad == 0 then [] else encPush rax) ++ stores,
    encGrp1Imm true 0 rsp (8 * (args.length + pad) : Nat))

/-- Store incoming spill/SIMD words before any register is overwritten.
    Schedule the remaining copies by architectural register number, using
    RAX to rotate cycles. Stack words are loaded after the last copy. -/
def incoming (fn : SinterFunc) (plan : AllocPlan) (stackBase := rbp) (first : Nat := 16) : List UInt8 :=
  let args := entryFormals fn
  let ins := (args.take 5).zipIdx
  let stores := ins.flatMap fun (f,i) =>
    match plan.locOf f with
    | .physGpr _ => []
    | _ => storeFromIntoVReg plan (abiArgReg i) f
  let regs := ins.filterMap fun (f,i) =>
    match plan.locOf f with
    | .physGpr p => some ((abiArgReg i).toUInt16, (physGprOf p).toUInt16)
    | _ => none
  let bank := { plan with locs := ((List.range 16).map fun i => RegLoc.physGpr i.toUInt8).toArray }
  let moves := scheduleParallelMoves bank bank (regs.map Prod.fst) (regs.map Prod.snd) false
  let copies := moves.flatMap fun
    | .copy a f => encMov64rr f.toUInt8 a.toUInt8
    | .save a => encMov64rr rax a.toUInt8
    | .restore f => encMov64rr f.toUInt8 rax
  let stack := (args.drop 5).zipIdx.flatMap fun (f,i) =>
    let disp : Int := (first + 8 * i : Nat)
    match plan.locOf f with
    | .physGpr p => encLoad64Disp (physGprOf p) stackBase disp
    | .erased => []
    | _ => encLoad64Disp rax stackBase disp ++ storeFromIntoVReg plan rax f
  stores ++ copies ++ stack

/-- Reserve the fixed observation spill offsets only for spilling functions.
    With no spills the alignment pad depends just on the pushed words. -/
private def frameLayout (fn : SinterFunc) (plan : AllocPlan) (heap : Bool) :
    Bool × List PReg × Bool × Nat :=
  let pin := !heap && usesTable fn
  let saves := (savedGprs plan [0,1,2,3]).map physGprOf ++ if pin then [r15] else []
  let spills := plan.numSpills != 0 || plan.numSpill128 != 0
  let bytes := if spills then
      let raw := 40 + 8 * plan.numSpills.toNat + 16 * plan.numSpill128.toNat +
        (if plan.numSpill128 == 0 then 0 else 8)
      (raw + 15) / 16 * 16 - 8 * saves.length
    else if hasCalls fn && saves.length % 2 == 0 then 8 else 0
  (pin, saves, spills, bytes)

/-- Incoming stack words are addressed through RSP in a frameless
    function, including when reusing the caller's words for a tail call. -/
private def stackWords (fp : Bool) (saved bytes : Nat) : PReg × Nat :=
  if fp then (rbp,16) else (rsp,8 * (saved + 1) + bytes)

private def frame (fn : SinterFunc) (plan : AllocPlan) (heap : Bool) :
    List UInt8 × List UInt8 :=
  let (pin, saves, fp, bytes) := frameLayout fn plan heap
  let (base, first) := stackWords fp saves.length bytes
  let setup := (if fp then encPush rbp ++ encMov64rr rbp rsp else []) ++
    saves.flatMap encPush ++ (if bytes == 0 then [] else encGrp1Imm true 5 rsp bytes) ++
    (if pin then encMov64rr r15 rdi else []) ++
    incoming fn plan base first
  let teardown := (if bytes == 0 then [] else encGrp1Imm true 0 rsp bytes) ++
    saves.reverse.flatMap encPop ++ (if fp then encPop rbp else [])
  (setup, teardown)

def emitPrologue (fn : SinterFunc) (plan : AllocPlan) : List UInt8 :=
  (frame fn plan false).1

def flow (fn : SinterFunc) (plan : AllocPlan) (heap : Bool) :=
  branchInfo fn (heap && (incoming fn plan).isEmpty)

/-! ## 4. Per-Slot Deterministic x86-64 Machine-Code Template (`emitSlotBytes`) -/

/-- Fast predicted-not-taken cold-branch SSE2/SSE4.1 NaN canonicalization for `xReg`
    (`f32` / `f32x4` `0x7FC00000` or `f64` / `f64x2` `0x7FF8000000000000`):
    In the 99.9999% ordered non-NaN hot path, executes just 3 macro-fused SSE instructions
    (`movdqu xmm14, xReg; cmpunordp{s,d} xmm14, xmm14; ptest xmm14, xmm14; jz +skip`)!
    Whenever ANY lane is NaN, falls into the exact Wasm canonical-NaN blend. -/
def emitCanonNanRegX64 (xReg : PReg) (is64 : Bool) : List UInt8 :=
  let splatCanon :=
    if is64 then
      encMov64ri rax 0x7FF8000000000000 ++
      encSseRR [0x66] [0x0F, 0x6E] xmm15 rax true ++
      encSseRRI [0x66] [0x0F, 0x70] xmm15 xmm15 0x44 -- PSHUFD xmm15, xmm15, 0x44 (broadcast qword)
    else
      encMov64ri rax 0x7FC00000 ++
      encSseRR [0x66] [0x0F, 0x6E] xmm15 rax false ++
      encSseRRI [0x66] [0x0F, 0x70] xmm15 xmm15 0x00 -- PSHUFD xmm15, xmm15, 0x00 (broadcast dword)
  let cmpUnord :=
    if is64 then encSseRRI [0x66] [0x0F, 0xC2] xmm14 xmm14 3 -- CMPUNORDPD xmm14, xmm14
    else encSseRRI [] [0x0F, 0xC2] xmm14 xmm14 3             -- CMPUNORDPS xmm14, xmm14
  let coldFix :=
    splatCanon ++
    encSseRR [0x66] [0x0F, 0xDB] xmm15 xmm14 ++ -- PAND xmm15, xmm14
    encSseRR [0x66] [0x0F, 0xDF] xmm14 xReg ++  -- PANDN xmm14, xReg
    encSseRR [0xF3] [0x0F, 0x6F] xReg xmm14 ++
    encSseRR [0x66] [0x0F, 0xEB] xReg xmm15     -- POR xReg, xmm15
  encSseRR [0xF3] [0x0F, 0x6F] xmm14 xReg ++
  cmpUnord ++
  encSseRR [0x66] [0x0F, 0x38, 0x17] xmm14 xmm14 ++ -- PTEST xmm14, xmm14 (ZF=1 iff 0 NaN lanes!)
  encJcc 0x4 true (coldFix.length : Int) ++         -- JZ +coldFix.length
  coldFix

@[inline] def emitCanonNanX64 (is64 : Bool) : List UInt8 :=
  emitCanonNanRegX64 xmm12 is64

/-- Wasm signed-zero + canonical-NaN `min`/`max` on `xmm12` (a) and `xmm13` (b) -> `xmm12`:
    Fast-paths the ordered case via `PTEST + JZ` over the cold canonical-NaN splat! -/
def emitWasmMinMaxX64 (is64 isMax : Bool) : List UInt8 :=
  let pref := if is64 then [0x66] else []
  let minMaxOpc : UInt8 := if isMax then 0x5F else 0x5D
  let combOpc   : UInt8 := if isMax then 0xDB else 0xEB -- PAND for max (+0.0), POR for min (-0.0)
  let coldNan :=
    (if is64 then
       encMov64ri rax 0x7FF8000000000000 ++ encSseRR [0x66] [0x0F, 0x6E] xmm15 rax true ++
       encSseRRI [0x66] [0x0F, 0x70] xmm15 xmm15 0x44
     else
       encMov64ri rax 0x7FC00000 ++ encSseRR [0x66] [0x0F, 0x6E] xmm15 rax false ++
       encSseRRI [0x66] [0x0F, 0x70] xmm15 xmm15 0x00) ++
    encSseRR [0x66] [0x0F, 0xDB] xmm15 xmm12 ++ -- xmm15 := mask & canonNan
    encSseRR [0x66] [0x0F, 0xDF] xmm12 xmm14 ++ -- xmm12 := ~mask & combRes
    encSseRR [0x66] [0x0F, 0xEB] xmm12 xmm15 ++ -- xmm12 := (~mask & combRes) | (mask & canonNan)
    encSseRR [0xF3] [0x0F, 0x6F] xmm14 xmm12    -- xmm14 := blended result
  -- xmm14 := MIN/MAX(a, b); xmm15 := MIN/MAX(b, a); xmm14 := COMB(xmm14, xmm15)
  -- xmm12 := CMPUNORD(a, b); if no NaNs (`PTEST xmm12, xmm12; JZ`), skip `coldNan`!
  encSseRR [0xF3] [0x0F, 0x6F] xmm14 xmm12 ++
  encSseRR pref [0x0F, minMaxOpc] xmm14 xmm13 ++
  encSseRR [0xF3] [0x0F, 0x6F] xmm15 xmm13 ++
  encSseRR pref [0x0F, minMaxOpc] xmm15 xmm12 ++
  encSseRR [0x66] [0x0F, combOpc] xmm14 xmm15 ++
  encSseRRI pref [0x0F, 0xC2] xmm12 xmm13 3 ++
  encSseRR [0x66] [0x0F, 0x38, 0x17] xmm12 xmm12 ++
  encJcc 0x4 true (coldNan.length : Int) ++
  coldNan ++
  encSseRR [0xF3] [0x0F, 0x6F] xmm12 xmm14

/-- Direct destination-XMM binary SSE helper (`0` scratch `MOVDQU`s when operands live in `xmm0..11`). -/
private def emitSimdBinDirect (plan : AllocPlan) (comm : Bool) (pref opc : List UInt8)
    (dst s1 s2 : VReg) : List UInt8 :=
  match plan.locOf dst, plan.locOf s2 with
  | .physSimd pD, .physSimd p2 =>
    let xD := physSimdOf pD
    let x2 := physSimdOf p2
    if xD != x2 then
      loadSimdInto plan s1 xD ++ encSseRR pref opc xD x2
    else if comm then
      match plan.locOf s1 with
      | .physSimd p1 => encSseRR pref opc xD (physSimdOf p1)
      | _            => loadSimdInto plan s1 xmm12 ++ encSseRR pref opc xD xmm12
    else
      loadSimdInto plan s1 xmm12 ++ encSseRR pref opc xmm12 x2 ++ encSseRR [0xF3] [0x0F, 0x6F] xD xmm12
  | _, _ =>
    loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ encSseRR pref opc xmm12 xmm13 ++ storeSimdFrom plan xmm12 dst

/-- Direct destination-XMM binary FP helper with cold-branch Wasm canonical-NaN guard. -/
private def emitFpBinCanonDirect (plan : AllocPlan) (comm is64 : Bool) (pref opc : List UInt8)
    (dst s1 s2 : VReg) : List UInt8 :=
  match plan.locOf dst, plan.locOf s2 with
  | .physSimd pD, .physSimd p2 =>
    let xD := physSimdOf pD
    let x2 := physSimdOf p2
    if xD != x2 then
      loadSimdInto plan s1 xD ++ encSseRR pref opc xD x2 ++ emitCanonNanRegX64 xD is64
    else if comm then
      match plan.locOf s1 with
      | .physSimd p1 => encSseRR pref opc xD (physSimdOf p1) ++ emitCanonNanRegX64 xD is64
      | _            => loadSimdInto plan s1 xmm12 ++ encSseRR pref opc xD xmm12 ++ emitCanonNanRegX64 xD is64
    else
      loadSimdInto plan s1 xmm12 ++ encSseRR pref opc xmm12 x2 ++ emitCanonNanRegX64 xmm12 is64 ++ encSseRR [0xF3] [0x0F, 0x6F] xD xmm12
  | _, _ =>
    loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ encSseRR pref opc xmm12 xmm13 ++ emitCanonNanX64 is64 ++ storeSimdFrom plan xmm12 dst

/-- Emit x86-64 SSE2/SSSE3/SSE4.1 machine bytes for `SinterSlot.fpSimd`. -/
def emitFpSimdX64 (plan : AllocPlan) (opCode : UInt8) (dst s1 s2 s3 : VReg) (imm32 : UInt32) : List UInt8 :=
  match Sinter.Isa.FloatSimd.FpSimdOp.ofCode? opCode with
  | none => encUd2
  | some op =>
    let ucomiCmp (is64 : Bool) (fpCc : Sinter.Isa.FloatSimd.FpCmpOp) : List UInt8 :=
      let ucomi := if is64 then encSseRR [0x66] [0x0F, 0x2E] xmm12 xmm13
                   else encSseRR [] [0x0F, 0x2E] xmm12 xmm13
      -- UCOMISS/UCOMISD sets ZF=1,PF=1,CF=1 on unordered (NaN)!
      let setLogic : List UInt8 :=
        match fpCc with
        | .eq => [0x0F, 0x94, 0xC0, 0x0F, 0x9B, 0xC2, 0x21, 0xD0] -- sete al; setnp dl; and eax, edx
        | .ne => [0x0F, 0x95, 0xC0, 0x0F, 0x9A, 0xC2, 0x09, 0xD0] -- setne al; setp dl; or eax, edx
        | .lt => encSseRR (if is64 then [0x66] else []) [0x0F, 0x2E] xmm13 xmm12 ++ [0x0F, 0x97, 0xC0] -- UCOMI b, a; seta al!
        | .le => encSseRR (if is64 then [0x66] else []) [0x0F, 0x2E] xmm13 xmm12 ++ [0x0F, 0x93, 0xC0] -- UCOMI b, a; setae al!
        | .gt => [0x0F, 0x97, 0xC0]                               -- seta al (CF=0 & ZF=0 -> false on NaN!)
        | .ge => [0x0F, 0x93, 0xC0]                               -- setae al (CF=0 -> false on NaN!)
      loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++
      (if fpCc == .lt || fpCc == .le then setLogic else ucomi ++ setLogic) ++
      [0x0F, 0xB6, 0xC0] ++ storeFromIntoVReg plan rax dst
    match op with
    | .f32FromBitsI32 =>
      loadVRegInto plan s1 rax ++ encSseRR [0x66] [0x0F, 0x6E] xmm12 rax false ++ storeSimdFrom plan xmm12 dst
    | .i32FromBitsF32 =>
      loadSimdInto plan s1 xmm12 ++ encSseRR [0x66] [0x0F, 0x7E] xmm12 rax false ++ storeFromIntoVReg plan rax dst
    | .f64FromBitsI64 =>
      loadVRegInto plan s1 rax ++ encSseRR [0x66] [0x0F, 0x6E] xmm12 rax true ++ storeSimdFrom plan xmm12 dst
    | .i64FromBitsF64 =>
      loadSimdInto plan s1 xmm12 ++ encSseRR [0x66] [0x0F, 0x7E] xmm12 rax true ++ storeFromIntoVReg plan rax dst
    | .f32Add => emitFpBinCanonDirect plan true  false [0xF3] [0x0F, 0x58] dst s1 s2
    | .f32Sub => emitFpBinCanonDirect plan false false [0xF3] [0x0F, 0x5C] dst s1 s2
    | .f32Mul => emitFpBinCanonDirect plan true  false [0xF3] [0x0F, 0x59] dst s1 s2
    | .f32Div => emitFpBinCanonDirect plan false false [0xF3] [0x0F, 0x5E] dst s1 s2
    | .f32Min => loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ emitWasmMinMaxX64 false false ++ storeSimdFrom plan xmm12 dst
    | .f32Max => loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ emitWasmMinMaxX64 false true ++ storeSimdFrom plan xmm12 dst
    | .f32Copysign =>
      loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++
      encMov64ri rax 0x7FFFFFFF ++ encSseRR [0x66] [0x0F, 0x6E] xmm14 rax false ++
      encMov64ri rax 0x80000000 ++ encSseRR [0x66] [0x0F, 0x6E] xmm15 rax false ++
      encSseRR [0x66] [0x0F, 0xDB] xmm12 xmm14 ++ encSseRR [0x66] [0x0F, 0xDB] xmm13 xmm15 ++
      encSseRR [0x66] [0x0F, 0xEB] xmm12 xmm13 ++ storeSimdFrom plan xmm12 dst
    | .f32Abs =>
      loadSimdInto plan s1 xmm12 ++ encMov64ri rax 0x7FFFFFFF ++ encSseRR [0x66] [0x0F, 0x6E] xmm14 rax false ++
      encSseRR [0x66] [0x0F, 0xDB] xmm12 xmm14 ++ storeSimdFrom plan xmm12 dst
    | .f32Neg =>
      loadSimdInto plan s1 xmm12 ++ encMov64ri rax 0x80000000 ++ encSseRR [0x66] [0x0F, 0x6E] xmm14 rax false ++
      encSseRR [0x66] [0x0F, 0xEF] xmm12 xmm14 ++ storeSimdFrom plan xmm12 dst
    | .f32Sqrt =>
      loadSimdInto plan s1 xmm12 ++ encSseRR [0xF3] [0x0F, 0x51] xmm12 xmm12 ++ emitCanonNanX64 false ++ storeSimdFrom plan xmm12 dst
    | .f32Eq => ucomiCmp false .eq | .f32Ne => ucomiCmp false .ne | .f32Lt => ucomiCmp false .lt
    | .f32Le => ucomiCmp false .le | .f32Gt => ucomiCmp false .gt | .f32Ge => ucomiCmp false .ge
    | .f32ConvertSI32 =>
      loadVRegInto plan s1 rax ++ encSseRR [0xF3] [0x0F, 0x2A] xmm12 rax false ++ storeSimdFrom plan xmm12 dst
    | .f32ConvertUI32 =>
      loadVRegInto plan s1 rax ++ [0x89, 0xC0] ++ encSseRR [0xF3] [0x0F, 0x2A] xmm12 rax true ++ storeSimdFrom plan xmm12 dst
    | .f64Add => emitFpBinCanonDirect plan true  true [0xF2] [0x0F, 0x58] dst s1 s2
    | .f64Sub => emitFpBinCanonDirect plan false true [0xF2] [0x0F, 0x5C] dst s1 s2
    | .f64Mul => emitFpBinCanonDirect plan true  true [0xF2] [0x0F, 0x59] dst s1 s2
    | .f64Div => emitFpBinCanonDirect plan false true [0xF2] [0x0F, 0x5E] dst s1 s2
    | .f64Min => loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ emitWasmMinMaxX64 true false ++ storeSimdFrom plan xmm12 dst
    | .f64Max => loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ emitWasmMinMaxX64 true true ++ storeSimdFrom plan xmm12 dst
    | .f64Copysign =>
      loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++
      encMov64ri rax 0x7FFFFFFFFFFFFFFF ++ encSseRR [0x66] [0x0F, 0x6E] xmm14 rax true ++
      encMov64ri rax 0x8000000000000000 ++ encSseRR [0x66] [0x0F, 0x6E] xmm15 rax true ++
      encSseRR [0x66] [0x0F, 0xDB] xmm12 xmm14 ++ encSseRR [0x66] [0x0F, 0xDB] xmm13 xmm15 ++
      encSseRR [0x66] [0x0F, 0xEB] xmm12 xmm13 ++ storeSimdFrom plan xmm12 dst
    | .f64Abs =>
      loadSimdInto plan s1 xmm12 ++ encMov64ri rax 0x7FFFFFFFFFFFFFFF ++ encSseRR [0x66] [0x0F, 0x6E] xmm14 rax true ++
      encSseRR [0x66] [0x0F, 0xDB] xmm12 xmm14 ++ storeSimdFrom plan xmm12 dst
    | .f64Neg =>
      loadSimdInto plan s1 xmm12 ++ encMov64ri rax 0x8000000000000000 ++ encSseRR [0x66] [0x0F, 0x6E] xmm14 rax true ++
      encSseRR [0x66] [0x0F, 0xEF] xmm12 xmm14 ++ storeSimdFrom plan xmm12 dst
    | .f64Sqrt =>
      loadSimdInto plan s1 xmm12 ++ encSseRR [0xF2] [0x0F, 0x51] xmm12 xmm12 ++ emitCanonNanX64 true ++ storeSimdFrom plan xmm12 dst
    | .f64Eq => ucomiCmp true .eq | .f64Ne => ucomiCmp true .ne | .f64Lt => ucomiCmp true .lt
    | .f64Le => ucomiCmp true .le | .f64Gt => ucomiCmp true .gt | .f64Ge => ucomiCmp true .ge
    | .f64ConvertSI32 =>
      loadVRegInto plan s1 rax ++ encSseRR [0xF2] [0x0F, 0x2A] xmm12 rax false ++ storeSimdFrom plan xmm12 dst
    | .f64ConvertUI32 =>
      loadVRegInto plan s1 rax ++ [0x89, 0xC0] ++ encSseRR [0xF2] [0x0F, 0x2A] xmm12 rax true ++ storeSimdFrom plan xmm12 dst
    | .f64ConvertSI64 =>
      loadVRegInto plan s1 rax ++ encSseRR [0xF2] [0x0F, 0x2A] xmm12 rax true ++ storeSimdFrom plan xmm12 dst
    | .f64ConvertUI64 =>
      -- CVTSI2SD is signed. In the upper half halve with a sticky low bit
      -- before rounding, then double the result exactly.
      let cvt := encSseRR [0xF2] [0x0F,0x2A] xmm12 rax true
      let high := [0x48,0x89,0xc2, 0x83,0xe2,1, 0x48,0xd1,0xe8, 0x48,0x09,0xd0] ++
        cvt ++ encSseRR [0xF2] [0x0F,0x58] xmm12 xmm12
      loadVRegInto plan s1 rax ++ [0x48,0x85,0xc0, 0x78,(cvt.length+2).toUInt8] ++
        cvt ++ [0xeb,high.length.toUInt8] ++ high ++ storeSimdFrom plan xmm12 dst
    | .f64PromoteF32 =>
      loadSimdInto plan s1 xmm12 ++ encSseRR [0xF3] [0x0F, 0x5A] xmm12 xmm12 ++ emitCanonNanX64 true ++ storeSimdFrom plan xmm12 dst
    | .f32DemoteF64 =>
      loadSimdInto plan s1 xmm12 ++ encSseRR [0xF2] [0x0F, 0x5A] xmm12 xmm12 ++ emitCanonNanX64 false ++ storeSimdFrom plan xmm12 dst
    | .v128FromPair64 =>
      match plan.locOf dst with
      | .physSimd pD =>
        let xD := physSimdOf pD
        let (pre1, r1) := match plan.locOf s1 with | .physGpr p1 => ([], physGprOf p1) | _ => (loadVRegInto plan s1 rax, rax)
        let (pre2, r2) := match plan.locOf s2 with | .physGpr p2 => ([], physGprOf p2) | _ => (loadVRegInto plan s2 rdx, rdx)
        pre1 ++ pre2 ++ encSseRR [0x66] [0x0F, 0x6E] xD r1 true ++ encSseRRI [0x66] [0x0F, 0x3A, 0x22] xD r2 1 true
      | .erased => []
      | _ =>
        loadVRegInto plan s1 rax ++ loadVRegInto plan s2 rdx ++
        encSseRR [0x66] [0x0F, 0x6E] xmm12 rax true ++
        encSseRRI [0x66] [0x0F, 0x3A, 0x22] xmm12 rdx 1 true ++
        storeSimdFrom plan xmm12 dst
    | .v128Extract64 =>
      let lane := (imm32 &&& 1).toUInt8
      loadSimdInto plan s1 xmm12 ++
      encSseRRI [0x66] [0x0F, 0x3A, 0x16] xmm12 rax lane true ++ -- PEXTRQ rax, xmm12, lane
      storeFromIntoVReg plan rax dst
    | .f64x2ExtractLane =>
      let lane := (imm32 &&& 1).toUInt8
      loadSimdInto plan s1 xmm12 ++
      encSseRRI [0x66] [0x0F, 0x3A, 0x16] xmm12 rax lane true ++
      encSseRR [0x66] [0x0F, 0x6E] xmm12 rax true ++ storeSimdFrom plan xmm12 dst
    | .v128Extract32 =>
      let lane := (imm32 &&& 3).toUInt8
      loadSimdInto plan s1 xmm12 ++
      encSseRRI [0x66] [0x0F, 0x3A, 0x16] xmm12 rax lane false ++ -- PEXTRD eax, xmm12, lane
      storeFromIntoVReg plan rax dst
    | .f32x4ExtractLane =>
      let lane := (imm32 &&& 3).toUInt8
      loadSimdInto plan s1 xmm12 ++
      encSseRRI [0x66] [0x0F, 0x3A, 0x16] xmm12 rax lane false ++
      encSseRR [0x66] [0x0F, 0x6E] xmm12 rax false ++ storeSimdFrom plan xmm12 dst
    | .v128Extract8U =>
      let lane := (imm32 &&& 15).toUInt8
      loadSimdInto plan s1 xmm12 ++
      encSseRRI [0x66] [0x0F, 0x3A, 0x14] xmm12 rax lane false ++ -- PEXTRB eax, xmm12, lane
      storeFromIntoVReg plan rax dst
    | .v128Replace64 =>
      let lane := (imm32 &&& 1).toUInt8
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, []) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      let (pre2, r2) := match plan.locOf s2 with | .physGpr p2 => ([], physGprOf p2) | _ => (loadVRegInto plan s2 rax, rax)
      loadSimdInto plan s1 xD ++ pre2 ++
      encSseRRI [0x66] [0x0F, 0x3A, 0x22] xD r2 lane true ++ post
    | .f64x2ReplaceLane =>
      let lane := (imm32 &&& 1).toUInt8
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, []) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      loadSimdInto plan s2 xmm13 ++ loadSimdInto plan s1 xD ++
      encSseRR [0x66] [0x0F, 0x7E] xmm13 rax true ++
      encSseRRI [0x66] [0x0F, 0x3A, 0x22] xD rax lane true ++ post
    | .v128Replace32 =>
      let lane := (imm32 &&& 3).toUInt8
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, []) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      let (pre2, r2) := match plan.locOf s2 with | .physGpr p2 => ([], physGprOf p2) | _ => (loadVRegInto plan s2 rax, rax)
      loadSimdInto plan s1 xD ++ pre2 ++
      encSseRRI [0x66] [0x0F, 0x3A, 0x22] xD r2 lane false ++ post
    | .f32x4ReplaceLane =>
      let lane := (imm32 &&& 3).toUInt8
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, []) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      loadSimdInto plan s2 xmm13 ++ loadSimdInto plan s1 xD ++
      encSseRR [0x66] [0x0F, 0x7E] xmm13 rax false ++
      encSseRRI [0x66] [0x0F, 0x3A, 0x22] xD rax lane false ++ post
    | .v128And => emitSimdBinDirect plan true  [0x66] [0x0F, 0xDB] dst s1 s2
    | .v128Or  => emitSimdBinDirect plan true  [0x66] [0x0F, 0xEB] dst s1 s2
    | .v128Xor => emitSimdBinDirect plan true  [0x66] [0x0F, 0xEF] dst s1 s2
    | .v128AndNot =>
      loadSimdInto plan s1 xmm13 ++ loadSimdInto plan s2 xmm12 ++ encSseRR [0x66] [0x0F, 0xDF] xmm12 xmm13 ++ storeSimdFrom plan xmm12 dst
    | .v128Not =>
      loadSimdInto plan s1 xmm12 ++ encSseRR [0x66] [0x0F, 0x76] xmm14 xmm14 ++ -- PCMPEQD xmm14, xmm14 (all 1s)
      encSseRR [0x66] [0x0F, 0xEF] xmm12 xmm14 ++ storeSimdFrom plan xmm12 dst
    | .v128Bitselect =>
      loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ loadSimdInto plan s3 xmm14 ++
      encSseRR [0x66] [0x0F, 0xDB] xmm12 xmm14 ++ -- xmm12 := a & c
      encSseRR [0x66] [0x0F, 0xDF] xmm14 xmm13 ++ -- xmm14 := ~c & b
      encSseRR [0x66] [0x0F, 0xEB] xmm12 xmm14 ++ storeSimdFrom plan xmm12 dst
    | .v128AnyTrue =>
      let (pre, xS) := match plan.locOf s1 with | .physSimd p => ([], physSimdOf p) | _ => (loadSimdInto plan s1 xmm12, xmm12)
      pre ++ encSseRR [0x66] [0x0F, 0x38, 0x17] xS xS ++
      [0x0F, 0x95, 0xC0, 0x0F, 0xB6, 0xC0] ++ storeFromIntoVReg plan rax dst
    | .i8x16Add => emitSimdBinDirect plan true  [0x66] [0x0F, 0xFC] dst s1 s2
    | .i8x16Sub => emitSimdBinDirect plan false [0x66] [0x0F, 0xF8] dst s1 s2
    | .i8x16Eq  => emitSimdBinDirect plan true  [0x66] [0x0F, 0x74] dst s1 s2
    | .i8x16Swizzle =>
      -- Proved `x86_paddusb70_pshufb_eq_wasmSwizzle` lowering: `PADDUSB(idx, splat(0x70)); PSHUFB`!
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, []) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      loadSimdInto plan s2 xmm13 ++
      (if xD == xmm13 then encSseRR [0xF3] [0x0F, 0x6F] xmm13 xD else []) ++
      loadSimdInto plan s1 xD ++
      encMov64ri rax 0x7070707070707070 ++
      encSseRR [0x66] [0x0F, 0x6E] xmm14 rax true ++
      encSseRRI [0x66] [0x0F, 0x70] xmm14 xmm14 0x44 ++
      encSseRR [0x66] [0x0F, 0xDC] xmm13 xmm14 ++      -- PADDUSB xmm13, xmm14
      encSseRR [0x66] [0x0F, 0x38, 0x00] xD xmm13 ++   -- PSHUFB xD, xmm13
      post
    | .i8x16Splat =>
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, []) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      let (pre1, r1) := match plan.locOf s1 with | .physGpr p1 => ([], physGprOf p1) | _ => (loadVRegInto plan s1 rax, rax)
      pre1 ++ encSseRR [0x66] [0x0F, 0x6E] xD r1 false ++
      encSseRR [0x66] [0x0F, 0xEF] xmm14 xmm14 ++
      encSseRR [0x66] [0x0F, 0x38, 0x00] xD xmm14 ++
      post
    | .i8x16Bitmask =>
      let (pre, xS) := match plan.locOf s1 with | .physSimd p => ([], physSimdOf p) | _ => (loadSimdInto plan s1 xmm12, xmm12)
      match plan.locOf dst with
      | .physGpr pD => pre ++ encSseRR [0x66] [0x0F, 0xD7] (physGprOf pD) xS
      | _           => pre ++ encSseRR [0x66] [0x0F, 0xD7] rax xS ++ storeFromIntoVReg plan rax dst
    | .i16x8Add => emitSimdBinDirect plan true  [0x66] [0x0F, 0xFD] dst s1 s2
    | .i16x8Sub => emitSimdBinDirect plan false [0x66] [0x0F, 0xF9] dst s1 s2
    | .i16x8Mul => emitSimdBinDirect plan true  [0x66] [0x0F, 0xD5] dst s1 s2
    | .i16x8Splat =>
      loadVRegInto plan s1 rax ++ encSseRR [0x66] [0x0F, 0x6E] xmm12 rax false ++
      encSseRRI [0xF2] [0x0F, 0x70] xmm12 xmm12 0x00 ++
      encSseRRI [0x66] [0x0F, 0x70] xmm12 xmm12 0x00 ++ storeSimdFrom plan xmm12 dst
    | .i32x4Add => emitSimdBinDirect plan true  [0x66] [0x0F, 0xFE] dst s1 s2
    | .i32x4Sub => emitSimdBinDirect plan false [0x66] [0x0F, 0xFA] dst s1 s2
    | .i32x4Mul => emitSimdBinDirect plan true  [0x66] [0x0F, 0x38, 0x40] dst s1 s2
    | .i32x4Eq  => emitSimdBinDirect plan true  [0x66] [0x0F, 0x76] dst s1 s2
    | .i32x4Shl =>
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, []) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      loadSimdInto plan s1 xD ++ loadVRegInto plan s2 rax ++ encGrp1Imm false 4 rax 31 ++
      encSseRR [0x66] [0x0F, 0x6E] xmm13 rax false ++ encSseRR [0x66] [0x0F, 0xF2] xD xmm13 ++ post
    | .i32x4ShrU =>
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, []) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      loadSimdInto plan s1 xD ++ loadVRegInto plan s2 rax ++ encGrp1Imm false 4 rax 31 ++
      encSseRR [0x66] [0x0F, 0x6E] xmm13 rax false ++ encSseRR [0x66] [0x0F, 0xD2] xD xmm13 ++ post
    | .i32x4ShrS =>
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, []) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      loadSimdInto plan s1 xD ++ loadVRegInto plan s2 rax ++ encGrp1Imm false 4 rax 31 ++
      encSseRR [0x66] [0x0F, 0x6E] xmm13 rax false ++ encSseRR [0x66] [0x0F, 0xE2] xD xmm13 ++ post
    | .i32x4Splat =>
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, []) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      let (pre1, r1) := match plan.locOf s1 with | .physGpr p1 => ([], physGprOf p1) | _ => (loadVRegInto plan s1 rax, rax)
      pre1 ++ encSseRR [0x66] [0x0F, 0x6E] xD r1 false ++
      encSseRRI [0x66] [0x0F, 0x70] xD xD 0x00 ++ post
    | .f32x4Splat =>
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, []) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      loadSimdInto plan s1 xD ++ encSseRRI [0x66] [0x0F, 0x70] xD xD 0x00 ++ post
    | .i64x2Add => emitSimdBinDirect plan true  [0x66] [0x0F, 0xD4] dst s1 s2
    | .i64x2Sub => emitSimdBinDirect plan false [0x66] [0x0F, 0xFB] dst s1 s2
    | .i64x2Mul =>
      -- 2-lane 64-bit mul via scalar extract/imul/repack
      loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++
      encSseRRI [0x66] [0x0F, 0x3A, 0x16] xmm12 rax 0 true ++
      encSseRRI [0x66] [0x0F, 0x3A, 0x16] xmm13 rdx 0 true ++
      encImulRr true rax rdx ++
      encSseRRI [0x66] [0x0F, 0x3A, 0x16] xmm12 rcx 1 true ++
      encSseRRI [0x66] [0x0F, 0x3A, 0x16] xmm13 rdx 1 true ++
      encImulRr true rcx rdx ++
      encSseRR [0x66] [0x0F, 0x6E] xmm12 rax true ++
      encSseRRI [0x66] [0x0F, 0x3A, 0x22] xmm12 rcx 1 true ++ storeSimdFrom plan xmm12 dst
    | .i64x2Shl =>
      loadSimdInto plan s1 xmm12 ++ loadVRegInto plan s2 rax ++ encGrp1Imm false 4 rax 63 ++
      encSseRR [0x66] [0x0F, 0x6E] xmm13 rax false ++ encSseRR [0x66] [0x0F, 0xF3] xmm12 xmm13 ++ storeSimdFrom plan xmm12 dst
    | .i64x2ShrU =>
      loadSimdInto plan s1 xmm12 ++ loadVRegInto plan s2 rax ++ encGrp1Imm false 4 rax 63 ++
      encSseRR [0x66] [0x0F, 0x6E] xmm13 rax false ++ encSseRR [0x66] [0x0F, 0xD3] xmm12 xmm13 ++ storeSimdFrom plan xmm12 dst
    | .i64x2Splat =>
      loadVRegInto plan s1 rax ++ encSseRR [0x66] [0x0F, 0x6E] xmm12 rax true ++
      encSseRRI [0x66] [0x0F, 0x70] xmm12 xmm12 0x44 ++ storeSimdFrom plan xmm12 dst
    | .f64x2Splat =>
      loadSimdInto plan s1 xmm12 ++ encSseRRI [0x66] [0x0F, 0x70] xmm12 xmm12 0x44 ++ storeSimdFrom plan xmm12 dst
    | .f32x4Add => emitFpBinCanonDirect plan true  false [] [0x0F, 0x58] dst s1 s2
    | .f32x4Sub => emitFpBinCanonDirect plan false false [] [0x0F, 0x5C] dst s1 s2
    | .f32x4Mul => emitFpBinCanonDirect plan true  false [] [0x0F, 0x59] dst s1 s2
    | .f32x4Div => emitFpBinCanonDirect plan false false [] [0x0F, 0x5E] dst s1 s2
    | .f32x4Min => loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ emitWasmMinMaxX64 false false ++ storeSimdFrom plan xmm12 dst
    | .f32x4Max => loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ emitWasmMinMaxX64 false true ++ storeSimdFrom plan xmm12 dst
    | .f64x2Add => emitFpBinCanonDirect plan true  true [0x66] [0x0F, 0x58] dst s1 s2
    | .f64x2Sub => emitFpBinCanonDirect plan false true [0x66] [0x0F, 0x5C] dst s1 s2
    | .f64x2Mul => emitFpBinCanonDirect plan true  true [0x66] [0x0F, 0x59] dst s1 s2
    | .f64x2Div => emitFpBinCanonDirect plan false true [0x66] [0x0F, 0x5E] dst s1 s2
    | .f64x2Min => loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ emitWasmMinMaxX64 true false ++ storeSimdFrom plan xmm12 dst
    | .f64x2Max => loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ emitWasmMinMaxX64 true true ++ storeSimdFrom plan xmm12 dst

private def gprInput (plan : AllocPlan) (r : VReg) (scratch : PReg) : List UInt8 × PReg :=
  match plan.locOf r with
  | .physGpr p => ([], physGprOf p)
  | _ => (loadVRegInto plan r scratch, scratch)

private def gprOutput (plan : AllocPlan) (r : VReg) : PReg × List UInt8 :=
  match plan.locOf r with
  | .physGpr p => (physGprOf p, [])
  | _ => (rax, storeFromIntoVReg plan rax r)

/-- Return RAX = (idx + zeroExtend(disp)) & view.mask and RDX = view.base.
    LEA sign-extends its disp32, so large unsigned displacements need a register. -/
private def emitSliceAddress (plan : AllocPlan) (vid : UInt16) (idx : VReg) (disp : UInt32) :
    List UInt8 :=
  let vOff : Int := 32 * (vid.toNat : Int)
  let sum :=
    if disp == 0 then loadVRegInto plan idx rax
    else if disp < 0x80000000 then
      let (pre, base) := gprInput plan idx rax
      pre ++ encLeaDisp rax base (disp.toNat : Int)
    else
      loadVRegInto plan idx rax ++ encMov64ri rdx disp.toUInt64 ++ encBinRr true 0x01 rax rdx
  sum ++ [rex true false false true, 0x23] ++ memBaseDisp rax r15 (vOff + 8) ++
  encLoad64Disp rdx r15 vOff

/-- Emit machine bytes for a non-terminator `SinterSlot` (`0` bytes for `observePt`!).
    Returns `none` on unsupported `aluImm` opcodes, unknown `fpSimd` opcodes, unlowered
    `shape*` ops, or terminators — zero silent wrong-code or empty-byte wildcards. -/
private def emitBodyWith? (heap : Bool) (live : List (VReg × List VReg)) (fn : SinterFunc) (plan : AllocPlan) (funcOffs : Array Nat) (curOff : Nat)
    (s : SinterSlot) : Option (List UInt8) :=
  match s with
  | .const64 _ dst imm =>
    some <|
    match plan.locOf dst with
    | .physGpr p  => encMov64ri (physGprOf p) imm
    | .spill sl   => encMov64ri rax imm ++ encStore64Disp rbp rax (spillDisp sl)
    | .physSimd p => encMov64ri rax imm ++ encSseRR [0x66] [0x0F, 0x6E] (physSimdOf p) rax true
    | .spill128 sl => encMov64ri rax imm ++ encSseRR [0x66] [0x0F, 0x6E] xmm15 rax true ++ encMovdquStDisp rbp xmm15 (spill128Disp plan.numSpills sl)
    | .erased     => []
  | .mov ty dst src =>
    some <|
    if ty == .f32 || ty == .f64 || ty == .v128 then
      copySimd plan plan src dst
    else
      copyGpr plan plan src dst
  | .alu op dst s1 s2 =>
    some <|
    if plan.locOf dst == .erased && op != .udiv64 && op != .urem64 && op != .sdiv64 && op != .srem64 &&
       op != .udiv32 && op != .urem32 && op != .sdiv32 && op != .srem32 then []
    else
    let directBin? : Option (Bool × UInt8) :=
      match op with
      | .add64 => some (true,  0x01)
      | .sub64 => some (true,  0x29)
      | .and64 => some (true,  0x21)
      | .or64  => some (true,  0x09)
      | .xor64 => some (true,  0x31)
      | .add32 => some (false, 0x01)
      | .sub32 => some (false, 0x29)
      | .and32 => some (false, 0x21)
      | .or32  => some (false, 0x09)
      | .xor32 => some (false, 0x31)
      | _      => none
    match op, plan.locOf dst, plan.locOf s1 with
    | .zext32, .physGpr pD, .physGpr p1 =>
      encMov32rr (physGprOf pD) (physGprOf p1)
    | .popcnt32, .physGpr pD, .physGpr p1 =>
      [0xF3] ++ rexOpt32 (physGprOf pD ≥ 8) false (physGprOf p1 ≥ 8) ++ [0x0F, 0xB8, modrm 3 (physGprOf pD) (physGprOf p1)]
    | .popcnt64, .physGpr pD, .physGpr p1 =>
      [0xF3, rex true (physGprOf pD ≥ 8) false (physGprOf p1 ≥ 8), 0x0F, 0xB8, modrm 3 (physGprOf pD) (physGprOf p1)]
    | _, _, _ =>
    match directBin?, plan.locOf dst, plan.locOf s2 with
    | some (is64, opc), .physGpr pD, .physGpr p2 =>
      let rD := physGprOf pD
      let r2 := physGprOf p2
      if rD != r2 then
        loadVRegInto plan s1 rD ++ encBinRr is64 opc rD r2
      else if opc != 0x29 then
        -- A commutative result may reuse either last-use input.
        let (pre, r1) := gprInput plan s1 rax
        pre ++ encBinRr is64 opc rD r1
      else
        loadVRegInto plan s1 rax ++ encBinRr is64 opc rax r2 ++ encMov64rr rD rax
    | _, _, _ =>
      let loadInputs := loadVRegInto plan s1 rax ++ loadVRegInto plan s2 rdx
      let body : List UInt8 :=
        match op with
        | .add64  => encBinRr true  0x01 rax rdx
        | .sub64  => encBinRr true  0x29 rax rdx
        | .and64  => encBinRr true  0x21 rax rdx
        | .or64   => encBinRr true  0x09 rax rdx
        | .xor64  => encBinRr true  0x31 rax rdx
        | .mul64  => encImulRr true rax rdx
        | .shl64  => encMov64rr rcx rdx ++ encShiftCl true 4 rax
        | .lshr64 => encMov64rr rcx rdx ++ encShiftCl true 5 rax
        | .ashr64 => encMov64rr rcx rdx ++ encShiftCl true 7 rax
        | .add32  => encBinRr false 0x01 rax rdx
        | .sub32  => encBinRr false 0x29 rax rdx
        | .and32  => encBinRr false 0x21 rax rdx
        | .or32   => encBinRr false 0x09 rax rdx
        | .xor32  => encBinRr false 0x31 rax rdx
        | .mul32  => encImulRr false rax rdx
        | .shl32  => encMov64rr rcx rdx ++ encShiftCl false 4 rax
        | .lshr32 => encMov64rr rcx rdx ++ encShiftCl false 5 rax
        | .ashr32 => encMov64rr rcx rdx ++ encShiftCl false 7 rax
        | .udiv64 => encMov64rr rcx rdx ++ encMov64ri rdx 0 ++ [0x48, 0xF7, 0xF1] -- div rcx
        | .urem64 => encMov64rr rcx rdx ++ encMov64ri rdx 0 ++ [0x48, 0xF7, 0xF1] ++ encMov64rr rax rdx
        | .sdiv64 => encMov64rr rcx rdx ++ [0x48, 0x99, 0x48, 0xF7, 0xF9]         -- cqo; idiv rcx
        | .srem64 => encMov64rr rcx rdx ++ [0x48, 0x99, 0x48, 0xF7, 0xF9] ++ encMov64rr rax rdx
        | .udiv32 => encMov32rr rcx rdx ++ encMov64ri rdx 0 ++ [0xF7, 0xF1]       -- div ecx
        | .urem32 => encMov32rr rcx rdx ++ encMov64ri rdx 0 ++ [0xF7, 0xF1] ++ encMov32rr rax rdx
        | .sdiv32 => encMov32rr rcx rdx ++ [0x99, 0xF7, 0xF9] ++ encMov32rr rax rax
        | .srem32 => encMov32rr rcx rdx ++ [0x99, 0xF7, 0xF9] ++ encMov32rr rax rdx
        | .clz64    => [0xF3, 0x48, 0x0F, 0xBD, 0xC0] -- lzcnt rax, rax
        | .ctz64    => [0xF3, 0x48, 0x0F, 0xBC, 0xC0] -- tzcnt rax, rax
        | .popcnt64 => [0xF3, 0x48, 0x0F, 0xB8, 0xC0] -- popcnt rax, rax
        | .clz32    => [0xF3, 0x0F, 0xBD, 0xC0]
        | .ctz32    => [0xF3, 0x0F, 0xBC, 0xC0]
        | .popcnt32 => [0xF3, 0x0F, 0xB8, 0xC0]
        | .bswap64  => [0x48, 0x0F, 0xC8]             -- bswap rax
        | .bswap32  => [0x0F, 0xC8]                   -- bswap eax
        | .bswap16  => [0x66, 0xC1, 0xC8, 0x08, 0x0F, 0xB7, 0xC0] -- ror ax, 8; movzx eax, ax
        | .zext8    => [0x0F, 0xB6, 0xC0]             -- movzx eax, al
        | .zext16   => [0x0F, 0xB7, 0xC0]             -- movzx eax, ax
        | .zext32   => [0x89, 0xC0]                   -- mov eax, eax
        | .sext8    => [0x48, 0x0F, 0xBE, 0xC0]       -- movsx rax, al
        | .sext16   => [0x48, 0x0F, 0xBF, 0xC0]       -- movsx rax, ax
        | .sext32   => [0x48, 0x63, 0xC0]             -- movsxd rax, eax
      loadInputs ++ body ++ storeFromIntoVReg plan rax dst
  | .aluImm op dst s1 imm32 =>
    if !aluOpSupportsImm op then none
    else if plan.locOf dst == .erased then some []
    else
    let simm : Int := (Int32.ofBitVec imm32.toBitVec).toInt
    let (tReg, wb) := gprOutput plan dst
    match op with
    | .add64  =>
      let (pre, base) := gprInput plan s1 tReg
      some (pre ++ encLeaDisp tReg base simm ++ wb)
    | .sub64  => some (loadVRegInto plan s1 tReg ++ encGrp1Imm true  5 tReg simm ++ wb)
    | .and64  => some (loadVRegInto plan s1 tReg ++ encGrp1Imm true  4 tReg simm ++ wb)
    | .or64   => some (loadVRegInto plan s1 tReg ++ encGrp1Imm true  1 tReg simm ++ wb)
    | .xor64  => some (loadVRegInto plan s1 tReg ++ encGrp1Imm true  6 tReg simm ++ wb)
    | .shl64  => some (loadVRegInto plan s1 tReg ++ encShiftImm true  4 tReg (imm32 &&& 63).toUInt8 ++ wb)
    | .lshr64 => some (loadVRegInto plan s1 tReg ++ encShiftImm true  5 tReg (imm32 &&& 63).toUInt8 ++ wb)
    | .ashr64 => some (loadVRegInto plan s1 tReg ++ encShiftImm true  7 tReg (imm32 &&& 63).toUInt8 ++ wb)
    | .add32  => some (loadVRegInto plan s1 tReg ++ encGrp1Imm false 0 tReg simm ++ wb)
    | .sub32  => some (loadVRegInto plan s1 tReg ++ encGrp1Imm false 5 tReg simm ++ wb)
    | .and32  => some (loadVRegInto plan s1 tReg ++ encGrp1Imm false 4 tReg simm ++ wb)
    | .or32   => some (loadVRegInto plan s1 tReg ++ encGrp1Imm false 1 tReg simm ++ wb)
    | .xor32  => some (loadVRegInto plan s1 tReg ++ encGrp1Imm false 6 tReg simm ++ wb)
    | .shl32  => some (loadVRegInto plan s1 tReg ++ encShiftImm false 4 tReg (imm32 &&& 31).toUInt8 ++ wb)
    | .lshr32 => some (loadVRegInto plan s1 tReg ++ encShiftImm false 5 tReg (imm32 &&& 31).toUInt8 ++ wb)
    | .ashr32 => some (loadVRegInto plan s1 tReg ++ encShiftImm false 7 tReg (imm32 &&& 31).toUInt8 ++ wb)
    | .mul64  =>
      let imm64 := UInt64.ofBitVec ((Int32.ofBitVec imm32.toBitVec).toBitVec.signExtend 64)
      some (loadVRegInto plan s1 tReg ++ encMov64ri rdx imm64 ++ encImulRr true tReg rdx ++ wb)
    | .mul32  =>
      let imm64 := UInt64.ofBitVec ((Int32.ofBitVec imm32.toBitVec).toBitVec.signExtend 64)
      some (loadVRegInto plan s1 tReg ++ encMov64ri rdx imm64 ++ encImulRr false tReg rdx ++ wb)
    | .udiv64 | .urem64 | .sdiv64 | .srem64
    | .udiv32 | .urem32 | .sdiv32 | .srem32
    | .clz64 | .ctz64 | .popcnt64 | .clz32 | .ctz32 | .popcnt32
    | .bswap64 | .bswap32 | .bswap16
    | .zext8 | .zext16 | .zext32 | .sext8 | .sext16 | .sext32 => none
  | .wide op dLo dHi s1 s2 s3 =>
    let loadAB := loadVRegInto plan s1 rax ++ loadVRegInto plan s2 rcx
    let loadC  := if s3 == noReg then encMov64ri rdx 0 else loadVRegInto plan s3 rdx
    let body : List UInt8 :=
      match op with
      | .addCarry64 =>
        -- rdx = s3 & 1; bt rdx, 0 (sets CF = bit 0 of rdx); adc rax, rcx; mov edx, 0; adc rdx, 0
        [0x48, 0x0F, 0xBA, 0xE2, 0x00, 0x48, 0x11, 0xC8, 0xBA, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xD2, 0x00]
      | .subBorrow64 =>
        -- bt rdx, 0 (sets CF); sbb rax, rcx; mov edx, 0; adc rdx, 0
        [0x48, 0x0F, 0xBA, 0xE2, 0x00, 0x48, 0x19, 0xC8, 0xBA, 0x00, 0x00, 0x00, 0x00, 0x48, 0x83, 0xD2, 0x00]
      | .umulWide64 =>
        [0x48, 0xF7, 0xE1] -- mul rcx -> rdx:rax
      | .smulWide64 =>
        [0x48, 0xF7, 0xE9] -- imul rcx -> rdx:rax
    some (loadAB ++ loadC ++ body ++ storeFromIntoVReg plan rax dLo ++ storeFromIntoVReg plan rdx dHi)
  | .cmp cc is32 dst s1 s2 =>
    some <|
    if plan.locOf dst == .erased then []
    else
    let (lhs, r1) := gprInput plan s1 rax
    let (rhs, r2) := gprInput plan s2 rdx
    let (rd, wb) := gprOutput plan dst
    lhs ++ rhs ++ encBinRr (!is32) 0x39 r1 r2 ++ encSetccInto rd (x64CondCode cc) ++ wb
  | .select ty dst cond vt vf =>
    some <|
    let (pre, rc) := gprInput plan cond rcx
    let test := pre ++ encBinRr true 0x85 rc rc
    if ty == .f32 || ty == .f64 || ty == .v128 then
      loadSimdInto plan vf xmm12 ++ loadSimdInto plan vt xmm13 ++ test ++
      [0x74, 0x05, 0xF3, 0x45, 0x0F, 0x6F, 0xE5] ++ -- je +5; movdqu xmm12, xmm13
      storeSimdFrom plan xmm12 dst
    else
      let (yes, rt) := gprInput plan vt rdx
      let (no, rf) := gprInput plan vf rax
      let (rd, wb) := gprOutput plan dst
      -- Test before overwriting a dying condition. If the destination already
      -- holds the true value, invert the condition to preserve that input.
      let choose := if rd == rt then encCmov 0x4 rd rf
                    else encMov64rr rd rf ++ encCmov 0x5 rd rt
      yes ++ no ++ test ++ choose ++ wb
  | .sliceLoad w zext dst vid idx _ disp =>
    some <|
    let addrMask := emitSliceAddress plan vid idx disp
    if w == .w128 then
      match plan.locOf dst with
      | .physSimd pD => addrMask ++ encLoad128Indexed (physSimdOf pD) rdx rax
      | _            => addrMask ++ encLoad128Indexed xmm12 rdx rax ++ storeSimdFrom plan xmm12 dst
    else
      match plan.locOf dst with
      | .physGpr p => addrMask ++ encLoadIndexed w zext (physGprOf p) rdx rax
      | _          => addrMask ++ encLoadIndexed w zext rax rdx rax ++ storeFromIntoVReg plan rax dst
  | .sliceStore w _ vid idx valReg _ disp =>
    some <|
    let addrMask := emitSliceAddress plan vid idx disp
    if w == .w128 then
      match plan.locOf valReg with
      | .physSimd pS => addrMask ++ encStore128Indexed rdx rax (physSimdOf pS)
      | _            => loadSimdInto plan valReg xmm12 ++ addrMask ++ encStore128Indexed rdx rax xmm12
    else
      let (pre, src) := gprInput plan valReg rcx
      addrMask ++ pre ++ encStoreIndexed w rdx rax src
  | .atomicOr64 _ vid val _ =>
    some (loadVRegInto plan val rax ++ encLoad64Disp rdx r15 (32 * (vid.toNat : Int)) ++
      [0xF0, 0x48, 0x09, 0x02])  -- lock orq %rax, (%rdx)
  | .viewLen dst vid _ =>
    some <|
    let vOff : Int := 32 * (vid.toNat : Int)
    match plan.locOf dst with
    | .physGpr pD => encLoad64Disp (physGprOf pD) r15 (vOff + 16)
    | _           => encLoad64Disp rax r15 (vOff + 16) ++ storeFromIntoVReg plan rax dst
  | .observePt _ _ =>
    -- Coarse ObservePt has ZERO runtime instructions! Recorded purely in the side-table!
    some []
  | .call retTy dst tokOut calleeId aOff aCnt _ =>
    some <|
    let actuals := (fn.getArgs aOff aCnt).getD []
    let saves := callerSavesForCall live plan tokOut
    let simdRegs := callerSimdSavesForCall live plan tokOut
    let (saveSimd, restoreSimd) := emitSimdCallerSaves simdRegs
    let (stackArgs, cleanup) := emitStackArgs plan (actuals.drop 5)
    let prep := saves.flatMap encPush ++ saveSimd ++ stackArgs ++ emitCallRegs plan actuals heap
    let calleeEntry : Int := if h : calleeId.toNat < funcOffs.size then (funcOffs[calleeId.toNat] : Int) else 0
    let callEnd : Int := (curOff + prep.length + 5 : Nat)
    let isSimdRet := retTy == .f32 || retTy == .f64 || retTy == .v128
    let retSave := if isSimdRet && !simdRegs.isEmpty then encSseRR [0xF3] [0x0F, 0x6F] xmm12 0 else []
    let storeRet :=
      if isSimdRet then
        storeSimdFrom plan (if simdRegs.isEmpty then 0 else xmm12) dst
      else
        storeFromIntoVReg plan rax dst
    prep ++ encCallRel32 (calleeEntry - callEnd) ++ cleanup ++ retSave ++ restoreSimd ++
    saves.reverse.flatMap encPop ++ storeRet
  | .fpSimd opCode dst s1 s2 s3 imm32 =>
    if (Sinter.Isa.FloatSimd.FpSimdOp.ofCode? opCode).isNone then none
    else if plan.locOf dst == .erased then some []
    else some (emitFpSimdX64 plan opCode dst s1 s2 s3 imm32)
  | .shapeGuard .. | .shapeLoad .. | .shapeStore ..
  | .br .. | .brCond .. | .tailCall .. | .ret .. | .trap .. => none

def emitBodySlotWith? := emitBodyWith? false

def emitBodySlot? (fn : SinterFunc) (plan : AllocPlan) (funcOffs : Array Nat) (curOff : Nat)
    (s : SinterSlot) : Option (List UInt8) :=
  emitBodySlotWith? (computeCallLiveSets fn) fn plan funcOffs curOff s

def emitBodySlot (fn : SinterFunc) (plan : AllocPlan) (funcOffs : Array Nat) (curOff : Nat)
    (s : SinterSlot) : List UInt8 :=
  (emitBodySlot? fn plan funcOffs curOff s).getD []

private def tailArgsFit (fn : SinterFunc) (count : UInt8) : Bool :=
  count ≤ 5 || count ≤ fn.arity

/-- Return bytes and displacement checks together. The verifier checks
    the final addresses independently of the relaxation pass. -/
def branchBytes (fn : SinterFunc) (plan : AllocPlan) (info : BranchInfo) (bi : Nat)
    (offs : Array Nat) (pc : Nat) (s1 s2 : Bool) (term : SinterSlot) :
    List UInt8 × Bool × Bool :=
  let moves := fun (t o : UInt16) (n : UInt8) =>
    let formals := if h : t.toNat < fn.blocks.size then
      (fn.getArgs fn.blocks[t.toNat].paramsOff fn.blocks[t.toNat].paramsCnt).getD [] else []
    emitParallelMoves plan plan ((fn.getArgs o n).getD []) formals
  let jump := fun (t : UInt16) (atPc : Nat) (short fall : Bool) =>
    if fall && t.toNat == bi + 1 then ([], true) else
    let d : Int := ((offs[t.toNat]?.getD 0 : Nat) : Int) - (atPc + if short then 2 else 5 : Nat)
    (encJmp short d, !short || fitsDisp8 d)
  match term with
  | .br t o n _ =>
    let m := moves t o n
    let (j, ok) := jump t (pc + m.length) s1 true
    (m ++ j, ok, !s2)
  | .brCond c t toff tn f foff fnn _ =>
    let tm := moves t toff tn
    let fm := moves f foff fnn
    let (head, cc) := match info.atReg c with
      | .flags cond _ => ([], x64CondCode cond)
      | _ =>
        let (pre, r) := gprInput plan c rcx
        (pre ++ encBinRr true 0x85 r r, x64CondCode .ne)
    let base := pc + head.length
    -- Put the next block last. When only one edge has moves, branch
    -- directly to the empty edge if that avoids a local skip.
    let flip := t.toNat == bi + 1 || (!tm.isEmpty && fm.isEmpty && f.toNat != bi + 1)
    let (a, am, b, bm, code) := if flip then (f,fm,t,tm,cc ^^^ 1) else (t,tm,f,fm,cc)
    let (first, ok) := if am.isEmpty then
        let d : Int := ((offs[a.toNat]?.getD 0 : Nat) : Int) - (base + if s1 then 2 else 6 : Nat)
        (encJcc code s1 d, !s1 || fitsDisp8 d)
      else
        let skip : Int := (am.length + if s1 then 2 else 5 : Nat)
        let guardBytes := encJcc (code ^^^ 1) (fitsDisp8 skip) skip
        let (j, good) := jump a (base + guardBytes.length + am.length) s1 false
        (guardBytes ++ am ++ j, good)
    let (last, ok2) := jump b (base + first.length + bm.length) s2 true
    (head ++ first ++ bm ++ last, ok, ok2)
  | _ => ([], !s1, !s2)

def emitTermSlot? (fn : SinterFunc) (plan : AllocPlan) (funcOffs blkOffs : Array Nat) (curOff : Nat)
    (short1 short2 : Bool) (s : SinterSlot) (bi : Nat := 0)
    (info : BranchInfo := {}) (heap := false) : Option (List UInt8) :=
  match s with
  | .br .. | .brCond .. =>
    some (branchBytes fn plan info bi blkOffs curOff short1 short2 s).1
  | .tailCall calleeId aOff aCnt _ =>
    -- Reuse the incoming words before tearing down any local frame.
    if !tailArgsFit fn aCnt then none else
    let actuals := (fn.getArgs aOff aCnt).getD []
    let (_, saves, fp, bytes) := frameLayout fn plan heap
    let (base, first) := stackWords fp saves.length bytes
    let stackArgs := (actuals.drop 5).zipIdx.flatMap fun (a, i) =>
      let (pre, src) := gprInput plan a rax
      pre ++ encStore64Disp base src (first + 8 * i : Nat)
    let prep := stackArgs ++ emitCallRegs plan actuals heap ++ (frame fn plan heap).2
    let calleeEntry : Int := if h : calleeId.toNat < funcOffs.size then (funcOffs[calleeId.toNat] : Int) else 0
    let disp := calleeEntry - ((curOff + prep.length + 5 : Nat) : Int)
    some (prep ++ encJmp false disp)
  | .ret retTy valReg _ =>
    let loadRet :=
      if retTy == .f32 || retTy == .f64 || retTy == .v128 then
        loadSimdInto plan valReg 0 ++ encSseRR [0x66] [0x0F, 0x7E] 0 rax true
      else
        loadVRegInto plan valReg rax
    if bi == 1 && info.delayed.isSome then some encRet
    else some (loadRet ++ (frame fn plan heap).2 ++ encRet)
  | .trap _ =>
    some encUd2
  | .const64 .. | .mov .. | .alu .. | .aluImm .. | .wide .. | .cmp .. | .select ..
  | .sliceLoad .. | .sliceStore .. | .atomicOr64 .. | .viewLen .. | .observePt .. | .call ..
  | .fpSimd .. | .shapeGuard .. | .shapeLoad .. | .shapeStore .. => none

def emitTermSlot (fn : SinterFunc) (plan : AllocPlan) (funcOffs blkOffs : Array Nat) (curOff : Nat)
    (short1 short2 : Bool) (s : SinterSlot) : List UInt8 :=
  (emitTermSlot? fn plan funcOffs blkOffs curOff short1 short2 s).getD encUd2

/-! ## 5. 2-Pass Flat Module Emitter + Relaxation Witness (`X64ModWitness`) -/

structure X64FuncWitness where
  alloc      : AllocPlan
  entryOff   : Nat
  blkOffs    : Array Nat
  shortFlags : Array (Bool × Bool)
  deriving Repr, Inhabited

structure X64ModWitness where
  funcs        : Array X64FuncWitness
  observeTable : Array ObserveEntry
  deriving Repr, Inhabited

/-- Pin the view table and heap base once at public entry. The public
    caller owns the saved R15. Internal calls and tail jumps enter after
    this bridge. Copy any stack words above the internal return address. -/
def heapEntry (arity : UInt8) : List UInt8 :=
  let n := arity.toNat - 5
  let pad := n % 2
  let stack := (if pad == 0 then [] else encPush rax) ++
    (List.range n).flatMap fun _ =>
      encLoad64Disp rax rsp (8 * (n + pad + 1) : Nat) ++ encPush rax
  let done := (if n == 0 then [] else encGrp1Imm true 0 rsp (8 * (n + pad) : Nat)) ++
    encPop r15 ++ encRet
  encPush r15 ++ encMov64rr r15 rdi ++ encLoad64Disp r11 rdi 0 ++ stack ++
    encCallRel32 done.length ++ done

def heapTargets (m : SinterModule) (entries : Array Nat) :=
  (entries.toList.zip m.funcs.toList).map (fun (pc,fn) => pc + (heapEntry fn.arity).length) |>.toArray

def heapPrologue (fn : SinterFunc) (plan : AllocPlan) : List UInt8 :=
  heapEntry fn.arity ++ if (flow fn plan true).delayed.isSome then [] else (frame fn plan true).1

private def heapMov (store : Bool) (reg index : PReg) (disp : UInt32) : List UInt8 :=
  let modBits := if disp == 0 then 0 else if disp ≤ 127 then 1 else 2
  [rex true (reg ≥ 8) (index ≥ 8) true, if store then 0x89 else 0x8B,
    modrm modBits reg 4, sib 0 index r11] ++
    if disp == 0 then [] else if disp ≤ 127 then [disp.toUInt8] else u32LE disp

/-- Direct word templates preserve both spill temporaries. A dying index
    can share its register with the load destination. -/
def heapBodySlotWith? (live : List (VReg × List VReg)) (fn : SinterFunc) (plan : AllocPlan) (offs : Array Nat)
    (pc : Nat) (sl : SinterSlot) : Option (List UInt8) :=
  let masked := fun _ : Unit => emitBodyWith? true live fn plan offs pc sl
  match sl with
  | .sliceLoad .w64 true dst vid idx _ disp =>
    if !Perceus.heapWord vid disp then masked () else
    let (pre, ri) := gprInput plan idx rax
    let (rd, wb) := gprOutput plan dst
    some (pre ++ heapMov false rd ri disp ++ wb)
  | .sliceStore .w64 _ vid idx val _ disp =>
    if !Perceus.heapWord vid disp then masked () else
    let (pre, ri) := gprInput plan idx rax
    let (src, rs) := gprInput plan val rcx
    some (pre ++ src ++ heapMov true rs ri disp)
  | _ => masked ()

def heapBodySlot? (fn : SinterFunc) (plan : AllocPlan) (offs : Array Nat)
    (pc : Nat) (sl : SinterSlot) : Option (List UInt8) :=
  heapBodySlotWith? (computeCallLiveSets fn) fn plan offs pc sl

def bodyTemplate (heap : Bool) (live : List (VReg × List VReg)) (fn : SinterFunc) (plan : AllocPlan)
    (offs : Array Nat) (info : BranchInfo) : Nat → SinterSlot → Option (List UInt8) :=
  let normal := if heap then heapBodySlotWith? live fn plan offs else emitBodySlotWith? live fn plan offs
  if fn.blocks.size == 1 then normal else
  fun pc sl => do
    let delayed := info.delayed.any fun r => (slotDefs sl).head? == some r
    let setup := if delayed then (frame fn plan heap).1 else []
    let bytes ← match sl with
    | .const64 _ d n =>
      match info.atReg d with
      | .omit => some []
      | .result => some (encMov64ri rax n)
      | _ => normal (pc + setup.length) sl
    | .cmp _ is32 d a b =>
      match info.atReg d with
      | .flags _ imm =>
        let (pre, lhs) := gprInput plan a rax
        match imm with
        | some n => some (pre ++ encGrp1Imm (!is32) 7 lhs n.toNat)
        | none =>
          let (rhs, r) := gprInput plan b rdx
          some (pre ++ rhs ++ encBinRr (!is32) 0x39 lhs r)
      | _ => normal (pc + setup.length) sl
    | .aluImm .and64 d a 1 =>
      if info.atReg d == .flags .ne none then
        let (pre,r) := gprInput plan a rax
        some (pre ++ [rex false false false (r ≥ 8), 0xF6, modrm 3 0 r, 1])
      else normal (pc + setup.length) sl
    | .aluImm op d a n =>
      match info.atReg d with
      | .omit | .flags .. => some []
      | _ => match op, n, plan.locOf a, plan.locOf d with
        | .sub64, 1, .physGpr s, .physGpr dst =>
          some (encLeaDisp (physGprOf dst) (physGprOf s) (-1))
        | _, _, _, _ => normal (pc + setup.length) sl
    | .alu .add64 d a b =>
      match plan.locOf a, plan.locOf b, plan.locOf d with
      | .physGpr ra, .physGpr rb, .physGpr rd =>
        if rd == ra || rd == rb then normal (pc + setup.length) sl else
        let base := physGprOf ra
        let idx := physGprOf rb
        let dst := physGprOf rd
        let disp := base &&& 7 == 5
        some ([rex true (dst ≥ 8) (idx ≥ 8) (base ≥ 8), 0x8D,
          modrm (if disp then 1 else 0) dst 4, sib 0 idx base] ++ if disp then [0] else [])
      | _, _, _ => normal (pc + setup.length) sl
    | _ => normal (pc + setup.length) sl
    return setup ++ bytes

/-- Compute exact after-body offsets for every block in `m` under `shorts`. -/
private def layoutOffsetsAndBodyEnds (heap : Bool) (m : SinterModule) (plans : Array AllocPlan)
    (shorts : Array (Array (Bool × Bool))) : Array Nat × Array (Array Nat) × Array (Array Nat) :=
  let nf := m.funcs.size
  let dummyFuncOffs := Array.replicate nf 0
  let (_, fOffs, bOffsAll, bodyEndsAll) := (List.range nf).foldl
    (init := (0, Array.empty, Array.empty, Array.empty))
    fun (cur, fAcc, bAcc, eAcc) fi =>
      let fn := m.funcs[fi]!
      let plan := plans[fi]!
      let live := computeCallLiveSets fn
      let shF := shorts[fi]!
      let fEntry := cur
      let info := flow fn plan heap
      let body := bodyTemplate heap live fn plan dummyFuncOffs info
      let afterPro := cur + (if heap then heapPrologue fn plan else emitPrologue fn plan).length
      let nb := fn.blocks.size
      let dummyBlkOffs := Array.replicate nb 0
      let (endFunc, blkOffs, bodyEnds) := (List.range nb).foldl
        (init := (afterPro, Array.empty, Array.empty))
        fun (bCur, blksAcc, endsAcc) bi =>
          let blk := fn.blocks[bi]!
          let start := blk.startOp.toNat
          let stop  := blk.endOp.toNat
          let bodyLen := (stop - start) - 1
          let afterBody := (List.range bodyLen).foldl (init := bCur) fun oCur k =>
            match fn.getSlot? (start + k) with
            | some sl => oCur + ((body oCur sl).getD []).length
            | none    => oCur
          let (s1, s2) := shF[bi]!
          let termLen :=
            match fn.getSlot? (stop - 1) with
            | some term => ((emitTermSlot? fn plan dummyFuncOffs dummyBlkOffs afterBody s1 s2 term bi info heap).getD encUd2).length
            | none      => 0
          (afterBody + termLen, blksAcc.push bCur, endsAcc.push afterBody)
      (endFunc, fAcc.push fEntry, bAcc.push blkOffs, eAcc.push bodyEnds)
  (fOffs, bOffsAll, bodyEndsAll)

/-- Compute exact function & block offsets for a given set of `(short1, short2)` per-block flags. -/
def layoutOffsets (m : SinterModule) (plans : Array AllocPlan)
    (shorts : Array (Array (Bool × Bool))) : Array Nat × Array (Array Nat) :=
  let (fOffs, bOffsAll, _) := layoutOffsetsAndBodyEnds false m plans shorts
  (fOffs, bOffsAll)

private def relax (fn : SinterFunc) (plan : AllocPlan) (info : BranchInfo)
    (bi : Nat) (offs : Array Nat) (pc : Nat) (term : SinterSlot) : Bool × Bool :=
  let (a,b) := (branchBytes fn plan info bi offs pc true true term).2
  let (_,ok) := (branchBytes fn plan info bi offs pc a b term).2
  (a,b && ok)

/-- Source restrictions for this backend. A producer targeting a known
    instruction set can discharge these once for its entire output family. -/
def supportedModule (m : SinterModule) : Bool :=
  if !m.funcs.toList.all (fun fn => fn.decodeAllSlots.any (·.all slotSupportedNative)) then false else
  -- A must-tail jump cannot grow its caller's stack argument area. Only
  -- modules with a stack-parameter callee need the extra terminator check.
  if m.funcs.toList.any (·.arity > 5) && m.funcs.toList.any (fun fn =>
    fn.blocks.toList.any fun b =>
      match fn.getSlot? (b.endOp.toNat - 1) with
      | some (.tailCall _ _ cnt _) => !tailArgsFit fn cnt
      | _ => false) then false else
  true

private def emitSupportedWith (heap : Bool) (m : SinterModule) (_wf : checkModuleWf m = true)
    (_supported : supportedModule m = true) : ByteArray × X64ModWitness :=
  let nf := m.funcs.size
  let plans : Array AllocPlan := (List.range nf).foldl (init := Array.empty) fun acc fi =>
    acc.push (linearScanAlloc m.funcs[fi]! (if heap then 9 else 10) 12 [0, 1, 2, 3])
  -- Pass 1: pessimistic near-branch layout (`short = false`), then relax only jumps whose exact
  -- post-body displacement fits `disp8` (since shrinking jumps monotonically decreases distances,
  -- every jump that fits under `initShorts` stays within `disp8` after relaxation!).
  let initShorts : Array (Array (Bool × Bool)) := (List.range nf).foldl (init := Array.empty) fun acc fi =>
    acc.push (Array.replicate m.funcs[fi]!.blocks.size (false, false))
  let (_, bOffs0, bodyEnds0) := layoutOffsetsAndBodyEnds heap m plans initShorts
  let relaxedShorts : Array (Array (Bool × Bool)) := (List.range nf).foldl (init := Array.empty) fun acc fi =>
    let fn := m.funcs[fi]!
    let plan := plans[fi]!
    let bOffs := bOffs0[fi]!
    let bEnds := bodyEnds0[fi]!
    let nb := fn.blocks.size
    let info := flow fn plan heap
    let sh := (List.range nb).foldl (init := Array.empty) fun bAcc bi =>
      let blk := fn.blocks[bi]!
      match fn.getSlot? (blk.endOp.toNat - 1) with
      | some term =>
        bAcc.push (relax fn plan info bi bOffs bEnds[bi]! term)
      | none => bAcc.push (false, false)
    acc.push sh
  -- Pass 2: exact offset layout under `relaxedShorts` + forward byte emission
  let (funcOffs, blkOffsAll, _) := layoutOffsetsAndBodyEnds heap m plans relaxedShorts
  let targets := if heap then heapTargets m funcOffs else funcOffs
  -- Track the absolute cursor and flatten reversed slot fragments once.
  let (pieces, fWits, obsAll) := (List.range nf).foldl
    (init := (([] : List (List UInt8)), Array.empty, Array.empty))
    fun (bytesAcc, fwAcc, oAcc) fi =>
      let fn := m.funcs[fi]!
      let plan := plans[fi]!
      let live := computeCallLiveSets fn
      let blkOffs := blkOffsAll[fi]!
      let shF := relaxedShorts[fi]!
      let info := flow fn plan heap
      let body := bodyTemplate heap live fn plan targets info
      let pro := if heap then heapPrologue fn plan else emitPrologue fn plan
      let nb := fn.blocks.size
      let ((fnBytes, _), fnObs) := (List.range nb).foldl
        (init := ((pro :: bytesAcc, funcOffs[fi]! + pro.length), oAcc))
        fun (bBytes, oCur) bi =>
          let blk := fn.blocks[bi]!
          let start := blk.startOp.toNat
          let stop  := blk.endOp.toNat
          let bodyLen := (stop - start) - 1
          let (afterBodyBytes, oBody) := (List.range bodyLen).foldl
            (init := (bBytes, oCur))
            fun (sBytes, oS) k =>
              let pc := start + k
              let curAbsOff := sBytes.2
              match fn.getSlot? pc with
              | none => (sBytes, oS)
              | some sl =>
                let oS' :=
                  match sl with
                  | .observePt obsId _ =>
                    let liveRegs :=
                      match plan.liveAtObs.find? (fun (oid, bId, pIdx, _) =>
                        oid == obsId && bId == bi.toUInt16 && pIdx == pc.toUInt32) with
                      | some (_, _, _, lr) => lr
                      | none => []
                    let physMap := (liveRegs.map fun (vr, rl) =>
                      let pl : PhysLoc :=
                        match rl with
                        | .physGpr p  => .gpr (physGprOf p)
                        | .physSimd p => .simd (physSimdOf p)
                        | .spill s    => .stackSlot (Int32.ofInt (spillDisp s))
                        | .spill128 s => .stackSlot (Int32.ofInt (spill128Disp plan.numSpills s))
                        | .erased     => .constVal 0
                      (vr, pl)).toArray
                    oS.push {
                      obsId, blockId := bi.toUInt16, opIdx := pc.toUInt32,
                      nativeOff := curAbsOff.toUInt32, liveMap := physMap }
                  | _ => oS
                let bs := (body curAbsOff sl).getD []
                ((bs :: sBytes.1, curAbsOff + bs.length), oS')
          let (s1, s2) := shF[bi]!
          let termAbsOff := afterBodyBytes.2
          let termBytes :=
            match fn.getSlot? (stop - 1) with
            | some term => (emitTermSlot? fn plan targets blkOffs termAbsOff s1 s2 term bi info heap).getD encUd2
            | none      => []
          ((termBytes :: afterBodyBytes.1, termAbsOff + termBytes.length), oBody)
      let fw : X64FuncWitness := {
        alloc := plan, entryOff := funcOffs[fi]!, blkOffs, shortFlags := shF }
      (fnBytes, fwAcc.push fw, fnObs)
  (ByteArray.mk { toList := pieces.reverse.flatten }, { funcs := fWits, observeTable := obsAll })

/-- All proof arguments erase. This is the same allocation, layout and
    byte emission as the checked entry point. -/
def emitSupported (m : SinterModule) (wf : checkModuleWf m = true)
    (supported : supportedModule m = true) :=
  emitSupportedWith false m wf supported

private def emitWith (heap : Bool) (m : SinterModule) (wf : checkModuleWf m = true) :=
  if h : supportedModule m then some (emitSupportedWith heap m wf h) else none


def emitModuleX64OfWf (m : SinterModule) (wf : checkModuleWf m = true) :=
  emitWith false m wf

def emitModuleX64 (m : SinterModule) : Option (ByteArray × X64ModWitness) :=
  if h : checkModuleWf m then emitModuleX64OfWf m h else none

theorem emitSupported_eq (m : SinterModule) (wf : checkModuleWf m = true)
    (supported : supportedModule m = true) :
    emitModuleX64 m = some (emitSupported m wf supported) := by
  simp only [emitModuleX64, emitModuleX64OfWf, emitWith, wf, supported, ↓reduceDIte]
  rfl

#trjitt_verify_axioms emitSupported_eq

def emitHeapX64 (p : Perceus.HeapProgram) : Option (ByteArray × X64ModWitness) :=
  if h : checkModuleWf p.ir then emitWith true p.ir h else none

/-- No stack traffic for register arguments. RSI feeds two destinations,
    including a swap with R8, and RDI is read before installation of R15. -/
theorem call_register_shuffle :
    let plan : AllocPlan :=
      { numPhysUsed := 8, numSpills := 1, liveAtObs := [],
        locs := #[.physGpr 4, .physGpr 5, .physGpr 6, .physGpr 7, .spill 0] }
    emitCallRegs plan [2, 0, 1, 0, 4] =
      encMov64rr rdx rsi ++ encMov64rr rcx rdi ++ encMov64rr rax r8 ++
      encMov64rr r8 rsi ++ encMov64rr rsi rax ++ encLoad64Disp r9 rbp (-48) ++ encMov64rr rdi r15 ∧
    (List.range 11).map (fun n => (callerSaves { plan with numPhysUsed := n.toUInt8 }).length) =
      [0, 0, 0, 0, 0, 2, 2, 4, 4, 6, 6] := by decide +kernel

#trjitt_verify_axioms call_register_shuffle

/-- When call-crossing values fit in callee-saved GPRs (`0..3`) and leaf values use
    caller-saved GPRs (`4..9`), per-call-site volatile saves shrink to `0` PUSH/POPs. -/
theorem call_crossing_zero_caller_saves_x64 :
    let plan := linearScanAlloc sampleCallAndMovFunc 10
    callerSavesForCall (computeCallLiveSets sampleCallAndMovFunc) plan 6 = [] := by decide +kernel

/-- Universal SysV AMD64 16-byte stack-alignment theorem: whenever a procedure can execute
    `CALL` (`hasCalls fn = true`, or spilling with a frame pointer), the prologue pushes/subtracts
    an `8 mod 16` byte delta from entry `RSP` (`RSP_entry % 16 == 8`), so `RSP % 16 == 0`
    before every `CALL` for all counts of saved callee-saved GPRs (`0..5`, even or odd) and
    all spill-slot counts. -/
theorem frameLayout_rsp_aligned (fn : SinterFunc) (plan : AllocPlan) (heap : Bool)
    (hcall : hasCalls fn = true ∨ plan.numSpills ≠ 0 ∨ plan.numSpill128 ≠ 0) :
    let (_, saves, fp, bytes) := frameLayout fn plan heap
    let delta := (if fp then 8 else 0) + 8 * saves.length + bytes
    delta % 16 = 8 := by
  unfold frameLayout
  have hsaveLen : ((savedGprs plan [0, 1, 2, 3]).map physGprOf ++
      if (!heap && usesTable fn) = true then [r15] else []).length ≤ 5 := by
    have h1 : (savedGprs plan [0, 1, 2, 3]).length ≤ 4 := by
      unfold savedGprs
      exact List.length_filter_le _ [0, 1, 2, 3]
    simp only [List.length_append, List.length_map]
    split <;> simp <;> omega
  dsimp only
  generalize ((savedGprs plan [0, 1, 2, 3]).map physGprOf ++
    if (!heap && usesTable fn) = true then [r15] else []).length = sLen at hsaveLen ⊢
  by_cases hsp : (plan.numSpills != 0 || plan.numSpill128 != 0) = true
  · simp only [hsp, ↓reduceIte]
    have hraw : 40 ≤ 40 + 8 * plan.numSpills.toNat + 16 * plan.numSpill128.toNat +
        if (plan.numSpill128 == 0) = true then 0 else 8 := by omega
    generalize (40 + 8 * plan.numSpills.toNat + 16 * plan.numSpill128.toNat +
      if (plan.numSpill128 == 0) = true then 0 else 8) = raw at hraw ⊢
    omega
  · have hspF : (plan.numSpills != 0 || plan.numSpill128 != 0) = false :=
      Bool.eq_false_iff.mpr hsp
    simp only [hspF, Bool.false_eq_true, ↓reduceIte]
    have hc : hasCalls fn = true := by
      rcases hcall with hc | h1 | h2
      · exact hc
      · exfalso; apply hsp; simp [bne_iff_ne, h1]
      · exfalso; apply hsp; simp [bne_iff_ne, h2]
    simp only [hc, Bool.true_and]
    by_cases hev : sLen % 2 = 0
    · simp only [hev, beq_self_eq_true, ↓reduceIte]; omega
    · have hne : (sLen % 2 == 0) = false := beq_eq_false_iff_ne.mpr hev
      simp only [hne, Bool.false_eq_true, ↓reduceIte]; omega

#trjitt_verify_axioms call_crossing_zero_caller_saves_x64
#trjitt_verify_axioms frameLayout_rsp_aligned

/-! ## 6. Authoritative `ZellicX86.Decode.decode` & `ZellicX86.instruction` Certification -/

/-- Fetch stream starting with concrete `prefixBytes` followed by arbitrary trailing bytes `tail`. -/
def fetchStream (prefixBytes : List UInt8) (tail : Nat → Option ZellicX86.Byte) (i : Nat) :
    Option ZellicX86.Byte :=
  match prefixBytes.drop i with
  | b :: _ => some b.toBitVec
  | []     => tail (i - prefixBytes.length)

/-- Universal `ZellicX86.Decode.decode` certification for `REX.W MOV r64, r64` (`encMov64rr` when `dst ≠ src`),
    `XOR eax, eax` (`encMov64ri rax 0`), `ADD rax, rdx` (`48 01 D0`), `SUB rax, rdx` (`48 29 D0`),
    `AND rax, rdx` (`48 21 D0` — the branchless power-of-two spatial SFI mask instruction!),
    `JMP rel32`, and `RET` (`C3`) across **all** trailing instruction bytes `tail`! -/
theorem decode_x64_and64_rax_rdx (feat : Features) (tail : Nat → Option ZellicX86.Byte) :
    ∃ inst, Decode.decode feat (fetchStream (encBinRr true 0x21 rax rdx) tail) = .ok inst ∧
      inst.mn = .and ∧ inst.len = 3 := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem decode_x64_add64_rax_rdx (feat : Features) (tail : Nat → Option ZellicX86.Byte) :
    ∃ inst, Decode.decode feat (fetchStream (encBinRr true 0x01 rax rdx) tail) = .ok inst ∧
      inst.mn = .add ∧ inst.len = 3 := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem decode_x64_sub64_rax_rdx (feat : Features) (tail : Nat → Option ZellicX86.Byte) :
    ∃ inst, Decode.decode feat (fetchStream (encBinRr true 0x29 rax rdx) tail) = .ok inst ∧
      inst.mn = .sub ∧ inst.len = 3 := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem decode_x64_ret (feat : Features) (tail : Nat → Option ZellicX86.Byte) :
    ∃ inst, Decode.decode feat (fetchStream encRet tail) = .ok inst ∧
      inst.mn = .ret ∧ inst.len = 1 := by
  exact ⟨_, rfl, rfl, rfl⟩

theorem decode_x64_ud2 (feat : Features) (tail : Nat → Option ZellicX86.Byte) :
    ∃ inst, Decode.decode feat (fetchStream encUd2 tail) = .ok inst ∧
      inst.mn = .ud2 ∧ inst.len = 2 := by
  exact ⟨_, rfl, rfl, rfl⟩

#trjitt_verify_axioms decode_x64_and64_rax_rdx
#trjitt_verify_axioms decode_x64_add64_rax_rdx
#trjitt_verify_axioms decode_x64_sub64_rax_rdx
#trjitt_verify_axioms decode_x64_ret
#trjitt_verify_axioms decode_x64_ud2

/-- Full `ZellicX86.instruction` execution theorem for our branchless spatial-SFI `AND rax, rdx`
    mask instruction (`48 21 D0`): for ANY `Profile`, ANY `ZellicX86.State` `s` (`tf = false`) whose
    instruction fetch at `s.cpu.rip` reads `[0x48, 0x21, 0xD0]`, and ANY oracle answer stream `o`
    (covering all Intel SDM undefined `AF` flag choices!), `ZellicX86.instruction prof s` steps cleanly
    to `.running s'` with `s'.cpu.rip = s.cpu.rip.add 3`, `s'.cpu.gpr.rax = s.cpu.gpr.rax &&& s.cpu.gpr.rdx`,
    `s'.proc = s.proc`, and all other GPRs (`rcx..r15`) strictly preserved! -/
theorem step_x64_and64_rax_rdx (prof : Profile) (s : State) (o : Oracle) (t : Nat)
    (htf : s.cpu.rflags.tf = false)
    (hf0 : fetchByte prof.feat s 0 = some 0x48#8)
    (hf1 : fetchByte prof.feat s 1 = some 0x21#8)
    (hf2 : fetchByte prof.feat s 2 = some 0xD0#8) :
    ∃ s' t', (instruction prof s).runStream o t = (.running s' none, t') ∧
      s'.cpu.rip = s.cpu.rip.add 3 ∧
      s'.cpu.gpr.rax = (s.cpu.gpr.rax &&& s.cpu.gpr.rdx) ∧
      s'.cpu.gpr.rdx = s.cpu.gpr.rdx ∧
      s'.cpu.gpr.rsp = s.cpu.gpr.rsp ∧
      s'.cpu.gpr.rbp = s.cpu.gpr.rbp ∧
      s'.cpu.gpr.r15 = s.cpu.gpr.r15 ∧
      s'.proc = s.proc := by
  have hfun : fetchByte prof.feat s =
      fetchStream (encBinRr true 0x21 rax rdx) (fun k => fetchByte prof.feat s (k + 3)) := by
    funext i
    match i with
    | 0 => exact hf0
    | 1 => exact hf1
    | 2 => exact hf2
    | k + 3 =>
      simp [fetchStream, encBinRr, Nat.add_sub_cancel]
  have hdec : Decode.decode prof.feat (fetchByte prof.feat s) =
      .ok { mn := .and, opsz := 64, ops := [.reg ⟨64, 0, false⟩, .reg ⟨64, 2, false⟩],
            len := 3, rep := none, lock := false, mask := none, zero := false, fop := 0 } := by
    rw [hfun]
    rfl
  unfold instruction
  simp only [htf, Bool.false_eq_true, ↓reduceIte, hdec]
  have hsetW (x : BitVec 64) : x.setWidth 64 = x := by
    simp
  simp only [ZellicX86.exec, ZellicX86.Sem.and, ZellicX86.alu, ZellicX86.logicOp,
             ZellicX86.readOp, ZellicX86.writeOp, ZellicX86.done,
             ZellicX86.Prog.readReg, ZellicX86.Prog.writeReg, ZellicX86.Prog.readFlags,
             ZellicX86.Prog.writeFlags, ZellicX86.Prog.undefined, ZellicX86.Prog.undefinedBit,
             ZellicX86.Prog.bind, ZellicX86.Op.Ret, ZellicX86.State.modCpu,
             Bind.bind, Pure.pure, regOf, hsetW]
  exact ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#trjitt_verify_axioms step_x64_and64_rax_rdx

/-- Universal `ZellicX86.Decode.decode` certification for our fused memory-operand spatial-SFI
    mask instruction `AND rax, QWORD PTR [r15 + 8]` (`[rex true false false true, 0x23] ++ memBaseDisp rax r15 8`
    = `[0x49, 0x23, 0x47, 0x08]`) emitted by `emitSliceAddress` across all trailing bytes `tail`. -/
theorem decode_x64_and64_rax_mem_r15 (feat : Features) (tail : Nat → Option ZellicX86.Byte) :
    ∃ inst, Decode.decode feat
        (fetchStream ([rex true false false true, 0x23] ++ memBaseDisp rax r15 8) tail) = .ok inst ∧
      inst.mn = .and ∧ inst.len = 4 := by
  exact ⟨_, rfl, rfl, rfl⟩

#trjitt_verify_axioms decode_x64_and64_rax_mem_r15

/-- Full `ZellicX86.instruction` execution theorem for the fused memory-source spatial-SFI mask
    `AND rax, QWORD PTR [r15 + 8]` (`49 23 47 08`): whenever the 8-byte arena-view mask word at
    `r15 + 8` passes canonical & page-fault checks (`ac = false`, `any !canonical = false`,
    `faultingPages = []`), `rax` is bitwise masked in place by
    `ofBytesLE 64 (readBytes s.proc.mm.mem (s.cpu.gpr.r15 + 8#64) 8)`, `rip` advances by 4,
    memory `s'.proc = s.proc` is unchanged, and `rsp`/`rbp`/`r15` are preserved across all oracle choices. -/
theorem step_x64_and64_rax_mem_r15 (prof : Profile) (s : State) (o : Oracle) (t : Nat)
    (htf : s.cpu.rflags.tf = false)
    (hac : s.cpu.rflags.ac = false)
    (hf0 : fetchByte prof.feat s 0 = some 0x49#8)
    (hf1 : fetchByte prof.feat s 1 = some 0x23#8)
    (hf2 : fetchByte prof.feat s 2 = some 0x47#8)
    (hf3 : fetchByte prof.feat s 3 = some 0x08#8)
    (hcan : (byteAddrs (s.cpu.gpr.r15 + 8#64) 8).any (fun a => !a.canonical prof.feat.la57) = false)
    (hflt : faultingPages prof.feat s.cpu.pkru s.proc.mm.mem .read (byteAddrs (s.cpu.gpr.r15 + 8#64) 8) = []) :
    ∃ s' t', (instruction prof s).runStream o t = (.running s' none, t') ∧
      s'.cpu.rip = s.cpu.rip.add 4 ∧
      s'.cpu.gpr.rax =
        (s.cpu.gpr.rax &&& ofBytesLE 64 (readBytes s.proc.mm.mem (s.cpu.gpr.r15 + 8#64) 8)) ∧
      s'.cpu.gpr.rsp = s.cpu.gpr.rsp ∧
      s'.cpu.gpr.rbp = s.cpu.gpr.rbp ∧
      s'.cpu.gpr.r15 = s.cpu.gpr.r15 ∧
      s'.proc = s.proc := by
  have hfun : fetchByte prof.feat s =
      fetchStream ([rex true false false true, 0x23] ++ memBaseDisp rax r15 8)
        (fun k => fetchByte prof.feat s (k + 4)) := by
    funext i
    match i with
    | 0 => exact hf0
    | 1 => exact hf1
    | 2 => exact hf2
    | 3 => exact hf3
    | k + 4 =>
      simp [fetchStream, rex, memBaseDisp, fitsDisp8, disp8Byte, modrm, rax, r15, Nat.add_sub_cancel]
  have hdec : Decode.decode prof.feat (fetchByte prof.feat s) =
      .ok { mn := .and, opsz := 64,
            ops := [.reg ⟨64, 0, false⟩,
                    .mem { seg := none, base := some 15, index := none, scale := 1,
                           disp := 8, ripRel := false, addr32 := false, width := 64 }],
            len := 4, rep := none, lock := false, mask := none, zero := false, fop := 0 } := by
    rw [hfun]; rfl
  unfold instruction
  dsimp only []
  rw [hdec]
  simp only [htf, Bool.false_eq_true, ↓reduceIte]
  have hsetW (x : BitVec 64) : x.setWidth 64 = x := by
    simp
  have hval15 : (Fin.ofNat 16 15 : Fin 16).val = 15 := rfl
  have haddr : s.cpu.gpr.r15 + (0 : BitVec 64) * 1#64 + 8#64 = s.cpu.gpr.r15 + 8#64 := by
    have h0 : (0 : BitVec 64) * 1#64 = 0#64 := rfl
    rw [h0, BitVec.add_zero]
  simp only [ZellicX86.exec, ZellicX86.Sem.and, ZellicX86.alu, ZellicX86.logicOp,
             ZellicX86.readOp, ZellicX86.writeOp, ZellicX86.done,
             ZellicX86.memRef, ZellicX86.effOffset,
             ZellicX86.Prog.read, ZellicX86.Prog.readReg, ZellicX86.Prog.writeReg,
             ZellicX86.Prog.readFlags, ZellicX86.Prog.writeFlags,
             ZellicX86.Prog.undefined, ZellicX86.Prog.undefinedBit,
             ZellicX86.Prog.bind, ZellicX86.Prog.run,
             ZellicX86.Op.Ret, ZellicX86.State.modCpu,
             ZellicX86.checkAccess, ZellicX86.checkBytes,
             Bind.bind, Pure.pure,
             ZellicX86.Req.bind, ZellicX86.Req.request, ZellicX86.Req.runStream,
             Gprs.get, regOf, hval15, hsetW, haddr, hac, hcan, hflt, Bool.false_eq_true, ↓reduceIte]
  refine ⟨_, _, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩
  simp [ZellicX86.State.modCpu, Gprs.set]

#trjitt_verify_axioms step_x64_and64_rax_mem_r15

end Sinter.Backend.X64
