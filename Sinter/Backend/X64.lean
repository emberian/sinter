/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.X64Encoding
import Sinter.Backend.NativeLayout
import Sinter.Backend.HeapCall
import Sinter.Backend.RuntimeTemplate
import Sinter.Perceus.HeapProgram
import Sinter.Isa.FloatSimd

/-!
# Single-pass x86-64 Native Emitter & `ZellicX86` Step Proofs (`Sinter.Backend.X64`)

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
3. Backward jumps use rel8 when possible. Forward jumps reserve rel32 fields.
4. **Pure-Kernel `ZellicX86` Decode & Step Theorems**:
   Proved directly against `ZellicX86.Decode.decode` and `ZellicX86.instruction`.
   Each public proof is audited by `sinter-check-env`.
-/

set_option autoImplicit false

namespace Sinter.Backend.X64

open Sinter.Ir Sinter.Backend

private def encCmov (ccCode : UInt8) (dst src : PReg) : Encoding :=
  (Encoding.four (rex true (dst ≥ 8) false (src ≥ 8)) 0x0F (0x40 + ccCode) (modrm 3 dst src))

private def encLeaDisp (dst base : PReg) (disp : Int) : Encoding :=
  (Encoding.two (rex true (dst ≥ 8) false (base ≥ 8)) 0x8D) ++ memBaseDisp dst base disp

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
def encJmp (short : Bool) (disp : Int) : Encoding :=
  if short then (Encoding.two 0xEB (disp8Byte disp))
  else (Encoding.one 0xE9) ++ disp32Bytes disp

def encJcc (ccCode : UInt8) (short : Bool) (disp : Int) : Encoding :=
  if short then (Encoding.two (0x70 + (ccCode &&& 15)) (disp8Byte disp))
  else (Encoding.two 0x0F (0x80 + (ccCode &&& 15))) ++ disp32Bytes disp

def encCallRel32 (disp : Int) : Encoding :=
  (Encoding.one 0xE8) ++ disp32Bytes disp

def encRet : Encoding := (Encoding.one 0xC3)
def encUd2 : Encoding := (Encoding.two 0x0F 0x0B)

/-- SSE/SSE2/SSSE3/SSE4.1 register-register encoder (`[pref] [REX] [opc...] ModRM(3, reg, rm)`). -/
def encSseRR (pref opc : Encoding) (reg rm : PReg) (rexW : Bool := false) : Encoding :=
  let needRex := rexW || reg ≥ 8 || rm ≥ 8
  pref ++ (if needRex then (Encoding.one (rex rexW (reg ≥ 8) false (rm ≥ 8))) else Encoding.nil) ++ opc ++ (Encoding.one (modrm 3 reg rm))

def encSseRRI (pref opc : Encoding) (reg rm : PReg) (imm8 : UInt8) (rexW : Bool := false) : Encoding :=
  encSseRR pref opc reg rm rexW ++ (Encoding.one imm8)

def encMovdquLdDisp (dst base : PReg) (disp : Int) : Encoding :=
  (Encoding.one 0xF3) ++ rexOpt32 (dst ≥ 8) false (base ≥ 8) ++ (Encoding.two 0x0F 0x6F) ++ memBaseDisp dst base disp

def encMovdquStDisp (base src : PReg) (disp : Int) : Encoding :=
  (Encoding.one 0xF3) ++ rexOpt32 (src ≥ 8) false (base ≥ 8) ++ (Encoding.two 0x0F 0x7F) ++ memBaseDisp src base disp

def encLoad128Indexed (dst base idx : PReg) : Encoding :=
  (Encoding.one 0xF3) ++ rexOpt32 (dst ≥ 8) (idx ≥ 8) (base ≥ 8) ++ (Encoding.two 0x0F 0x6F) ++ memBaseIdx dst base idx

def encStore128Indexed (base idx src : PReg) : Encoding :=
  (Encoding.one 0xF3) ++ rexOpt32 (src ≥ 8) (idx ≥ 8) (base ≥ 8) ++ (Encoding.two 0x0F 0x7F) ++ memBaseIdx src base idx

/-! ## 3. Stack Frame & `RegLoc` Materialization Helpers -/

/-- Fixed offsets leave space for up to five saved registers below RBP. -/
@[inline] def spillDisp (s : UInt16) : Int :=
  -(48 + 8 * (s.toNat : Int))

@[inline] def spill128Disp (numSpills s128 : UInt16) : Int :=
  -(48 + 8 * (numSpills.toNat : Int) + 16 * ((s128.toNat : Int) + 1))

/-- Read an SSA `VReg` into target physical GPR `dst`. -/
def loadVRegInto (plan : AllocPlan) (r : VReg) (dst : PReg) : Encoding :=
  match plan.locOf r with
  | .physGpr p  => encMov64rr dst (physGprOf p)
  | .spill s    => encLoad64Disp dst rbp (spillDisp s)
  | .physSimd p => encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x7E) (physSimdOf p) dst true
  | .spill128 s => encLoad64Disp dst rbp (spill128Disp plan.numSpills s)
  | .erased     => encMov64ri dst 0

/-- Store value currently in GPR `src` into SSA `VReg` `r`'s assigned `RegLoc`. -/
def storeFromIntoVReg (plan : AllocPlan) (src : PReg) (r : VReg) : Encoding :=
  match plan.locOf r with
  | .physGpr p  => encMov64rr (physGprOf p) src
  | .spill s    => encStore64Disp rbp src (spillDisp s)
  | .physSimd p => encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) (physSimdOf p) src true
  | .spill128 s => encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm15 src true ++ encMovdquStDisp rbp xmm15 (spill128Disp plan.numSpills s)
  | .erased     => Encoding.nil

/-- Read an SSA `VReg` (`f32`/`f64`/`v128` or GPR) into target 128-bit XMM register `dstX`. -/
def loadSimdInto (plan : AllocPlan) (r : VReg) (dstX : PReg) : Encoding :=
  match plan.locOf r with
  | .physSimd p => if dstX == physSimdOf p then Encoding.nil else encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x6F) dstX (physSimdOf p)
  | .spill128 s => encMovdquLdDisp dstX rbp (spill128Disp plan.numSpills s)
  | .physGpr p  => encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) dstX (physGprOf p) true
  | .spill s    => encLoad64Disp rax rbp (spillDisp s) ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) dstX rax true
  | .erased     => encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xEF) dstX dstX

/-- Store 128-bit XMM value `srcX` into SSA `VReg` `r`'s assigned `RegLoc`. -/
def storeSimdFrom (plan : AllocPlan) (srcX : PReg) (r : VReg) : Encoding :=
  match plan.locOf r with
  | .physSimd p => if physSimdOf p == srcX then Encoding.nil else encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x6F) (physSimdOf p) srcX
  | .spill128 s => encMovdquStDisp rbp srcX (spill128Disp plan.numSpills s)
  | .physGpr p  => encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x7E) srcX (physGprOf p) true
  | .spill s    => encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x7E) srcX rax true ++ encStore64Disp rbp rax (spillDisp s)
  | .erased     => Encoding.nil

private def copyGpr (srcPlan dstPlan : AllocPlan) (a f : VReg) : Encoding :=
  match srcPlan.locOf a, dstPlan.locOf f with
  | .physGpr p, _ => storeFromIntoVReg dstPlan (physGprOf p) f
  | _, .physGpr p => loadVRegInto srcPlan a (physGprOf p)
  | _, _ => loadVRegInto srcPlan a rax ++ storeFromIntoVReg dstPlan rax f

private def copySimd (srcPlan dstPlan : AllocPlan) (a f : VReg) : Encoding :=
  match srcPlan.locOf a, dstPlan.locOf f with
  | .physSimd p, _ => storeSimdFrom dstPlan (physSimdOf p) f
  | _, .physSimd p => loadSimdInto srcPlan a (physSimdOf p)
  | _, _ => loadSimdInto srcPlan a xmm15 ++ storeSimdFrom dstPlan xmm15 f

/-- Rotate block arguments through `rdx` and `xmm14`. Spill-to-spill copies
    use `rax` and `xmm15`, so a saved cycle value survives intervening moves. -/
def emitParallelMoves (srcPlan dstPlan : AllocPlan) (actuals formals : List VReg) : Encoding :=
  let gprBytes := (scheduleParallelMoves srcPlan dstPlan actuals formals false).encode fun
    | .copy a f => copyGpr srcPlan dstPlan a f
    | .save a => loadVRegInto srcPlan a rdx
    | .restore f => storeFromIntoVReg dstPlan rdx f
  let simdBytes := (scheduleParallelMoves srcPlan dstPlan actuals formals true).encode fun
    | .copy a f => copySimd srcPlan dstPlan a f
    | .save a => loadSimdInto srcPlan a xmm14
    | .restore f => storeSimdFrom dstPlan xmm14 f
  gprBytes ++ simdBytes

/-- Save only the given volatile allocation indices (`4..9`), padding an odd count with
    the one-byte PUSH/POP of scratch RCX to keep RSP 16-byte aligned. -/
private def callerSavesList (regs : List PReg) : List PReg :=
  (regs.map physGprOf) ++ (if regs.length % 2 == 0 then [] else [rcx])

/-- The allocator uses a prefix of the register file. Save just its volatile
    suffix, padding an odd count with the one-byte PUSH/POP of scratch RCX. -/
private def callerSaves (plan : AllocPlan) : List PReg :=
  callerSavesList (([4, 5, 6, 7, 8, 9] : List PReg).filter (· < plan.numPhysUsed))

/-- Per-call-site volatile GPR saves: only save volatile physical GPRs (`4..9`) that hold
    a value actually live across this `.call` (`tokOut`). Falls back to `callerSaves plan`
    if `fn` does not record `tokOut` (e.g. standalone slot tests). -/
def callerSavesForCall (live : TreeScan.RegRows) (plan : AllocPlan) (tokOut : VReg) : List PReg :=
  match live[tokOut.toNat]? with
  | none => callerSaves plan
  | some liveAcross =>
    callerSavesList (liveColors plan liveAcross .physGpr [4, 5, 6, 7, 8, 9])

/-- Per-call-site volatile SIMD saves: all allocatable `xmm0..xmm11` are caller-saved on
    SysV AMD64. Save every `physSimd` register holding a value live across `.call` (`tokOut`). -/
def callerSimdSavesForCall (live : TreeScan.RegRows) (plan : AllocPlan) (tokOut : VReg) : List PReg :=
  let bank := (List.range 12).map Nat.toUInt8
  let regs := match live[tokOut.toNat]? with
    | none => bank.filter fun p => plan.locs.contains (RegLoc.physSimd p)
    | some liveAcross => liveColors plan liveAcross .physSimd bank
  regs.map physSimdOf

-- Interleave GPR and SIMD indices. Keep all UInt8 values distinct, even
-- for unvalidated allocation plans, with no truncation at the word size.
private def colorBit : RegLoc → Nat
  | .physGpr i => 1 <<< (2 * i.toNat)
  | .physSimd i => 1 <<< (2 * i.toNat + 1)
  | _ => 0

private def colors (p : AllocPlan) (rs : Array VReg) : Nat :=
  rs.foldl (fun bits r => bits ||| colorBit (p.locOf r)) 0

private theorem colors_at (p : AllocPlan) (rs : Array VReg) (i : Nat) (l : RegLoc)
    (bit : ∀ k, (colorBit k).testBit i = (k == l)) :
    (colors p rs).testBit i = rs.any (fun r => p.locOf r == l) := by
  have aux (xs : List VReg) (n : Nat) :
      (xs.foldl (fun m r => m ||| colorBit (p.locOf r)) n).testBit i =
        (n.testBit i || xs.any (fun r => p.locOf r == l)) := by
    induction xs generalizing n with
    | nil => simp
    | cons x xs ih => rw [List.foldl_cons,ih,Nat.testBit_or,bit,List.any_cons,Bool.or_assoc]
  simp only [colors, ← Array.foldl_toList, aux]
  simp

/-- Collect both volatile register banks in a single live-row traversal. -/
def callerSaveLists (live : TreeScan.RegRows) (p : AllocPlan) (tok : VReg) :=
  match live[tok.toNat]? with
  | none => (callerSaves p, ((List.range 12).map Nat.toUInt8 |>.filter fun i =>
      p.locs.contains (.physSimd i)).map physSimdOf)
  | some rs =>
    let bits := colors p rs
    let gprs := ([4,5,6,7,8,9] : List UInt8).filter fun (i : UInt8) => bits.testBit (2 * i.toNat)
    let simd := ((List.range 12).map Nat.toUInt8).filter fun (i : UInt8) => bits.testBit (2 * i.toNat + 1)
    (callerSavesList gprs, simd.map physSimdOf)

theorem callerSaveLists_eq (live : TreeScan.RegRows) (p : AllocPlan) (tok : VReg) :
    callerSaveLists live p tok = (callerSavesForCall live p tok, callerSimdSavesForCall live p tok) := by
  unfold callerSaveLists callerSavesForCall callerSimdSavesForCall
  cases live[tok.toNat]? with
  | none => rfl
  | some rs =>
    have g (i : UInt8) : (colors p rs).testBit (2*i.toNat) =
        rs.any (fun r => p.locOf r == .physGpr i) := by
      apply colors_at
      intro k
      cases k <;> apply Bool.eq_iff_iff.mpr <;>
        simp [colorBit,Nat.shiftLeft_eq,Nat.testBit_two_pow,UInt8.toNat_inj, Nat.mul_right_inj (by decide : 2 ≠ 0)] <;> omega
    have v (i : UInt8) : (colors p rs).testBit (2*i.toNat+1) =
        rs.any (fun r => p.locOf r == .physSimd i) := by
      apply colors_at
      intro k
      cases k <;> apply Bool.eq_iff_iff.mpr <;>
        simp [colorBit,Nat.shiftLeft_eq,Nat.testBit_two_pow,UInt8.toNat_inj, Nat.mul_right_inj (by decide : 2 ≠ 0)] <;> omega
    simp only [liveColors, g, v]

/-- Save and restore 128-bit XMM registers on the stack in 16-byte-aligned chunks (`0` bytes when empty). -/
def emitSimdCallerSaves (regs : List PReg) : Encoding × Encoding :=
  if regs.isEmpty then (Encoding.nil, Encoding.nil) else
  let bytes : Nat := 16 * regs.length
  let save := encGrp1Imm true 5 rsp bytes ++
    (regs.zipIdx.encode fun (x, i) => encMovdquStDisp rsp x (16 * i : Int))
  let restore :=
    (regs.zipIdx.encode fun (x, i) => encMovdquLdDisp x rsp (16 * i : Int)) ++
    encGrp1Imm true 0 rsp bytes
  (save, restore)

/-- Schedule in architectural register numbers so RDX and RCX, which have
    no allocation index, participate just like RSI, R8 and R9. Delay all
    non-GPR sources until the old argument registers have no readers.
    RDI may itself hold an actual, so install the arena pointer last. -/
def emitCallRegs (plan : AllocPlan) (actuals : List VReg) (heap := false) : Encoding :=
  let args := (actuals.take 5).zipIdx
  let regs := args.filterMap fun (a, i) =>
    match plan.locOf a with
    | .physGpr p => some ((physGprOf p).toUInt16, (abiArgReg i).toUInt16)
    | _ => none
  let bank := { plan with locs := ((List.range 16).map fun i => RegLoc.physGpr i.toUInt8).toArray }
  let moves := scheduleParallelMoves bank bank (regs.map Prod.fst) (regs.map Prod.snd) false
  let copies := moves.encode fun
    | .copy src dst => encMov64rr dst.toUInt8 src.toUInt8
    | .save src => encMov64rr rax src.toUInt8
    | .restore dst => encMov64rr dst.toUInt8 rax
  let loads := args.encode fun (a, i) =>
    match plan.locOf a with
    | .physGpr _ => Encoding.nil
    | _ => loadVRegInto plan a (abiArgReg i)
  copies ++ loads ++ if heap then Encoding.nil else encMov64rr rdi r15

/-- Only arguments beyond R9 occupy outgoing stack slots. Push right to
    left before overwriting any sources, with padding above the last word.
    Spill loads remain relative to RBP throughout. -/
private def emitStackArgs (plan : AllocPlan) (args : List VReg) : Encoding × Encoding :=
  if args.isEmpty then (Encoding.nil, Encoding.nil) else
  let pad := args.length % 2
  let stores := args.reverse.encode fun a =>
    match plan.locOf a with
    | .physGpr p => encPush (physGprOf p)
    | _ => loadVRegInto plan a rax ++ encPush rax
  ((if pad == 0 then Encoding.nil else encPush rax) ++ stores,
    encGrp1Imm true 0 rsp (8 * (args.length + pad) : Nat))

/-- Store incoming spill/SIMD words before any register is overwritten.
    Schedule the remaining copies by architectural register number, using
    RAX to rotate cycles. Stack words are loaded after the last copy. -/
def incoming (fn : SinterFunc) (plan : AllocPlan) (stackBase := rbp) (first : Nat := 16) : Encoding :=
  let args := entryFormals fn
  let ins := (args.take 5).zipIdx
  let stores := ins.encode fun (f,i) =>
    match plan.locOf f with
    | .physGpr _ => Encoding.nil
    | _ => storeFromIntoVReg plan (abiArgReg i) f
  let regs := ins.filterMap fun (f,i) =>
    match plan.locOf f with
    | .physGpr p => some ((abiArgReg i).toUInt16, (physGprOf p).toUInt16)
    | _ => none
  let bank := { plan with locs := ((List.range 16).map fun i => RegLoc.physGpr i.toUInt8).toArray }
  let moves := scheduleParallelMoves bank bank (regs.map Prod.fst) (regs.map Prod.snd) false
  let copies := moves.encode fun
    | .copy a f => encMov64rr f.toUInt8 a.toUInt8
    | .save a => encMov64rr rax a.toUInt8
    | .restore f => encMov64rr f.toUInt8 rax
  let stack := (args.drop 5).zipIdx.encode fun (f,i) =>
    let disp : Int := (first + 8 * i : Nat)
    match plan.locOf f with
    | .physGpr p => encLoad64Disp (physGprOf p) stackBase disp
    | .erased => Encoding.nil
    | _ => encLoad64Disp rax stackBase disp ++ storeFromIntoVReg plan rax f
  stores ++ copies ++ stack

/-- Reserve the fixed observation spill offsets only for spilling functions.
    With no spills the alignment pad depends just on the pushed words. -/
private def frameLayout (fn : SinterFunc) (plan : AllocPlan) (heap : Bool)
    (table := usesTable fn) (calls := hasCalls fn) :
    Bool × List PReg × Bool × Nat :=
  let pin := !heap && table
  let saves := (savedGprs plan [0,1,2,3]).map physGprOf ++ if pin then [r15] else []
  let spills := plan.numSpills != 0 || plan.numSpill128 != 0
  let bytes := if spills then
      let raw := 40 + 8 * plan.numSpills.toNat + 16 * plan.numSpill128.toNat +
        (if plan.numSpill128 == 0 then 0 else 8)
      (raw + 15) / 16 * 16 - 8 * saves.length
    else if calls && saves.length % 2 == 0 then 8 else 0
  (pin, saves, spills, bytes)

/-- Incoming stack words are addressed through RSP in a frameless
    function, including when reusing the caller's words for a tail call. -/
private def stackWords (fp : Bool) (saved bytes : Nat) : PReg × Nat :=
  if fp then (rbp,16) else (rsp,8 * (saved + 1) + bytes)

private def frame (fn : SinterFunc) (plan : AllocPlan) (heap : Bool)
    (table := usesTable fn) (calls := hasCalls fn) :
    Encoding × Encoding :=
  let (pin, saves, fp, bytes) := frameLayout fn plan heap table calls
  let (base, first) := stackWords fp saves.length bytes
  let setup := (if fp then encPush rbp ++ encMov64rr rbp rsp else Encoding.nil) ++
    saves.encode encPush ++ encStackAlloc bytes ++
    (if pin then encMov64rr r15 rdi else Encoding.nil) ++
    incoming fn plan base first
  let teardown := (if bytes == 0 then Encoding.nil else encGrp1Imm true 0 rsp bytes) ++
    saves.reverse.encode encPop ++ (if fp then encPop rbp else Encoding.nil)
  (setup, teardown)

def emitPrologue (fn : SinterFunc) (plan : AllocPlan) : Encoding :=
  (frame fn plan false).1

def flow (fn : SinterFunc) (plan : AllocPlan) (heap : Bool) :=
  branchInfo fn (heap && (incoming fn plan).isEmpty)

/-! ## 4. Per-Slot Deterministic x86-64 Machine-Code Template (`emitSlotBytes`) -/

/-- Fast predicted-not-taken cold-branch SSE2/SSE4.1 NaN canonicalization for `xReg`
    (`f32` / `f32x4` `0x7FC00000` or `f64` / `f64x2` `0x7FF8000000000000`):
    In the 99.9999% ordered non-NaN hot path, executes just 3 macro-fused SSE instructions
    (`movdqu xmm14, xReg; cmpunordp{s,d} xmm14, xmm14; ptest xmm14, xmm14; jz +skip`)!
    Whenever ANY lane is NaN, falls into the exact Wasm canonical-NaN blend. -/
def emitCanonNanRegX64 (xReg : PReg) (is64 : Bool) : Encoding :=
  let splatCanon :=
    if is64 then
      encMov64ri rax 0x7FF8000000000000 ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm15 rax true ++
      encSseRRI (Encoding.one 0x66) (Encoding.two 0x0F 0x70) xmm15 xmm15 0x44 -- PSHUFD xmm15, xmm15, 0x44 (broadcast qword)
    else
      encMov64ri rax 0x7FC00000 ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm15 rax false ++
      encSseRRI (Encoding.one 0x66) (Encoding.two 0x0F 0x70) xmm15 xmm15 0x00 -- PSHUFD xmm15, xmm15, 0x00 (broadcast dword)
  let cmpUnord :=
    if is64 then encSseRRI (Encoding.one 0x66) (Encoding.two 0x0F 0xC2) xmm14 xmm14 3 -- CMPUNORDPD xmm14, xmm14
    else encSseRRI Encoding.nil (Encoding.two 0x0F 0xC2) xmm14 xmm14 3             -- CMPUNORDPS xmm14, xmm14
  let coldFix :=
    splatCanon ++
    encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xDB) xmm15 xmm14 ++ -- PAND xmm15, xmm14
    encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xDF) xmm14 xReg ++  -- PANDN xmm14, xReg
    encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x6F) xReg xmm14 ++
    encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xEB) xReg xmm15     -- POR xReg, xmm15
  encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x6F) xmm14 xReg ++
  cmpUnord ++
  encSseRR (Encoding.one 0x66) (Encoding.three 0x0F 0x38 0x17) xmm14 xmm14 ++ -- PTEST xmm14, xmm14 (ZF=1 iff 0 NaN lanes!)
  encJcc 0x4 true (coldFix.length : Int) ++         -- JZ +coldFix.length
  coldFix

@[inline] def emitCanonNanX64 (is64 : Bool) : Encoding :=
  emitCanonNanRegX64 xmm12 is64

/-- Wasm signed-zero + canonical-NaN `min`/`max` on `xmm12` (a) and `xmm13` (b) -> `xmm12`:
    Fast-paths the ordered case via `PTEST + JZ` over the cold canonical-NaN splat! -/
def emitWasmMinMaxX64 (is64 isMax : Bool) : Encoding :=
  let pref := if is64 then (Encoding.one 0x66) else Encoding.nil
  let minMaxOpc : UInt8 := if isMax then 0x5F else 0x5D
  let combOpc   : UInt8 := if isMax then 0xDB else 0xEB -- PAND for max (+0.0), POR for min (-0.0)
  let coldNan :=
    (if is64 then
       encMov64ri rax 0x7FF8000000000000 ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm15 rax true ++
       encSseRRI (Encoding.one 0x66) (Encoding.two 0x0F 0x70) xmm15 xmm15 0x44
     else
       encMov64ri rax 0x7FC00000 ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm15 rax false ++
       encSseRRI (Encoding.one 0x66) (Encoding.two 0x0F 0x70) xmm15 xmm15 0x00) ++
    encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xDB) xmm15 xmm12 ++ -- xmm15 := mask & canonNan
    encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xDF) xmm12 xmm14 ++ -- xmm12 := ~mask & combRes
    encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xEB) xmm12 xmm15 ++ -- xmm12 := (~mask & combRes) | (mask & canonNan)
    encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x6F) xmm14 xmm12    -- xmm14 := blended result
  -- xmm14 := MIN/MAX(a, b); xmm15 := MIN/MAX(b, a); xmm14 := COMB(xmm14, xmm15)
  -- xmm12 := CMPUNORD(a, b); if no NaNs (`PTEST xmm12, xmm12; JZ`), skip `coldNan`!
  encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x6F) xmm14 xmm12 ++
  encSseRR pref (Encoding.two 0x0F minMaxOpc) xmm14 xmm13 ++
  encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x6F) xmm15 xmm13 ++
  encSseRR pref (Encoding.two 0x0F minMaxOpc) xmm15 xmm12 ++
  encSseRR (Encoding.one 0x66) (Encoding.two 0x0F combOpc) xmm14 xmm15 ++
  encSseRRI pref (Encoding.two 0x0F 0xC2) xmm12 xmm13 3 ++
  encSseRR (Encoding.one 0x66) (Encoding.three 0x0F 0x38 0x17) xmm12 xmm12 ++
  encJcc 0x4 true (coldNan.length : Int) ++
  coldNan ++
  encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x6F) xmm12 xmm14

/-- Direct destination-XMM binary SSE helper (`0` scratch `MOVDQU`s when operands live in `xmm0..11`). -/
private def emitSimdBinDirect (plan : AllocPlan) (comm : Bool) (pref opc : Encoding)
    (dst s1 s2 : VReg) : Encoding :=
  match plan.locOf dst, plan.locOf s2 with
  | .physSimd pD, .physSimd p2 =>
    let xD := physSimdOf pD
    let x2 := physSimdOf p2
    if xD != x2 || s1 == s2 then
      loadSimdInto plan s1 xD ++ encSseRR pref opc xD x2
    else if comm then
      match plan.locOf s1 with
      | .physSimd p1 => encSseRR pref opc xD (physSimdOf p1)
      | _            => loadSimdInto plan s1 xmm12 ++ encSseRR pref opc xD xmm12
    else
      loadSimdInto plan s1 xmm12 ++ encSseRR pref opc xmm12 x2 ++ encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x6F) xD xmm12
  | _, _ =>
    loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ encSseRR pref opc xmm12 xmm13 ++ storeSimdFrom plan xmm12 dst

/-- Direct destination-XMM binary FP helper with cold-branch Wasm canonical-NaN guard. -/
private def emitFpBinCanonDirect (plan : AllocPlan) (comm is64 : Bool) (pref opc : Encoding)
    (dst s1 s2 : VReg) : Encoding :=
  match plan.locOf dst, plan.locOf s2 with
  | .physSimd pD, .physSimd p2 =>
    let xD := physSimdOf pD
    let x2 := physSimdOf p2
    if xD != x2 || s1 == s2 then
      loadSimdInto plan s1 xD ++ encSseRR pref opc xD x2 ++ emitCanonNanRegX64 xD is64
    else if comm then
      match plan.locOf s1 with
      | .physSimd p1 => encSseRR pref opc xD (physSimdOf p1) ++ emitCanonNanRegX64 xD is64
      | _            => loadSimdInto plan s1 xmm12 ++ encSseRR pref opc xD xmm12 ++ emitCanonNanRegX64 xD is64
    else
      loadSimdInto plan s1 xmm12 ++ encSseRR pref opc xmm12 x2 ++ emitCanonNanRegX64 xmm12 is64 ++ encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x6F) xD xmm12
  | _, _ =>
    loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ encSseRR pref opc xmm12 xmm13 ++ emitCanonNanX64 is64 ++ storeSimdFrom plan xmm12 dst

/-- Emit x86-64 SSE2/SSSE3/SSE4.1 machine bytes for `SinterSlot.fpSimd`. -/
def emitFpSimdX64 (plan : AllocPlan) (opCode : UInt8) (dst s1 s2 s3 : VReg) (imm32 : UInt32) : Encoding :=
  match Sinter.Isa.FloatSimd.FpSimdOp.ofCode? opCode with
  | none => encUd2
  | some op =>
    let ucomiCmp (is64 : Bool) (fpCc : Sinter.Isa.FloatSimd.FpCmpOp) : Encoding :=
      let input (r : VReg) (scratch : PReg) : Encoding × PReg := match plan.locOf r with
        | .physSimd p => (Encoding.nil, physSimdOf p)
        | _ => (loadSimdInto plan r scratch, scratch)
      let (lhs, x) := input s1 xmm12
      let (rhs, y) := input s2 xmm13
      let ucomi := if is64 then encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x2E) x y
                   else encSseRR Encoding.nil (Encoding.two 0x0F 0x2E) x y
      -- UCOMISS/UCOMISD sets ZF=1,PF=1,CF=1 on unordered (NaN)!
      let setLogic : Encoding :=
        match fpCc with
        | .eq => (Encoding.four 0x0F 0x94 0xC0 0x0F ++ Encoding.four 0x9B 0xC2 0x21 0xD0) -- sete al; setnp dl; and eax, edx
        | .ne => (Encoding.four 0x0F 0x95 0xC0 0x0F ++ Encoding.four 0x9A 0xC2 0x09 0xD0) -- setne al; setp dl; or eax, edx
        | .lt => encSseRR (if is64 then (Encoding.one 0x66) else Encoding.nil) (Encoding.two 0x0F 0x2E) y x ++ (Encoding.three 0x0F 0x97 0xC0) -- UCOMI b, a; seta al!
        | .le => encSseRR (if is64 then (Encoding.one 0x66) else Encoding.nil) (Encoding.two 0x0F 0x2E) y x ++ (Encoding.three 0x0F 0x93 0xC0) -- UCOMI b, a; setae al!
        | .gt => (Encoding.three 0x0F 0x97 0xC0)                               -- seta al (CF=0 & ZF=0 -> false on NaN!)
        | .ge => (Encoding.three 0x0F 0x93 0xC0)                               -- setae al (CF=0 -> false on NaN!)
      lhs ++ rhs ++
      (if fpCc == .lt || fpCc == .le then setLogic else ucomi ++ setLogic) ++
      (Encoding.three 0x0F 0xB6 0xC0) ++ storeFromIntoVReg plan rax dst
    match op with
    | .f32FromBitsI32 =>
      loadVRegInto plan s1 rax ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm12 rax false ++ storeSimdFrom plan xmm12 dst
    | .i32FromBitsF32 =>
      loadSimdInto plan s1 xmm12 ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x7E) xmm12 rax false ++ storeFromIntoVReg plan rax dst
    | .f64FromBitsI64 =>
      let d := match plan.locOf dst with
        | .physSimd p => physSimdOf p
        | _ => xmm12
      loadSimdInto plan s1 d ++ storeSimdFrom plan d dst
    | .i64FromBitsF64 =>
      match plan.locOf s1 with
      | .physSimd p => storeSimdFrom plan (physSimdOf p) dst
      | _ => loadSimdInto plan s1 xmm12 ++ storeSimdFrom plan xmm12 dst
    | .f32Add => emitFpBinCanonDirect plan true  false (Encoding.one 0xF3) (Encoding.two 0x0F 0x58) dst s1 s2
    | .f32Sub => emitFpBinCanonDirect plan false false (Encoding.one 0xF3) (Encoding.two 0x0F 0x5C) dst s1 s2
    | .f32Mul => emitFpBinCanonDirect plan true  false (Encoding.one 0xF3) (Encoding.two 0x0F 0x59) dst s1 s2
    | .f32Div => emitFpBinCanonDirect plan false false (Encoding.one 0xF3) (Encoding.two 0x0F 0x5E) dst s1 s2
    | .f32Min => loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ emitWasmMinMaxX64 false false ++ storeSimdFrom plan xmm12 dst
    | .f32Max => loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ emitWasmMinMaxX64 false true ++ storeSimdFrom plan xmm12 dst
    | .f32Copysign =>
      loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++
      encMov64ri rax 0x7FFFFFFF ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm14 rax false ++
      encMov64ri rax 0x80000000 ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm15 rax false ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xDB) xmm12 xmm14 ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xDB) xmm13 xmm15 ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xEB) xmm12 xmm13 ++ storeSimdFrom plan xmm12 dst
    | .f32Abs =>
      loadSimdInto plan s1 xmm12 ++ encMov64ri rax 0x7FFFFFFF ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm14 rax false ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xDB) xmm12 xmm14 ++ storeSimdFrom plan xmm12 dst
    | .f32Neg =>
      loadSimdInto plan s1 xmm12 ++ encMov64ri rax 0x80000000 ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm14 rax false ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xEF) xmm12 xmm14 ++ storeSimdFrom plan xmm12 dst
    | .f32Sqrt =>
      loadSimdInto plan s1 xmm12 ++ encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x51) xmm12 xmm12 ++ emitCanonNanX64 false ++ storeSimdFrom plan xmm12 dst
    | .f32Eq => ucomiCmp false .eq | .f32Ne => ucomiCmp false .ne | .f32Lt => ucomiCmp false .lt
    | .f32Le => ucomiCmp false .le | .f32Gt => ucomiCmp false .gt | .f32Ge => ucomiCmp false .ge
    | .f32ConvertSI32 =>
      loadVRegInto plan s1 rax ++ encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x2A) xmm12 rax false ++ storeSimdFrom plan xmm12 dst
    | .f32ConvertUI32 =>
      loadVRegInto plan s1 rax ++ (Encoding.two 0x89 0xC0) ++ encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x2A) xmm12 rax true ++ storeSimdFrom plan xmm12 dst
    -- Keep operand order even for add/mul. Swapping two NaNs can change
    -- which payload survives. SSE needs a copy only for a destructive tie.
    | .f32FmaRaw | .f64FmaRaw =>
      -- VFMADD213SS/SD xmm12,xmm13,xmm14. All three inputs are read
      -- before publishing the destination, even when it aliases a source.
      loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ loadSimdInto plan s3 xmm14 ++
        Encoding.three 0xc4 0x42 (if op == .f32FmaRaw then 0x11 else 0x91) ++
        Encoding.two 0xa9 0xe6 ++ storeSimdFrom plan xmm12 dst
    | .f32SqrtRaw | .f32PromoteRaw | .f64DemoteRaw =>
      loadSimdInto plan s1 xmm12 ++
        encSseRR (Encoding.one (if op == .f64DemoteRaw then 0xf2 else 0xf3))
          (Encoding.two 0x0f (if op == .f32SqrtRaw then 0x51 else 0x5a)) xmm12 xmm12 ++
        storeSimdFrom plan xmm12 dst
    | .f32AddRaw => emitSimdBinDirect plan false (Encoding.one 0xF3) (Encoding.two 0x0F 0x58) dst s1 s2
    | .f32SubRaw => emitSimdBinDirect plan false (Encoding.one 0xF3) (Encoding.two 0x0F 0x5C) dst s1 s2
    | .f32MulRaw => emitSimdBinDirect plan false (Encoding.one 0xF3) (Encoding.two 0x0F 0x59) dst s1 s2
    | .f32DivRaw => emitSimdBinDirect plan false (Encoding.one 0xF3) (Encoding.two 0x0F 0x5E) dst s1 s2
    | .f64AddRaw => emitSimdBinDirect plan false (Encoding.one 0xF2) (Encoding.two 0x0F 0x58) dst s1 s2
    | .f64SubRaw => emitSimdBinDirect plan false (Encoding.one 0xF2) (Encoding.two 0x0F 0x5C) dst s1 s2
    | .f64MulRaw => emitSimdBinDirect plan false (Encoding.one 0xF2) (Encoding.two 0x0F 0x59) dst s1 s2
    | .f64DivRaw => emitSimdBinDirect plan false (Encoding.one 0xF2) (Encoding.two 0x0F 0x5E) dst s1 s2
    | .f64SqrtRaw =>
      let (load, x) : Encoding × PReg := match plan.locOf s1 with
        | .physSimd p => (Encoding.nil, physSimdOf p)
        | _ => (loadSimdInto plan s1 xmm12, xmm12)
      let d := match plan.locOf dst with
        | .physSimd p => physSimdOf p
        | _ => xmm12
      load ++ encSseRR (Encoding.one 0xF2) (Encoding.two 0x0F 0x51) d x ++ storeSimdFrom plan d dst
    | .f64NegRaw =>
      let d := match plan.locOf dst with
        | .physSimd p => physSimdOf p
        | _ => xmm12
      -- PCMPEQD and PSLLQ synthesize the sign mask without a GPR.
      loadSimdInto plan s1 d ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x76) xmm13 xmm13 ++
        (Encoding.four 0x66 0x41 0x0F 0x73 ++ Encoding.two 0xF5 63) ++
        encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x57) d xmm13 ++ storeSimdFrom plan d dst
    | .f64Add => emitFpBinCanonDirect plan true  true (Encoding.one 0xF2) (Encoding.two 0x0F 0x58) dst s1 s2
    | .f64Sub => emitFpBinCanonDirect plan false true (Encoding.one 0xF2) (Encoding.two 0x0F 0x5C) dst s1 s2
    | .f64Mul => emitFpBinCanonDirect plan true  true (Encoding.one 0xF2) (Encoding.two 0x0F 0x59) dst s1 s2
    | .f64Div => emitFpBinCanonDirect plan false true (Encoding.one 0xF2) (Encoding.two 0x0F 0x5E) dst s1 s2
    | .f64Min => loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ emitWasmMinMaxX64 true false ++ storeSimdFrom plan xmm12 dst
    | .f64Max => loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ emitWasmMinMaxX64 true true ++ storeSimdFrom plan xmm12 dst
    | .f64Copysign =>
      loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++
      encMov64ri rax 0x7FFFFFFFFFFFFFFF ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm14 rax true ++
      encMov64ri rax 0x8000000000000000 ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm15 rax true ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xDB) xmm12 xmm14 ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xDB) xmm13 xmm15 ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xEB) xmm12 xmm13 ++ storeSimdFrom plan xmm12 dst
    | .f64Abs =>
      loadSimdInto plan s1 xmm12 ++ encMov64ri rax 0x7FFFFFFFFFFFFFFF ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm14 rax true ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xDB) xmm12 xmm14 ++ storeSimdFrom plan xmm12 dst
    | .f64Neg =>
      loadSimdInto plan s1 xmm12 ++ encMov64ri rax 0x8000000000000000 ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm14 rax true ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xEF) xmm12 xmm14 ++ storeSimdFrom plan xmm12 dst
    | .f64Sqrt =>
      loadSimdInto plan s1 xmm12 ++ encSseRR (Encoding.one 0xF2) (Encoding.two 0x0F 0x51) xmm12 xmm12 ++ emitCanonNanX64 true ++ storeSimdFrom plan xmm12 dst
    | .f64Eq => ucomiCmp true .eq | .f64Ne => ucomiCmp true .ne | .f64Lt => ucomiCmp true .lt
    | .f64Le => ucomiCmp true .le | .f64Gt => ucomiCmp true .gt | .f64Ge => ucomiCmp true .ge
    | .f64ConvertSI32 =>
      loadVRegInto plan s1 rax ++ encSseRR (Encoding.one 0xF2) (Encoding.two 0x0F 0x2A) xmm12 rax false ++ storeSimdFrom plan xmm12 dst
    | .f64ConvertUI32 =>
      loadVRegInto plan s1 rax ++ (Encoding.two 0x89 0xC0) ++ encSseRR (Encoding.one 0xF2) (Encoding.two 0x0F 0x2A) xmm12 rax true ++ storeSimdFrom plan xmm12 dst
    | .f64ConvertSI64 =>
      loadVRegInto plan s1 rax ++ encSseRR (Encoding.one 0xF2) (Encoding.two 0x0F 0x2A) xmm12 rax true ++ storeSimdFrom plan xmm12 dst
    | .f64ConvertUI64 =>
      -- CVTSI2SD is signed. In the upper half halve with a sticky low bit
      -- before rounding, then double the result exactly.
      let d := match plan.locOf dst with
        | .physSimd p => physSimdOf p
        | _ => xmm12
      let cvt := encSseRR (Encoding.one 0xF2) (Encoding.two 0x0F 0x2A) d rax true
      let high := (Encoding.four 0x48 0x89 0xc2 0x83 ++ Encoding.four 0xe2 1 0x48 0xd1 ++ Encoding.four 0xe8 0x48 0x09 0xd0) ++
        cvt ++ encSseRR (Encoding.one 0xF2) (Encoding.two 0x0F 0x58) d d
      -- Break the old destination dependency of scalar CVTSI2SD.
      loadVRegInto plan s1 rax ++ encSseRR Encoding.nil (Encoding.two 0x0F 0x57) d d ++
        (Encoding.four 0x48 0x85 0xc0 0x78 ++ Encoding.one ((cvt.length+2).toUInt8)) ++
        cvt ++ (Encoding.two 0xeb high.length.toUInt8) ++ high ++ storeSimdFrom plan d dst
    | .f64PromoteF32 =>
      loadSimdInto plan s1 xmm12 ++ encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x5A) xmm12 xmm12 ++ emitCanonNanX64 true ++ storeSimdFrom plan xmm12 dst
    | .f32DemoteF64 =>
      loadSimdInto plan s1 xmm12 ++ encSseRR (Encoding.one 0xF2) (Encoding.two 0x0F 0x5A) xmm12 xmm12 ++ emitCanonNanX64 false ++ storeSimdFrom plan xmm12 dst
    | .v128FromPair64 =>
      match plan.locOf dst with
      | .physSimd pD =>
        let xD := physSimdOf pD
        let (pre1, r1) := match plan.locOf s1 with | .physGpr p1 => (Encoding.nil, physGprOf p1) | _ => (loadVRegInto plan s1 rax, rax)
        let (pre2, r2) := match plan.locOf s2 with | .physGpr p2 => (Encoding.nil, physGprOf p2) | _ => (loadVRegInto plan s2 rdx, rdx)
        pre1 ++ pre2 ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xD r1 true ++ encSseRRI (Encoding.one 0x66) (Encoding.three 0x0F 0x3A 0x22) xD r2 1 true
      | .erased => Encoding.nil
      | _ =>
        loadVRegInto plan s1 rax ++ loadVRegInto plan s2 rdx ++
        encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm12 rax true ++
        encSseRRI (Encoding.one 0x66) (Encoding.three 0x0F 0x3A 0x22) xmm12 rdx 1 true ++
        storeSimdFrom plan xmm12 dst
    | .v128Extract64 =>
      let lane := (imm32 &&& 1).toUInt8
      loadSimdInto plan s1 xmm12 ++
      encSseRRI (Encoding.one 0x66) (Encoding.three 0x0F 0x3A 0x16) xmm12 rax lane true ++ -- PEXTRQ rax, xmm12, lane
      storeFromIntoVReg plan rax dst
    | .f64x2ExtractLane =>
      let lane := (imm32 &&& 1).toUInt8
      loadSimdInto plan s1 xmm12 ++
      encSseRRI (Encoding.one 0x66) (Encoding.three 0x0F 0x3A 0x16) xmm12 rax lane true ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm12 rax true ++ storeSimdFrom plan xmm12 dst
    | .v128Extract32 =>
      let lane := (imm32 &&& 3).toUInt8
      loadSimdInto plan s1 xmm12 ++
      encSseRRI (Encoding.one 0x66) (Encoding.three 0x0F 0x3A 0x16) xmm12 rax lane false ++ -- PEXTRD eax, xmm12, lane
      storeFromIntoVReg plan rax dst
    | .f32x4ExtractLane =>
      let lane := (imm32 &&& 3).toUInt8
      loadSimdInto plan s1 xmm12 ++
      encSseRRI (Encoding.one 0x66) (Encoding.three 0x0F 0x3A 0x16) xmm12 rax lane false ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm12 rax false ++ storeSimdFrom plan xmm12 dst
    | .v128Extract8U =>
      let lane := (imm32 &&& 15).toUInt8
      loadSimdInto plan s1 xmm12 ++
      encSseRRI (Encoding.one 0x66) (Encoding.three 0x0F 0x3A 0x14) xmm12 rax lane false ++ -- PEXTRB eax, xmm12, lane
      storeFromIntoVReg plan rax dst
    | .v128Replace64 =>
      let lane := (imm32 &&& 1).toUInt8
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, Encoding.nil) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      let (pre2, r2) := match plan.locOf s2 with | .physGpr p2 => (Encoding.nil, physGprOf p2) | _ => (loadVRegInto plan s2 rax, rax)
      loadSimdInto plan s1 xD ++ pre2 ++
      encSseRRI (Encoding.one 0x66) (Encoding.three 0x0F 0x3A 0x22) xD r2 lane true ++ post
    | .f64x2ReplaceLane =>
      let lane := (imm32 &&& 1).toUInt8
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, Encoding.nil) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      loadSimdInto plan s2 xmm13 ++ loadSimdInto plan s1 xD ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x7E) xmm13 rax true ++
      encSseRRI (Encoding.one 0x66) (Encoding.three 0x0F 0x3A 0x22) xD rax lane true ++ post
    | .v128Replace32 =>
      let lane := (imm32 &&& 3).toUInt8
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, Encoding.nil) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      let (pre2, r2) := match plan.locOf s2 with | .physGpr p2 => (Encoding.nil, physGprOf p2) | _ => (loadVRegInto plan s2 rax, rax)
      loadSimdInto plan s1 xD ++ pre2 ++
      encSseRRI (Encoding.one 0x66) (Encoding.three 0x0F 0x3A 0x22) xD r2 lane false ++ post
    | .f32x4ReplaceLane =>
      let lane := (imm32 &&& 3).toUInt8
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, Encoding.nil) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      loadSimdInto plan s2 xmm13 ++ loadSimdInto plan s1 xD ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x7E) xmm13 rax false ++
      encSseRRI (Encoding.one 0x66) (Encoding.three 0x0F 0x3A 0x22) xD rax lane false ++ post
    | .v128And => emitSimdBinDirect plan true  (Encoding.one 0x66) (Encoding.two 0x0F 0xDB) dst s1 s2
    | .v128Or  => emitSimdBinDirect plan true  (Encoding.one 0x66) (Encoding.two 0x0F 0xEB) dst s1 s2
    | .v128Xor => emitSimdBinDirect plan true  (Encoding.one 0x66) (Encoding.two 0x0F 0xEF) dst s1 s2
    | .v128AndNot =>
      loadSimdInto plan s1 xmm13 ++ loadSimdInto plan s2 xmm12 ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xDF) xmm12 xmm13 ++ storeSimdFrom plan xmm12 dst
    | .v128Not =>
      loadSimdInto plan s1 xmm12 ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x76) xmm14 xmm14 ++ -- PCMPEQD xmm14, xmm14 (all 1s)
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xEF) xmm12 xmm14 ++ storeSimdFrom plan xmm12 dst
    | .v128Bitselect =>
      loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ loadSimdInto plan s3 xmm14 ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xDB) xmm12 xmm14 ++ -- xmm12 := a & c
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xDF) xmm14 xmm13 ++ -- xmm14 := ~c & b
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xEB) xmm12 xmm14 ++ storeSimdFrom plan xmm12 dst
    | .v128AnyTrue =>
      let (pre, xS) := match plan.locOf s1 with | .physSimd p => (Encoding.nil, physSimdOf p) | _ => (loadSimdInto plan s1 xmm12, xmm12)
      pre ++ encSseRR (Encoding.one 0x66) (Encoding.three 0x0F 0x38 0x17) xS xS ++
      (Encoding.four 0x0F 0x95 0xC0 0x0F ++ Encoding.two 0xB6 0xC0) ++ storeFromIntoVReg plan rax dst
    | .i8x16Add => emitSimdBinDirect plan true  (Encoding.one 0x66) (Encoding.two 0x0F 0xFC) dst s1 s2
    | .i8x16Sub => emitSimdBinDirect plan false (Encoding.one 0x66) (Encoding.two 0x0F 0xF8) dst s1 s2
    | .i8x16Eq  => emitSimdBinDirect plan true  (Encoding.one 0x66) (Encoding.two 0x0F 0x74) dst s1 s2
    | .i8x16Swizzle =>
      -- Proved `x86_paddusb70_pshufb_eq_wasmSwizzle` lowering: `PADDUSB(idx, splat(0x70)); PSHUFB`!
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, Encoding.nil) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      loadSimdInto plan s2 xmm13 ++
      (if xD == xmm13 then encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x6F) xmm13 xD else Encoding.nil) ++
      loadSimdInto plan s1 xD ++
      encMov64ri rax 0x7070707070707070 ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm14 rax true ++
      encSseRRI (Encoding.one 0x66) (Encoding.two 0x0F 0x70) xmm14 xmm14 0x44 ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xDC) xmm13 xmm14 ++      -- PADDUSB xmm13, xmm14
      encSseRR (Encoding.one 0x66) (Encoding.three 0x0F 0x38 0x00) xD xmm13 ++   -- PSHUFB xD, xmm13
      post
    | .i8x16Splat =>
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, Encoding.nil) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      let (pre1, r1) := match plan.locOf s1 with | .physGpr p1 => (Encoding.nil, physGprOf p1) | _ => (loadVRegInto plan s1 rax, rax)
      pre1 ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xD r1 false ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xEF) xmm14 xmm14 ++
      encSseRR (Encoding.one 0x66) (Encoding.three 0x0F 0x38 0x00) xD xmm14 ++
      post
    | .i8x16Bitmask =>
      let (pre, xS) := match plan.locOf s1 with | .physSimd p => (Encoding.nil, physSimdOf p) | _ => (loadSimdInto plan s1 xmm12, xmm12)
      match plan.locOf dst with
      | .physGpr pD => pre ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xD7) (physGprOf pD) xS
      | _           => pre ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xD7) rax xS ++ storeFromIntoVReg plan rax dst
    | .i16x8Add => emitSimdBinDirect plan true  (Encoding.one 0x66) (Encoding.two 0x0F 0xFD) dst s1 s2
    | .i16x8Sub => emitSimdBinDirect plan false (Encoding.one 0x66) (Encoding.two 0x0F 0xF9) dst s1 s2
    | .i16x8Mul => emitSimdBinDirect plan true  (Encoding.one 0x66) (Encoding.two 0x0F 0xD5) dst s1 s2
    | .i16x8Splat =>
      loadVRegInto plan s1 rax ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm12 rax false ++
      encSseRRI (Encoding.one 0xF2) (Encoding.two 0x0F 0x70) xmm12 xmm12 0x00 ++
      encSseRRI (Encoding.one 0x66) (Encoding.two 0x0F 0x70) xmm12 xmm12 0x00 ++ storeSimdFrom plan xmm12 dst
    | .i32x4Add => emitSimdBinDirect plan true  (Encoding.one 0x66) (Encoding.two 0x0F 0xFE) dst s1 s2
    | .i32x4Sub => emitSimdBinDirect plan false (Encoding.one 0x66) (Encoding.two 0x0F 0xFA) dst s1 s2
    | .i32x4Mul => emitSimdBinDirect plan true  (Encoding.one 0x66) (Encoding.three 0x0F 0x38 0x40) dst s1 s2
    | .i32x4Eq  => emitSimdBinDirect plan true  (Encoding.one 0x66) (Encoding.two 0x0F 0x76) dst s1 s2
    | .i32x4Shl =>
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, Encoding.nil) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      loadSimdInto plan s1 xD ++ loadVRegInto plan s2 rax ++ encGrp1Imm false 4 rax 31 ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm13 rax false ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xF2) xD xmm13 ++ post
    | .i32x4ShrU =>
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, Encoding.nil) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      loadSimdInto plan s1 xD ++ loadVRegInto plan s2 rax ++ encGrp1Imm false 4 rax 31 ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm13 rax false ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xD2) xD xmm13 ++ post
    | .i32x4ShrS =>
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, Encoding.nil) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      loadSimdInto plan s1 xD ++ loadVRegInto plan s2 rax ++ encGrp1Imm false 4 rax 31 ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm13 rax false ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xE2) xD xmm13 ++ post
    | .i32x4Splat =>
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, Encoding.nil) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      let (pre1, r1) := match plan.locOf s1 with | .physGpr p1 => (Encoding.nil, physGprOf p1) | _ => (loadVRegInto plan s1 rax, rax)
      pre1 ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xD r1 false ++
      encSseRRI (Encoding.one 0x66) (Encoding.two 0x0F 0x70) xD xD 0x00 ++ post
    | .f32x4Splat =>
      let (xD, post) := match plan.locOf dst with | .physSimd pD => (physSimdOf pD, Encoding.nil) | _ => (xmm12, storeSimdFrom plan xmm12 dst)
      loadSimdInto plan s1 xD ++ encSseRRI (Encoding.one 0x66) (Encoding.two 0x0F 0x70) xD xD 0x00 ++ post
    | .i64x2Add => emitSimdBinDirect plan true  (Encoding.one 0x66) (Encoding.two 0x0F 0xD4) dst s1 s2
    | .i64x2Sub => emitSimdBinDirect plan false (Encoding.one 0x66) (Encoding.two 0x0F 0xFB) dst s1 s2
    | .i64x2Mul =>
      -- 2-lane 64-bit mul via scalar extract/imul/repack
      loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++
      encSseRRI (Encoding.one 0x66) (Encoding.three 0x0F 0x3A 0x16) xmm12 rax 0 true ++
      encSseRRI (Encoding.one 0x66) (Encoding.three 0x0F 0x3A 0x16) xmm13 rdx 0 true ++
      encImulRr true rax rdx ++
      encSseRRI (Encoding.one 0x66) (Encoding.three 0x0F 0x3A 0x16) xmm12 rcx 1 true ++
      encSseRRI (Encoding.one 0x66) (Encoding.three 0x0F 0x3A 0x16) xmm13 rdx 1 true ++
      encImulRr true rcx rdx ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm12 rax true ++
      encSseRRI (Encoding.one 0x66) (Encoding.three 0x0F 0x3A 0x22) xmm12 rcx 1 true ++ storeSimdFrom plan xmm12 dst
    | .i64x2Shl =>
      loadSimdInto plan s1 xmm12 ++ loadVRegInto plan s2 rax ++ encGrp1Imm false 4 rax 63 ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm13 rax false ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xF3) xmm12 xmm13 ++ storeSimdFrom plan xmm12 dst
    | .i64x2ShrU =>
      loadSimdInto plan s1 xmm12 ++ loadVRegInto plan s2 rax ++ encGrp1Imm false 4 rax 63 ++
      encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm13 rax false ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0xD3) xmm12 xmm13 ++ storeSimdFrom plan xmm12 dst
    | .i64x2Splat =>
      loadVRegInto plan s1 rax ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm12 rax true ++
      encSseRRI (Encoding.one 0x66) (Encoding.two 0x0F 0x70) xmm12 xmm12 0x44 ++ storeSimdFrom plan xmm12 dst
    | .f64x2Splat =>
      loadSimdInto plan s1 xmm12 ++ encSseRRI (Encoding.one 0x66) (Encoding.two 0x0F 0x70) xmm12 xmm12 0x44 ++ storeSimdFrom plan xmm12 dst
    | .f32x4Add => emitFpBinCanonDirect plan true  false Encoding.nil (Encoding.two 0x0F 0x58) dst s1 s2
    | .f32x4Sub => emitFpBinCanonDirect plan false false Encoding.nil (Encoding.two 0x0F 0x5C) dst s1 s2
    | .f32x4Mul => emitFpBinCanonDirect plan true  false Encoding.nil (Encoding.two 0x0F 0x59) dst s1 s2
    | .f32x4Div => emitFpBinCanonDirect plan false false Encoding.nil (Encoding.two 0x0F 0x5E) dst s1 s2
    | .f32x4Min => loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ emitWasmMinMaxX64 false false ++ storeSimdFrom plan xmm12 dst
    | .f32x4Max => loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ emitWasmMinMaxX64 false true ++ storeSimdFrom plan xmm12 dst
    | .f64x2Add => emitFpBinCanonDirect plan true  true (Encoding.one 0x66) (Encoding.two 0x0F 0x58) dst s1 s2
    | .f64x2Sub => emitFpBinCanonDirect plan false true (Encoding.one 0x66) (Encoding.two 0x0F 0x5C) dst s1 s2
    | .f64x2Mul => emitFpBinCanonDirect plan true  true (Encoding.one 0x66) (Encoding.two 0x0F 0x59) dst s1 s2
    | .f64x2Div => emitFpBinCanonDirect plan false true (Encoding.one 0x66) (Encoding.two 0x0F 0x5E) dst s1 s2
    | .f64x2Min => loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ emitWasmMinMaxX64 true false ++ storeSimdFrom plan xmm12 dst
    | .f64x2Max => loadSimdInto plan s1 xmm12 ++ loadSimdInto plan s2 xmm13 ++ emitWasmMinMaxX64 true true ++ storeSimdFrom plan xmm12 dst

def gprInput (plan : AllocPlan) (r : VReg) (scratch : PReg) : Encoding × PReg :=
  match plan.locOf r with
  | .physGpr p => (Encoding.nil, physGprOf p)
  | _ => (loadVRegInto plan r scratch, scratch)

private def gprOutput (plan : AllocPlan) (r : VReg) : PReg × Encoding :=
  match plan.locOf r with
  | .physGpr p => (physGprOf p, Encoding.nil)
  | _ => (rax, storeFromIntoVReg plan rax r)

/-- Return RAX = (idx + zeroExtend(disp)) & view.mask and RDX = view.base.
    LEA sign-extends its disp32, so large unsigned displacements need a register. -/
def emitSliceAddress (plan : AllocPlan) (vid : UInt16) (idx : VReg) (disp : UInt32) :
    Encoding :=
  let vOff : Int := 32 * (vid.toNat : Int)
  let sum :=
    if disp == 0 then loadVRegInto plan idx rax
    else if disp < 0x80000000 then
      let (pre, base) := gprInput plan idx rax
      pre ++ encLeaDisp rax base (disp.toNat : Int)
    else
      loadVRegInto plan idx rax ++ encMov64ri rdx disp.toUInt64 ++ encBinRr true 0x01 rax rdx
  sum ++ (Encoding.two (rex true false false true) 0x23) ++ memBaseDisp rax r15 (vOff + 8) ++
  encLoad64Disp rdx r15 vOff

def atomicAddress (p : AllocPlan) (v i : UInt16) (d : UInt32) : Encoding :=
  emitSliceAddress p v i d ++ encGrp1Imm true 4 rax (-8) ++ encBinRr true 0x01 rdx rax

-- All operands use reserved scratch registers. CMPXCHG updates RAX on
-- failure. Rebuild the proposed word from that new observation on retry.
def lockCmpxchg := Encoding.four 0xf0 0x48 0x0f 0xb1 ++ Encoding.one 0x0a
def lockXadd := Encoding.four 0xf0 0x48 0x0f 0xc1 ++ Encoding.one 0x0a
def swapMem := Encoding.three 0x48 0x87 0x0a
def mfence := Encoding.three 0x0f 0xae 0xf0

private def fetchOp (p : AllocPlan) (op : AtomicRmwOp) (v dst : VReg) : Encoding :=
  let operand := loadVRegInto p v rcx
  let save := storeFromIntoVReg p rcx dst
  match op with
  | .add64 => operand ++ lockXadd ++ save
  | .sub64 => operand ++ Encoding.three 0x48 0xf7 0xd9 ++ lockXadd ++ save
  | .xchg64 => operand ++ swapMem ++ save
  | .and64 | .or64 | .xor64 =>
    let opcode := match op with | .and64 => 0x21 | .or64 => 0x09 | _ => 0x31
    let body := operand ++ encBinRr true opcode rcx rax ++ lockCmpxchg
    encLoad64Disp rax rdx 0 ++ body ++ encJcc 5 true (-(body.length + 2 : Int)) ++
      storeFromIntoVReg p rax dst

/-- Emit machine bytes for a non-terminator `SinterSlot` (`0` bytes for `observePt`!).
    Returns `none` on unsupported `aluImm` opcodes, unknown `fpSimd` opcodes, unlowered
    `shape*` ops, or terminators — zero silent wrong-code or empty-byte wildcards. -/
private def emitBodyWith? (heap : Bool) (live : TreeScan.RegRows) (fn : SinterFunc) (plan : AllocPlan) (funcOffs : Array Nat) (curOff : Nat)
    (s : SinterSlot) : Option Encoding :=
  match s with
  | .const64 _ dst imm =>
    some <|
    match plan.locOf dst with
    | .physGpr p  => encMov64ri (physGprOf p) imm
    | .spill sl   => encMov64ri rax imm ++ encStore64Disp rbp rax (spillDisp sl)
    | .physSimd p => encMov64ri rax imm ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) (physSimdOf p) rax true
    | .spill128 sl => encMov64ri rax imm ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6E) xmm15 rax true ++ encMovdquStDisp rbp xmm15 (spill128Disp plan.numSpills sl)
    | .erased     => Encoding.nil
  | .mov ty dst src =>
    some <|
    if ty == .f32 || ty == .f64 || ty == .v128 then
      copySimd plan plan src dst
    else
      copyGpr plan plan src dst
  | .alu op dst s1 s2 =>
    some <|
    if plan.locOf dst == .erased && op != .udiv64 && op != .urem64 && op != .sdiv64 && op != .srem64 &&
       op != .udiv32 && op != .urem32 && op != .sdiv32 && op != .srem32 then Encoding.nil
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
    | .ctz64, .physGpr pD, .physGpr p1 =>
      let d := physGprOf pD
      let r := physGprOf p1
      Encoding.four 0xF3 (rex true (d ≥ 8) false (r ≥ 8)) 0x0F 0xBC ++ Encoding.one (modrm 3 d r)
    | .blsr64, .physGpr pD, .physGpr p1 =>
      -- VEX.NDD.LZ.0F38.W1 F3 /1 encodes the destination in inverted vvvv.
      let d := physGprOf pD
      let r := physGprOf p1
      Encoding.four 0xC4 (if r ≥ 8 then 0xC2 else 0xE2)
        ((0x80 : UInt8) ||| ((15 ^^^ d) <<< 3)) 0xF3 ++ Encoding.one (modrm 3 1 r)
    | .popcnt32, .physGpr pD, .physGpr p1 =>
      (Encoding.one 0xF3) ++ rexOpt32 (physGprOf pD ≥ 8) false (physGprOf p1 ≥ 8) ++ (Encoding.three 0x0F 0xB8 (modrm 3 (physGprOf pD) (physGprOf p1)))
    | .popcnt64, .physGpr pD, .physGpr p1 =>
      (Encoding.four 0xF3 (rex true (physGprOf pD ≥ 8) false (physGprOf p1 ≥ 8)) 0x0F 0xB8 ++ Encoding.one (modrm 3 (physGprOf pD) (physGprOf p1)))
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
      let body : Encoding :=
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
        | .udiv64 => encMov64rr rcx rdx ++ encMov64ri rdx 0 ++ (Encoding.three 0x48 0xF7 0xF1) -- div rcx
        | .urem64 => encMov64rr rcx rdx ++ encMov64ri rdx 0 ++ (Encoding.three 0x48 0xF7 0xF1) ++ encMov64rr rax rdx
        | .sdiv64 => encMov64rr rcx rdx ++ (Encoding.four 0x48 0x99 0x48 0xF7 ++ Encoding.one 0xF9)         -- cqo; idiv rcx
        | .srem64 => encMov64rr rcx rdx ++ (Encoding.four 0x48 0x99 0x48 0xF7 ++ Encoding.one 0xF9) ++ encMov64rr rax rdx
        | .udiv32 => encMov32rr rcx rdx ++ encMov64ri rdx 0 ++ (Encoding.two 0xF7 0xF1)       -- div ecx
        | .urem32 => encMov32rr rcx rdx ++ encMov64ri rdx 0 ++ (Encoding.two 0xF7 0xF1) ++ encMov32rr rax rdx
        | .sdiv32 => encMov32rr rcx rdx ++ (Encoding.three 0x99 0xF7 0xF9) ++ encMov32rr rax rax
        | .srem32 => encMov32rr rcx rdx ++ (Encoding.three 0x99 0xF7 0xF9) ++ encMov32rr rax rdx
        | .clz64    => (Encoding.four 0xF3 0x48 0x0F 0xBD ++ Encoding.one 0xC0) -- lzcnt rax, rax
        | .blsr64   => Encoding.four 0xC4 0xE2 0xF8 0xF3 ++ Encoding.one 0xC8
        | .ctz64    => (Encoding.four 0xF3 0x48 0x0F 0xBC ++ Encoding.one 0xC0) -- tzcnt rax, rax
        | .popcnt64 => (Encoding.four 0xF3 0x48 0x0F 0xB8 ++ Encoding.one 0xC0) -- popcnt rax, rax
        | .clz32    => (Encoding.four 0xF3 0x0F 0xBD 0xC0)
        | .ctz32    => (Encoding.four 0xF3 0x0F 0xBC 0xC0)
        | .popcnt32 => (Encoding.four 0xF3 0x0F 0xB8 0xC0)
        | .bswap64  => (Encoding.three 0x48 0x0F 0xC8)             -- bswap rax
        | .bswap32  => (Encoding.two 0x0F 0xC8)                   -- bswap eax
        | .bswap16  => (Encoding.four 0x66 0xC1 0xC8 0x08 ++ Encoding.three 0x0F 0xB7 0xC0) -- ror ax, 8; movzx eax, ax
        | .zext8    => (Encoding.three 0x0F 0xB6 0xC0)             -- movzx eax, al
        | .zext16   => (Encoding.three 0x0F 0xB7 0xC0)             -- movzx eax, ax
        | .zext32   => (Encoding.two 0x89 0xC0)                   -- mov eax, eax
        | .sext8    => (Encoding.four 0x48 0x0F 0xBE 0xC0)       -- movsx rax, al
        | .sext16   => (Encoding.four 0x48 0x0F 0xBF 0xC0)       -- movsx rax, ax
        | .sext32   => (Encoding.three 0x48 0x63 0xC0)             -- movsxd rax, eax
      loadInputs ++ body ++ storeFromIntoVReg plan rax dst
  | .aluImm op dst s1 imm32 =>
    if !aluOpSupportsImm op then none
    else if plan.locOf dst == .erased then some Encoding.nil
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
    | .blsr64 | .clz64 | .ctz64 | .popcnt64 | .clz32 | .ctz32 | .popcnt32
    | .bswap64 | .bswap32 | .bswap16
    | .zext8 | .zext16 | .zext32 | .sext8 | .sext16 | .sext32 => none
  | .wide op dLo dHi s1 s2 s3 =>
    let loadAB := loadVRegInto plan s1 rax ++ loadVRegInto plan s2 rcx
    let loadC  := if s3 == noReg then encMov64ri rdx 0 else loadVRegInto plan s3 rdx
    let body : Encoding :=
      match op with
      | .addCarry64 =>
        -- rdx = s3 & 1; bt rdx, 0 (sets CF = bit 0 of rdx); adc rax, rcx; mov edx, 0; adc rdx, 0
        (Encoding.four 0x48 0x0F 0xBA 0xE2 ++ Encoding.four 0x00 0x48 0x11 0xC8 ++ Encoding.four 0xBA 0x00 0x00 0x00 ++ Encoding.four 0x00 0x48 0x83 0xD2 ++ Encoding.one 0x00)
      | .subBorrow64 =>
        -- bt rdx, 0 (sets CF); sbb rax, rcx; mov edx, 0; adc rdx, 0
        (Encoding.four 0x48 0x0F 0xBA 0xE2 ++ Encoding.four 0x00 0x48 0x19 0xC8 ++ Encoding.four 0xBA 0x00 0x00 0x00 ++ Encoding.four 0x00 0x48 0x83 0xD2 ++ Encoding.one 0x00)
      | .udiv128 =>
        -- DIV faults on both zero and quotient overflow. In either case
        -- leave RDX intact and saturate RAX for the quotient estimate.
        encBinRr true 0x39 rdx rcx ++ Encoding.two 0x73 5 ++
        Encoding.three 0x48 0xF7 0xF1 ++ Encoding.two 0xEB 4 ++
        Encoding.four 0x48 0x83 0xC8 0xFF
      | .umulWide64 =>
        (Encoding.three 0x48 0xF7 0xE1) -- mul rcx -> rdx:rax
      | .smulWide64 =>
        (Encoding.three 0x48 0xF7 0xE9) -- imul rcx -> rdx:rax
    some (loadAB ++ loadC ++ body ++ storeFromIntoVReg plan rax dLo ++ storeFromIntoVReg plan rdx dHi)
  | .cmp cc is32 dst s1 s2 =>
    some <|
    if plan.locOf dst == .erased then Encoding.nil
    else
    let (lhs, r1) := gprInput plan s1 rax
    let (rhs, r2) := gprInput plan s2 rdx
    let (rd, wb) := gprOutput plan dst
    lhs ++ rhs ++ encBinRr (!is32) 0x39 r1 r2 ++ encSetccInto rd (x64CondCode cc) ++ wb
  | .select ty dst cond vt vf =>
    some <|
    let (pre, rc) := gprInput plan cond rcx
    let test := pre ++ encBinRr true 0x85 rc rc
    if ty == .f32 || ty == .f64 then
      loadVRegInto plan vf rax ++ loadVRegInto plan vt rdx ++ test ++
        encCmov 5 rax rdx ++ storeFromIntoVReg plan rax dst
    else if ty == .v128 then
      loadSimdInto plan vf xmm12 ++ loadSimdInto plan vt xmm13 ++ test ++
      (Encoding.four 0x74 0x05 0xF3 0x45 ++ Encoding.three 0x0F 0x6F 0xE5) ++ -- je +5; movdqu xmm12, xmm13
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
  | .atomicLoad64 dst _ _ vid i _ d =>
    some (atomicAddress plan vid i d ++ encLoad64Disp rax rdx 0 ++ storeFromIntoVReg plan rax dst)
  | .atomicStore64 _ o vid i x _ d =>
    some (atomicAddress plan vid i d ++ loadVRegInto plan x rcx ++
      (if o == .seqCst then swapMem else encStore64Disp rdx rcx 0))
  | .atomicCas64 dst _ _ vid i x y _ d =>
    some (atomicAddress plan vid i d ++ loadVRegInto plan x rax ++ loadVRegInto plan y rcx ++
      lockCmpxchg ++ storeFromIntoVReg plan rax dst)
  | .atomicRmw64 op dst _ _ vid i x _ d =>
    some (atomicAddress plan vid i d ++ fetchOp plan op x dst)
  | .atomicFence _ o _ => some (if o == .seqCst then mfence else Encoding.nil)
  | .atomicOr64 _ vid val _ =>
    some (loadVRegInto plan val rax ++ encLoad64Disp rdx r15 (32 * (vid.toNat : Int)) ++
      (Encoding.four 0xF0 0x48 0x09 0x02))  -- lock orq %rax, (%rdx)
  | .viewLen dst vid _ =>
    some <|
    let vOff : Int := 32 * (vid.toNat : Int)
    match plan.locOf dst with
    | .physGpr pD => encLoad64Disp (physGprOf pD) r15 (vOff + 16)
    | _           => encLoad64Disp rax r15 (vOff + 16) ++ storeFromIntoVReg plan rax dst
  | .observePt _ _ =>
    -- Coarse ObservePt has ZERO runtime instructions! Recorded purely in the side-table!
    some Encoding.nil
  | .call retTy dst tokOut calleeId aOff aCnt _ =>
    some <|
    let actuals := (fn.getArgs aOff aCnt).getD []
    let (saves,simdRegs) := callerSaveLists live plan tokOut
    let (saveSimd, restoreSimd) := emitSimdCallerSaves simdRegs
    let (stackArgs, cleanup) := emitStackArgs plan (actuals.drop 5)
    let prep := saves.encode encPush ++ saveSimd ++ stackArgs ++ emitCallRegs plan actuals heap
    let call := match funcOffs[calleeId.toNat]? with
      | some dest => encCallRel32 ((dest : Int) - (curOff + prep.length + 5 : Nat))
      | none => Encoding.one 0xE8 ++ Encoding.fix (.func calleeId.toNat) .rel32
    let isSimdRet := retTy == .f32 || retTy == .f64 || retTy == .v128
    let retSave := if isSimdRet && !simdRegs.isEmpty then encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x6F) xmm12 0 else Encoding.nil
    let storeRet :=
      if isSimdRet then
        storeSimdFrom plan (if simdRegs.isEmpty then 0 else xmm12) dst
      else
        storeFromIntoVReg plan rax dst
    prep ++ call ++ cleanup ++ retSave ++ restoreSimd ++
    saves.reverse.encode encPop ++ storeRet
  | .fpSimd opCode dst s1 s2 s3 imm32 =>
    if (Sinter.Isa.FloatSimd.FpSimdOp.ofCode? opCode).isNone then none
    else if plan.locOf dst == .erased then some Encoding.nil
    else some (emitFpSimdX64 plan opCode dst s1 s2 s3 imm32)
  | .shapeGuard .. | .shapeLoad .. | .shapeStore ..
  | .br .. | .brCond .. | .brTable .. | .tailCall .. | .ret .. | .trap .. => none

def emitBodySlotWith? := emitBodyWith? false

def emitBodySlot? (fn : SinterFunc) (plan : AllocPlan) (funcOffs : Array Nat) (curOff : Nat)
    (s : SinterSlot) : Option Encoding :=
  emitBodySlotWith? (callLiveTable fn) fn plan funcOffs curOff s

def emitBodySlot (fn : SinterFunc) (plan : AllocPlan) (funcOffs : Array Nat) (curOff : Nat)
    (s : SinterSlot) : Encoding :=
  (emitBodySlot? fn plan funcOffs curOff s).getD Encoding.nil

private def tailArgsFit (fn : SinterFunc) (count : UInt8) : Bool :=
  count ≤ 5 || count ≤ fn.arity

-- Scale by two and set the tag without touching flags. The displacement
-- byte is present even for R13, and REX.X keeps R12 usable as an index.
private def tagWord (dst src : PReg) : Encoding :=
  Encoding.four (rex true (dst ≥ 8) (src ≥ 8) (src ≥ 8)) 0x8d
    (modrm 1 dst 4) (sib 0 src src) ++ Encoding.one 1

-- Block arguments and condition selection depend on the allocated CFG.
-- The jump displacements and their admissible widths depend on placement.
private inductive Edges where
  | single (target : UInt16) (moves : Encoding)
  | pair (head : Encoding) (first : UInt16) (left : Encoding)
      (last : UInt16) (right : Encoding) (cc : UInt8)
  | other

private def planEdges (fn : SinterFunc) (plan : AllocPlan) (info : BranchInfo)
    (bi : Nat) (term : SinterSlot) : Edges :=
  let moves := fun (t o : UInt16) (n : UInt8) =>
    let formals := if h : t.toNat < fn.blocks.size then
      (fn.getArgs fn.blocks[t.toNat].paramsOff fn.blocks[t.toNat].paramsCnt).getD [] else []
    emitParallelMoves plan plan ((fn.getArgs o n).getD []) formals
  match term with
  | .br t o n _ => .single (info.redirect t) (moves t o n)
  | .brCond c t toff tn f foff fnn _ =>
    let tm := moves t toff tn
    let fm := moves f foff fnn
    let t := info.redirect t
    let f := info.redirect f
    let (head, cc) := match info.atReg c with
      | .flags cond _ => (Encoding.nil, x64CondCode cond)
      | _ =>
        let (pre, r) := gprInput plan c rcx
        (pre ++ encBinRr true 0x85 r r, x64CondCode .ne)
    let flip := info.falls bi t || (!tm.isEmpty && fm.isEmpty && !info.falls bi f)
    if flip then .pair head f fm t tm (cc ^^^ 1) else .pair head t tm f fm cc
  | _ => .other

/-- A branch plan can travel across the two sizing passes and final placement.
    Keep the origin explicit so a stale row cannot select a different move
    schedule. The independent replay constructs its own plan. -/
private structure SavedEdges (fn : SinterFunc) (plan : AllocPlan) (info : BranchInfo) where
  block : Nat
  term : SinterSlot
  edges : Edges
  valid : edges = planEdges fn plan info block term

private def getEdges {fn : SinterFunc} {plan : AllocPlan} {info : BranchInfo}
    (cache : Array (Option (SavedEdges fn plan info))) (bi : Nat) (term : SinterSlot) :
    { p : Edges // p = planEdges fn plan info bi term } :=
  let fresh := fun _ : Unit => (⟨planEdges fn plan info bi term,rfl⟩ :
    {p // p = planEdges fn plan info bi term})
  match cache[bi]?.join with
  | none => fresh ()
  | some row =>
    let same := withPtrEq row.term term (fun _ => decide (row.term = term))
      (by intro h; exact decide_eq_true h)
    if h : row.block == bi && same then
      ⟨row.edges,by
        simp only [same,withPtrEq, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
        rw [row.valid,h.1,h.2]⟩
    else fresh ()

private def placeEdges (info : BranchInfo) (bi : Nat) (offs : Array Nat) (pc : Nat)
    (edges : Edges) (fi : Nat) (widths : Option (Bool × Bool))
    (rank : Array Nat := #[]) : Encoding × Bool × Bool :=
  let jump := fun (t : UInt16) (start : Nat) (cc : Option UInt8) (second fall : Bool)
      (moveSize : Nat) =>
    if fall && info.falls bi t then (Encoding.nil, widths.isSome) else
    let dest := offs[rank[t.toNat]?.getD t.toNat]?
    let guardSize := fun (n : Nat) =>
      if moveSize == 0 then 0 else if fitsDisp8 (moveSize + n : Nat) then 2 else 6
    let shortDisp : Int := (dest.getD 0 : Nat) - (Int.ofNat (start + guardSize 2 + moveSize + 2))
    let fits := dest.isSome && fitsDisp8 shortDisp
    let short := match widths with
      | some (a,b) => if second then b else a
      | none => fits
    let bytes := if short then
        match cc with
        | some c => encJcc c true shortDisp
        | none => encJmp true shortDisp
      else
        let op := match cc with
          | some c => Encoding.two 0x0F (0x80 + (c &&& 15))
          | none => Encoding.one 0xE9
        let field := match dest with
          | some target =>
            disp32Bytes ((target : Int) - (start + guardSize 5 + moveSize + op.length + 4 : Nat))
          | none => Encoding.fix (.block fi t.toNat) .rel32
        op ++ field
    (bytes, if widths.isSome then !short || fits else short)
  let unused := fun (second : Bool) => widths.any fun (a,b) => !(if second then b else a)
  match edges with
  | .single target m =>
    let (j,s) := jump target (pc + m.length) none false true 0
    (m ++ j, s, unused true)
  | .pair head a am b bm code =>
    let base := pc + head.length
    let (first,s1) := if am.isEmpty then jump a base (some code) false false 0 else
      let (j,s) := jump a base none false false am.length
      let skip : Int := (am.length + j.length : Nat)
      (encJcc (code ^^^ 1) (fitsDisp8 skip) skip ++ am ++ j, s)
    let (last,s2) := jump b (base + first.length + bm.length) none true true 0
    (head ++ first ++ bm ++ last, s1, s2)
  | _ => (Encoding.nil, unused false, unused true)

/-- When emitting, only the prefix through the current block is known.
Replay instead supplies the complete offsets and the two witnessed widths.
The skip over a move sequence is local and its size is known immediately. -/
private def branch (fn : SinterFunc) (plan : AllocPlan) (info : BranchInfo) (bi : Nat)
    (offs : Array Nat) (pc : Nat) (term : SinterSlot) (fi : Nat)
    (widths : Option (Bool × Bool)) (rank : Array Nat := #[]) : Encoding × Bool × Bool :=
  placeEdges info bi offs pc (planEdges fn plan info bi term) fi widths rank

def branchBytes (fn : SinterFunc) (plan : AllocPlan) (info : BranchInfo) (bi : Nat)
    (offs : Array Nat) (pc : Nat) (s1 s2 : Bool) (term : SinterSlot) :=
  branch fn plan info bi offs pc term 0 (some (s1,s2))

/-- The unsigned bounds check also handles a wrapped bias. RIP after
    LEA is nine bytes before the first signed displacement. -/
private def emitTable (fn : SinterFunc) (plan : AllocPlan) (offs : Array Nat)
    (pc : Nat) (r off n d : UInt16) (emitFor : Option Nat) : Option Encoding := do
  let pre := loadVRegInto plan r rax ++ encGrp1Imm true 7 rax n.toNat
  let after := pc + pre.length + 6
  let miss ← match emitFor with
    | some fi => some (Encoding.two 0x0F 0x83 ++ Encoding.fix (.block fi d.toNat) .rel32)
    | none => do pure (encJcc 3 false (← relative32 after (← offs[d.toNat]?)))
  let dispatch := Encoding.four 0x48 0x63 0x04 0x81 ++ Encoding.three 0x48 0x01 0xC8 ++
    Encoding.two 0xFF 0xE0
  let lea := Encoding.three 0x48 0x8D 0x0D ++ disp32Bytes dispatch.length
  let words ← Encoding.table fn offs (after + lea.length + dispatch.length) off n emitFor
  return pre ++ miss ++ lea ++ dispatch ++ words

def emitTermSlot? (fn : SinterFunc) (plan : AllocPlan) (funcOffs blkOffs : Array Nat) (curOff : Nat)
    (short1 short2 : Bool) (s : SinterSlot) (bi : Nat := 0)
    (info : BranchInfo := {}) (heap := false)
    (teardown := (frame fn plan heap).2)
    (layout := frameLayout fn plan heap) (emitFor : Option Nat := none) : Option Encoding :=
  match s with
  | .brTable r off n d _ => emitTable fn plan blkOffs curOff r off n d emitFor
  | .br .. | .brCond .. =>
    some (branchBytes fn plan info bi blkOffs curOff short1 short2 s).1
  | .tailCall calleeId aOff aCnt _ =>
    -- Reuse the incoming words before tearing down any local frame.
    if !tailArgsFit fn aCnt then none else
    let actuals := (fn.getArgs aOff aCnt).getD []
    let (_, saves, fp, bytes) := layout
    let (base, first) := stackWords fp saves.length bytes
    let stackArgs := (actuals.drop 5).zipIdx.encode fun (a, i) =>
      let (pre, src) := gprInput plan a rax
      pre ++ encStore64Disp base src (first + 8 * i : Nat)
    let prep := stackArgs ++ emitCallRegs plan actuals heap ++ teardown
    let jump := match funcOffs[calleeId.toNat]? with
      | some dest => encJmp false ((dest : Int) - (curOff + prep.length + 5 : Nat))
      | none => Encoding.one 0xE9 ++ Encoding.fix (.func calleeId.toNat) .rel32
    some (prep ++ jump)
  | .ret retTy valReg _ =>
    let loadRet :=
      if retTy == .f32 || retTy == .f64 || retTy == .v128 then
        loadSimdInto plan valReg 0 ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x7E) 0 rax true
      else
        loadVRegInto plan valReg rax
    if bi == 1 && info.delayed.isSome then some encRet
    else some (loadRet ++ teardown ++ encRet)
  | .trap n =>
    if n == 11 && (info.pads[bi]?).join.isSome then some Encoding.nil
    else some encUd2
  | .const64 .. | .mov .. | .alu .. | .aluImm .. | .wide .. | .cmp .. | .select ..
  | .atomicLoad64 .. | .atomicStore64 .. | .atomicCas64 .. | .atomicRmw64 .. | .atomicFence ..
  | .sliceLoad .. | .sliceStore .. | .atomicOr64 .. | .viewLen .. | .observePt .. | .call ..
  | .fpSimd .. | .shapeGuard .. | .shapeLoad .. | .shapeStore .. => none

/-- Pass frame data to replay as values. A partially applied function
can otherwise recompute both encodings at each slot. -/
def replayFrame (fn : SinterFunc) (plan : AllocPlan) (heap : Bool)
    (table := usesTable fn) (calls := hasCalls fn) :=
  (frame fn plan heap table calls, frameLayout fn plan heap table calls)

def emitTermSlot (fn : SinterFunc) (plan : AllocPlan) (funcOffs blkOffs : Array Nat) (curOff : Nat)
    (short1 short2 : Bool) (s : SinterSlot) : Encoding :=
  (emitTermSlot? fn plan funcOffs blkOffs curOff short1 short2 s).getD encUd2

/-! ## 5. Single-pass Module Emitter + Branch Witness (`X64ModWitness`) -/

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
def heapEntry (arity : UInt8) : Encoding :=
  let n := arity.toNat - 5
  let pad := n % 2
  let stack := (if pad == 0 then Encoding.nil else encPush rax) ++
    (List.range n).encode fun _ =>
      encLoad64Disp rax rsp (8 * (n + pad + 1) : Nat) ++ encPush rax
  let done := (if n == 0 then Encoding.nil else encGrp1Imm true 0 rsp (8 * (n + pad) : Nat)) ++
    encPop r15 ++ encRet
  encPush r15 ++ encMov64rr r15 rdi ++ encLoad64Disp r11 rdi 0 ++ stack ++
    encCallRel32 done.length ++ done

-- Heap entry has a 16-byte fixed portion. Extra arguments contribute
-- one load and push each, an optional alignment push, and stack cleanup.
-- At fifteen extra words both displacements require the long form.
@[inline] private def bridgeBytes (arity : UInt8) : UInt64 :=
  if arity ≤ 5 then 16 else
  let n := arity.toUInt64 - 5
  let pad := n &&& 1
  if n < 15 then 20 + pad + 6*n else 23 + pad + 9*n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem bridgeSizes : ∀ i : Fin 256,
    (bridgeBytes i.val.toUInt8).toNat = (heapEntry i.val.toUInt8).length ∧
    (bridgeBytes i.val.toUInt8).toNat < 2^63 := by
  decide +kernel

@[inline] private def heapTarget (pc : Nat) (arity : UInt8) : Nat :=
  let len := bridgeBytes arity
  if pc < 2^63 then (pc.toUInt64 + len).toNat else pc + len.toNat

private theorem heapTarget_eq (pc : Nat) (arity : UInt8) :
    heapTarget pc arity = pc + (heapEntry arity).length := by
  have h := bridgeSizes ⟨arity.toNat,arity.toNat_lt⟩
  change (bridgeBytes arity.toNat.toUInt8).toNat = (heapEntry arity.toNat.toUInt8).length ∧
    (bridgeBytes arity.toNat.toUInt8).toNat < 2^63 at h
  simp at h
  rw [← h.1,heapTarget]
  split
  · rw [UInt64.toNat_add,Nat.toUInt64_eq,UInt64.toNat_ofNat']
    omega
  · rfl

def heapTargets (m : SinterModule) (entries : Array Nat) := Id.run do
  let count := min entries.size m.funcs.size
  let mut targets := Array.emptyWithCapacity count
  for i in [:count] do
    targets := targets.push (heapTarget entries[i]! m.funcs[i]!.arity)
  return targets

def heapPrologue (fn : SinterFunc) (plan : AllocPlan) : Encoding :=
  heapEntry fn.arity ++ if (flow fn plan true).delayed.isSome then Encoding.nil else (frame fn plan true).1

private def heapMov (w : MemWidth) (store zext : Bool) (reg index : PReg) (disp : UInt32) : Encoding :=
  let modBits := if disp == 0 then 0 else if disp ≤ 127 then 1 else 2
  let rexByte := rex (w == .w64 || (!store && !zext)) (reg ≥ 8) (index ≥ 8) true
  let opcode := if w == .w8 then
      if store then Encoding.two rexByte 0x88
      else Encoding.three rexByte 0x0F (if zext then 0xB6 else 0xBE)
    else Encoding.two rexByte (if store then 0x89 else 0x8B)
  opcode ++ Encoding.two (modrm modBits reg 4) (sib 0 index r11) ++
    if disp == 0 then Encoding.nil else if disp ≤ 127 then Encoding.one disp.toUInt8 else u32LE disp

-- MOVQ xmm,m64 zeroes the upper lane, as required by f64FromBitsI64.
def heapFloatLoad (reg index : PReg) (disp : UInt32) : Encoding :=
  let mode := if disp == 0 then 0 else if disp ≤ 127 then 1 else 2
  Encoding.four 0xF3 (rex false (reg ≥ 8) (index ≥ 8) true) 0x0F 0x7E ++
    Encoding.two (modrm mode reg 4) (sib 0 index r11) ++
    if disp == 0 then Encoding.nil else if disp ≤ 127 then Encoding.one disp.toUInt8 else u32LE disp

-- All allocated registers except the result survive this leaf sequence.
-- Read the full header, test only its low word and trap before incrementing.
def retainWord (plan : AllocPlan) (arg dst : VReg) : Encoding :=
  let (pre,x) := gprInput plan arg rax
  let inc := encGrp1Imm false 7 rdx (-1) ++ encJcc 5 true encUd2.length ++ encUd2 ++
    encLeaDisp rdx rdx 1 ++ heapMov .w64 true false rdx x 0
  let header := heapMov .w64 false true rdx x 0 ++ encBinRr false 0x85 rdx rdx ++
    encJcc 4 true inc.length ++ inc
  let check := encGrp1Imm true 7 x 128 ++ encJcc 2 true header.length ++ header
  pre ++ Encoding.four (rex false false false (x ≥ 8)) 0xF6 (modrm 3 0 x) 1 ++
    encJcc 5 true check.length ++ check ++ storeFromIntoVReg plan x dst

def heapBodySlotWith? (live : TreeScan.RegRows) (fn : SinterFunc) (plan : AllocPlan) (offs : Array Nat)
    (pc : Nat) (sl : SinterSlot) : Option Encoding :=
  let masked := fun _ : Unit => emitBodyWith? true live fn plan offs pc sl
  match sl with
  | .sliceLoad w zext dst vid idx _ disp =>
    if !Perceus.directAccess w vid disp then masked () else
    let (pre, ri) := gprInput plan idx rax
    let (rd, wb) := gprOutput plan dst
    some (pre ++ heapMov w false zext rd ri disp ++ wb)
  | .sliceStore w _ vid idx val _ disp =>
    if !Perceus.directAccess w vid disp then masked () else
    let (pre, ri) := gprInput plan idx rax
    let (src, rs) := gprInput plan val rcx
    some (pre ++ src ++ heapMov w true false rs ri disp)
  | _ => masked ()

def heapBodySlot? (fn : SinterFunc) (plan : AllocPlan) (offs : Array Nat)
    (pc : Nat) (sl : SinterSlot) : Option Encoding :=
  heapBodySlotWith? (callLiveTable fn) fn plan offs pc sl

/-- A SIB has two register fields. Materialize the native base once
    with LEA, then use a scaled memory operand. RAX, RCX and RDX are
    reserved, so spills and a dying input reused by the result are safe. -/
def scaledHeapWord (plan : AllocPlan) (store : Bool) (base index data : VReg) (off : UInt32) :
    Encoding :=
  let (pb,b) := gprInput plan base rax
  let (pi,i) := gprInput plan index rcx
  let lea := Encoding.four (rex true false (b ≥ 8) true) 0x8d (modrm 0 rax 4) (sib 0 b r11)
  let (pre,r,post) := if store then
      let (p,x) := gprInput plan data rdx
      (p,x,Encoding.nil)
    else
      let (x,q) := gprOutput plan data
      (Encoding.nil,x,q)
  pb ++ pi ++ lea ++ pre ++
    Encoding.four (rex true (r ≥ 8) (i ≥ 8) false) (if store then 0x89 else 0x8b)
      (modrm 1 r 4) (sib 3 i rax) ++ Encoding.one off.toUInt8 ++ post

/-- R12 is a valid index with REX.X. A base with low bits 101
    requires an explicit displacement even when the addend is zero. -/
def scaledLea (dst base index : PReg) (k : UInt32) (n : UInt32) : Encoding :=
  let disp := (Int32.ofBitVec n.toBitVec).toInt
  let mode : UInt8 := if n == 0 && base &&& 7 != 5 then 0 else if fitsDisp8 disp then 1 else 2
  Encoding.four (rex true (dst ≥ 8) (index ≥ 8) (base ≥ 8)) 0x8D
    (modrm mode dst 4) (sib k.toUInt8 index base) ++
    if mode == 0 then Encoding.nil else if mode == 1 then Encoding.one (disp8Byte disp)
    else disp32Bytes disp

private def fuse (plan : AllocPlan) (info : BranchInfo) (f : Core.Isle.Fusion) : Option Encoding :=
  let lea := fun a b d k n =>
    let (lhs,x) := gprInput plan a rax
    let (rhs,y) := gprInput plan b rdx
    let (dst,wb) := gprOutput plan d
    some (lhs ++ rhs ++ scaledLea dst x y k n ++ wb)
  let finish := fun d cc bytes =>
    if let .flags .. := info.atReg d then some bytes else
    let (dst,wb) := gprOutput plan d
    some (bytes ++ encSetccInto dst (x64CondCode cc) ++ wb)
  match f with
  | .shift .sub .. => none
  | .shift _ a b _ d k none => lea a b d k 0
  | .shift _ a b _ _ k (some (r,n)) => lea a b r k n
  | .offset a b _ d n => lea a b d 0 n
  | .test a mask _ _ d cc =>
    let (pre,x) := gprInput plan a rax
    let test := match mask with
      | .reg b =>
        let (rhs,y) := gprInput plan b rdx
        rhs ++ encBinRr true 0x85 x y
      | .imm n => Encoding.three (rex true false false (x ≥ 8)) 0xf7 (modrm 3 0 x) ++ u32LE n
    finish d cc (pre ++ test)
  | .compare n _ a _ d small cc =>
    let (pre,x) := gprInput plan a rax
    finish d cc (pre ++ encGrp1Imm (!small) 7 x (Int32.ofBitVec n.toUInt32.toBitVec).toInt)
  | _ => none

/-- The unwind writer needs the same padded, ordered save lists
as the instruction stream, including saves shared across calls. -/
def callCuts (info : BranchInfo) (tok : VReg) : List PReg × List PReg :=
  match info.cuts[tok.toNat]? with
  | some c => (callerSavesList c.save, (callerSavesList c.reload).reverse)
  | none => ([],[])

/-- Gather low qwords before overwriting any allocated home. The packed
instruction retains the original operand order even for raw addition
and multiplication. Scalar results have zero in the upper half. -/
def emitPacked (plan : AllocPlan) (p : Core.Packed.Pair) : Encoding :=
  let gather (d : PReg) (x y : VReg) :=
    let (pre,r) := match plan.locOf y with
      | .physSimd i => (Encoding.nil,physSimdOf i)
      | _ => (loadSimdInto plan y xmm14,xmm14)
    loadSimdInto plan x d ++ pre ++ encSseRR (Encoding.one 0x66) (Encoding.two 0x0F 0x6C) d r
  let low := match plan.locOf p.lo.dst with
    | .physSimd i => encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x7E) (physSimdOf i) xmm12
    | .spill128 _ => encSseRR (Encoding.one 0xF3) (Encoding.two 0x0F 0x7E) xmm13 xmm12 ++
        storeSimdFrom plan xmm13 p.lo.dst
    | _ => storeSimdFrom plan xmm12 p.lo.dst
  let code : UInt8 := match p.op with
    | .add => 0xD4 | .sub => 0xFB | .xor => 0xEF | .and => 0xDB | .or => 0xEB
    | .fadd _ => 0x58 | .fsub _ => 0x5C | .fmul _ => 0x59 | .fdiv _ => 0x5E
  let square := p.lo.x == p.lo.y && p.hi.x == p.hi.y
  gather xmm12 p.lo.x p.hi.x ++ (if square then Encoding.nil else gather xmm13 p.lo.y p.hi.y) ++
    encSseRR (Encoding.one 0x66) (Encoding.two 0x0F code) xmm12 (if square then xmm12 else xmm13) ++
    (if p.op.floating && !p.op.raw then emitCanonNanX64 true else Encoding.nil) ++ low ++
    encSseRRI (Encoding.one 0x66) (Encoding.two 0x0F 0x73) 3 xmm12 8 ++
    storeSimdFrom plan xmm12 p.hi.dst

/-- A plain slot can retain its own writer through sizing and placement.
    Only a delayed prologue or a split call needs surrounding writers. -/
@[inline] private def slotFrame (info : BranchInfo) (delayedSetup : Encoding) (sl : SinterSlot) :
    Option (Encoding × Encoding) :=
  let delayed := info.delayed.any fun r => (slotDefs sl).head? == some r
  let frame := if delayed then some (delayedSetup, Encoding.nil) else none
  match sl with
  | .call _ _ tok .. =>
    let (pushes,pops) := callCuts info tok
    if pushes.isEmpty && pops.isEmpty then frame else
      let setup := if delayed then delayedSetup else Encoding.nil
      some (setup ++ pushes.encode encPush, pops.encode encPop)
  | _ => frame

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
    let frame := slotFrame info delayedSetup sl
    let setup := (frame.map Prod.fst).getD Encoding.nil
    match windowOp info.xWindows sl with
    | .packed p => return setup ++ emitPacked plan p
    | .skip => return setup
    | .emit f => return setup ++ (← fuse plan info f)
    | .keep => pure ()
    let bytes ← match sl with
    | .const64 _ d n =>
      match info.atReg d with
      | .omit => some Encoding.nil
      | .result => some (encMov64ri rax n)
      | _ => normal (pc + setup.length) sl
    | .sliceStore .w64 _ 0 i v _ off =>
      match info.atReg i with
      | .scaled base idx => some (scaledHeapWord plan true base idx v off)
      | _ => normal (pc + setup.length) sl
    | .sliceLoad .w64 _ d _ i _ off =>
      if let .scaled base idx := info.atReg i then some (scaledHeapWord plan false base idx d off)
      else match heap, info.atReg d with
      | true, .fpLoad out =>
        let (pre,x) := gprInput plan i rax
        let dst := match plan.locOf out with
          | .physSimd p => physSimdOf p
          | _ => xmm12
        some (pre ++ heapFloatLoad dst x off ++ storeSimdFrom plan dst out)
      | _, _ => normal (pc + setup.length) sl
    | .fpSimd _ d .. =>
      if heap && info.atReg d == .fpLoaded then some Encoding.nil
      else normal (pc + setup.length) sl
    | .wide .umulWide64 lo hi a b _ =>
      -- MUL overwrites both RAX and RDX. There is no carry input.
      let (pre,r) := gprInput plan b rcx
      some (loadVRegInto plan a rax ++ pre ++
        Encoding.three (rex true false false (r ≥ 8)) 0xF7 (modrm 3 4 r) ++
        storeFromIntoVReg plan rax lo ++ storeFromIntoVReg plan rdx hi)
    | .aluImm .mul64 d a n =>
      if plan.locOf d == .erased then some Encoding.nil else
      let (pre,r) := gprInput plan a rax
      let (dst,wb) := gprOutput plan d
      let imm := (Int32.ofBitVec n.toBitVec).toInt
      let short := fitsDisp8 imm
      let op := Encoding.three (rex true (dst ≥ 8) false (r ≥ 8))
        (if short then 0x6B else 0x69) (modrm 3 dst r)
      some (pre ++ op ++ (if short then Encoding.one n.toUInt8 else disp32Bytes imm) ++ wb)
    | .cmp cc is32 d a b =>
      match info.atReg d with
      | .omit => some Encoding.nil
      | .immediate n =>
        let (pre,x) := gprInput plan a rax
        let (dst,wb) := gprOutput plan d
        let cmp := if n == 0 then encBinRr (!is32) 0x85 x x else encGrp1Imm (!is32) 7 x n.toNat
        some (pre ++ cmp ++ encSetccInto dst (x64CondCode cc) ++ wb)
      | .flags _ imm =>
        let (pre, lhs) := gprInput plan a rax
        match imm with
        | some 0 => some (pre ++ encBinRr (!is32) 0x85 lhs lhs)
        | some n => some (pre ++ encGrp1Imm (!is32) 7 lhs n.toNat)
        | none =>
          let (rhs, r) := gprInput plan b rdx
          some (pre ++ rhs ++ encBinRr (!is32) 0x39 lhs r)
      | _ => normal (pc + setup.length) sl
    | .alu .or64 d .. =>
      if info.atReg d == .flags .ult none then some Encoding.nil
      else normal (pc + setup.length) sl
    | .aluImm .and64 d a 1 =>
      if let .oddOrBelow n := info.atReg d then
        let (pre,x) := gprInput plan a rax
        let cmp := encGrp1Imm true 7 x n.toNat
        -- BT x,0 sets CF. Keep it on odd values, otherwise take CF from CMP.
        some (pre ++ Encoding.four (rex true false false (x ≥ 8)) 0x0F 0xBA (modrm 3 4 x) ++
          Encoding.one 0 ++ encJcc 2 true cmp.length ++ cmp)
      else if info.atReg d == .flags .ne none then
        let (pre,r) := gprInput plan a rax
        some (pre ++ if r == rax then Encoding.two 0xA8 1
          else if r < 4 then Encoding.three 0xF6 (modrm 3 0 r) 1
          else Encoding.four (rex false false false (r ≥ 8)) 0xF6 (modrm 3 0 r) 1)
      else normal (pc + setup.length) sl
    | .aluImm op d a n =>
      match info.atReg d with
      | .tag =>
        let (pre,src) := gprInput plan a rax
        let (dst,wb) := gprOutput plan d
        some (pre ++ tagWord dst src ++ wb)
      | .copy => some (copyGpr plan plan a d)
      | .consumed | .omit | .flags .. => some Encoding.nil
      | _ => match op, n, plan.locOf a, plan.locOf d with
        | .sub64, k, .physGpr s, .physGpr dst =>
          -- Negating INT32_MIN cannot be represented by a signed disp32.
          if k == 0x80000000 || (s == dst && k != 1) then normal (pc + setup.length) sl
          else some (encLeaDisp (physGprOf dst) (physGprOf s) (-(Int32.ofBitVec k.toBitVec).toInt))
        | _, _, _, _ => normal (pc + setup.length) sl
    | .alu .and64 d a b =>
      if info.atReg d == .flags .ne none then
        let (lhs,x) := gprInput plan a rax
        let (rhs,y) := gprInput plan b rdx
        some (lhs ++ rhs ++ encBinRr true 0x85 x y)
      else normal (pc + setup.length) sl
    | .select .i64 d _ a b =>
      match info.atReg d with
      | .selectFlags cc =>
        let (yes,x) := gprInput plan a rdx
        let (no,y) := gprInput plan b rax
        let (dst,wb) := gprOutput plan d
        let op := x64CondCode cc
        let choose := if dst == x then encCmov (op ^^^ 1) dst y
          else encMov64rr dst y ++ encCmov op dst x
        some (yes ++ no ++ choose ++ wb)
      | _ => normal (pc + setup.length) sl
    | .alu .add64 d a b =>
      if let .scaled .. := info.atReg d then some Encoding.nil else
      match plan.locOf a, plan.locOf b, plan.locOf d with
      | .physGpr ra, .physGpr rb, .physGpr rd =>
        if rd == ra || rd == rb then normal (pc + setup.length) sl else
        let base := physGprOf ra
        let idx := physGprOf rb
        let dst := physGprOf rd
        let disp := base &&& 7 == 5
        some ((Encoding.four (rex true (dst ≥ 8) (idx ≥ 8) (base ≥ 8)) 0x8D (modrm (if disp then 1 else 0) dst 4) (sib 0 idx base)) ++ if disp then (Encoding.one 0) else Encoding.nil)
      | _, _, _ => normal (pc + setup.length) sl
    | _ => normal (pc + setup.length) sl
    return match frame with
      | none => bytes
      | some (before,after) => before ++ bytes ++ after

-- With no target table, even direct calls emit a future rel32 patch.
-- Its PC comes from the destination CodeBuf when the writer is run.
private theorem unresolvedPosition (heap : Bool) (live : TreeScan.RegRows) (fn : SinterFunc) (plan : AllocPlan) :
    emitBodyWith? heap live fn plan #[] = fun _ => emitBodyWith? heap live fn plan #[] 0 := by
  funext pc sl
  cases sl with
  | call _ _ _ id _ _ _ =>
    conv => lhs; whnf
    conv => rhs; whnf
    simp only [Array.getElem?_empty]
  | _ => rfl

/-- Unlinked body writers are independent of position. Equality includes
    the write action and all fixups, as well as failure. The same image,
    frame and allocation are required on both sides. -/
theorem bodyWithFrame_position_independent (heap : Bool) (image : Option SinterModule)
    (live : TreeScan.RegRows) (fn : SinterFunc) (plan : AllocPlan)
    (info : BranchInfo) (setup : Encoding) (before after : Nat) :
    bodyWithFrame heap image live fn plan #[] info setup before =
      bodyWithFrame heap image live fn plan #[] info setup after := by
  unfold bodyWithFrame emitBodySlotWith? heapBodySlotWith?
  rw [unresolvedPosition false, unresolvedPosition true]
  split <;> cases heap <;> rfl

/-- A suspended write for an unresolved body slot, valid at every final
    PC. No resolved target or terminator is admitted here. -/
def prepareBody (heap : Bool) (image : Option SinterModule) (live : TreeScan.RegRows)
    (fn : SinterFunc) (plan : AllocPlan) (info : BranchInfo) (setup : Encoding) :
    { body : SinterSlot → Option Encoding //
      ∀ pc, body = bodyWithFrame heap image live fn plan #[] info setup pc } :=
  ⟨bodyWithFrame heap image live fn plan #[] info setup 0,
    bodyWithFrame_position_independent heap image live fn plan info setup 0⟩

-- A residual carries the exact slot it was prepared for. The hit check
-- normally compares pointers into the same decoded block. A missed or
-- reordered slot falls back to fresh preparation with identical semantics.
private structure Residual (body : SinterSlot → Option Encoding) where
  slot : SinterSlot
  bytes : Encoding
  valid : body slot = some bytes

@[inline] private def reuse (body : SinterSlot → Option Encoding)
    (saved : Array (Residual body)) (i : Nat) (sl : SinterSlot) :
    { result : Option Encoding // result = body sl } :=
  match saved[i]? with
  | none => ⟨body sl,rfl⟩
  | some r =>
    let same := withPtrEq r.slot sl (fun _ => decide (r.slot = sl)) (by
      intro h
      exact decide_eq_true h)
    if h : same then
      ⟨some r.bytes,by
        simp only [same,withPtrEq,decide_eq_true_eq] at h
        rw [← h]
        exact r.valid.symm⟩
    else ⟨body sl,rfl⟩

def bodyTemplate (heap : Bool) (live : TreeScan.RegRows) (fn : SinterFunc) (plan : AllocPlan)
    (offs : Array Nat) (info : BranchInfo) :=
  bodyWithFrame heap none live fn plan offs info ((frame fn plan heap).1)

def allocateDecl (fn : SinterFunc) (d : DecodedFunc) (heap : Bool) : AllocPlan :=
  TreeScan.allocateWith fn d.flow d.points (if heap then 9 else 10) 12 [0,1,2,3]

def prepare (fn : SinterFunc) (d : DecodedFunc) (heap : Bool)
    (plan := allocateDecl fn d heap) : PreparedFunc :=
  let (setup, teardown) := frame fn plan heap d.usesTable d.hasCalls
  let info := branchInfoWith fn (heap && (incoming fn plan).isEmpty) d.flow.bodies
    (if heap then some (false,plan) else none)
  let (info,rows) := info.splitCalls heap fn d.flow.bodies plan [4,5,6,7,8,9] d.callLiveByTok
  { toDecodedFunc := {d with callLiveByTok := rows}, plan, info, setup, teardown }

def physical (a : AllocPlan) : RegLoc → PhysLoc
  | .physGpr p => .gpr (physGprOf p)
  | .physSimd p => .simd (physSimdOf p)
  | .spill s => .stackSlot (Int32.ofInt (spillDisp s))
  | .spill128 s => .stackSlot (Int32.ofInt (spill128Disp a.numSpills s))
  | .erased => .constVal 0

/-- Start from conservative near branches. Shrinking a local jump never
    increases the distance across it. Check both final displacements while
    writing, and again during replay. Retain a bounded prefix of unlinked
    writers in physical order. Block count and source order do not determine
    their final PCs. A large function re-encodes only the uncached suffix. -/
private def relax (fn : SinterFunc) (p : PreparedFunc) (order : Opt.CodeLayout.Plan) (start : Nat)
    (layout : Bool × List PReg × Bool × Nat) (body : SinterSlot → Option Encoding) :
    Option (Array Nat × Array (Bool × Bool) × Array (Residual body) ×
      Array (Option (SavedEdges fn p.plan p.info))) := do
  let mut old := Array.replicate p.blocks.size 0
  let mut ends := Array.replicate p.blocks.size (0,0)
  let mut pc := start
  let mut prepared : Array (Residual body) := #[]
  let mut edges := Array.replicate (min p.blocks.size 2048) none
  for bi in order.ids.toList do
    let slots ← p.blocks[bi]?
    old := old.set! bi pc
    for j in [:slots.size-1] do
      let sl ← slots[j]?
      if let .observePt .. := sl then continue
      let some ⟨bytes,h⟩ := (body sl).attach | none
      pc := pc + bytes.length
      -- Both counters are monotone. Skipping a writer ends the prefix.
      if prepared.size < 2048 && pc - start ≤ 65536 then
        prepared := prepared.push ⟨sl,bytes,h⟩
    let term ← slots.back?
    let bytes ← match term with
      | .br .. | .brCond .. => do
        let e := planEdges fn p.plan p.info bi term
        let size := (placeEdges p.info bi #[] pc e 0 none).1
        if pc + size.length - start ≤ 65536 then
          edges := edges.setIfInBounds bi (some ⟨bi,term,e,rfl⟩)
        pure size
      | _ => emitTermSlot? fn p.plan #[] #[] pc false false term bi p.info true p.teardown layout (some 0)
    ends := ends.set! bi (pc,bytes.length)
    pc := pc + bytes.length
  let mut widths := Array.replicate p.blocks.size (false,false)
  let mut offsets := #[]
  let mut saved := 0
  for bi in order.ids.toList do
    offsets := offsets.push ((← old[bi]?) - saved)
    let (atTerm,n) ← ends[bi]?
    let term ← (← p.blocks[bi]?).back?
    match term with
    | .br .. | .brCond .. =>
      let e := (getEdges edges bi term).val
      let (bytes,a,b) := placeEdges p.info bi old atTerm e 0 none
      guard (bytes.length ≤ n)
      saved := saved + (n - bytes.length)
      widths := widths.set! bi (a,b)
    | _ => pure ()
  return (order.labels offsets,widths,prepared,edges)

/-- Internal heap calls enter after the public bridge. Observations use
    absolute PCs after branch relaxation. -/
private def emitImage (heap : Bool) (m : SinterModule) (decoded : Array DecodedFunc)
    (seed : NativeImage X64FuncWitness) (port : Option (Nat × Encoding) := none)
    (plans : Array PreparedFunc := #[]) (callees : SinterModule := m) : Option (NativeImage X64FuncWitness) := do
  let nf := m.funcs.size
  let start := seed.funcs.size
  guard (decoded.size + start == nf)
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
    let entry := buf.size
    -- The port occupies its declared call index. CodeBuf resolves callers
    -- to this entry alongside every other forward or backward target.
    if let some (i, bytes) := port then
      if i == fi then
        targets := targets.push (if heap then heapTarget entry fn.arity else entry)
        funcs := funcs.push ⟨p.plan, entry, #[], #[]⟩
        blocks := blocks.push #[]
        buf := bytes.write buf
        continue
    if heap then
      buf := (heapEntry fn.arity).write buf
    targets := targets.push buf.size
    let order := Opt.CodeLayout.placement fn p.flow p.points
      (Opt.CodeLayout.slowCalls callees (Opt.CodeLayout.deps (some p.flow.bodies)))
    let p := {p with info := Cert.placedInfo fn order p.info}
    if p.info.delayed.isNone then
      buf := p.setup.write buf
    let layout := frameLayout fn p.plan heap p.usesTable p.hasCalls
    let body := (prepareBody heap (some callees) p.callLiveByTok fn p.plan p.info p.setup).val
    let (destinations,widths,prepared,edges) ← if heap && p.blocks.size > 1 then relax fn p order buf.size layout body
      else some (#[],#[],#[],#[])
    let mut nextWriter := 0
    let mut points := Cert.placedObservations p.plan order
    let mut offsets := Array.emptyWithCapacity p.blocks.size
    let mut flags := Array.replicate p.blocks.size (false,false)
    for bi in order.ids.toList do
      let slots ← p.blocks[bi]?
      if !destinations.isEmpty then guard (destinations[bi]? == some buf.size)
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
          let bytes ← (reuse body prepared nextWriter sl).val
          nextWriter := nextWriter + 1
          buf := bytes.write buf
      let term ← slots.back?
      match term with
      | .br .. | .brCond .. =>
        let (bytes,s1,s2) ← match widths[bi]? with
          | none => some (branch fn p.plan p.info bi offsets buf.size term fi none order.rank)
          | some (a,b) => do
            let e := (getEdges edges bi term).val
            let (bytes,ok1,ok2) := placeEdges p.info bi destinations buf.size e 0 (some (a,b))
            guard (ok1 && ok2)
            pure (bytes,a,b)
        buf := bytes.write buf
        flags := flags.set! bi (s1,s2)
      | _ =>
        let bytes ← emitTermSlot? fn p.plan #[] #[] buf.size false false term bi p.info heap
          p.teardown layout (some fi)
        buf := bytes.write buf
    -- All fixups and certificates are keyed by logical block ID.
    offsets := order.labels offsets
    guard (buf.size - entry ≤ 2147483648)
    funcs := funcs.push ⟨p.plan, entry, offsets, flags⟩
    blocks := blocks.push offsets
  return ⟨{buf with obs},funcs,targets,blocks⟩

private def finishImage (m : SinterModule) (policy : Option FoldPolicy) (img : NativeImage X64FuncWitness) : Option (ByteArray × X64ModWitness) := do
  let img ← match policy with
    | some p => img.foldIdenticalProcs m p (·.entryOff) fun w pc bs =>
        { w with entryOff := pc, blkOffs := bs }
    | none => some img
  let out ← img.buf.resolve img.targets img.blocks
  return (out.bytes, ⟨img.funcs,out.obs⟩)

private def emitDecoded (heap : Bool) (m : SinterModule) (decoded : Array DecodedFunc)
    (port : Option (Nat × Encoding) := none) : Option (ByteArray × X64ModWitness) := do
  finishImage m none (← emitImage heap m decoded {} port)

/-- Use the same local emitter when allocation has already been timed separately. -/
def plannedTemplate (heap : Bool) (m : SinterModule) (fn : SinterFunc) (d : DecodedFunc)
    (plan : AllocPlan) : Option (RuntimeTemplate X64FuncWitness) := do
  (← emitImage heap { funcs := #[fn], entryFunc := 0 } #[d] {}
    (plans := #[prepare fn d heap plan]) (callees := m)).template

/-- Emit a locally resolved stencil using the actual linked image to
    decide whether a retain call may be inlined. -/
def declTemplate (heap : Bool) (m : SinterModule) (fn : SinterFunc) (d : DecodedFunc) :
    Option (RuntimeTemplate X64FuncWitness) := do
  (← emitImage heap { funcs := #[fn], entryFunc := 0 } #[d] {} (callees := m)).template

/-- Public callers enter the normal heap bridge. Internal callers already
    carry R15. Restore SysV RDI for the port and preserve R11 across every
    syscall. The push also aligns the stack for the port call. -/
def processBridge : Encoding :=
  heapEntry 3 ++ encPush r11 ++ encMov64rr rdi r15 ++ encCallRel32 3 ++ encPop r11 ++ encRet

/-- The process allocator and port differ from the library runtime.
    Keep the module call table while emitting only this prefix. -/
def processPrefix (m : SinterModule) (count port : Nat) (text : List UInt8)
    (origin : Option (PLift (Perceus.HeapOrigin m)) := none) :
    Option (NativeImage X64FuncWitness) := do
  let fs := m.funcs.extract 0 count
  let f ← fs[port]?
  guard (f.name == "mach_process" && f.arity == 3 && !text.isEmpty)
  let bridge := if origin.isSome then processBridge else Encoding.nil
  emitImage origin.isSome {m with funcs := fs} (← fs.mapM decodeNative) {}
    (some (port,bridge ++ text.encode Encoding.one)) (callees := m)

/-- One process-port stencil at its original ordinal. -/
def portTemplate (heap : Bool) (m : SinterModule) (fn : SinterFunc) (d : DecodedFunc)
    (text : List UInt8) (plan := allocateDecl fn d heap) :
    Option (RuntimeTemplate X64FuncWitness) := do
  guard (fn.name == "mach_process" && fn.arity == 3 && !text.isEmpty)
  let body := (if heap then processBridge else Encoding.nil) ++ text.encode Encoding.one
  (← emitImage heap { funcs := #[fn], entryFunc := 0 } #[d] {} (some (0,body))
    (plans := #[prepare fn d heap plan]) (callees := m)).template

def runtimeTemplate (heap : Bool) (fn : SinterFunc) (d : DecodedFunc) :
    Option (RuntimeTemplate X64FuncWitness) := do
  -- A template contains one function, but its calls still use unpruned
  -- runtime ordinals. Inspect that image for the same retain inlining
  -- decision that fresh emission makes after relocation.
  (← emitImage heap { funcs := #[fn], entryFunc := 0 } #[d] {}
    (callees := { funcs := Runtime.runtimeFuncs, entryFunc := 0 })).template

/-- Prepare user functions lazily for this ISA. Even an unchanged job
    lays out every user block and resolves the complete call graph. -/
def prepareSpliced (src : SinterModule ⊕ Perceus.HeapProgram) (users : Array DecodedFunc)
    (policy : FoldPolicy := {}) :
    NativeImage X64FuncWitness → Option (ByteArray × X64ModWitness) :=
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
    (policy : FoldPolicy := {}) : Option (ByteArray × X64ModWitness) := do
  let m : SinterModule := src.elim id Perceus.HeapProgram.ir
  finishImage m (if src.isRight then some policy else none) (← emitImage src.isRight m d.val {})

private def emitWith (heap : Bool) (m : SinterModule) := do
  let d := (← m.funcs.toList.mapM decodeNative).toArray
  emitDecoded heap m d

/-- Replace only the freestanding process stub. Ordinary and heap emission
    never install a native binding. -/
def emitProcessX64 (m : SinterModule) (_wf : checkModuleWf m = true) (port : List UInt8)
    (i : Nat := Perceus.runtimeProcessIdx.toNat) : Option (ByteArray × X64ModWitness) := do
  let f ← m.funcs[i]?
  guard (f.name == "mach_process" && f.arity == 3 && !port.isEmpty)
  emitDecoded false m (← m.funcs.mapM decodeNative) (some (i, port.encode Encoding.one))

def emitHeapProcess (p : Perceus.HeapProgram) (_wf : checkModuleWf p.ir = true)
    (port : Nat) (text : List UInt8) (policy : FoldPolicy) : Option (ByteArray × X64ModWitness) := do
  let f ← p.ir.funcs[port]?
  guard (f.name == "mach_process" && f.arity == 3 && !text.isEmpty)
  let img ← emitImage true p.ir (← p.ir.funcs.mapM decodeNative) {}
    (some (port,processBridge ++ text.encode Encoding.one))
  finishImage p.ir (some policy) img

end Sinter.Backend.X64

namespace Sinter.Cert
open Sinter.Ir Sinter.Backend Sinter.Backend.X64

def shortValidX64 (fn : SinterFunc) (fw : X64FuncWitness)
    (info : BranchInfo) (bi afterBodyOff : Nat) (s1 s2 : Bool) (term : SinterSlot) : Bool :=
  let (_, first, second) :=
    X64.branchBytes fn fw.alloc info bi fw.blkOffs afterBodyOff s1 s2 term
  first && second

/-- Replay a branch only once. The first component is usable exactly
    when the two displacement checks on that same encoding pass. All
    other terminators still reject either stray short-jump flag. -/
def replayTermX64 (fn : SinterFunc) (fw : X64FuncWitness) (info : BranchInfo)
    (offsets : Array Nat) (bi pc : Nat) (s1 s2 : Bool) (sl : SinterSlot)
    (heap : Bool) (teardown : Encoding) (layout : Bool × List PReg × Bool × Nat) :
    Option Encoding := do
  match sl with
  | .br .. | .brCond .. =>
    let result := branchBytes fn fw.alloc info bi fw.blkOffs pc s1 s2 sl
    guard (result.2.1 && result.2.2)
    return result.1
  | _ =>
    guard (!s1 && !s2)
    emitTermSlot? fn fw.alloc offsets fw.blkOffs pc s1 s2 sl bi info heap teardown layout

theorem replayTermX64_eq (fn : SinterFunc) (fw : X64FuncWitness) (info : BranchInfo)
    (offsets : Array Nat) (bi pc : Nat) (s1 s2 : Bool) (sl : SinterSlot)
    (heap : Bool) (teardown : Encoding) (layout : Bool × List PReg × Bool × Nat) :
    replayTermX64 fn fw info offsets bi pc s1 s2 sl heap teardown layout =
      (do guard (shortValidX64 fn fw info bi pc s1 s2 sl)
          emitTermSlot? fn fw.alloc offsets fw.blkOffs pc s1 s2 sl bi info heap teardown layout) := by
  cases sl <;> rfl

def offsetsX64 (heap : Bool) (ir : SinterModule) (w : X64ModWitness) : Array Nat :=
  let entries := (w.funcs.toList.map (·.entryOff)).toArray
  if heap then X64.heapTargets ir entries else entries

-- An explicit argument keeps table construction outside the specialized fold worker.
@[noinline] def stepX64Cached (offsets : Array Nat) (fetch : Nat → SinterFunc → ReplayData)
    (heap : Bool) (ir : SinterModule) (w : X64ModWitness) : NativeLayout → Nat → Option NativeLayout :=
  fun l fi => withReplay ir fetch fi fun fn data => do
    let fw ← w.funcs[fi]?
    let a := fw.alloc
    let table := data.table
    let calls := data.calls
    let order := Opt.CodeLayout.placement fn data.flow data.points
      (Opt.CodeLayout.slowCalls ir (Opt.CodeLayout.deps data.slices))
    let live := indexCallLive fn.numRegs.toNat data.points.calls
    let info := if heap then
        branchInfoWith fn (X64.incoming fn a).isEmpty
          (data.slices.getD #[]) (some (false,a))
      else if fn.blocks.size == 1 then ({} : BranchInfo) else
      branchInfoWith fn (heap && (X64.incoming fn a).isEmpty) (data.slices.getD #[])
    let (info,live) := info.splitCalls heap fn (data.slices.getD #[]) a [4,5,6,7,8,9] live
    let info := placedInfo fn order info
    let frame := X64.replayFrame fn a heap table calls
    guard (fw.shortFlags.size == fn.blocks.size)
    let prologue := if heap then X64.heapEntry fn.arity ++
        (if info.delayed.isSome then Encoding.nil else frame.1.1)
      else frame.1.1
    (if heap then layoutPrivate else @layoutFunc) fn {
      order, plan := a, entry := fw.entryOff, offsets := fw.blkOffs, alignment := 1
      prologue
      body := X64.bodyWithFrame heap (some ir) live fn a offsets info frame.1.1
      term := fun bi off sl => do
        let (s1, s2) ← fw.shortFlags[bi]?
        replayTermX64 fn fw info offsets bi off s1 s2 sl heap frame.1.2 frame.2
      physical := fun
        | .physGpr p => .gpr (X64.physGprOf p)
        | .physSimd p => .simd (X64.physSimdOf p)
        | .spill s => .stackSlot (Int32.ofInt (X64.spillDisp s))
        | .spill128 s => .stackSlot (Int32.ofInt (X64.spill128Disp a.numSpills s))
        | .erased => .constVal 0 } l data.slices

@[inline] def stepX64With (heap : Bool) (ir : SinterModule) (w : X64ModWitness) :=
  stepX64Cached (offsetsX64 heap ir w) (fun _ => replayData) heap ir w

@[inline] def layoutX64Step (ir : SinterModule) (w : X64ModWitness) :=
  stepX64With false ir w

def layoutX64 (ir : SinterModule) (w : X64ModWitness) : Option NativeLayout :=
  (List.range ir.funcs.size).foldlM (layoutX64Step ir w) {}

@[inline] def layoutHeapX64Step (p : Perceus.HeapProgram) (w : X64ModWitness) :=
  stepX64With true p.ir w

def layoutHeapX64 (p : Perceus.HeapProgram) (w : X64ModWitness) : Option NativeLayout :=
  (List.range p.ir.funcs.size).foldlM (layoutHeapX64Step p w) {}

end Sinter.Cert

namespace Sinter.Backend.X64
open Sinter.Ir Sinter.Backend Sinter.Cert

def plans (m : SinterModule) : Array AllocPlan :=
  (m.funcs.toList.map (fun f => linearScanAlloc f 10 12)).toArray

/-- Use the same branch order and frame sizes in ordinary and bootstrap emission. -/
def sizingWith (m : SinterModule) (fn : SinterFunc) (p : AllocPlan) (d : DecodedFunc) : Sizing :=
  let order := Opt.CodeLayout.placement fn d.flow d.points
    (Opt.CodeLayout.slowCalls m (Opt.CodeLayout.deps (some d.flow.bodies)))
  let info := placedInfo fn order (branchInfoWith fn false d.flow.bodies)
  let frame := replayFrame fn p false d.usesTable d.hasCalls
  { order, setup := frame.1.1.length
    body := bodyWithFrame false none d.callLiveByTok fn p #[] info frame.1.1
    term := fun bi offsets pc sl => do
      match sl with
      | .br .. | .brCond .. => return branch fn p info bi offsets pc sl 0 none order.rank
      | _ =>
        let bytes ← emitTermSlot? fn p #[] #[] pc false false sl bi info false
          frame.1.2 frame.2 (some 0)
        return (bytes,false,false) }

def sizing := sizingWith {funcs := #[], entryFunc := 0}

def witnesses (m : SinterModule) (ps : Array AllocPlan) (rows : Array AddressRow) :
    Array X64FuncWitness :=
  ((List.range m.funcs.size).map fun i =>
    let r := rows[i]!
    (⟨ps[i]!,r.entry,r.offsets,r.widths⟩ : X64FuncWitness)).toArray

def emitOrdinary (m : SinterModule) : Option (ByteArray × X64ModWitness) := do
  let ps := plans m
  let rows ← measure m ps (sizingWith m) 2147483647
  let fs := witnesses m ps rows
  let l ← layoutX64 m ⟨fs,#[]⟩
  return (l.text, ⟨fs,l.obsRev.reverse.toArray⟩)

/-- The executable support test includes representability of every displacement. -/
def supportedModule (m : SinterModule) := (emitOrdinary m).isSome

def emitSupported (m : SinterModule) (_wf : checkModuleWf m = true)
    (supported : supportedModule m = true) :=
  (emitOrdinary m).get supported

def emitModuleX64OfWf (m : SinterModule) (_wf : checkModuleWf m = true) :=
  emitOrdinary m

def emitModuleX64 (m : SinterModule) : Option (ByteArray × X64ModWitness) :=
  if h : checkModuleWfFast m then emitModuleX64OfWf m ((congrFun checkModuleWf_eq_fast m).trans h) else none

theorem emitSupported_eq (m : SinterModule) (wf : checkModuleWf m = true)
    (supported : supportedModule m = true) :
    emitModuleX64 m = some (emitSupported m wf supported) := by
  simp only [emitModuleX64, emitModuleX64OfWf, ← checkModuleWf_eq_fast, wf, ↓reduceDIte, emitSupported]
  exact (Option.some_get supported).symm

def emitHeapX64 (p : Perceus.HeapProgram) : Option (ByteArray × X64ModWitness) :=
  if checkModuleWfFast p.ir then emitWith true p.ir else none

/-- No stack traffic for register arguments. RSI feeds two destinations,
    including a swap with R8, and RDI is read before installation of R15. -/
theorem call_register_shuffle :
    let plan : AllocPlan :=
      { numPhysUsed := 8, numSpills := 1, liveAtObs := [],
        locs := #[.physGpr 4, .physGpr 5, .physGpr 6, .physGpr 7, .spill 0] }
    (emitCallRegs plan [2, 0, 1, 0, 4]).view = (
      encMov64rr rdx rsi ++ encMov64rr rcx rdi ++ encMov64rr rax r8 ++
      encMov64rr r8 rsi ++ encMov64rr rsi rax ++ encLoad64Disp r9 rbp (-48) ++ encMov64rr rdi r15).view ∧
    (List.range 11).map (fun n => (callerSaves { plan with numPhysUsed := n.toUInt8 }).length) =
      [0, 0, 0, 0, 0, 2, 2, 4, 4, 6, 6] := by decide +kernel

/-- When call-crossing values fit in callee-saved GPRs (`0..3`) and leaf values use
    caller-saved GPRs (`4..9`), per-call-site volatile saves shrink to `0` PUSH/POPs. -/
theorem call_crossing_zero_caller_saves_x64 :
    let plan := linearScanAlloc sampleCallAndMovFunc 10
    callerSavesForCall (callLiveTable sampleCallAndMovFunc) plan 6 = [] := by decide +kernel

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

end Sinter.Backend.X64
