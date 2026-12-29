/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CheckNative
import Sinter.Object.Elf64Host
import Sinter.Object.MachO64Host

/-!
# Step 1 Self-Hosted Kernels in `SinterSSA` (`Sinter.Bootstrap.SbpfBootstrap`)

Implements the two Step 1 Gate workloads directly in `SinterSSA` (compiled by `Sinter.Backend.X64` and
`Sinter.Backend.Arm64` into standalone zero-C `libsinter_sbpf.so` and `libsinter_sbpf.dylib`, and
certified in-kernel by `checkNativeModuleX64` / `checkNativeModuleArm64` + `con-ron --verified` +
`nanoda_bin` with `0` axioms):

1. **`mach_sbpf_verify_lower` (Proc 0)**:
   Fused table-driven sBPF bytecode verifier + 16-byte slot lowerer matching `QuickFront` (`mark`
   leader/operand/jump/LDDW/call validation and `lower` 16-byte slot emission with `r10`
   stack-frame folding) over explicit power-of-two masked arenas (`Arena 0` = sBPF text,
   `Arena 1` = 256-B class table + 1024-B lowering table, `Arena 2` = leader bitset,
   `Arena 3` = output 16-B lowered slots).
2. **`mach_flat_emit_x64` (Proc 1)**:
   `SinterSSA`'s own flat x86-64 machine-code emitter kernel expressed in `SinterSSA`! Reads 16-byte
   `SinterSlot` `(w0, w1)` records from `Arena 0`, maps virtual registers via `Arena 1`, emits
   compact Intel SDM REX + opcode + ModRM + immediate bytes into `Arena 2`, and returns the emitted
   code byte count.
-/

set_option autoImplicit false

namespace Sinter.Bootstrap

open Sinter.Ir Sinter.Backend Sinter.Cert
open Sinter.Object.Elf64Host Sinter.Object.MachO64Host

/-! ## 1. Authoritative sBPF Version Opcode Tables (Standalone 1,280-Byte `Arena 1` Image) -/

/-- sBPF version flags bit-layout passed in scalar `verFlags` (`a1`):
    - bit 0 (`1`): `staticSyscalls` (v3)
    - bit 1 (`2`): `manualStackFrameBump` (v1..v3: dynamic stack frames)
    - bit 2 (`4`): `callxUsesDst` (v3)
    - bit 3 (`8`): `callxUsesSrc` (v2)
    - bit 4 (`16`): `disableLddw` (v2..v3)
    - bits 16..31: `stackFrameSize` (e.g. `4096` when not `manualStackFrameBump`). -/
inductive SbpfVer where
  | v0 | v1 | v2 | v3
  deriving DecidableEq, Repr

namespace SbpfVer

def staticSyscalls : SbpfVer → Bool | .v3 => true | _ => false
def manualStackFrameBump : SbpfVer → Bool | .v0 => false | _ => true
def callxUsesDst : SbpfVer → Bool | .v3 => true | _ => false
def callxUsesSrc : SbpfVer → Bool | .v2 => true | _ => false
def disableLddw : SbpfVer → Bool | .v2 | .v3 => true | _ => false
def moveMemClasses : SbpfVer → Bool | .v2 | .v3 => true | _ => false
def enablePqr : SbpfVer → Bool | .v2 | .v3 => true | _ => false
def swapSubImm : SbpfVer → Bool | .v2 | .v3 => true | _ => false

def toVerFlags (v : SbpfVer) (stackFrameSize : Nat := 4096) : UInt64 :=
  (if v.staticSyscalls then (1 : UInt64) else 0) |||
  (if v.manualStackFrameBump then (2 : UInt64) else 0) |||
  (if v.callxUsesDst then (4 : UInt64) else 0) |||
  (if v.callxUsesSrc then (8 : UInt64) else 0) |||
  (if v.disableLddw then (16 : UInt64) else 0) |||
  (((if v.manualStackFrameBump then 0 else min stackFrameSize 32768).toUInt64) <<< 16)

/-- 12 opcode verification classes (`0 = invalid, 1 = call, 2 = callx, 3 = divisor, 4 = endian,
    5 = plain, 6 = store, 7 = jump, 8 = wide, 9 = shift32, 10 = shift64, 11 = exit`). -/
def verifyClassOf (v : SbpfVer) (opc : UInt8) : UInt8 :=
  let mv := v.moveMemClasses
  let pqr := v.enablePqr
  match opc with
  | 0x07 | 0x17 | 0x47 | 0x57 | 0xa7 | 0xb7 => 5 -- alu64Imm plain
  | 0x67 | 0x77 | 0xc7 => 10                     -- shift64
  | 0x27 => if mv then 6 else 5                  -- mul64Imm / stbImm
  | 0x37 | 0x97 => if mv then 6 else 3           -- div/mod64Imm or sth/stdwImm
  | 0x87 => if mv then 6 else 5                  -- neg64 / stwImm
  | 0xf7 => if v.disableLddw then 5 else 0       -- hor64Imm
  | 0x04 | 0x14 | 0x24 | 0x44 | 0x54 | 0x84 | 0xa4 | 0xb4 => 5 -- alu32Imm plain
  | 0x34 | 0x94 => if pqr then 0 else 3          -- div/mod32Imm (moved to PQR in v2+)
  | 0x64 | 0x74 | 0xc4 => 9                      -- shift32
  | 0x0f | 0x1f | 0x4f | 0x5f | 0x6f | 0x7f | 0xaf | 0xbf | 0xcf => 5 -- alu64Reg
  | 0x2f => if mv then 6 else 5
  | 0x3f | 0x9f => if mv then 6 else 5
  | 0x8f => if mv then 6 else 0
  | 0x0c | 0x1c | 0x2c | 0x4c | 0x5c | 0x6c | 0x7c | 0xac | 0xbc | 0xcc => 5
  | 0x3c | 0x9c => if mv then 5 else (if pqr then 0 else 5)
  | 0x8c => if mv then 5 else 0
  | 0x71 | 0x69 | 0x61 | 0x79 => if mv then 0 else 5 -- legacy ldx
  | 0x73 | 0x6b | 0x63 | 0x7b => if mv then 0 else 6 -- legacy stx
  | 0x72 | 0x6a | 0x62 | 0x7a => if mv then 0 else 6 -- legacy stImm
  | 0x05 => 7                                    -- ja
  | 0x95 => if v == .v3 then 0 else 11           -- legacy exit (`0x9d` in v3!)
  | 0x9d => if v == .v3 then 11 else 0           -- v3 return/exit
  | 0x15 | 0x25 | 0x35 | 0x45 | 0x55 | 0x65 | 0x75 | 0xa5 | 0xb5 | 0xc5 | 0xd5 => 7
  | 0x1d | 0x2d | 0x3d | 0x4d | 0x5d | 0x6d | 0x7d | 0xad | 0xbd | 0xcd | 0xdd => 7
  | 0x16 | 0x26 | 0xa6 => 7
  | 0x36 => if pqr then 5 else 7
  | 0x46 | 0x56 | 0x66 | 0x76 => if pqr then 3 else 7
  | 0x86 | 0x96 => if pqr then 5 else 0
  | 0xb6 => if pqr then 5 else 7
  | 0xc6 | 0xd6 => if pqr then 3 else 7
  | 0xe6 | 0xf6 => if pqr then 3 else 0
  | 0x1e | 0x2e | 0xae => 7
  | 0x3e | 0x4e | 0x5e | 0x6e | 0x7e | 0xbe | 0xce | 0xde => if pqr then 5 else 7
  | 0x8e | 0x9e | 0xee | 0xfe => if pqr then 5 else 0
  | 0x85 => 1                                    -- call
  | 0x8d => 2                                    -- callx
  | 0x18 => if v.disableLddw then 0 else 8       -- lddw
  | 0xd4 => if v.disableLddw then 0 else 4       -- le endian
  | 0xdc => 4                                    -- be endian
  | _ => 0

/-- 4-byte lowering table entry `[lkind:8, width:8, tag:8, sub:8]` matching `QuickFront.entryOf`. -/
def lowerEntryOf (v : SbpfVer) (opc : UInt8) : UInt32 :=
  let mv := v.moveMemClasses
  let pqr := v.enablePqr
  let pack (lk w tag sub : UInt8) : UInt32 :=
    lk.toUInt32 ||| (w.toUInt32 <<< 8) ||| (tag.toUInt32 <<< 16) ||| (sub.toUInt32 <<< 24)
  let aluI (tag sub : UInt8) (lk : UInt8 := 4) := pack lk (1 <<< (sub &&& 3)) tag sub
  let aluR (tag sub : UInt8) (lk : UInt8 := 3) := pack lk (1 <<< (sub &&& 3)) tag sub
  let ldx (sub : UInt8) := pack 0 (1 <<< (sub &&& 3)) 7 sub
  let stx (sub : UInt8) := pack 1 (1 <<< (sub &&& 3)) 8 sub
  let sti (sub : UInt8) := pack 2 (1 <<< (sub &&& 3)) 9 sub
  let jI (tag sub : UInt8) := pack 6 (1 <<< (sub &&& 3)) tag sub
  let jR (tag sub : UInt8) := pack 5 (1 <<< (sub &&& 3)) tag sub
  match opc with
  | 0x07 => aluI 1 0 9
  | 0x17 => aluI 1 1 (if v.swapSubImm then 4 else 10)
  | 0x47 => aluI 1 4 | 0x57 => aluI 1 5 | 0x67 => aluI 1 6 11 | 0x77 => aluI 1 7 12
  | 0xa7 => aluI 1 10 | 0xb7 => aluI 1 11 | 0xc7 => aluI 1 12
  | 0xf7 => if v.disableLddw then aluI 1 17 else 0
  | 0x27 => if mv then sti 0 else aluI 1 2
  | 0x37 => if mv then sti 1 else aluI 1 3
  | 0x87 => if mv then sti 2 else pack 3 1 1 8
  | 0x97 => if mv then sti 3 else aluI 1 9
  | 0x04 => aluI 3 0 | 0x14 => aluI 3 1 | 0x24 => aluI 3 2 | 0x34 => aluI 3 3
  | 0x44 => aluI 3 4 | 0x54 => aluI 3 5 | 0x64 => aluI 3 6 | 0x74 => aluI 3 7
  | 0x84 => pack 3 1 3 8 | 0x94 => aluI 3 9 | 0xa4 => aluI 3 10 | 0xb4 => aluI 3 11 | 0xc4 => aluI 3 12
  | 0x0f => aluR 2 0 | 0x1f => aluR 2 1 | 0x4f => aluR 2 4 | 0x5f => aluR 2 5
  | 0x6f => aluR 2 6 | 0x7f => aluR 2 7 | 0xaf => aluR 2 10 | 0xbf => aluR 2 11 8 | 0xcf => aluR 2 12
  | 0x2f => if mv then stx 0 else aluR 2 2 | 0x3f => if mv then stx 1 else aluR 2 3
  | 0x8f => stx 2 | 0x9f => if mv then stx 3 else aluR 2 9
  | 0x0c => aluR 4 0 | 0x1c => aluR 4 1 | 0x4c => aluR 4 4 | 0x5c => aluR 4 5
  | 0x6c => aluR 4 6 | 0x7c => aluR 4 7 | 0xac => aluR 4 10 | 0xbc => aluR 4 11 | 0xcc => aluR 4 12
  | 0x2c => if mv then ldx 0 else aluR 4 2 | 0x3c => if mv then ldx 1 else aluR 4 3
  | 0x8c => ldx 2 | 0x9c => if mv then ldx 3 else aluR 4 9
  | 0x71 => ldx 0 | 0x69 => ldx 1 | 0x61 => ldx 2 | 0x79 => ldx 3
  | 0x73 => stx 0 | 0x6b => stx 1 | 0x63 => stx 2 | 0x7b => stx 3
  | 0x72 => sti 0 | 0x6a => sti 1 | 0x62 => sti 2 | 0x7a => sti 3
  | 0x05 => pack 7 1 10 0 | 0x95 => pack 7 1 18 0 | 0x9d => pack 7 1 18 0
  | 0x15 => jI 11 0 | 0x25 => jI 11 1 | 0x35 => jI 11 2 | 0x45 => jI 11 3 | 0x55 => jI 11 4
  | 0x65 => jI 11 5 | 0x75 => jI 11 6 | 0xa5 => jI 11 7 | 0xb5 => jI 11 8 | 0xc5 => jI 11 9 | 0xd5 => jI 11 10
  | 0x1d => jR 12 0 | 0x2d => jR 12 1 | 0x3d => jR 12 2 | 0x4d => jR 12 3 | 0x5d => jR 12 4
  | 0x6d => jR 12 5 | 0x7d => jR 12 6 | 0xad => jR 12 7 | 0xbd => jR 12 8 | 0xcd => jR 12 9 | 0xdd => jR 12 10
  | 0x16 => jI 13 0 | 0x26 => jI 13 1
  | 0x36 => if pqr then aluI 1 15 else jI 13 2
  | 0x46 => if pqr then aluI 3 3 else jI 13 3
  | 0x56 => if pqr then aluI 1 3 else jI 13 4
  | 0x66 => if pqr then aluI 3 9 else jI 13 5
  | 0x76 => if pqr then aluI 1 9 else jI 13 6
  | 0x86 => aluI 3 2 | 0x96 => aluI 1 2 | 0xa6 => jI 13 7
  | 0xb6 => if pqr then aluI 1 16 else jI 13 8
  | 0xc6 => if pqr then aluI 3 13 else jI 13 9
  | 0xd6 => if pqr then aluI 1 13 else jI 13 10
  | 0xe6 => aluI 3 14 | 0xf6 => aluI 1 14
  | 0x1e => jR 14 0 | 0x2e => jR 14 1
  | 0x3e => if pqr then aluR 2 15 else jR 14 2
  | 0x4e => if pqr then aluR 4 3 else jR 14 3
  | 0x5e => if pqr then aluR 2 3 else jR 14 4
  | 0x6e => if pqr then aluR 4 9 else jR 14 5
  | 0x7e => if pqr then aluR 2 9 else jR 14 6
  | 0x8e => aluR 4 2 | 0x9e => aluR 2 2 | 0xae => jR 14 7
  | 0xbe => if pqr then aluR 2 16 else jR 14 8
  | 0xce => if pqr then aluR 4 13 else jR 14 9
  | 0xde => if pqr then aluR 2 13 else jR 14 10
  | 0xee => aluR 4 14 | 0xfe => aluR 2 14
  | 0x85 => pack 13 1 0 0
  | 0x18 => pack 14 1 6 0
  | 0x8d => pack 15 1 17 0
  | 0xd4 => pack 16 1 5 0
  | 0xdc => pack 16 1 5 3
  | _ => 0

/-- Build the 2,064-byte (`mask = 2047`) `Arena 1` table image for version `v`:
    - `[0..256)`: `verifyClassOf v opc`
    - `[256..1280)`: fused 4-byte `[lkind:8, (fastPlainBit | verifyClass):8, tag:8, sub:8]` entry! -/
def buildArena1Bytes (v : SbpfVer) : ByteArray :=
  let cls := (List.range 256).map fun i => verifyClassOf v i.toUInt8
  let low := (List.range 256).foldl (init := ([] : List UInt8)) fun acc i =>
    let vcls := verifyClassOf v i.toUInt8
    let rawLow := lowerEntryOf v i.toUInt8
    let lk := (rawLow &&& 0xFF).toUInt8
    let fastBit : UInt8 := if vcls == 5 && lk >= 3 then 0x80 else 0
    let fused : UInt32 := (rawLow &&& (0xFFFF00FF : UInt32)) ||| ((vcls ||| fastBit).toUInt32 <<< 8)
    acc ++ Sinter.Object.Elf64Host.u32Bytes fused
  let pad := List.replicate (2064 - (256 + 1024)) (0 : UInt8)
  ByteArray.mk { toList := cls ++ low ++ pad }

end SbpfVer

/-! ## 2. Declarative `SinterSSA` Builder Monad (SSA Register + Linear Token Auto-Threading!) -/

/-- Pure compile-time builder so complex multi-block `SinterSSA` procedures (`mach_sbpf_verify_lower`
    and `mach_flat_emit_x64`) assemble cleanly with zero manual `VReg` numbering typos, and are
    still checked by `checkModuleWf` in the kernel! -/
structure FnBuilder where
  regTypes : Array ValTy := #[]
  blocks   : Array SinterBlock := #[]
  slots    : Array SinterSlot := #[]
  args     : Array VReg := #[]
  curStart : Nat := 0
  curParO  : UInt16 := 0
  curParC  : UInt8 := 0
  curTokP  : VReg := 0
  liveTok  : VReg := 0

abbrev BuildM := StateM FnBuilder

namespace BuildM

def freshReg (ty : ValTy) : BuildM VReg := do
  let s ← get
  let r := s.regTypes.size.toUInt16
  set { s with regTypes := s.regTypes.push ty }
  return r

def pushArgs (rs : List VReg) : BuildM (UInt16 × UInt8) := do
  let s ← get
  let off := s.args.size.toUInt16
  let args' := rs.foldl Array.push s.args
  set { s with args := args' }
  return (off, rs.length.toUInt8)

def beginBlock (paramTys : List ValTy) : BuildM (UInt16 × List VReg) := do
  let params ← paramTys.mapM freshReg
  let tokP ← freshReg .tok
  let (pOff, pCnt) ← pushArgs params
  let s ← get
  let blkId := s.blocks.size.toUInt16
  set { s with
    curStart := s.slots.size
    curParO  := pOff
    curParC  := pCnt
    curTokP  := tokP
    liveTok  := tokP }
  return (blkId, params)

def emit (sl : SinterSlot) : BuildM Unit := do
  let s ← get
  set { s with slots := s.slots.push sl }

def finishBlock (term : SinterSlot) : BuildM Unit := do
  emit term
  let s ← get
  let blk : SinterBlock := {
    startOp   := s.curStart.toUInt32
    endOp     := s.slots.size.toUInt32
    paramsOff := s.curParO
    paramsCnt := s.curParC
    tokParam  := s.curTokP }
  set { s with blocks := s.blocks.push blk }

def constI64 (v : UInt64) : BuildM VReg := do
  let d ← freshReg .i64
  emit (.const64 .i64 d v)
  return d

def alu (op : AluOp) (a b : VReg) : BuildM VReg := do
  let d ← freshReg .i64
  emit (.alu op d a b)
  return d

def aluI (op : AluOp) (a : VReg) (imm : UInt32) : BuildM VReg := do
  let d ← freshReg .i64
  emit (.aluImm op d a imm)
  return d

def cmp (cc : CmpCond) (a b : VReg) (is32 : Bool := false) : BuildM VReg := do
  let d ← freshReg .i64
  emit (.cmp cc is32 d a b)
  return d

def sel (c vt vf : VReg) : BuildM VReg := do
  let d ← freshReg .i64
  emit (.select .i64 d c vt vf)
  return d

def load (w : MemWidth) (zext : Bool) (vid : UInt16) (idx : VReg) (disp : UInt32 := 0) : BuildM VReg := do
  let d ← freshReg .i64
  let tok := (← get).liveTok
  emit (.sliceLoad w zext d vid idx tok disp)
  return d

def store (w : MemWidth) (vid : UInt16) (idx valReg : VReg) (disp : UInt32 := 0) : BuildM Unit := do
  let tokIn := (← get).liveTok
  let tokOut ← freshReg .tok
  emit (.sliceStore w tokOut vid idx valReg tokIn disp)
  modify fun s => { s with liveTok := tokOut }

def obs (id : UInt32) : BuildM Unit := do
  let tok := (← get).liveTok
  emit (.observePt id tok)

def endBr (tgt : UInt16) (actuals : List VReg) : BuildM Unit := do
  let (aOff, aCnt) ← pushArgs actuals
  let tok := (← get).liveTok
  finishBlock (.br tgt aOff aCnt tok)

def endBrCond (cond : VReg) (tb : UInt16) (tArgs : List VReg) (fb : UInt16) (fArgs : List VReg) : BuildM Unit := do
  let (tOff, tCnt) ← pushArgs tArgs
  let (fOff, fCnt) ← pushArgs fArgs
  let tok := (← get).liveTok
  finishBlock (.brCond cond tb tOff tCnt fb fOff fCnt tok)

def endRet (valReg : VReg) : BuildM Unit := do
  let tok := (← get).liveTok
  finishBlock (.ret .i64 valReg tok)

def buildFunc (name : String) (arity : UInt8) (act : BuildM Unit) : SinterFunc :=
  let (_, st) := act.run {}
  SinterFunc.ofSlots name arity .i64 st.regTypes st.blocks st.slots st.args

end BuildM

/-! ## 3. Procedure 0: Fused sBPF Verifier + 16-B Slot Lowerer in `SinterSSA` -/

open BuildM in
private def jumpFallthrough (raw target pcPlus1 : VReg) : BuildM VReg := do
  -- JA has just one successor. A conditional backedge to entry still splits the block.
  let isCond ← cmp .ne (← aluI .and64 raw 0xFF) (← constI64 0x05)
  sel isCond pcPlus1 target

open BuildM in
private def markLeaders (nSlots entryPc target fallthrough : VReg) : BuildM Unit := do
  -- Entry was marked in block 0, so it doubles as a no-op for absent leaders.
  -- SHL64 masks the shift count to the low six bits.
  let mark (idx : VReg) : BuildM Unit := do
    let atPc ← sel (← cmp .ult idx nSlots) idx entryPc
    let byteOff ← aluI .shl64 (← aluI .lshr64 atPc 6) 3
    let bit ← alu .shl64 (← constI64 1) atPc
    store .w64 2 byteOff (← alu .or64 (← load .w64 true 2 byteOff) bit)
  mark target
  mark fallthrough

set_option maxRecDepth 65536 in
open BuildM in
/-- `mach_sbpf_verify_lower(nSlots, verFlags, entryPc)`:
    - Verifies every sBPF instruction in `Arena 0` against the
      256-entry class table in `Arena 1`, checks register bounds (`< 10` or legal `r10` store/bump),
      jump targets (`< nSlots` and not inside an `LDDW` second slot!), `LDDW` zero-opcode pairs,
      shift bounds (`< 32` / `< 64`), non-zero immediate divisors, endian widths (`16/32/64`),
      and `call`/`callx` rules, setting leader bits in `Arena 2` and accumulating `fl`!
    - In the same walk, reads `QuickFront.table` from `Arena 1[256 + opc*4]`,
      folds `r10` frame accesses, lowers `LDDW` 64-bit immediates and all ALU/mem/branch/call slots
      into `16 B` `(lo, hi)` records in `Arena 3[pc * 16]`, returning `(nSlots << 8) | fl` (or
      `0xFFFFFFFFFFFFFFFF` on verification refusal)! -/
def machSbpfVerifyLowerFunc : SinterFunc :=
  buildFunc "mach_sbpf_verify_lower" 3 do
    let bEntry   : UInt16 := 0
    let bHdr     : UInt16 := 1
    let bFastAlu : UInt16 := 2
    let bClass   : UInt16 := 3
    let bMem     : UInt16 := 4
    let bFrame   : UInt16 := 5
    let bFold    : UInt16 := 6
    let bJmp     : UInt16 := 7
    let bJmpDo   : UInt16 := 8
    let bImm     : UInt16 := 9
    let bOther   : UInt16 := 10
    let bCall    : UInt16 := 11
    let bWide    : UInt16 := 12
    let bWideDo  : UInt16 := 13
    let bMisc    : UInt16 := 14
    let bNext    : UInt16 := 15
    let bAccept  : UInt16 := 16
    let bReject  : UInt16 := 17
    let _ := bEntry

    -- Block 0: Entry (`nSlots`, `verFlags`, `entryPc`) — keep ONLY `nSlots, verFlags, entryPc` live across loop!
    let (_, entryParams) ← beginBlock [.i64, .i64, .i64]
    let nSlots   := entryParams[0]!
    let verFlags := entryParams[1]!
    let entryPc  := entryParams[2]!
    let eZero    ← constI64 0
    let eOne     ← constI64 1
    let okEntryLt ← cmp .ult entryPc nSlots
    let entryOpc  ← load .w8 true 0 (← aluI .shl64 entryPc 3)
    let okEntryOp ← cmp .ne entryOpc eZero
    let okEntry   ← alu .and64 okEntryLt okEntryOp
    let leadW0    ← load .w64 true 2 eZero
    store .w64 2 eZero (← aluI .or64 leadW0 1)
    let epByteOff ← aluI .shl64 (← aluI .lshr64 entryPc 6) 3
    let epMask    ← alu .shl64 eOne (← aluI .and64 entryPc 63)
    store .w64 2 epByteOff (← alu .or64 (← load .w64 true 2 epByteOff) epMask)
    endBrCond okEntry bHdr [eZero, eZero] bReject []

    -- Block 1: Fused 1-Walk Loop Header (`pc`, `fl`) + `ObservePt #1`
    let (_, w1Params) ← beginBlock [.i64, .i64]
    let pc := w1Params[0]!
    let fl := w1Params[1]!
    obs 1
    let more1 ← cmp .ult pc nSlots
    endBrCond more1 bFastAlu [] bAccept []

    -- Block 2: Pack the output before computing predicates to keep their
    -- lifetimes disjoint. AND32 clears the immediate above the offset field.
    let _ ← beginBlock []
    let raw     ← load .w64 true 0 (← aluI .shl64 pc 3)
    let ent     ← load .w32 true 1 (← aluI .shl64 (← aluI .and64 raw 0xFF) 2) 256
    let dSh     ← aluI .shl64 (← aluI .and64 raw 0x0F00) 8
    let sSh     ← aluI .shl64 (← aluI .and64 raw 0xF000) 12
    let lo1     ← alu .or64 (← alu .or64 dSh sSh) (← aluI .lshr64 ent 16)
    let oSh     ← aluI .shl64 (← aluI .and32 raw 0xFFFF0000) 16
    let loFast  ← alu .or64 lo1 oSh
    let outOff  ← aluI .shl64 pc 4
    store .w64 3 outOff loFast
    store .w64 3 outOff (← aluI .lshr64 raw 32) 8
    -- Both differences are small. Their common sign bit tests src <= 10 and dst < 10.
    let regs    ← aluI .and64 (← aluI .lshr64 raw 8) 0xFF
    let dst     ← aluI .and64 regs 0xF
    let bounds  ← alu .and64 (← aluI .sub64 regs 0xB0) (← aluI .sub64 dst 10)
    let baseOk  ← aluI .lshr64 bounds 63
    let fastOk  ← alu .and64 baseOk (← aluI .lshr64 ent 15)
    let pcPlus1 ← aluI .add64 pc 1
    endBrCond fastOk bHdr [pcPlus1, fl] bClass []

    -- Block 3: The fused class byte is 5 for loads, 6 for stores and 0x85
    -- for non-memory plain operations (including a possible r10 bump).
    let _ ← beginBlock []
    let cls     ← aluI .and64 (← aluI .lshr64 ent 8) 0xFF
    -- SUB32 zero-extends underflow, so the sign of the final 64-bit
    -- difference is set exactly for the two classes starting at 5.
    let inPair (k : VReg) (first : UInt32) : BuildM VReg := do
      let rel ← aluI .sub32 k first
      aluI .lshr64 (← aluI .sub64 rel 2) 63
    let isMem   ← inPair cls 5
    endBrCond isMem bMem [raw, ent] bJmp [raw, cls, baseOk]

    -- Block 4: Loads (lk = 0) and stores (lk = 1 or 2) have different
    -- destination limits. Only stores may use r10 as their destination.
    let (_, memP) ← beginBlock [.i64, .i64]
    let mRaw := memP[0]!; let mEnt := memP[1]!
    let mClass  ← aluI .and64 (← aluI .lshr64 mEnt 8) 0xFF
    let mRegs   ← aluI .and64 (← aluI .lshr64 mRaw 8) 0xFF
    let mDst    ← aluI .and64 mRegs 0xF
    let mSrc    ← aluI .lshr64 mRegs 4
    let isLoad  ← aluI .and64 mClass 1
    let baseReg ← sel isLoad mSrc mDst
    let srcDiff ← aluI .sub64 mSrc 11
    let dstDiff ← alu .sub64 mDst (← aluI .add64 mClass 5) -- 10 for loads, 11 for stores
    let memOk   ← aluI .lshr64 (← alu .and64 srcDiff dstDiff) 63
    endBrCond memOk bFrame [] bReject []

    -- Blocks 5-6: Patch only a frame-relative access with a nonzero frame size.
    let _ ← beginBlock []
    let isB10   ← cmp .eq baseReg (← constI64 10)
    let frame   ← aluI .lshr32 verFlags 16
    let doFold  ← sel isB10 frame (← constI64 0)
    let mPc1    ← aluI .add64 pc 1
    endBrCond doFold bFold [] bHdr [mPc1, fl]

    let _ ← beginBlock []
    let head    ← aluI .lshr64 mEnt 16
    store .w16 3 (← aluI .shl64 pc 4) (← aluI .add64 head 14)
    endBr bHdr [mPc1, fl]

    -- Blocks 7-8: Only jumps load the target opcode and mark a jump leader.
    let (_, jP) ← beginBlock [.i64, .i64, .i64]
    let isJump ← cmp .eq jP[1]! (← constI64 7)
    endBrCond isJump bJmpDo [jP[0]!, jP[2]!] bImm jP

    let (_, jDo) ← beginBlock [.i64, .i64]
    let jRaw := jDo[0]!; let jBaseOk := jDo[1]!
    let jPc1      ← aluI .add64 pc 1
    let rawSh16   ← aluI .lshr64 jRaw 16
    let offSext   ← alu .sext16 rawSh16 rawSh16
    let jmpDest   ← alu .add64 jPc1 offSext
    let jmpInBnd  ← cmp .ult jmpDest nSlots
    let jmpTgtOpc ← load .w8 true 0 (← aluI .shl64 jmpDest 3)
    let jmpNotMid ← cmp .ne jmpTgtOpc (← constI64 0)
    let jmpAllOk  ← alu .and64 (← alu .and64 jBaseOk jmpInBnd) jmpNotMid
    let ftIdx     ← jumpFallthrough jRaw jmpDest jPc1
    endBr bNext [jmpAllOk, jmpDest, ftIdx, jPc1, fl]

    -- Block 9: For shift classes 9 and 10 the exclusive bounds are 32
    -- and 64. Both operands of the subtraction fit comfortably in 64 bits.
    let (_, shiftP) ← beginBlock [.i64, .i64, .i64]
    let shiftRaw := shiftP[0]!; let shiftKind := shiftP[1]!; let shiftRegs := shiftP[2]!
    let isShift ← inPair shiftKind 9
    let bound   ← aluI .shl64 (← aluI .sub64 shiftKind 8) 5
    let shiftOk ← cmp .ult (← aluI .lshr64 shiftRaw 32) bound
    let okShift ← alu .and64 (← alu .and64 isShift shiftOk) shiftRegs
    endBrCond okShift bHdr [← aluI .add64 pc 1, fl] bOther shiftP

    -- Block 10: Immediate divisors and aligned manual frame bumps.
    let (_, sP) ← beginBlock [.i64, .i64, .i64]
    let sRaw := sP[0]!; let sKind := sP[1]!; let sBaseOk := sP[2]!
    let sImm32  ← aluI .lshr64 sRaw 32
    let isK3    ← aluI .lshr64 (← aluI .sub64 (← aluI .xor64 sKind 3) 1) 63
    let okDiv   ← alu .and64 isK3 (← cmp .ne sImm32 (← constI64 0))
    let okBase  ← alu .and64 sBaseOk okDiv
    let isBump  ← cmp .eq (← aluI .and64 sRaw 0xFFF) (← constI64 0xA07)
    let regsOk  ← cmp .ult (← aluI .and64 sRaw 0xFFFF) (← constI64 0xB000)
    let hasMan  ← cmp .ne (← aluI .and64 verFlags 2) (← constI64 0)
    let algn64  ← cmp .eq (← aluI .and64 sImm32 63) (← constI64 0)
    let okBump  ← alu .and64 (← alu .and64 regsOk isBump) (← alu .and64 hasMan algn64)
    let sPc1    ← aluI .add64 pc 1
    endBrCond (← alu .or64 okBase okBump) bHdr [sPc1, fl] bCall [sRaw, sKind, sPc1, sBaseOk]

    -- Block 11: Check `kind == 1 (call)`
    let (_, cParams) ← beginBlock [.i64, .i64, .i64, .i64]
    let cRaw := cParams[0]!; let cKind := cParams[1]!; let cPc1 := cParams[2]!; let baseOkC := cParams[3]!
    let cZero   ← constI64 0
    let cOne    ← constI64 1
    let cSrc    ← aluI .and64 (← aluI .lshr64 cRaw 12) 0xF
    let cImm32  ← aluI .lshr64 cRaw 32
    let isCall  ← cmp .eq cKind cOne
    let srcEq1  ← cmp .eq cSrc cOne
    let immSext ← alu .sext32 cImm32 cImm32
    let callDst ← alu .add64 cPc1 immSext
    let cInBnd  ← cmp .ult callDst nSlots
    let cTgtOpc ← load .w8 true 0 (← aluI .shl64 callDst 3)
    let cNotMid ← cmp .ne cTgtOpc cZero
    let isStat  ← cmp .ne (← aluI .and64 verFlags 1) cZero
    let intOk   ← alu .or64 (← alu .and64 cInBnd cNotMid) (← alu .and64 isStat (← cmp .uge callDst nSlots))
    let callFl1 ← aluI .or64 fl 1
    let callFl2 ← aluI .or64 fl 2
    let srcEq0  ← cmp .eq cSrc cZero
    let newCallFl ← sel srcEq1 callFl1 (← sel srcEq0 callFl2 (← sel isStat callFl1 callFl2))
    let callOk  ← alu .and64 baseOkC (← sel srcEq1 intOk cOne)
    let markTgt ← sel (← alu .and64 srcEq1 cInBnd) callDst cPc1
    endBrCond isCall bNext [callOk, markTgt, cPc1, cPc1, newCallFl] bWide [cRaw, cKind, cPc1, baseOkC]

    -- Block 12: Test `kind == 8 (LDDW wide)` BEFORE writing wide slot!
    let (_, wParams) ← beginBlock [.i64, .i64, .i64, .i64]
    let wRaw := wParams[0]!; let wKind := wParams[1]!; let wPc1 := wParams[2]!; let baseOkW := wParams[3]!
    let isWide  ← aluI .lshr64 (← aluI .sub64 (← aluI .xor64 wKind 8) 1) 63
    endBrCond isWide bWideDo [wRaw, wPc1, baseOkW] bMisc [wRaw, wKind, wPc1, baseOkW]

    -- Block 13: Execute `LDDW` verification & overwrite `Arena 3[pc << 4]` with 64-bit wide immediate!
    let (_, wdP) ← beginBlock [.i64, .i64, .i64]
    let wdRaw := wdP[0]!; let wdPc1 := wdP[1]!; let wdBaseOk := wdP[2]!
    let pcPlus2 ← aluI .add64 wdPc1 1
    let hasNext ← cmp .ult wdPc1 nSlots
    let nxtWord ← load .w64 true 0 (← aluI .shl64 wdPc1 3)
    let nxtZero ← cmp .eq (← aluI .and64 nxtWord 0xFF) (← constI64 0)
    let wideOk  ← alu .and64 (← alu .and64 wdBaseOk hasNext) nxtZero
    let wDstSh  ← aluI .and64 (← aluI .shl64 wdRaw 8) 0x000F0000
    let wHiTop  ← alu .and64 nxtWord (← constI64 0xFFFFFFFF00000000)
    let wOutOff ← aluI .shl64 pc 4
    store .w64 3 wOutOff (← aluI .or64 wDstSh 6) 0
    store .w64 3 wOutOff (← alu .or64 (← aluI .lshr64 wdRaw 32) wHiTop) 8
    endBr bNext [wideOk, entryPc, entryPc, pcPlus2, fl]

    -- Block 14: Remaining classes (`2=callx, 4=endian, 11=exit`)
    let (_, mParams) ← beginBlock [.i64, .i64, .i64, .i64]
    let mRaw := mParams[0]!; let mKind := mParams[1]!; let mPc1 := mParams[2]!; let baseOkM := mParams[3]!
    let mZero   ← constI64 0
    let mOne    ← constI64 1
    let mTen    ← constI64 10
    let c32     ← constI64 32
    let c64     ← constI64 64
    let mSrc    ← aluI .and64 (← aluI .lshr64 mRaw 12) 0xF
    let mImm32  ← aluI .lshr64 mRaw 32
    let isCallx ← aluI .lshr64 (← aluI .sub64 (← aluI .xor64 mKind 2) 1) 63
    let cxDst   ← cmp .ne (← aluI .and64 verFlags 4) mZero
    let cxSrc   ← cmp .ne (← aluI .and64 verFlags 8) mZero
    let cxRegOk ← sel cxDst mOne (← sel cxSrc (← cmp .ult mSrc mTen) (← cmp .ult mImm32 mTen))
    let isEnd   ← aluI .lshr64 (← aluI .sub64 (← aluI .xor64 mKind 4) 1) 63
    let end16   ← aluI .lshr64 (← aluI .sub64 (← aluI .xor64 mImm32 16) 1) 63
    let endOk   ← alu .or64 end16 (← alu .or64 (← cmp .eq mImm32 c32) (← cmp .eq mImm32 c64))
    let isExit  ← aluI .lshr64 (← aluI .sub64 (← aluI .xor64 mKind 11) 1) 63
    let miscMatch ← alu .or64 (← alu .and64 isCallx cxRegOk) (← alu .or64 (← alu .and64 isEnd endOk) isExit)
    let miscOk  ← alu .and64 baseOkM miscMatch
    let flCx    ← aluI .or64 fl 5
    let miscFl  ← sel isCallx flCx fl
    let leadNext ← sel (← alu .or64 isCallx isExit) mPc1 entryPc
    endBr bNext [miscOk, leadNext, leadNext, mPc1, miscFl]

    -- Block 15: Bound each leader independently of the scan cursor and the other leader.
    let (_, nParams) ← beginBlock [.i64, .i64, .i64, .i64, .i64]
    let okFlag := nParams[0]!; let tgt1 := nParams[1]!; let ftIdx := nParams[2]!
    let nextPc := nParams[3]!; let nextFl := nParams[4]!
    markLeaders nSlots entryPc tgt1 ftIdx
    endBrCond okFlag bHdr [nextPc, nextFl] bReject []

    -- Block 16: Accept — return `(nSlots << 8) | fl`
    let _ ← beginBlock []
    let nSh8 ← aluI .shl64 nSlots 8
    let res  ← alu .or64 nSh8 fl
    endRet res

    -- Block 17: Reject — return `0xFFFFFFFFFFFFFFFF`
    let _ ← beginBlock []
    let errCode ← constI64 0xFFFFFFFFFFFFFFFF
    endRet errCode

open BuildM in
/-- Execute the two leader operations from blocks 8 and 15 with entry and target at zero. -/
private def backedgeLeaders (raw : UInt64) : Option UInt64 :=
  let fn := buildFunc "backedge" 0 do
    let _ ← beginBlock []
    let entry ← constI64 0
    let next ← constI64 1
    let ft ← jumpFallthrough (← constI64 raw) entry next
    markLeaders (← constI64 2) entry entry ft
    endRet (← load .w64 true 2 entry)
  let view : ArenaView := { basePtr := 0, maskPow2Minus1 := 7, byteLen := 8,
                            bytes := ByteArray.mk (#[1] ++ Array.replicate 23 0) }
  match evalModule 40 { funcs := #[fn], entryFunc := 0 } [] #[view, view, view] with
  | some (.returned word _ _) => some word
  | _ => none

set_option maxRecDepth 16384 in
/-- Probe 4. `jeq r1, 0, -1` splits off the exit at slot 1. `ja -1` has no fallthrough. -/
theorem tooth_entry_backedge_marks_fallthrough :
    backedgeLeaders 0xffff0115 = some 0b0011 ∧ backedgeLeaders 0xffff0005 = some 0b0001 :=
  ⟨rfl, rfl⟩

#trjitt_verify_axioms tooth_entry_backedge_marks_fallthrough

/-! ## 4. Procedure 1: `SinterSSA`'s Own Flat x86-64 Machine-Code Emitter Kernel in `SinterSSA` -/

open BuildM in
/-- `mach_flat_emit_x64(nOps)`:
    Self-hosted flat x86-64 machine-code emitter kernel written in `SinterSSA`:
    - `Arena 0`: input `16 B`-per-op `SinterSSA` `opsSlab` (`nOps * 16` bytes)
    - `Arena 1`: register allocation byte table (`Arena1.u8[vreg]` = physical x86-64 `PReg` `0..15`)
    - `Arena 2`: output x86-64 machine-code buffer
    Walks `i = 0 .. nOps - 1` (with `ObservePt #3`), decodes `(w0, w1)` (`const64`, `mov`, `alu`
    `add64`/`sub64`/`and64`/`or64`/`xor64`, `aluImm`, `ret`), emits exact Intel SDM REX.W + opcode
    + ModRM + immediate bytes into `Arena 2`, and returns the emitted native code byte count! -/
def machFlatEmitX64Func : SinterFunc :=
  buildFunc "mach_flat_emit_x64" 1 do
    let bHdr  : UInt16 := 1
    let bBody : UInt16 := 2
    let bCst  : UInt16 := 3
    let bAlu  : UInt16 := 4
    let bRet  : UInt16 := 5
    let bDone : UInt16 := 6

    -- Block 0: Entry (`nOps`) — emit SysV mini-prologue `mov rax, rsi` (`48 89 F0`, 3 B: `a0` in `rsi` -> `r0`=`rax`)
    let (_, eParams) ← beginBlock [.i64]
    let nOps  := eParams[0]!
    let cZero ← constI64 0
    endBr bHdr [cZero, cZero]

    -- Block 1: Emitter Loop Header (`opIdx`, `cursor`)
    let (_, hParams) ← beginBlock [.i64, .i64]
    let opIdx  := hParams[0]!
    let cursor := hParams[1]!
    obs 3
    let more ← cmp .ult opIdx nOps
    endBrCond more bBody [] bDone []

    -- Block 2: Decode 16-byte `(w0, w1)` slot from `Arena 0` & map `dst, s1, s2` via `Arena 1`
    let _ ← beginBlock []
    let slOff ← aluI .shl64 opIdx 4
    let w0    ← load .w64 true 0 slOff 0
    let w1    ← load .w64 true 0 slOff 8
    let tag   ← aluI .and64 w0 0xFF
    let sub   ← aluI .and64 (← aluI .lshr64 w0 8) 0xFF
    let aReg  ← aluI .and64 (← aluI .lshr64 w0 16) 0xFFFF
    let bReg  ← aluI .and64 (← aluI .lshr64 w0 32) 0xFFFF
    let cReg  ← aluI .and64 (← aluI .lshr64 w0 48) 0xFFFF
    let pA    ← load .w8 true 1 aReg
    let pB    ← load .w8 true 1 bReg
    let pC    ← load .w8 true 1 cReg
    let nextI ← aluI .add64 opIdx 1
    let cOne  ← constI64 1
    let isCst ← cmp .eq tag cOne
    endBrCond isCst bCst [pA, w1, nextI] bAlu [tag, sub, pA, pB, pC, nextI]

    -- Block 3: Emit `const64`: `REX.W (0x48 | (pA >> 3))`, `0xB8 + (pA & 7)`, `imm64` (`10 B`)
    let (_, cstP) ← beginBlock [.i64, .i64, .i64]
    let cpA := cstP[0]!; let cImm := cstP[1]!; let cNxt := cstP[2]!
    let rexB ← aluI .or64 (← aluI .lshr64 cpA 3) 0x48
    let opcB ← aluI .add64 (← aluI .and64 cpA 7) 0xB8
    store .w8  2 cursor rexB 0
    store .w8  2 cursor opcB 1
    store .w64 2 cursor cImm 2
    let cur10 ← aluI .add64 cursor 10
    endBr bHdr [cNxt, cur10]

    -- Block 4: Emit `mov (tag=2)` or `alu64 (tag=3: add=0, sub=1, and=2, or=3, xor=4)` (`6 B`: `mov dst, s1; op dst, s2`)
    let (_, aluP) ← beginBlock [.i64, .i64, .i64, .i64, .i64, .i64]
    let aTag := aluP[0]!; let aSub := aluP[1]!
    let apD := aluP[2]!; let apS1 := aluP[3]!; let apS2 := aluP[4]!; let aNxt := aluP[5]!
    let c23 ← constI64 23
    let isRet ← cmp .eq aTag c23
    -- Emit `REX.W 89 modrm(3, s1, dst)` (3 B) + if `tag == 3`, `REX.W opc modrm(3, s2, dst)` (3 B)
    let dHi  ← aluI .lshr64 apD 3
    let s1Hi ← aluI .shl64 (← aluI .lshr64 apS1 3) 2
    let rex1 ← aluI .or64 (← alu .or64 dHi s1Hi) 0x48
    let mrm1 ← aluI .or64 (← alu .or64 (← aluI .shl64 (← aluI .and64 apS1 7) 3) (← aluI .and64 apD 7)) 0xC0
    store .w8 2 cursor rex1 0
    store .w8 2 cursor (← constI64 0x89) 1
    store .w8 2 cursor mrm1 2
    -- Map `aSub` (0=add->0x01, 1=sub->0x29, 2=and->0x21, 3=or->0x09, 4=xor->0x31)
    let cZero2 ← constI64 0; let cOne2 ← constI64 1; let cTwo2 ← constI64 2; let cThr2 ← constI64 3
    let xOpc ← sel (← cmp .eq aSub cZero2) (← constI64 0x01)
              (← sel (← cmp .eq aSub cOne2) (← constI64 0x29)
              (← sel (← cmp .eq aSub cTwo2) (← constI64 0x21)
              (← sel (← cmp .eq aSub cThr2) (← constI64 0x09) (← constI64 0x31))))
    let s2Hi ← aluI .shl64 (← aluI .lshr64 apS2 3) 2
    let rex2 ← aluI .or64 (← alu .or64 dHi s2Hi) 0x48
    let mrm2 ← aluI .or64 (← alu .or64 (← aluI .shl64 (← aluI .and64 apS2 7) 3) (← aluI .and64 apD 7)) 0xC0
    let cThreeTag ← constI64 3
    let isAluTag  ← cmp .eq aTag cThreeTag
    store .w8 2 cursor rex2 3
    store .w8 2 cursor xOpc 4
    store .w8 2 cursor mrm2 5
    let stepBytes ← sel isAluTag (← constI64 6) cThr2
    let curAfterAlu ← alu .add64 cursor stepBytes
    endBrCond isRet bRet [apD, aNxt] bHdr [aNxt, curAfterAlu]

    -- Block 5: Emit `ret (tag=23)`: `mov rax, pVal; ret` (`48 89 x8 C3` = `4 B`)
    let (_, retP) ← beginBlock [.i64, .i64]
    let rpV := retP[0]!; let rNxt := retP[1]!
    let rvHi ← aluI .shl64 (← aluI .lshr64 rpV 3) 2
    let rexR ← aluI .or64 rvHi 0x48
    let mrmR ← aluI .or64 (← aluI .shl64 (← aluI .and64 rpV 7) 3) 0xC0
    store .w8 2 cursor rexR 0
    store .w8 2 cursor (← constI64 0x89) 1
    store .w8 2 cursor mrmR 2
    store .w8 2 cursor (← constI64 0xC3) 3
    let curR ← aluI .add64 cursor 4
    endBr bHdr [rNxt, curR]

    -- Block 6: Return total emitted native byte count `cursor`
    let _ ← beginBlock []
    endRet cursor

/-- The complete Step 1 self-hosted `SinterModule` containing both `mach_sbpf_verify_lower`
    and `mach_flat_emit_x64`. -/
def machStep1Module : SinterModule :=
  { funcs := #[machSbpfVerifyLowerFunc, machFlatEmitX64Func], entryFunc := 0 }

/-! ## 5. Standalone Shared-Object Builders (`libsinter_sbpf.so` & `libsinter_sbpf.dylib`) -/

def step1ElfExports (off0 off1 totalSize : Nat) : List ElfExport :=
  [{ name := "mach_sbpf_verify_lower", codeOff := off0, size := off1 - off0 },
   { name := "mach_flat_emit_x64",     codeOff := off1, size := totalSize - off1 }]

def step1MachOExports (off0 off1 : Nat) : List MachOExport :=
  [{ name := "mach_sbpf_verify_lower", codeOff := off0 },
   { name := "mach_flat_emit_x64",     codeOff := off1 }]

def buildStep1LinuxSo : Option (ByteArray × ByteArray × X64.X64ModWitness) :=
  match X64.emitModuleX64 machStep1Module with
  | none => none
  | some (code, wit) =>
    let off0 := wit.funcs[0]!.entryOff
    let off1 := wit.funcs[1]!.entryOff
    let so := writeHostElf64So (step1ElfExports off0 off1 code.size) code
    some (so, code, wit)

def buildStep1MacosDylib : Option (ByteArray × ByteArray × Arm64.Arm64ModWitness) :=
  match Arm64.emitModuleArm64 machStep1Module with
  | none => none
  | some (code, wit) =>
    let off0 := wit.funcs[0]!.entryOff
    let off1 := wit.funcs[1]!.entryOff
    let dylib := writeHostMachO64Dylib "@rpath/libsinter_sbpf.dylib"
      (step1MachOExports off0 off1) code
    some (dylib, code, wit)

end Sinter.Bootstrap
