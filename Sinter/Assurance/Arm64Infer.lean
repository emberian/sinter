/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64Placed
import Sinter.Assurance.Arm64Layout

/-! Recover a scalar certificate from a production module, including its
selected entry, register assignment, physical block order and actual words.
The generator is untrusted. The checker independently verifies instruction
fields, live SSA substitutions and both successors of every branch. -/

set_option autoImplicit false
namespace Sinter.Assurance.Native.ArmLoader
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Cfg Sinter.Cert.Cfg.A
open ZellicX86 (Reg)

private def reg (n : Nat) : Option Reg :=
  if h : n < 16 then some ⟨n,h⟩ else none

private def operand (r : BitVec 5) := reg r.toNat

private def binary (d a b : BitVec 5) (sf : BitVec 1) (wide narrow : Bin) : Option Ins := do
  return .set (← operand d) (.bin (if sf == 1 then wide else narrow) (← operand a) (← operand b))

/-- Recover operands from the model's decoder. The subsequent indexed
check compares the entire instruction, including unused fields. -/
private def dataOp (i : ArmInst) : Option Ins := do
  match i with
  | .LDST (.Reg_unsigned_imm a) => return .incoming (← operand a.Rt) a.imm12
  | .DPI (.Move_wide_imm a) =>
    let d ← operand a.Rd
    if a.opc == 3 then return .movk d a.hw a.imm16
    return .set d (.li a.imm16)
  | .DPI (.Add_sub_imm a) =>
    return .set (← operand a.Rd) (.imm (a.op == 1) (← operand a.Rn) a.imm12)
  | .DPR (.Logical_shifted_reg a) =>
    if a.Rn == 31 then return .set (← operand a.Rd) (.mov (← operand a.Rm))
    let op := binary a.Rd a.Rn a.Rm a.sf
    match a.opc.toNat with
    | 0 => op .and .and32
    | 1 => op .or .or32
    | 2 => op .xor .xor32
    | _ => none
  | .DPR (.Add_sub_shifted_reg a) =>
    let op := binary a.Rd a.Rn a.Rm a.sf
    if a.op == 1 then op .sub .sub32 else op .add .add32
  | .DPR (.Data_processing_three_source a) =>
    binary a.Rd a.Rn a.Rm a.sf .mul .mul32
  | .DPR (.Data_processing_two_source a) =>
    let op := binary a.Rd a.Rn a.Rm a.sf
    match a.opcode.toNat with
    | 8 => op .shl .shl32
    | 9 => op .lshr .lshr32
    | 10 => op .ashr .ashr32
    | _ => none
  | _ => none

/-- A slot is a straight-line window except for the terminator. The
conditional template can jump over a parallel copy and an unconditional
branch. Follow a forward internal target, stopping at an external target
or a backedge. RET is checked separately by the graph exit rule. -/
private def arc (code : ByteArray) (off size : Nat) (nonzero : Bool) : Option (List Ins) := do
  guard (off % 4 == 0 && size % 4 == 0 && off + size ≤ code.size)
  let mut ops := []
  let mut pc := off
  for _ in [:size/4] do
    if pc ≥ off + size then break
    let i ← decode_raw_inst (Slab.baReadU32LE code pc).toBitVec
    match i with
    | .BR (.Uncond_branch_imm a) =>
      ops := Ins.go a.imm26 :: ops
      break
    | .BR (.Compare_branch a) =>
      let nz := a.op == 1
      let taken := nz == nonzero
      ops := .branchZero (← operand a.Rt) nz taken a.imm19 :: ops
      if taken then
        if a.imm19.toInt ≤ 0 then break
        pc := pc + 4*a.imm19.toNat
      else pc := pc+4
    | _ =>
      ops := (← dataOp i) :: ops
      pc := pc+4
  return ops.reverse

private def homes (p : AllocPlan) (live : RegSet) : Option (List (Reg × VReg)) := do
  let mut out := []
  for v in live do
    match p.locOf v with
    | .physGpr r => out := ((← reg (Arm64.physGprOf r).toNat),v) :: out
    | .erased => continue
    | _ => return ← none
  return out

/-- Only the selected function is traversed. The backend supplies window
lengths for optimized operations and for shuffled edges. Labels, including
coincident labels for empty slots, remain in module coordinates. -/
def infer (m : SinterModule) (code : ByteArray) (w : Arm64.Arm64ModWitness) :
    Option (Graph Ins) := do
  let fn ← m.funcs[m.entryFunc.toNat]?
  let fw ← w.funcs[m.entryFunc.toNat]?
  let first ← fw.blkOffs[0]?
  guard (fw.entryOff ≤ first)
  let prologue ← arc code fw.entryOff (first - fw.entryOff) false
  let slices ← fn.blockSlices
  let blocks := Liveness.flows fn slices
  let ins ← Liveness.inputs blocks
  let info := Sinter.Assurance.Layout.info m fn
  let setup := Arm64.frameSetup fn fw.alloc false
  let teardown := Arm64.emitFrameTeardown fn fw.alloc false
  let body := Arm64.bodyWithFrame false none #[] fn fw.alloc #[] info setup
  let term := fun off sl bi =>
    Arm64.emitTermSlot? fn fw.alloc #[] fw.blkOffs off sl bi info false teardown
  let mut nodes := []
  for (block,bi) in blocks.zipIdx do
    let b ← fn.blocks[bi]?
    let mut off ← fw.blkOffs[bi]?
    for ((sl,live),j) in (block.slots.zip (liveSets fn block ins)).zipIdx do
      let size ← match sl with
        | .ret .. => do
          let term ← term off sl bi
          guard (4 ≤ term.length)
          pure (term.length - 4)
        | .br .. | .brCond .. => do
          pure (← term off sl bi).length
        | .observePt .. => pure 0
        | .alu .. | .mov .. | .aluImm .. | .const64 .. => do pure (← body off sl).length
        | _ => none
      let no ← arc code off size false
      let yes ← if (test sl).isSome then arc code off size true else pure no
      let pos := Point.mk bi.toUInt16 (b.startOp+j.toUInt32)
      nodes := Node.mk pos (BitVec.ofNat 64 off) (← homes fw.alloc live) no yes :: nodes
      off := off + size
  return {prologue,nodes := nodes.reverse}

def validate (m : SinterModule) (code : ByteArray) (w : Arm64.Arm64ModWitness) : Bool :=
  (infer m code w).any fun g => accepts w.funcs[m.entryFunc.toNat]!.entryOff code g m

theorem validate_graph {m code w} (ok : validate m code w = true) :
    ∃ g, accepts w.funcs[m.entryFunc.toNat]!.entryOff code g m = true := by
  unfold validate at ok
  cases h : infer m code w with
  | none => rw [h] at ok; contradiction
  | some g => rw [h] at ok; exact ⟨g,ok⟩

theorem validate_sound {m code w origin img args vs reserve k o}
    (em : Arm64.emitModuleArm64 m = some (code,w))
    (ok : validate m code w = true)
    (map : AMapping code w.funcs[m.entryFunc.toNat]!.entryOff origin img)
    (iso : LogicalRelation.Isolated vs)
    (place : ∃ table sp, Placement.arm64 origin img code args vs reserve table sp)
    (ev : evalModule k m args vs = some o) :
    ∃ s : ArmState,
      Placement.arm64 origin img code args vs reserve (read_gpr 64 0 s) (read_gpr 64 31 s) ∧
      AExecutionFrom origin img code w.funcs[m.entryFunc.toNat]!.entryOff args vs o s := by
  obtain ⟨_,graph⟩ := validate_graph ok
  exact simulate em graph map iso place ev

end Sinter.Assurance.Native.ArmLoader
