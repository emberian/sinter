/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.MegaGhidra.SbpfDecode
import Trjitt.SbpfSem
import Trjitt.Backend.BitVecBridges

/-! Reverse the strict v3 decoder. Each open instruction binds its two
inputs before writing the destination. The guest interpretation retains
the VM's fault addresses, CU, frames and region permissions. The scalar
arena interpretation uses zero-based byte indices, as in Sinter.Ir.Sem. -/
set_option autoImplicit false
namespace Sinter.MegaGhidra.Sbpf
open Trjitt.Sbpf Sinter.Core Sinter.Ir
open Trjitt.Backend.BitVecBridges

def Arg.read (s : VmState) : Arg → UInt64
  | .reg r => s.getReg r
  | .lit v => v

private def width : Trjitt.Sbpf.MemWidth → Ir.MemWidth
  | .b1 => .w8 | .b2 => .w16 | .b4 => .w32 | .b8 => .w64

private def guestWidth : Ir.MemWidth → Trjitt.Sbpf.MemWidth
  | .w8 => .b1 | .w16 => .b2 | .w32 => .b4 | _ => .b8

private theorem width_ok (w : Trjitt.Sbpf.MemWidth) : guestWidth (width w) = w := by
  cases w <;> rfl

private def alu (op : Trjitt.Sbpf.AluOp) (d : Reg) (b : Arg) : Option Fragment :=
  match op with
  | .add => some (arithmetic .add d b)
  | .sub => some (arithmetic .sub d b)
  | .mul => some (arithmetic .mul d b)
  | .div => some (arithmetic .div d b)
  | .or => some (arithmetic .or d b)
  | .and => some (arithmetic .and d b)
  | .lsh => some (arithmetic .lsh d b)
  | .rsh => some (arithmetic .rsh d b)
  | .neg => some (arithmetic .neg d b)
  | .mod => some (arithmetic .mod d b)
  | .xor => some (arithmetic .xor d b)
  | .mov => some (arithmetic .mov d b)
  | .arsh => some (arithmetic .arsh d b)
  | _ => none

private def testOf : JmpCond → Condition
  | .eq => .eq
  | .gt => .gt
  | .ge => .ge
  | .set => .set
  | .ne => .ne
  | .sgt => .sgt
  | .sge => .sge
  | .lt => .lt
  | .le => .le
  | .slt => .slt
  | .sle => .sle

def liftOne (pc : Nat) : Insn → Option Fragment
  | .alu64Imm op d i => alu op d (.lit (sext32To64 i))
  | .alu64Reg op d r => alu op d (.reg r)
  | .lddw d v => some {op := some (scalar d.toUInt16 (.lit .i64 v)), slots := 2}
  | .ldx w d r off => some {op := some (.effect
        (.sliceLoad (width w) true d.toUInt16 0 r.toUInt16 0 0)), disp := off}
  | .stx w d r off => some (store (width w) d off (.reg r))
  | .stImm w d off i => some (store (width w) d off (.lit (sext32To64 i)))
  | .ja off => some {flow := .jump (jumpTargetPc pc off)}
  | .jcc64Imm c d off i => some (branch pc (testOf c) d off (.lit (sext32To64 i)))
  | .jcc64Reg c d r off => some (branch pc (testOf c) d off (.reg r))
  | .exit => some {flow := .exit}
  | _ => none

def decode (bytes : ByteArray) : Except String VerifiedProgram :=
  (verifyProgram .v3 bytes).mapError (fun e => s!"sBPF verification failed {reprStr e}")

def fragments (p : VerifiedProgram) : Array (Option Fragment) :=
  p.insns.mapIdx fun pc insn => insn.bind (liftOne pc)

def liftProgram (p : VerifiedProgram) : Except String Graph := do
  unless p.version == .v3 && p.entryPc == 0 do throw "expected sBPF v3 entry at slot 0"
  let fs := fragments p
  let mut rows := #[]
  for pc in [:p.insns.size] do
    if let some i := p.insns[pc]! then
      let some f := fs[pc]! | throw s!"unsupported sBPF slot {pc} ({reprStr i})"
      rows := rows.push (← f.row pc)
  link .sbpf rows

def lift (bytes : ByteArray) : Except String Graph := decode bytes >>= liftProgram

/-! Guest semantics of open regions. The same scalar opcodes, conditional
edges and memory widths used by the linker determine the transition. -/
private def evalOpen (a b : UInt64) (e : Expr) : Option UInt64 :=
  let get := fun (x : VReg) => if x == 31 then a else b
  match e with
  | .lit _ v => some v
  | .mov _ x => some (get x)
  | .bin op x y => evalAlu op (get x) (get y)
  | .cmp c w x y => some (evalCmp c w (get x) (get y))
  | _ => none

private def leave (s : VmState) : Trjitt.Sbpf.StepOutcome :=
  if s.frames.size > 0 then
    let t := s.frames.back!
    let u := s.setReg 6 t.savedR6 |>.setReg 7 t.savedR7 |>.setReg 8 t.savedR8
      |>.setReg 9 t.savedR9 |>.setReg 10 t.savedR10
    .cont {u with frames := s.frames.pop, pc := t.returnPc}
  else .halt .ok s

private def fault (s : VmState) (cfg : AgaveConfig) (w : Trjitt.Sbpf.MemWidth)
    (addr : UInt64) (kind : UInt8) : Trjitt.Sbpf.StepOutcome :=
  .halt .accessViolation {s with faultVaddr := addr, faultLen := w.bytes.toUInt32, faultKind := if s.mem.stack.isStackGapFault cfg addr w.bytes then FAULT_STACK_GAP_AV else kind}

def guestStep (cfg : AgaveConfig) (f : Fragment) (s : VmState) : Trjitt.Sbpf.StepOutcome :=
  if s.cu ≤ 0 then .halt .outOfCompute s else
  let t := {s with cu := s.cu - 1}
  let next := t.pc + f.slots
  let addr := fun (r : VReg) => t.getReg r.toUInt8 + Int64.toUInt64 (Int64.ofInt f.disp.toInt)
  match f.op, f.flow with
  | none, .exit => leave t
  | none, .jump j => .cont {t with pc := j}
  | some (.step (.set a)), flow =>
    match evalOpen (f.a.read t) (f.b.read t) a.expr with
    | none => .halt .divByZeroOrOverflow {t with faultKind := FAULT_DIV_BY_ZERO}
    | some v => match flow with
      | .test _ y n => .cont {t with pc := if v != 0 then y else n}
      | _ => .cont {t.setReg a.dst.toUInt8 v with pc := next}
  | some (.effect (.sliceLoad w _ d _ r _ _)), _ =>
    match t.mem.loadWithCfg cfg (guestWidth w) (addr r) with
    | none => fault t cfg (guestWidth w) (addr r) FAULT_LOAD_AV
    | some v => .cont {t.setReg d.toUInt8 v with pc := next}
  | some (.effect (.sliceStore w _ _ r _ _ _)), _ =>
    match t.mem.storeWithCfg cfg (guestWidth w) (addr r) (f.b.read t) with
    | none => fault t cfg (guestWidth w) (addr r) FAULT_STORE_AV
    | some m => .cont {t with mem := m, pc := next}
  | _, _ => .halt .invalidCallTarget t

private theorem pred_ok (c : JmpCond) (x y : UInt64) :
    evalOpen x y (condition (testOf c)) = some (if evalJcc64 c x y then 1 else 0) ∨
    (c = .set ∧ evalOpen x y (condition (testOf c)) = some (x &&& y)) := by
  cases c <;> first | exact .inl rfl | exact .inr ⟨rfl,rfl⟩ | skip
  all_goals left; simp [condition,testOf,evalOpen,evalCmp, BitVec.slt, BitVec.sle] <;> rfl

private theorem take_ok (c : JmpCond) (x y : UInt64) (u v : Nat) (s : VmState)
    (bad : Trjitt.Sbpf.StepOutcome) :
    (match evalOpen x y (condition (testOf c)) with
     | none => bad
     | some r => Trjitt.Sbpf.StepOutcome.cont {s with pc := if r != 0 then u else v}) =
      .cont {s with pc := if evalJcc64 c x y then u else v} := by
  rcases pred_ok c x y with h | ⟨rfl,h⟩
  · rw [h]; cases evalJcc64 c x y <;> rfl
  · rw [h]; rfl

private theorem sar (x y : UInt64) :
    evalAlu .ashr64 x y = some (arsh64 x y) := by
  unfold evalAlu
  apply congrArg some
  apply UInt64.eq_of_toBitVec_eq
  rw [arsh64_toBitVec, ← uint64_and63_eq_cl_mod64]

set_option maxHeartbeats 1500000 in
theorem liftOne_step (p : VerifiedProgram) (sys : SyscallHandler) (s : VmState)
    (i : Insn) (f : Fragment) (ver : p.version = .v3) (bound : s.pc < p.numSlots)
    (fetch : p.insns[s.pc]! = some i) (hit : liftOne s.pc i = some f) :
    guestStep p.cfg f s = stepInsn p sys s := by
  unfold stepInsn guestStep
  rw [ite_eq_right (Nat.not_le_of_gt bound), fetch, ver]
  split
  · rfl
  cases i <;> simp only [liftOne] at hit <;> try contradiction
  case alu64Imm op d k | alu64Reg op d k =>
    cases op <;> simp [alu,arithmetic] at hit <;> subst f <;>
      simp only [scalar,evalOpen,Arg.read,UInt8.toUInt8_toUInt16,sar] <;> rfl
  case jcc64Imm c d off k | jcc64Reg c d k off =>
    cases hit
    simp only [branch,scalar,Arg.read]
    apply take_ok c _ _ _ _ {s with cu := s.cu - 1}
  all_goals cases hit
  all_goals first | rfl | simp only [store,width_ok,scalar,evalOpen,Arg.read,UInt8.toUInt8_toUInt16] <;> rfl

/-- Execute the same table as the linker. An unsupported or absent
instruction gives no certificate. Exhaustion remains a VM outcome. -/
def execute (cfg : AgaveConfig) (limit : Nat) (table : Array (Option Fragment)) :
    Nat → VmState → Option Trjitt.Sbpf.StepOutcome
  | 0, s => some (.halt .outOfCompute s)
  | k+1, s =>
    if s.pc < limit then
      match table[s.pc]?.join with
      | none => none
      | some f =>
        match guestStep cfg f s with
        | .cont t => execute cfg limit table k t
        | .halt c t => some (.halt c t)
    else none

theorem execute_sound (p : VerifiedProgram) (sys : SyscallHandler) (fuel : Nat)
    (s : VmState) (out : Trjitt.Sbpf.StepOutcome) (ver : p.version = .v3)
    (ok : execute p.cfg p.numSlots (fragments p) fuel s = some out) :
    runFuel p sys fuel s = out := by
  induction fuel generalizing s with
  | zero => exact Option.some.inj ok
  | succ k ih =>
    rw [execute] at ok
    split at ok
    · rename_i bound
      simp only [fragments,Array.getElem?_mapIdx] at ok
      cases fetch : p.insns[s.pc]? with
      | none => rw [fetch] at ok; contradiction
      | some v =>
        rw [fetch] at ok
        obtain ⟨inside,eq⟩ := Array.getElem?_eq_some_iff.mp fetch
        cases v with
        | none => contradiction
        | some i =>
          change (match liftOne s.pc i with
            | none => none
            | some f => match guestStep p.cfg f s with
              | .cont t => execute p.cfg p.numSlots (fragments p) k t
              | .halt c t => some (.halt c t)) = some out at ok
          cases h : liftOne s.pc i with
          | none => rw [h] at ok; contradiction
          | some f =>
            have hi : p.insns[s.pc]! = some i := by rw [getElem!_pos p.insns s.pc inside,eq]
            rw [h] at ok
            rw [runFuel,← liftOne_step p sys s i f ver bound hi h]
            cases e : guestStep p.cfg f s with
            | cont t => apply ih; simpa only [e] using ok
            | halt c t => simpa only [e,Option.some.injEq] using ok
    · contradiction

end Sinter.MegaGhidra.Sbpf
