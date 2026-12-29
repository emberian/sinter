/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CheckNative
import ZellicX86.Spec.MemoryEval
import ZellicX86.Spec.Linux.Exec
import Trjitt.Tactics.ZellicX86Sim
import Trjitt.Tactics.LnsymSim

/-! # Machine execution of a scalar SinterSSA procedure

The code images below come from the module emitters. Execution starts at the
ABI entry point, including the argument saves, and ends *after* the return.
The x86 stream carries the position of the next oracle answer across steps.
-/

set_option autoImplicit false
namespace Sinter.Cert
open Sinter.Ir Sinter.Backend ZellicX86

-- Defer conversion of instruction traces to the kernel. The term is Eq.refl.
local elab "machine_rfl" : tactic => Lean.Elab.Tactic.liftMetaTactic fun g => g.withContext do
  let some (_, _, rhs) := (← Lean.instantiateMVars (← g.getType)).consumeMData.eq?
    | throwError "expected an equality"
  g.assign (← Lean.Meta.mkEqRefl rhs)
  return []

private def nextX64 (prof : Profile) (o : Oracle) (s : State) (t : Nat) :
    Option (State × Nat) :=
  match (instruction prof s).runStream o t with
  | (.running next none, t') => some (next, t')
  | _ => none

def runX64Steps (prof : Profile) (o : Oracle) : Nat → State → Nat → Option (State × Nat)
  | 0, s, t => some (s, t)
  | n + 1, s, t => (runX64Steps prof o n s t).bind fun (s', t') => nextX64 prof o s' t'

def runArm64Steps : Nat → ArmState → ArmState
  | 0, s => s
  | n + 1, s => stepi (runArm64Steps n s)

theorem runX64Steps_add (prof : Profile) (o : Oracle) (a b : Nat) (s : State) (t : Nat) :
    runX64Steps prof o (a + b) s t =
      (runX64Steps prof o a s t).bind fun (s', t') => runX64Steps prof o b s' t' := by
  induction b with
  | zero => cases runX64Steps prof o a s t <;> simp [runX64Steps]
  | succ b ih =>
    rw [Nat.add_succ, runX64Steps, ih]
    cases runX64Steps prof o a s t <;> rfl

theorem runArm64Steps_add (a b : Nat) (s : ArmState) :
    runArm64Steps (a + b) s = runArm64Steps b (runArm64Steps a s) := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.add_succ, runArm64Steps, ih, runArm64Steps]

#trjitt_verify_axioms runX64Steps_add
#trjitt_verify_axioms runArm64Steps_add

-- mapM fails if any live register is absent, erased, spilled or in the wrong
-- bank. In particular two failed lookups cannot count as agreement.
private def ssaValues (regs : Array UInt64) (live : List VReg) :=
  live.mapM fun r => regs[r.toNat]?.map UInt64.toBitVec

private def xValues (plan : AllocPlan) (cpu : Cpu) (live : List VReg) :=
  live.mapM fun r => match plan.locOf r with
    | .physGpr p => if p < 10 then some (cpu.gpr.get (regOf (X64.physGprOf p).toNat)) else none
    | _ => none

private def armValues (plan : AllocPlan) (s : ArmState) (live : List VReg) :=
  live.mapM fun r => match plan.locOf r with
    | .physGpr p =>
      if p < 16 then some (read_gpr 64 (BitVec.ofNat 5 (Arm64.physGprOf p).toNat) s) else none
    | _ => none

def SimulatesRegsX64 (plan : AllocPlan) (ssaRegs : Array UInt64) (cpu : Cpu)
    (live : List VReg) : Prop :=
  ∃ vs, ssaValues ssaRegs live = some vs ∧ xValues plan cpu live = some vs

def SimulatesRegsArm64 (plan : AllocPlan) (ssaRegs : Array UInt64) (s : ArmState)
    (live : List VReg) : Prop :=
  ∃ vs, ssaValues ssaRegs live = some vs ∧ armValues plan s live = some vs

namespace Scalar

/-- The extra use of the source keeps the first move from being coalesced. -/
def aluFn : SinterFunc :=
  SinterFunc.ofSlots "maskedSum" 2 .i64
    #[.i64, .i64, .tok, .i64, .i64, .i64, .i64, .i64, .i64, .i64]
    #[⟨0, 8, 0, 2, 2⟩]
    #[.mov .i64 3 0, .alu .and64 4 0 3, .const64 .i64 5 27, .alu .add64 6 4 5,
      .alu .and64 7 6 1, .const64 .i64 8 5, .alu .sub64 9 7 8, .ret .i64 9 2]
    #[0, 1]

def aluModule : SinterModule := { funcs := #[aluFn], entryFunc := 0 }

def result (x y : UInt64) := ((x + 27) &&& y) - 5

set_option maxRecDepth 32768 in
theorem eval_alu (x y : UInt64) :
    evalModule 8 aluModule [x,y] #[] = some (.returned (result x y) #[] []) := by
  refine Eq.trans (b := some (.returned ((((x &&& x) + 27) &&& y) - 5) #[] [])) ?_ ?_
  · machine_rfl
  · unfold result
    rw [UInt64.and_self]

def baseProfile : Profile :=
  let feat : Features := {
    ssse3 := false, sse41 := false, sha := false, bmi1 := false, lzcnt := false,
    avx := false, avx512f := false, apx := false, pku := false, nx := true,
    la57 := false, sse42 := false, bmi2 := false, avx2 := false, avx512bw := false,
    avx512dq := false, avx512vl := false, movbe := false, rdtscp := false, sse3 := false,
    fma := false, cetSs := false, rtm := false, hle := false, xsavec := false
  }
  {
    vendor := .intel
    feat := feat
    aux := { hwcap := 0, hwcap2 := 0, minSigStkSz := 2048 }
    cpus := 1
    cpuid := fun _ _ _ => { eax := 0, ebx := 0, ecx := 0, edx := 0 }
    xcr0 := none
    mxcsrMask := 0xFFFF
    tscAux := fun _ => 0
    fdpExcptnOnly := false
    fcsDeprecated := false
    amdErrPtrs := false
    linux := {
      vdsoData := fun _ => false
      vdsoText := []
      compatBrk := false
    }
  }

/-- Descriptor at 0x12000 and arena payload at 0x12020, little endian. -/
def viewByte (off : Nat) : UInt8 :=
  match off with
  | 0 | 1 => 0x20
  | 2 => 1
  | 8 => 7
  | 16 => 8
  | 35 => 27
  | _ => 0

/-- Code, stack and descriptor occupy consecutive pages. The saved
    return address is 0x100. The two scalar arguments follow the view table. -/
def x64Entry (code : ByteArray) (x y : UInt64) : State :=
  let pages := [(16, 3)]
  let map := mapOn pages fun p =>
    let rights : Prot := if p == 16 then ⟨true, false, true⟩ else ⟨true, true, false⟩
    some { prot := rights, backing := p.toNat, pkey := 0, special := false,
           origin := none, area := p.toNat, maxProt := rights, growsDown := false }
  let mem : ZellicX86.Memory := {
    map, cover := pages, covers := mapOn_covers, fresh := 19, growsDown := []
    files := { page := fun _ _ => 0, size := fun _ => 0, denyWrite := fun _ => false,
               regular := fun _ => false }
    backings := fun page => .priv fun off =>
      if page == 16 then (code.data[off.toNat]?.getD 0).toBitVec
      else if page == 18 then (viewByte off.toNat).toBitVec
      else if page == 17 && off == 0xFF9 then 1 else 0 }
  let init := entryCpu 0x10000 0x11FF8 0
  let cpu := { init with gpr := { init.gpr with rsi := x.toBitVec, rdx := y.toBitVec, rdi := 0x12000 } }
  let proc : Proc := {
    mm := { mem := mem, brkMin := 0x500000, brk := 0x500000, startBrk := 0x500000, startData := 0x500000, endData := 0x500000 }
    files := fun _ => none
    opens := { pos := fun _ => { offset := 0, append := false, flags := 0 }, next := 0 }
    sighand := fun _ => SigAction.dfl
    signal := { pending := [], rlimits := fun _ => { cur := RLIM_INFINITY, max := RLIM_INFINITY }, unkillable := false }
    fdMax := 64
  }
  let thread : ThreadK := {
    tid := 1, sigmask := 0, pending := [], altStack := AltStack.disabled,
    rseq := none, clearChildTid := 0, robustList := 0, cpuidFaults := false,
    tscFaults := false, shstk := none, uid := 1000
  }
  { proc := proc, cpu := cpu, thread := thread }

def armImage (code : ByteArray) : Program :=
  (List.range (code.size / 4)).map fun i =>
    (BitVec.ofNat 64 (4*i), (Trjitt.FastByteSlab.baReadU32LE code (4*i)).toBitVec)

/-- The link register contains the same return sentinel. The program
    starts at zero, with SP aligned and the view table pointer in X0. -/
def armEntry (code : ByteArray) (x y : UInt64) : ArmState :=
  write_gpr 64 1 x.toBitVec <| write_gpr 64 2 y.toBitVec <|
  write_gpr 64 0 0x12000 <| write_gpr 64 31 0x12000 <| write_gpr 64 30 0x100 <|
  set_program { ArmState.default with mem := fun a => (viewByte (a - 0x12000).toNat).toBitVec } (armImage code)

def xCode := ((X64.emitModuleX64 aluModule).map Prod.fst).getD ByteArray.empty
def aCode := ((Arm64.emitModuleArm64 aluModule).map Prod.fst).getD ByteArray.empty

def xs (o : Oracle) (x y : UInt64) (n : Nat) :=
  runX64Steps baseProfile o n (x64Entry xCode x y) 0

def ars (x y : UInt64) (n : Nat) := runArm64Steps n (armEntry aCode x y)

set_option maxRecDepth 32768
set_option maxHeartbeats 1000000
def packedX (v : BitVec 64) := ofBytesLE 64 (toBytesLE v 8)
def amov (v : BitVec 64) := (0#64 ||| (v <<< 0))

private theorem byteBit (w : Nat) :
    ∀ (bs : List Byte) (i : Nat), i < w →
      (ZellicX86.ofBytesLE w bs).getLsbD i =
        if h : i / 8 < bs.length then (bs[i / 8]).getLsbD (i % 8) else false
  | [], i, _ => by simp [ZellicX86.ofBytesLE]
  | b :: bs, i, hi => by
    simp only [ZellicX86.ofBytesLE, BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
               BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases h8 : i < 8
    · have hdiv0 : i / 8 = 0 := Nat.div_eq_of_lt h8
      have hmod : i % 8 = i := Nat.mod_eq_of_lt h8
      have hn8 : ¬ (8 ≤ i) := by omega
      simp [hdiv0, hmod, hn8]
    · have hge8 : 8 ≤ i := by omega
      have hb_hi : b.getLsbD i = false := BitVec.getLsbD_of_ge b i hge8
      have hih := byteBit w bs (i - 8) (by omega)
      have hdiv : i / 8 = (i - 8) / 8 + 1 := by omega
      have hmod : i % 8 = (i - 8) % 8 := by omega
      simp only [hb_hi, Bool.false_or, hih,
                 List.length_cons, hdiv, hmod]
      by_cases hlt : (i - 8) / 8 < bs.length
      · have hlt' : (i - 8) / 8 + 1 < bs.length + 1 := by omega
        simp [hlt, hlt', h8]
      · have hlt' : ¬ ((i - 8) / 8 + 1 < bs.length + 1) := by omega
        simp [hlt, hlt', h8]

theorem packedX_eq (x : BitVec 64) :
    packedX x = x := by
  unfold packedX
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [byteBit 64 _ i hi]
  have hlen : (ZellicX86.toBytesLE x 8).length = 8 := by simp [ZellicX86.toBytesLE]
  have hlt : i / 8 < (ZellicX86.toBytesLE x 8).length := by omega
  simp only [hlt, ↓reduceDIte]
  have hget : (ZellicX86.toBytesLE x 8)[i / 8] = (x >>> (8 * (i / 8))).setWidth 8 := by
    simp [ZellicX86.toBytesLE]
  rw [hget, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
  have hmod8 : i % 8 < 8 := Nat.mod_lt i (by decide)
  have hrec : 8 * (i / 8) + i % 8 = i := by omega
  simp [hmod8, hrec]

#trjitt_verify_axioms packedX_eq

private theorem save1 (s : ArmState) (ok : read_err s = .None)
    (hf : fetch_inst (read_pc s) s = some (Arm64.encStp64 3 1 1 31 (-16)).toBitVec)
    (ha : CheckSPAlignment s) :
    (stepi s).mem = (write_mem_bytes 16 (read_gpr 64 31 s + (-16))
      (read_gpr 64 1 s ++ read_gpr 64 1 s) s).mem := by
  have h : stepi s = LDST.exec_reg_pair_pre_indexed
      { opc := 2, V := 0, L := 0, imm7 := 126, Rt2 := 1, Rn := 31, Rt := 1 } s := by
    unfold stepi
    simp only [ok, hf]
    machine_rfl
  rw [h]
  simp [state_simp_rules, minimal_theory, bitvec_rules, ha]

private theorem save2 (s : ArmState) (ok : read_err s = .None)
    (hf : fetch_inst (read_pc s) s = some (Arm64.encStp64 3 2 2 31 (-16)).toBitVec)
    (ha : CheckSPAlignment s) :
    (stepi s).mem = (write_mem_bytes 16 (read_gpr 64 31 s + (-16))
      (read_gpr 64 2 s ++ read_gpr 64 2 s) s).mem := by
  have h : stepi s = LDST.exec_reg_pair_pre_indexed
      { opc := 2, V := 0, L := 0, imm7 := 126, Rt2 := 2, Rn := 31, Rt := 2 } s := by
    unfold stepi
    simp only [ok, hf]
    machine_rfl
  rw [h]
  simp [state_simp_rules, minimal_theory, bitvec_rules, ha]

private theorem restore (s : ArmState) (ok : read_err s = .None)
    (hf : fetch_inst (read_pc s) s = some (Arm64.encLdp64 1 13 14 31 16).toBitVec)
    (ha : CheckSPAlignment s) :
    (stepi s).mem = s.mem ∧
    read_gpr 64 13 (stepi s) =
      (read_mem_bytes 16 (read_gpr 64 31 s) s).extractLsb' 0 64 := by
  have h : stepi s = LDST.exec_reg_pair_post_indexed
      { opc := 2, V := 0, L := 1, imm7 := 2, Rt2 := 14, Rn := 31, Rt := 13 } s := by
    unfold stepi
    simp only [ok, hf]
    machine_rfl
  rw [h]
  simp [state_simp_rules, minimal_theory, bitvec_rules, ha]

private theorem mov1_mem (s : ArmState) (ok : read_err s = .None)
    (hf : fetch_inst (read_pc s) s = some 0xAA0D03E1) :
    (stepi s).mem = s.mem := by
  have h : stepi s = write_gpr 64 1 (amov (read_gpr 64 13 s)) (write_pc (read_pc s + 4) s) := by
    unfold stepi
    simp only [ok, hf]
    machine_rfl
  rw [h]
  simp [state_simp_rules]

private theorem read_pair (m : _root_.Memory) (v : BitVec 64) (base : BitVec 64)
    (bound : base.toNat + 16 ≤ 2^64) :
    ((m.write_bytes 16 base (v ++ v)).read_bytes 16 base).extractLsb' 0 64 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have small : (BitVec.ofNat 64 (i / 8)).toNat = i / 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have addr : (base + BitVec.ofNat 64 (i / 8)).toNat = base.toNat + i / 8 := by
    rw [BitVec.toNat_add, small, Nat.mod_eq_of_lt (by omega)]
  have h₁ : i % 8 ≤ 7 := by omega
  have h₂ : i / 8 * 8 + i % 8 = i := by omega
  rw [BitVec.getLsbD_extractLsb', Nat.zero_add, Memory.getLsbD_read_bytes (by decide),
    Memory.write_bytes_eq_extractLsByte (by omega) (by omega) bound,
    BitVec.add_comm base, BitVec.add_sub_cancel, small]
  simp [hi, BitVec.getLsbD_extractLsByte, h₁, h₂, show i < 128 by omega]
  exact (BitVec.getElem_append (x := v) (y := v) (i := i) (by omega)).trans (dite_eq_left hi)

private theorem pop_first (m : _root_.Memory) (v : BitVec 128) :
    (m.write_bytes 16 0x11fa0 v).read_bytes 16 0x11fb0 = m.read_bytes 16 0x11fb0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [Memory.getLsbD_read_bytes (by decide), Memory.getLsbD_read_bytes (by decide),
      Memory.write_bytes_eq_of_ge _ (by decide)]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  change (73648 + i / 8 % 2^64) % 2^64 ≥ 73632 + 16
  omega

private theorem arm_inputs (x y : UInt64) :
    read_gpr 64 13 (ars x y 12) = x.toBitVec ∧ read_gpr 64 13 (ars x y 10) = y.toBitVec := by
  let s := ars x y
  have sm : (s 8).mem = (write_mem_bytes 16 0x11fb0 (x.toBitVec ++ x.toBitVec) (s 7)).mem := by
    have h := save1 (s 7) (by machine_rfl) (by machine_rfl) (of_decide_eq_true (by machine_rfl))
    rw [show read_gpr 64 31 (s 7) = 0x11fc0 by machine_rfl,
        show read_gpr 64 1 (s 7) = x.toBitVec by machine_rfl] at h
    exact h
  have sn : (s 9).mem = (write_mem_bytes 16 0x11fa0 (y.toBitVec ++ y.toBitVec) (s 8)).mem := by
    have h := save2 (s 8) (by machine_rfl) (by machine_rfl) (of_decide_eq_true (by machine_rfl))
    rw [show read_gpr 64 31 (s 8) = 0x11fb0 by machine_rfl,
        show read_gpr 64 2 (s 8) = y.toBitVec by machine_rfl] at h
    exact h
  have sx := restore (s 11) (by machine_rfl) (by machine_rfl) (of_decide_eq_true (by machine_rfl))
  have sy := restore (s 9) (by machine_rfl) (by machine_rfl) (of_decide_eq_true (by machine_rfl))
  have mv : (s 11).mem = (s 10).mem := mov1_mem (s 10) (by machine_rfl) (by machine_rfl)
  have mem : (s 10).mem = (s 9).mem := sy.1
  rw [Memory.write_mem_bytes_eq_mem_write_bytes] at sm sn
  have hx := sx.2
  have hy := sy.2
  rw [show read_gpr 64 31 (s 11) = 0x11fb0 by machine_rfl,
      Memory.State.read_mem_bytes_eq_mem_read_bytes, mv, mem, sn] at hx
  rw [show read_gpr 64 31 (s 9) = 0x11fa0 by machine_rfl,
      Memory.State.read_mem_bytes_eq_mem_read_bytes, sn] at hy
  dsimp only at hx hy
  rw [pop_first, sm] at hx
  dsimp only at hx
  rw [read_pair _ _ _ (by decide)] at hx hy
  exact ⟨hx, hy⟩

def ag (x y : UInt64) (n : Nat) (i : BitVec 5) := read_gpr 64 i (ars x y n)

private def rawArm (word : BitVec 32) (s : ArmState) : ArmState :=
  match decode_raw_inst word with
  | some op => exec_inst op s
  | none => write_err (.Unimplemented s!"Could not decode instruction {word} at PC {read_pc s}!") s

private theorem armStep (s : ArmState) (word : BitVec 32) (ok : read_err s = .None)
    (hf : fetch_inst (read_pc s) s = some word) :
    stepi s = rawArm word s := by
  unfold stepi rawArm
  simp only [ok, hf]
  cases decode_raw_inst word <;> rfl

private def amove (d i : BitVec 5) (s : ArmState) :=
  write_gpr 64 d (amov (read_gpr 64 i s)) (write_pc (read_pc s + 4) s)
private def aconst (d : BitVec 5) (v : BitVec 64) (s : ArmState) :=
  write_pc (read_pc s + 4) (write_gpr 64 d v s)
private def abinary (op : BitVec 64 → BitVec 64 → BitVec 64) (s : ArmState) :=
  write_gpr 64 0 (op (read_gpr 64 13 s) (read_gpr 64 14 s)) (write_pc (read_pc s + 4) s)

private theorem step_0xaa0203e3 (s : ArmState) :
    rawArm 0xaa0203e3 s = amove 3 2 s := by machine_rfl

private theorem step_0xaa0203ed (s : ArmState) :
    rawArm 0xaa0203ed s = amove 13 2 s := by machine_rfl

private theorem step_0xaa0303ee (s : ArmState) :
    rawArm 0xaa0303ee s = amove 14 3 s := by machine_rfl

private theorem step_0x8a0e01a0 (s : ArmState) :
    rawArm 0x8a0e01a0 s = abinary (fun a b => a &&& (b <<< 0)) s := by machine_rfl

private theorem step_0xaa0003e3 (s : ArmState) :
    rawArm 0xaa0003e3 s = amove 3 0 s := by machine_rfl

private theorem step_0xd2800362 (s : ArmState) :
    rawArm 0xd2800362 s = aconst 2 27 s := by machine_rfl

private theorem step_0xaa0303ed (s : ArmState) :
    rawArm 0xaa0303ed s = amove 13 3 s := by machine_rfl

private theorem step_0xaa0203ee (s : ArmState) :
    rawArm 0xaa0203ee s = amove 14 2 s := by machine_rfl

private theorem step_0x8b0e01a0 (s : ArmState) :
    rawArm 0x8b0e01a0 s = abinary (fun a b => (AddWithCarry a (b <<< 0) 0#1).1) s := by machine_rfl

private theorem step_0xaa0003e2 (s : ArmState) :
    rawArm 0xaa0003e2 s = amove 2 0 s := by machine_rfl

private theorem step_0xaa0103ee (s : ArmState) :
    rawArm 0xaa0103ee s = amove 14 1 s := by machine_rfl

private theorem step_0xd28000a1 (s : ArmState) :
    rawArm 0xd28000a1 s = aconst 1 5 s := by machine_rfl

private theorem step_0xcb0e01a0 (s : ArmState) :
    rawArm 0xcb0e01a0 s = abinary (fun a b => (AddWithCarry a (~~~(b <<< 0)) 1#1).1) s := by machine_rfl

private theorem step_0xaa0003e1 (s : ArmState) :
    rawArm 0xaa0003e1 s = amove 1 0 s := by machine_rfl

/-- A boundary just before an SSA slot. Counts start at the ABI entry.
    The last use of a value may share a physical register with a new result. -/
structure Boundary where
  slot : Nat
  xSteps : Nat
  aSteps : Nat
  live : List VReg

def points : List Boundary :=
  [⟨0, 15, 13, [0,1]⟩, ⟨1, 16, 14, [0,1,3]⟩, ⟨2, 17, 18, [1,4]⟩,
   ⟨3, 18, 19, [1,4,5]⟩, ⟨4, 19, 23, [1,6]⟩, ⟨5, 20, 27, [7]⟩,
   ⟨6, 21, 28, [7,8]⟩, ⟨7, 24, 32, [9]⟩]

/-- Recompute the set of live scalar registers before each slot in
    a single straight-line block, starting with no live values after RET. -/
def blockLive (fn : SinterFunc) (slots : List SinterSlot) : List (List VReg) :=
  (slots.foldr (init := (([] : List VReg), ([] : List (List VReg)))) fun sl (after, acc) =>
    let before := (slotUses fn sl ++ after.filter (fun r => !(slotDefs sl).contains r)).eraseDups
    (before, before :: acc)).2

theorem points_cover :
    points.map Boundary.slot = List.range aluFn.numOps.toNat ∧
    (aluFn.decodeAllSlots.map fun slots =>
      let sets := blockLive aluFn slots
      sets.length == points.length && (sets.zip points).all fun (rs,p) =>
        rs.all p.live.contains && p.live.all rs.contains) = some true := by
  constructor <;> machine_rfl

#trjitt_verify_axioms points_cover

def ssaState (x y : UInt64) : Nat → Option ExecState
  | 0 => some { funcId := 0, blkId := 0, pc := 0, regs := #[x,y,0,0,0,0,0,0,0,0],
                frames := [], arenas := #[], snaps := [] }
  | n+1 => do
    let s ← ssaState x y n
    let .next t ← stepState aluModule s | none
    some t

def xPlan := linearScanAlloc aluFn 10 12
def aPlan := linearScanAlloc aluFn 16 16

private def atSSA (x y : UInt64) (p : Boundary) := do
  let s ← ssaState x y p.slot
  ssaValues s.regs p.live

private def atX (o : Oracle) (x y : UInt64) (p : Boundary) := do
  let (s, _) ← xs o x y p.xSteps
  xValues xPlan s.cpu p.live

private def atArm (x y : UInt64) (p : Boundary) := do
  let s := ars x y p.aSteps
  if read_err s = StateError.None then armValues aPlan s p.live else none

private def observations (a b : BitVec 64) :=
  let sum := a + 27
  let masked := sum &&& b
  [[a,b], [a,b,a], [b,a], [b,a,27], [b,sum], [masked], [masked,5], [masked-5]]

private theorem ssa_trace (x y : UInt64) :
    points.mapM (atSSA x y) = some (observations x.toBitVec y.toBitVec) := by
  have raw : points.mapM (atSSA x y) =
      let a := x.toBitVec
      let b := y.toBitVec
      let d := a &&& a
      let sum := d + 27
      let masked := sum &&& b
      some [[a,b], [a,b,a], [b,d], [b,d,27], [b,sum], [masked], [masked,5], [masked-5]] := by
    machine_rfl
  simp only [BitVec.and_self] at raw
  exact raw

private theorem x_trace (o : Oracle) (x y : UInt64) :
    points.mapM (atX o x y) = some (observations x.toBitVec y.toBitVec) := by
  have raw : points.mapM (atX o x y) =
      let a := packedX x.toBitVec
      let b := packedX y.toBitVec
      let d := a &&& a
      let sum := 27 + d + 0
      let masked := sum &&& b
      some [[a,b], [a,b,a], [b,d], [b,d,27], [b,sum], [masked], [masked,5], [masked-5-0]] := by
    machine_rfl
  simp [packedX_eq] at raw
  rw [BitVec.add_comm (27#64)] at raw
  exact raw

private theorem arm_prologue (x y : UInt64) :
    ag x y 13 2 = x.toBitVec ∧ ag x y 13 1 = y.toBitVec := by
  have regs : (ag x y 13 2, ag x y 13 1) =
      (amov (read_gpr 64 13 (ars x y 12)), amov (read_gpr 64 13 (ars x y 10))) := by
    machine_rfl
  rw [(arm_inputs x y).1, (arm_inputs x y).2] at regs
  simpa only [amov, BitVec.shiftLeft_zero, BitVec.zero_or, Prod.mk.injEq] using regs

private theorem arm_trace (x y : UInt64) :
    points.mapM (atArm x y) = some (observations x.toBitVec y.toBitVec) := by
  have raw : points.mapM (atArm x y) =
      some [[ag x y 13 2, ag x y 13 1], [ag x y 14 2, ag x y 14 1, ag x y 14 3],
            [ag x y 18 1, ag x y 18 3], [ag x y 19 1, ag x y 19 3, ag x y 19 2],
            [ag x y 23 1, ag x y 23 2], [ag x y 27 2], [ag x y 28 2, ag x y 28 1],
            [ag x y 32 1]] := by machine_rfl
  have hp := arm_prologue x y
  rw [raw]
  have h14 : ars x y 14 = amove 3 2 (ars x y 13) :=
    (armStep (ars x y 13) 0xaa0203e3 (by machine_rfl) (by machine_rfl)).trans (step_0xaa0203e3 _)
  have h15 : ars x y 15 = amove 13 2 (ars x y 14) :=
    (armStep (ars x y 14) 0xaa0203ed (by machine_rfl) (by machine_rfl)).trans (step_0xaa0203ed _)
  have h16 : ars x y 16 = amove 14 3 (ars x y 15) :=
    (armStep (ars x y 15) 0xaa0303ee (by machine_rfl) (by machine_rfl)).trans (step_0xaa0303ee _)
  have h17 : ars x y 17 = abinary (fun a b => a &&& (b <<< 0)) (ars x y 16) :=
    (armStep (ars x y 16) 0x8a0e01a0 (by machine_rfl) (by machine_rfl)).trans (step_0x8a0e01a0 _)
  have h18 : ars x y 18 = amove 3 0 (ars x y 17) :=
    (armStep (ars x y 17) 0xaa0003e3 (by machine_rfl) (by machine_rfl)).trans (step_0xaa0003e3 _)
  have h19 : ars x y 19 = aconst 2 27 (ars x y 18) :=
    (armStep (ars x y 18) 0xd2800362 (by machine_rfl) (by machine_rfl)).trans (step_0xd2800362 _)
  have h20 : ars x y 20 = amove 13 3 (ars x y 19) :=
    (armStep (ars x y 19) 0xaa0303ed (by machine_rfl) (by machine_rfl)).trans (step_0xaa0303ed _)
  have h21 : ars x y 21 = amove 14 2 (ars x y 20) :=
    (armStep (ars x y 20) 0xaa0203ee (by machine_rfl) (by machine_rfl)).trans (step_0xaa0203ee _)
  have h22 : ars x y 22 = abinary (fun a b => (AddWithCarry a (b <<< 0) 0#1).1) (ars x y 21) :=
    (armStep (ars x y 21) 0x8b0e01a0 (by machine_rfl) (by machine_rfl)).trans (step_0x8b0e01a0 _)
  have h23 : ars x y 23 = amove 2 0 (ars x y 22) :=
    (armStep (ars x y 22) 0xaa0003e2 (by machine_rfl) (by machine_rfl)).trans (step_0xaa0003e2 _)
  have h24 : ars x y 24 = amove 13 2 (ars x y 23) :=
    (armStep (ars x y 23) 0xaa0203ed (by machine_rfl) (by machine_rfl)).trans (step_0xaa0203ed _)
  have h25 : ars x y 25 = amove 14 1 (ars x y 24) :=
    (armStep (ars x y 24) 0xaa0103ee (by machine_rfl) (by machine_rfl)).trans (step_0xaa0103ee _)
  have h26 : ars x y 26 = abinary (fun a b => a &&& (b <<< 0)) (ars x y 25) :=
    (armStep (ars x y 25) 0x8a0e01a0 (by machine_rfl) (by machine_rfl)).trans (step_0x8a0e01a0 _)
  have h27 : ars x y 27 = amove 2 0 (ars x y 26) :=
    (armStep (ars x y 26) 0xaa0003e2 (by machine_rfl) (by machine_rfl)).trans (step_0xaa0003e2 _)
  have h28 : ars x y 28 = aconst 1 5 (ars x y 27) :=
    (armStep (ars x y 27) 0xd28000a1 (by machine_rfl) (by machine_rfl)).trans (step_0xd28000a1 _)
  have h29 : ars x y 29 = amove 13 2 (ars x y 28) :=
    (armStep (ars x y 28) 0xaa0203ed (by machine_rfl) (by machine_rfl)).trans (step_0xaa0203ed _)
  have h30 : ars x y 30 = amove 14 1 (ars x y 29) :=
    (armStep (ars x y 29) 0xaa0103ee (by machine_rfl) (by machine_rfl)).trans (step_0xaa0103ee _)
  have h31 : ars x y 31 = abinary (fun a b => (AddWithCarry a (~~~(b <<< 0)) 1#1).1) (ars x y 30) :=
    (armStep (ars x y 30) 0xcb0e01a0 (by machine_rfl) (by machine_rfl)).trans (step_0xcb0e01a0 _)
  have h32 : ars x y 32 = amove 1 0 (ars x y 31) :=
    (armStep (ars x y 31) 0xaa0003e1 (by machine_rfl) (by machine_rfl)).trans (step_0xaa0003e1 _)
  unfold ag at hp ⊢
  simp only [h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30, h31, h32]
  simp [state_simp_rules, minimal_theory, bitvec_rules, amove, abinary, aconst, amov,
    observations, read_gpr] at hp ⊢
  rw [hp.1, hp.2]
  repeat' constructor

private theorem lookup_trace {α β : Type} {f : α → Option β} {ps : List α} {vs : List β}
    (h : ps.mapM f = some vs) (i : Nat) {p : α} (hp : ps[i]? = some p) :
    ∃ v, f p = some v ∧ vs[i]? = some v := by
  induction ps generalizing i vs with
  | nil => simp at hp
  | cons a ps ih =>
    cases ha : f a <;> cases ht : ps.mapM f <;> simp [List.mapM_cons, ha, ht] at h
    subst vs
    cases i with
    | zero =>
      simp at hp
      subst p
      exact ⟨_, ha, rfl⟩
    | succ i => exact ih ht i hp

private theorem agree {α β : Type} {f g : α → Option β} {ps : List α} {vs : List β}
    (h : ps.mapM f = some vs) (k : ps.mapM g = some vs) (p : α) (hp : p ∈ ps) :
    ∃ v, f p = some v ∧ g p = some v := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨v, hv, he⟩ := lookup_trace h i hi
  obtain ⟨w, hw, he'⟩ := lookup_trace k i hi
  rw [he] at he'
  cases he'
  exact ⟨_, hv, hw⟩

theorem x64_slots (o : Oracle) (x y : UInt64) (p : Boundary) (hp : p ∈ points) :
    ∃ st s t, ssaState x y p.slot = some st ∧ xs o x y p.xSteps = some (s,t) ∧
      SimulatesRegsX64 xPlan st.regs s.cpu p.live := by
  obtain ⟨v,hv,hx⟩ := agree (ssa_trace x y) (x_trace o x y) p hp
  cases hs : ssaState x y p.slot with
  | none => simp [atSSA, hs] at hv
  | some st =>
    cases hm : xs o x y p.xSteps with
    | none => simp [atX, hm] at hx
    | some pair =>
      obtain ⟨s,t⟩ := pair
      simp [atSSA, hs] at hv
      simp [atX, hm] at hx
      exact ⟨st,s,t,rfl,rfl,v,hv,hx⟩

theorem arm64_slots (x y : UInt64) (p : Boundary) (hp : p ∈ points) :
    ∃ st, ssaState x y p.slot = some st ∧ read_err (ars x y p.aSteps) = .None ∧
      SimulatesRegsArm64 aPlan st.regs (ars x y p.aSteps) p.live := by
  obtain ⟨v,hv,ha⟩ := agree (ssa_trace x y) (arm_trace x y) p hp
  cases hs : ssaState x y p.slot with
  | none => simp [atSSA, hs] at hv
  | some st =>
    simp [atSSA, hs] at hv
    by_cases ok : read_err (ars x y p.aSteps) = .None
    · simp [atArm, ok] at ha
      exact ⟨st,rfl,ok,v,hv,ha⟩
    · simp [atArm, ok] at ha

theorem x_emitted : ∃ w, X64.emitModuleX64 aluModule = some (xCode, w) ∧
    checkNativeModuleX64 aluModule xCode w = true ∧ w.funcs[0]!.alloc = xPlan := by
  refine ⟨((X64.emitModuleX64 aluModule).map Prod.snd).getD default, ?_, ?_, ?_⟩ <;> machine_rfl

theorem arm_emitted : ∃ w, Arm64.emitModuleArm64 aluModule = some (aCode, w) ∧
    checkNativeModuleArm64 aluModule aCode w = true ∧ w.funcs[0]!.alloc = aPlan := by
  refine ⟨((Arm64.emitModuleArm64 aluModule).map Prod.snd).getD default, ?_, ?_, ?_⟩ <;> machine_rfl

private def beforeRet : Boundary := ⟨7, 24, 32, [9]⟩

private theorem last_value {f : Boundary → Option (List (BitVec 64))} {x y : UInt64}
    (h : points.mapM f = some (observations x.toBitVec y.toBitVec)) :
    f beforeRet = some [(result x y).toBitVec] := by
  obtain ⟨v, hv, he⟩ := lookup_trace h 7 (p := beforeRet) rfl
  exact hv.trans he.symm

private theorem x64_exit {m : Option (State × Nat)} {v : BitVec 64}
    (value : m.map (fun p => [p.1.cpu.gpr.rax]) = some [v])
    (ret : m.map (fun p => (p.1.cpu.rip, p.1.cpu.gpr.rsp, p.2)) = some (0x100, 0x12000, 2)) :
    ∃ s, m = some (s, 2) ∧ s.cpu.gpr.rax = v ∧ s.cpu.rip = 0x100 ∧ s.cpu.gpr.rsp = 0x12000 := by
  cases m with
  | none => contradiction
  | some pair =>
    obtain ⟨s,t⟩ := pair
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at value ret
    exact ⟨s, by rw [ret.2.2], value, ret.1, ret.2.1⟩

/-- The epilogue moves the live return value to RAX, pops the saved registers
    and returns to the address stored on the entry stack. -/
theorem x64_ret (o : Oracle) (x y : UInt64) :
    ∃ s, xs o x y 33 = some (s, 2) ∧ s.cpu.gpr.rax = (result x y).toBitVec ∧
      s.cpu.rip = 0x100 ∧ s.cpu.gpr.rsp = 0x12000 := by
  have raw : (xs o x y 33).map (fun p => [p.1.cpu.gpr.rax]) =
      let a := packedX x.toBitVec
      let b := packedX y.toBitVec
      some [(((27 + (a &&& a) + 0) &&& b) - 5) - 0] := by machine_rfl
  have ret : (xs o x y 33).map (fun p => (p.1.cpu.rip, p.1.cpu.gpr.rsp, p.2)) =
      some (0x100, 0x12000, 2) := by machine_rfl
  refine x64_exit (raw.trans ?_) ret
  simp [packedX_eq, result]
  rw [BitVec.add_comm (27#64)]

theorem arm64_ret (x y : UInt64) :
    read_err (ars x y 39) = .None ∧ read_gpr 64 0 (ars x y 39) = (result x y).toBitVec ∧
      read_pc (ars x y 39) = 0x100 ∧ read_gpr 64 31 (ars x y 39) = 0x12000 := by
  have reg : atArm x y beforeRet = some [ag x y 32 1] := by machine_rfl
  have equal := reg.symm.trans (last_value (arm_trace x y))
  have ret : read_gpr 64 0 (ars x y 39) = amov (ag x y 32 1) := by machine_rfl
  simp only [Option.some.injEq, List.cons.injEq, and_true] at equal
  refine ⟨by machine_rfl, ?_, by machine_rfl, by machine_rfl⟩
  rw [ret, equal]
  simp [amov]

/-! ## From prefixes to individual slot transitions -/

private theorem segment_x {o : Oracle} {x y : UInt64} {i j t u : Nat} {s s' : State}
    (hi : xs o x y i = some (s,t)) (hj : xs o x y j = some (s',u)) (le : i ≤ j) :
    runX64Steps baseProfile o (j-i) s t = some (s',u) := by
  unfold xs at hi hj
  have h := runX64Steps_add baseProfile o i (j-i) (x64Entry xCode x y) 0
  rw [Nat.add_sub_of_le le, hi, hj] at h
  exact h.symm

private theorem segment_a (x y : UInt64) {i j : Nat} (le : i ≤ j) :
    runArm64Steps (j-i) (ars x y i) = ars x y j := by
  unfold ars
  rw [← runArm64Steps_add, Nat.add_sub_of_le le]

private theorem segment_ssa {x y : UInt64} {i : Nat} {st st' : ExecState}
    (hi : ssaState x y i = some st) (hj : ssaState x y (i+1) = some st') :
    stepState aluModule st = some (.next st') := by
  rw [ssaState, hi] at hj
  cases h : stepState aluModule st with
  | none => simp [h] at hj
  | some out =>
    cases out <;> simp [h] at hj
    rw [hj]

private theorem forward_counts {p q : Boundary} (hp : p ∈ points) (hq : q ∈ points)
    (h : q.slot = p.slot + 1) : p.xSteps < q.xSteps ∧ p.aSteps < q.aSteps := by
  have ok : (points.all fun a => points.all fun b =>
      b.slot != a.slot + 1 || (a.xSteps < b.xSteps && a.aSteps < b.aSteps)) = true := by
    machine_rfl
  have pair := List.all_eq_true.mp (List.all_eq_true.mp ok p hp) q hq
  simpa [h] using pair

/-- Every MOV, AND, MOV-immediate, ADD and SUB in the body is simulated
    by a nonempty run between consecutive boundaries. This includes the
    move through the scratch register for the noncommutative subtraction. -/
theorem body_slot_simulates (o : Oracle) (x y : UInt64) (p q : Boundary)
    (hp : p ∈ points) (hq : q ∈ points) (h : q.slot = p.slot + 1) :
    ∃ st st' s s' t u,
      ssaState x y p.slot = some st ∧ stepState aluModule st = some (.next st') ∧
      xs o x y p.xSteps = some (s,t) ∧ SimulatesRegsX64 xPlan st.regs s.cpu p.live ∧
      SimulatesRegsArm64 aPlan st.regs (ars x y p.aSteps) p.live ∧
      runX64Steps baseProfile o (q.xSteps - p.xSteps) s t = some (s',u) ∧
      runArm64Steps (q.aSteps - p.aSteps) (ars x y p.aSteps) = ars x y q.aSteps ∧
      read_err (ars x y q.aSteps) = .None ∧
      SimulatesRegsX64 xPlan st'.regs s'.cpu q.live ∧
      SimulatesRegsArm64 aPlan st'.regs (ars x y q.aSteps) q.live := by
  obtain ⟨st,s,t,hs,hx,sx⟩ := x64_slots o x y p hp
  obtain ⟨st',s',u,hs',hx',sx'⟩ := x64_slots o x y q hq
  obtain ⟨a,ha,_,sa⟩ := arm64_slots x y p hp
  obtain ⟨b,hb,ok,sa'⟩ := arm64_slots x y q hq
  cases Option.some.inj (ha.symm.trans hs)
  cases Option.some.inj (hb.symm.trans hs')
  obtain ⟨ltx,lta⟩ := forward_counts hp hq h
  rw [h] at hs'
  exact ⟨_,_,_,_,_,_,hs, segment_ssa hs hs', hx, sx, sa,
    segment_x hx hx' (Nat.le_of_lt ltx), segment_a x y (Nat.le_of_lt lta), ok, sx', sa'⟩

/-- Starting at the actual return slot, both epilogues consume the
    corresponding machine state and deliver the same scalar to the caller. -/
theorem return_slot_simulates (o : Oracle) (x y : UInt64) :
    ∃ st s t final,
      ssaState x y 7 = some st ∧
      stepState aluModule st = some (.returned (result x y) #[] []) ∧
      xs o x y 24 = some (s,t) ∧ runX64Steps baseProfile o 9 s t = some (final,2) ∧
      final.cpu.gpr.rax = (result x y).toBitVec ∧ final.cpu.rip = 0x100 ∧
      read_gpr 64 0 (runArm64Steps 7 (ars x y 32)) = (result x y).toBitVec ∧
      read_pc (runArm64Steps 7 (ars x y 32)) = 0x100 := by
  obtain ⟨st,s,t,hs,hx,_⟩ := x64_slots o x y beforeRet (by simp [points, beforeRet])
  have ev : (ssaState x y 7).bind (stepState aluModule) = evalModule 8 aluModule [x,y] #[] := by
    machine_rfl
  change ssaState x y 7 = some st at hs
  rw [hs, eval_alu] at ev
  obtain ⟨final,hf,reg,pc,_⟩ := x64_ret o x y
  have arm := arm64_ret x y
  exact ⟨st,s,t,final,hs,ev,hx,segment_x hx hf (by decide),reg,pc,arm.2.1,arm.2.2.1⟩

#trjitt_verify_axioms body_slot_simulates
#trjitt_verify_axioms return_slot_simulates

/-- Swapping the live argument registers loses agreement for unequal inputs. -/
theorem tooth_wrong_register_mapping :
    ¬ SimulatesRegsArm64 { aPlan with locs := (aPlan.locs.set! 0 (aPlan.locOf 1)).set! 1 (aPlan.locOf 0) }
      #[8,9] (ars 8 9 13) [0,1] := by
  rintro ⟨vs,hs,ha⟩
  have h : armValues { aPlan with locs := (aPlan.locs.set! 0 (aPlan.locOf 1)).set! 1 (aPlan.locOf 0) }
      (ars 8 9 13) [0,1] = some [ag 8 9 13 1, ag 8 9 13 2] := by machine_rfl
  rw [h, (arm_prologue 8 9).1, (arm_prologue 8 9).2] at ha
  change some [8#64,9#64] = some vs at hs
  have bad : some [9#64,8#64] = some [8#64,9#64] := ha.trans hs.symm
  contradiction

#trjitt_verify_axioms eval_alu
#trjitt_verify_axioms x_emitted
#trjitt_verify_axioms arm_emitted
#trjitt_verify_axioms x64_slots
#trjitt_verify_axioms arm64_slots
#trjitt_verify_axioms x64_ret
#trjitt_verify_axioms arm64_ret
#trjitt_verify_axioms tooth_wrong_register_mapping

end Scalar
open Scalar

/-- Forward execution from ABI entry through RET, with no restriction on either
    argument or on the oracle stream. -/
theorem native_x64_straightline_alu_simulates (o : Oracle) (x y v : UInt64)
    (ev : evalModule 8 aluModule [x,y] #[] = some (.returned v #[] [])) :
    ∃ s, runX64Steps baseProfile o 33 (x64Entry xCode x y) 0 = some (s,2) ∧
      s.cpu.gpr.rax = v.toBitVec ∧ s.cpu.rip = 0x100 ∧ s.cpu.gpr.rsp = 0x12000 := by
  rw [eval_alu] at ev
  cases ev
  exact x64_ret o x y

theorem native_arm64_straightline_alu_simulates (x y v : UInt64)
    (ev : evalModule 8 aluModule [x,y] #[] = some (.returned v #[] [])) :
    let s := runArm64Steps 39 (armEntry aCode x y)
    read_err s = .None ∧ read_gpr 64 0 s = v.toBitVec ∧
      read_pc s = 0x100 ∧ read_gpr 64 31 s = 0x12000 := by
  rw [eval_alu] at ev
  cases ev
  exact arm64_ret x y

#trjitt_verify_axioms native_x64_straightline_alu_simulates
#trjitt_verify_axioms native_arm64_straightline_alu_simulates

/-! ## Masked memory

The single view has an eight-byte window and a sixteen-byte tail. The address
uses the same descriptor and data on both targets. An unmasked index of 11
would fetch zero, whereas index 3 gives the word 27. -/
namespace Masked
set_option maxRecDepth 65536

def fn : SinterFunc :=
  SinterFunc.ofSlots "readMasked" 2 .i64
    #[.i64, .i64, .tok, .i64, .i64, .i64, .i64]
    #[⟨0, 5, 0, 2, 2⟩]
    #[.const64 .i64 3 11, .sliceLoad .w64 true 4 0 3 2 0,
      .alu .add64 5 0 4, .alu .and64 6 5 1, .ret .i64 6 2]
    #[0,1]

def ir : SinterModule := { funcs := #[fn], entryFunc := 0 }

def view : ArenaView :=
  ⟨0x12020, 7, 8, ByteArray.mk ((List.range 24).map fun i => viewByte (32+i)).toArray⟩

def codeX := ((X64.emitModuleX64 ir).map Prod.fst).getD ByteArray.empty
def codeA := ((Arm64.emitModuleArm64 ir).map Prod.fst).getD ByteArray.empty

def execX (o : Oracle) (x y : UInt64) := runX64Steps baseProfile o 31 (x64Entry codeX x y) 0
def execA (x y : UInt64) (n : Nat) := runArm64Steps n (armEntry codeA x y)

theorem eval_masked (x y : UInt64) :
    evalModule 5 ir [x,y] #[view] = some (.returned ((x + 27) &&& y) #[view] []) := by
  machine_rfl

theorem certified : view.wf = true ∧
    (∃ w, X64.emitModuleX64 ir = some (codeX, w) ∧ checkNativeModuleX64 ir codeX w = true) ∧
    (∃ w, Arm64.emitModuleArm64 ir = some (codeA, w) ∧ checkNativeModuleArm64 ir codeA w = true) := by
  refine ⟨rfl, ⟨((X64.emitModuleX64 ir).map Prod.snd).getD default, ?_, ?_⟩,
    ⟨((Arm64.emitModuleArm64 ir).map Prod.snd).getD default, ?_, ?_⟩⟩ <;> machine_rfl

/-- A masked, unaligned 64-bit little-endian load followed by ADD and AND. -/
theorem native_x64_masked_load_simulates (o : Oracle) (x y v : UInt64)
    (ev : evalModule 5 ir [x,y] #[view] = some (.returned v #[view] [])) :
    ∃ s, execX o x y = some (s,2) ∧ s.cpu.gpr.rax = v.toBitVec ∧
      s.cpu.rip = 0x100 ∧ s.cpu.gpr.rsp = 0x12000 := by
  rw [eval_masked] at ev
  cases ev
  have raw : (execX o x y).map (fun p => [p.1.cpu.gpr.rax]) =
      some [(27 + packedX x.toBitVec + 0) &&& packedX y.toBitVec] := by machine_rfl
  have ret : (execX o x y).map (fun p => (p.1.cpu.rip, p.1.cpu.gpr.rsp, p.2)) =
      some (0x100, 0x12000, 2) := by machine_rfl
  refine x64_exit (raw.trans ?_) ret
  simp [packedX_eq]
  rw [BitVec.add_comm (27#64)]

#trjitt_verify_axioms eval_masked
#trjitt_verify_axioms certified
#trjitt_verify_axioms native_x64_masked_load_simulates

/-- The view and mask are read successfully, but the next word is a
    register-offset LDR. The imported model has no decoder for this form. -/
theorem arm64_masked_prefix (x y : UInt64) :
    let s := execA x y 18
    read_err s = .None ∧ read_gpr 64 13 s = 3 ∧ read_gpr 64 15 s = 0x12020 ∧
    fetch_inst (read_pc s) s = some (Arm64.encLdrReg .w64 true 3 15 13).toBitVec ∧
    decode_raw_inst (Arm64.encLdrReg .w64 true 3 15 13).toBitVec = none ∧
    ∃ msg, read_err (execA x y 19) = .Unimplemented msg := by
  dsimp only
  refine ⟨by machine_rfl, by machine_rfl, by machine_rfl, by machine_rfl, by machine_rfl, ?_⟩
  let i := (Arm64.encLdrReg .w64 true 3 15 13).toBitVec
  let pc := read_pc (execA x y 18)
  exact ⟨s!"Could not decode instruction {i} at PC {pc}!", by machine_rfl⟩

/-- Extra fuel cannot make this masked-load image return successfully. -/
theorem arm64_masked_stuck (x y : UInt64) (n : Nat) :
    ∃ msg, read_err (execA x y (19+n)) = .Unimplemented msg := by
  induction n with
  | zero => exact (arm64_masked_prefix x y).2.2.2.2.2
  | succ n ih =>
    obtain ⟨msg,h⟩ := ih
    have stuck : stepi (execA x y (19+n)) = execA x y (19+n) := by
      unfold stepi
      simp only [h]
    refine ⟨msg, ?_⟩
    change read_err (stepi (execA x y (19+n))) = _
    rw [stuck, h]

#trjitt_verify_axioms arm64_masked_prefix
#trjitt_verify_axioms arm64_masked_stuck

end Masked

/-! ## Compositional straight-line simulation for `ZellicX86` and `Arm`

The two proofs share the IR execution, liveness and allocation lemmas. Arm derives
instruction effects from the checked bytes. The x86 proof composes instruction
segments validated by `checkX64Replay` on the given inputs and oracle. Both
support physical registers and stack spills. -/

/-- Decidable predicate for the 64-bit ALU opcodes covered by universal ISA simulation. -/
def isStraightlineAluOp : AluOp → Bool
  | .add64 | .sub64 | .and64 | .or64 | .xor64 => true
  | _ => false

/-- Decidable predicate for straight-line body slots covered by universal ISA simulation. -/
def isIsaSimBodySlot : SinterSlot → Bool
  | .const64 .i64 _ _ => true
  | .mov .i64 _ _ => true
  | .alu op _ _ _ => isStraightlineAluOp op
  | .aluImm op _ _ _ => isStraightlineAluOp op
  | .observePt _ _ => true
  | _ => false

/-- Decidable straight-line single-block fragment predicate for universal ISA simulation. -/
def checkIsaSimFunc (fn : SinterFunc) : Bool :=
  fn.blocks.size == 1 &&
  fn.arity ≤ 5 &&
  fn.retTy == .i64 &&
  fn.numRegs.toNat < 65536 &&
  fn.regTypes.toList.all (fun ty => ty == .i64 || ty == .tok) &&
  match fn.blocks[0]?, fn.decodeAllSlots with
  | some blk, some slots =>
    blk.startOp == 0 &&
    blk.endOp == fn.numOps &&
    slots.length == fn.numOps.toNat &&
    slots.length > 0 &&
    (slots.take (slots.length - 1)).all isIsaSimBodySlot &&
    match slots.getLast? with
    | some (.ret .i64 _ _) => true
    | _ => false
  | _, _ => false

/-- Decidable module-level predicate: entry procedure is a single-function straight-line
    module in the universal ISA simulation fragment. -/
def checkIsaSimFragment (m : SinterModule) : Bool :=
  m.funcs.size == 1 &&
  m.entryFunc == 0 &&
  match m.funcs[0]? with
  | some fn => checkIsaSimFunc fn
  | none => false

/-- Initial stack pointer for universal ARM64 straight-line simulation (16-byte aligned). -/
def armStackTop : BitVec 64 := 0x20000#64

/-- Generic AAPCS64 entry state for arbitrary emitted `code`, `entryOff`, and `args` (`≤ 5` args). -/
def armCallEntry (code : ByteArray) (entryOff : Nat) (args : List UInt64) : ArmState :=
  let base : ArmState :=
    write_pc (BitVec.ofNat 64 entryOff) <|
    write_gpr 64 0 0#64 <|
    write_gpr 64 31 armStackTop <|
    write_gpr 64 30 0x100#64 <|
    set_program ArmState.default (Scalar.armImage code)
  args.zipIdx.foldl (init := base) fun s (v, i) =>
    if i < 5 then write_gpr 64 (BitVec.ofNat 5 (i + 1)) v.toBitVec s else s

namespace Compositional

set_option maxHeartbeats 600000
set_option maxRecDepth 8192

open Trjitt.FastByteSlab
open Trjitt.Tactics.LnsymSim

/-! ### 1. Shared IR Bridge: `decodeAllSlots` ↔ `getSlot?` & Pure Straight-Line Evaluation -/

private theorem u64_from_u32_le (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    ((b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)).toUInt64 |||
     ((b4.toUInt32 ||| (b5.toUInt32 <<< 8) ||| (b6.toUInt32 <<< 16) ||| (b7.toUInt32 <<< 24)).toUInt64 <<< 32)) =
    (b0.toUInt64 ||| (b1.toUInt64 <<< 8) ||| (b2.toUInt64 <<< 16) ||| (b3.toUInt64 <<< 24) |||
     (b4.toUInt64 <<< 32) ||| (b5.toUInt64 <<< 40) ||| (b6.toUInt64 <<< 48) ||| (b7.toUInt64 <<< 56)) := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_or, UInt64.toBitVec_shiftLeft, UInt32.toBitVec_toUInt64,
             UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
             UInt8.toBitVec_toUInt64, BitVec.getLsbD_or,
             BitVec.getLsbD_setWidth]
  by_cases h : i < 32
  · simp (disch := omega) [h, hi, show i < 40 by omega, show i < 48 by omega, show i < 56 by omega]
  · simp (disch := omega) [h, Nat.sub_sub, Nat.sub_lt_iff_lt_add]

private theorem baGetBang_eq_list (b : ByteArray) (i : Nat) (hi : i < b.size) :
    b.get! i = b.data.toList[i]'(by simpa using hi) := by
  change (if h : i < b.data.size then b.data[i] else (0 : UInt8)) = _
  change i < b.data.size at hi
  rw [dite_eq_left hi]; rfl

private theorem decodeSlotsStream_getSlot :
    ∀ (n : Nat) (bs : List UInt8) (slots : List SinterSlot),
      SinterFunc.decodeSlotsStream n bs = some slots →
      slots.length = n ∧ bs.length = 16 * n ∧
      ∀ (i : Nat) (hi : i < slots.length),
        let b (k : Nat) := bs[16 * i + k]?.getD 0
        let w0 : UInt64 :=
          (b 0).toUInt64 ||| ((b 1).toUInt64 <<< 8) ||| ((b 2).toUInt64 <<< 16) ||| ((b 3).toUInt64 <<< 24) |||
          ((b 4).toUInt64 <<< 32) ||| ((b 5).toUInt64 <<< 40) ||| ((b 6).toUInt64 <<< 48) ||| ((b 7).toUInt64 <<< 56)
        let w1 : UInt64 :=
          (b 8).toUInt64 ||| ((b 9).toUInt64 <<< 8) ||| ((b 10).toUInt64 <<< 16) ||| ((b 11).toUInt64 <<< 24) |||
          ((b 12).toUInt64 <<< 32) ||| ((b 13).toUInt64 <<< 40) ||| ((b 14).toUInt64 <<< 48) ||| ((b 15).toUInt64 <<< 56)
        SinterSlot.decodeSlot w0 w1 = some slots[i]
  | 0, [], slots, h => by
    simp only [SinterFunc.decodeSlotsStream, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl, fun _ hi => nomatch hi⟩
  | 0, _ :: _, _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | n + 1, b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
           c0 :: c1 :: c2 :: c3 :: c4 :: c5 :: c6 :: c7 :: rest, slots, h => by
    unfold SinterFunc.decodeSlotsStream at h
    dsimp only at h
    cases hsl : SinterSlot.decodeSlot _ _ with
    | none => rw [hsl] at h; cases h
    | some sl =>
      rw [hsl] at h
      cases htl : SinterFunc.decodeSlotsStream n rest with
      | none => rw [htl] at h; cases h
      | some tl =>
        rw [htl] at h
        simp only [Option.some.injEq] at h
        subst h
        obtain ⟨hLen, hBsLen, hRest⟩ := decodeSlotsStream_getSlot n rest tl htl
        refine ⟨by simp [hLen], by simp [hBsLen]; omega, ?_⟩
        intro i hi
        cases i with
        | zero => simpa using hsl
        | succ i' =>
          have hi' : i' < tl.length := by simpa using hi
          have hr := hRest i' hi'
          rw [show 16 * (i' + 1) = 16 * i' + 16 by omega]
          exact hr
  | _ + 1, [], _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _ + 1, [_], _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _ + 1, [_, _], _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _ + 1, [_, _, _], _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _ + 1, [_, _, _, _], _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _ + 1, [_, _, _, _, _], _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _ + 1, [_, _, _, _, _, _], _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _ + 1, [_, _, _, _, _, _, _], _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _ + 1, [_, _, _, _, _, _, _, _], _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _ + 1, [_, _, _, _, _, _, _, _, _], _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _ + 1, [_, _, _, _, _, _, _, _, _, _], _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _ + 1, [_, _, _, _, _, _, _, _, _, _, _], _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _ + 1, [_, _, _, _, _, _, _, _, _, _, _, _], _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _ + 1, [_, _, _, _, _, _, _, _, _, _, _, _, _], _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _ + 1, [_, _, _, _, _, _, _, _, _, _, _, _, _, _], _, h => by simp [SinterFunc.decodeSlotsStream] at h
  | _ + 1, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, h => by simp [SinterFunc.decodeSlotsStream] at h

/-- Connecting `decodeAllSlots` (used by `CheckNative`) to `getSlot?` (used by `Sem.stepState`). -/
theorem getSlot?_eq_of_decodeAllSlots {fn : SinterFunc} {slots : List SinterSlot}
    (hDec : fn.decodeAllSlots = some slots) (i : Nat) (hi : i < slots.length) :
    fn.getSlot? i = some slots[i] := by
  obtain ⟨hLen, hBsLen, hAt⟩ := decodeSlotsStream_getSlot fn.numOps.toNat fn.opsSlab.data.toList slots hDec
  have hSz : fn.opsSlab.size = 16 * fn.numOps.toNat := by
    change fn.opsSlab.data.size = _; rw [← Array.length_toList, hBsLen]
  have hiOp : i < fn.numOps.toNat := by omega
  have hBound : 16 * (i + 1) ≤ fn.opsSlab.size := by omega
  unfold SinterFunc.getSlot?
  rw [ite_eq_left ⟨hiOp, hBound⟩]
  have hGet (k : Nat) (hk : k < 16) :
      fn.opsSlab.get! (16 * i + k) = fn.opsSlab.data.toList[16 * i + k]?.getD 0 := by
    have hlt : 16 * i + k < fn.opsSlab.size := by omega
    have hltL : 16 * i + k < fn.opsSlab.data.toList.length := by simpa using hlt
    rw [baGetBang_eq_list _ _ hlt, List.getElem?_eq_getElem hltL, Option.getD_some]
  have hW0 : baReadU64LE fn.opsSlab (16 * i) =
      let b (k : Nat) := fn.opsSlab.data.toList[16 * i + k]?.getD 0
      (b 0).toUInt64 ||| ((b 1).toUInt64 <<< 8) ||| ((b 2).toUInt64 <<< 16) ||| ((b 3).toUInt64 <<< 24) |||
      ((b 4).toUInt64 <<< 32) ||| ((b 5).toUInt64 <<< 40) ||| ((b 6).toUInt64 <<< 48) ||| ((b 7).toUInt64 <<< 56) := by
    unfold baReadU64LE baReadU32LE
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    have h0 := hGet 0 (by omega)
    simp only [Nat.add_zero] at h0
    simp only [h0, hGet 1 (by omega), hGet 2 (by omega), hGet 3 (by omega),
               hGet 4 (by omega), hGet 5 (by omega), hGet 6 (by omega), hGet 7 (by omega),
               Nat.add_zero, Nat.add_assoc]
    exact u64_from_u32_le _ _ _ _ _ _ _ _
  have hW1 : baReadU64LE fn.opsSlab (16 * i + 8) =
      let b (k : Nat) := fn.opsSlab.data.toList[16 * i + k]?.getD 0
      (b 8).toUInt64 ||| ((b 9).toUInt64 <<< 8) ||| ((b 10).toUInt64 <<< 16) ||| ((b 11).toUInt64 <<< 24) |||
      ((b 12).toUInt64 <<< 32) ||| ((b 13).toUInt64 <<< 40) ||| ((b 14).toUInt64 <<< 48) ||| ((b 15).toUInt64 <<< 56) := by
    unfold baReadU64LE baReadU32LE
    rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
    simp only [show 16 * i + 8 + 1 = 16 * i + 9 by omega, show 16 * i + 8 + 2 = 16 * i + 10 by omega,
               show 16 * i + 8 + 3 = 16 * i + 11 by omega, show 16 * i + 8 + 4 = 16 * i + 12 by omega,
               show 16 * i + 12 + 1 = 16 * i + 13 by omega, show 16 * i + 12 + 2 = 16 * i + 14 by omega,
               show 16 * i + 12 + 3 = 16 * i + 15 by omega,
               hGet 8 (by omega), hGet 9 (by omega), hGet 10 (by omega), hGet 11 (by omega),
               hGet 12 (by omega), hGet 13 (by omega), hGet 14 (by omega), hGet 15 (by omega)]
    exact u64_from_u32_le _ _ _ _ _ _ _ _
  rw [hW0, hW1]
  exact hAt i hi

#trjitt_verify_axioms getSlot?_eq_of_decodeAllSlots

@[inline] def rdRegAt (regs : Array UInt64) (r : VReg) : UInt64 :=
  if h : r.toNat < regs.size then regs[r.toNat] else 0

@[inline] def wrRegAt (regs : Array UInt64) (r : VReg) (v : UInt64) : Array UInt64 :=
  if r.toNat < regs.size then regs.set! r.toNat v else regs

theorem wrRegAt_size (regs : Array UInt64) (r : VReg) (v : UInt64) :
    (wrRegAt regs r v).size = regs.size := by
  unfold wrRegAt; split <;> simp

theorem rdRegAt_wrRegAt_self (regs : Array UInt64) (r : VReg) (v : UInt64)
    (hr : r.toNat < regs.size) :
    rdRegAt (wrRegAt regs r v) r = v := by
  unfold rdRegAt wrRegAt
  rw [ite_eq_left hr, dite_eq_left (by simp [hr])]
  change (regs.setIfInBounds r.toNat v)[r.toNat]'(by simp [hr]) = v
  simp

theorem rdRegAt_wrRegAt_ne (regs : Array UInt64) {r1 r2 : VReg} (hne : r1 ≠ r2) (v : UInt64) :
    rdRegAt (wrRegAt regs r1 v) r2 = rdRegAt regs r2 := by
  have hneN : r1.toNat ≠ r2.toNat := fun h => hne (UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h))
  unfold rdRegAt wrRegAt
  by_cases h1 : r1.toNat < regs.size
  · rw [ite_eq_left h1]
    by_cases h2 : r2.toNat < regs.size
    · rw [dite_eq_left (by simp [h2]), dite_eq_left h2]
      change (regs.setIfInBounds r1.toNat v)[r2.toNat]'(by simp [h2]) = regs[r2.toNat]'h2
      exact Array.getElem_setIfInBounds_ne h2 hneN
    · rw [dite_eq_right (by simp [h2]), dite_eq_right h2]
  · rw [ite_eq_right h1]

/-- Pure register-file transition for one body slot in the straight-line fragment. -/
def stepBodyRegs (regs : Array UInt64) (sl : SinterSlot) : Array UInt64 :=
  match sl with
  | .const64 .i64 dst imm => wrRegAt regs dst imm
  | .mov .i64 dst src => wrRegAt regs dst (rdRegAt regs src)
  | .alu op dst s1 s2 =>
    let a := rdRegAt regs s1
    let b := rdRegAt regs s2
    let v := match op with
      | .add64 => a + b
      | .sub64 => a - b
      | .and64 => a &&& b
      | .or64  => a ||| b
      | .xor64 => a ^^^ b
      | _      => a
    wrRegAt regs dst v
  | .aluImm op dst s1 imm32 =>
    let a := rdRegAt regs s1
    let imm64 := UInt64.ofBitVec ((Int32.ofBitVec imm32.toBitVec).toBitVec.signExtend 64)
    let v := match op with
      | .add64 => a + imm64
      | .sub64 => a - imm64
      | .and64 => a &&& imm64
      | .or64  => a ||| imm64
      | .xor64 => a ^^^ imm64
      | _      => a
    wrRegAt regs dst v
  | .observePt _ _ => regs
  | _ => regs

theorem stepBodyRegs_size (regs : Array UInt64) (sl : SinterSlot) :
    (stepBodyRegs regs sl).size = regs.size := by
  cases sl <;> try rfl
  case const64 ty _ _ => cases ty <;> simp [stepBodyRegs, wrRegAt_size]
  case mov ty _ _ => cases ty <;> simp [stepBodyRegs, wrRegAt_size]
  case alu => simp [stepBodyRegs, wrRegAt_size]
  case aluImm => simp [stepBodyRegs, wrRegAt_size]

def evalBodyRegs : List SinterSlot → Array UInt64 → Array UInt64
  | [], regs => regs
  | sl :: rest, regs => evalBodyRegs rest (stepBodyRegs regs sl)

theorem evalBodyRegs_size (sls : List SinterSlot) (regs : Array UInt64) :
    (evalBodyRegs sls regs).size = regs.size := by
  induction sls generalizing regs with
  | nil => rfl
  | cons sl rest ih => rw [evalBodyRegs, ih, stepBodyRegs_size]

#trjitt_verify_axioms wrRegAt_size
#trjitt_verify_axioms rdRegAt_wrRegAt_self
#trjitt_verify_axioms rdRegAt_wrRegAt_ne
#trjitt_verify_axioms stepBodyRegs_size
#trjitt_verify_axioms evalBodyRegs_size

/-- Relating `Sinter.Ir.stepState` on a straight-line body slot to `stepBodyRegs`. -/
private theorem stepState_bodySlot {m : SinterModule} {st : ExecState} {sl : SinterSlot}
    (hf : st.funcId.toNat < m.funcs.size)
    (hb : st.blkId.toNat < m.funcs[st.funcId.toNat].blocks.size)
    (hslot : m.funcs[st.funcId.toNat].getSlot? st.pc.toNat = some sl)
    (hok : isIsaSimBodySlot sl = true) :
    ∃ st', stepState m st = some (.next st') ∧
      st'.funcId = st.funcId ∧ st'.blkId = st.blkId ∧
      st'.pc = st.pc + 1 ∧ st'.regs = stepBodyRegs st.regs sl ∧
      st'.frames = st.frames := by
  unfold stepState
  rw [dite_eq_left hf, dite_eq_left hb, hslot]
  cases sl with
  | const64 ty dst imm =>
    cases ty <;> simp [isIsaSimBodySlot] at hok
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | mov ty dst src =>
    cases ty <;> simp [isIsaSimBodySlot] at hok
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | alu op dst s1 s2 =>
    cases op <;> simp [isIsaSimBodySlot, isStraightlineAluOp] at hok <;>
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | aluImm op dst s1 imm32 =>
    cases op <;> simp [isIsaSimBodySlot, isStraightlineAluOp] at hok <;>
      exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | observePt obsId tok =>
    exact ⟨_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | _ => simp [isIsaSimBodySlot] at hok

/-- Relating `runSteps` over `bodySlots ++ [.ret .i64 valReg tok]` to `evalBodyRegs`. -/
private theorem runSteps_straightline_ret {m : SinterModule} {fn : SinterFunc}
    {valReg tok : VReg} {allSlots : List SinterSlot}
    (hf : m.entryFunc.toNat < m.funcs.size)
    (hfn : m.funcs[m.entryFunc.toNat] = fn)
    (hb : 0 < fn.blocks.size)
    (hDec : fn.decodeAllSlots = some allSlots)
    (hLt32 : allSlots.length < 2 ^ 32) :
    ∀ (bodySlots : List SinterSlot) (pc : Nat) (st : ExecState) (fuel : Nat)
      (rv : UInt64) (arenas' : Array ArenaView) (snaps : List ObserveSnap),
      allSlots.drop pc = bodySlots ++ [.ret .i64 valReg tok] →
      bodySlots.all isIsaSimBodySlot = true →
      st.funcId = m.entryFunc →
      st.blkId = 0 →
      st.pc.toNat = pc →
      st.frames = [] →
      runSteps fuel m st = some (.returned rv arenas' snaps) →
      rv = rdRegAt (evalBodyRegs bodySlots st.regs) valReg
  | [], pc, st, fuel, rv, arenas', snaps, hDrop, _, hF, hB, hPc, hFr, hRun => by
    have hlt : pc < allSlots.length := by
      have hlen := congrArg List.length hDrop
      simp at hlen; omega
    have hAt : allSlots[pc] = .ret .i64 valReg tok := by
      have h0 := congrArg List.head? hDrop
      rw [List.head?_drop, List.getElem?_eq_getElem hlt] at h0
      exact Option.some.inj h0
    have hSlot : (m.funcs[st.funcId.toNat]'(by rwa [hF])).getSlot? st.pc.toNat = some (.ret .i64 valReg tok) := by
      have h1 : m.funcs[st.funcId.toNat]'(by rwa [hF]) = fn := by simpa [hF] using hfn
      rw [h1, hPc, getSlot?_eq_of_decodeAllSlots hDec pc hlt, hAt]
    cases fuel with
    | zero => simp [runSteps] at hRun
    | succ fuel' =>
      unfold runSteps at hRun
      have hStep : stepState m st = some (.returned (rdRegAt st.regs valReg) st.arenas st.snaps) := by
        unfold stepState
        have hf' : st.funcId.toNat < m.funcs.size := by rwa [hF]
        have hb' : st.blkId.toNat < m.funcs[st.funcId.toNat].blocks.size := by
          have h1 : m.funcs[st.funcId.toNat] = fn := by simpa [hF] using hfn
          rw [h1, hB]; exact hb
        rw [dite_eq_left hf', dite_eq_left hb', hSlot]
        rw [hFr]; rfl
      rw [hStep] at hRun
      cases hRun
      rfl
  | sl :: rest, pc, st, fuel, rv, arenas', snaps, hDrop, hAllOk, hF, hB, hPc, hFr, hRun => by
    have hlt : pc < allSlots.length := by
      have hlen := congrArg List.length hDrop
      simp at hlen; omega
    have hAt : allSlots[pc] = sl := by
      have h0 := congrArg List.head? hDrop
      rw [List.head?_drop, List.getElem?_eq_getElem hlt] at h0
      exact Option.some.inj h0
    have hDrop' : allSlots.drop (pc + 1) = rest ++ [.ret .i64 valReg tok] := by
      have hcons : allSlots.drop pc = allSlots[pc] :: allSlots.drop (pc + 1) :=
        List.drop_eq_getElem_cons hlt
      rw [hcons, hAt] at hDrop
      exact (List.cons.inj hDrop).2
    simp only [List.all_cons, Bool.and_eq_true] at hAllOk
    have hf' : st.funcId.toNat < m.funcs.size := by rwa [hF]
    have hb' : st.blkId.toNat < m.funcs[st.funcId.toNat].blocks.size := by
      have h1 : m.funcs[st.funcId.toNat] = fn := by simpa [hF] using hfn
      rw [h1, hB]; exact hb
    have hSlot : m.funcs[st.funcId.toNat].getSlot? st.pc.toNat = some sl := by
      have h1 : m.funcs[st.funcId.toNat] = fn := by simpa [hF] using hfn
      rw [h1, hPc, getSlot?_eq_of_decodeAllSlots hDec pc hlt, hAt]
    obtain ⟨st', hStep, hF', hB', hPc', hRegs', hFr'⟩ :=
      stepState_bodySlot hf' hb' hSlot hAllOk.1
    cases fuel with
    | zero => simp [runSteps] at hRun
    | succ fuel' =>
      unfold runSteps at hRun
      rw [hStep] at hRun
      have hPcNat' : st'.pc.toNat = pc + 1 := by
        rw [hPc', UInt32.toNat_add, hPc, show (1 : UInt32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
      have hRec := runSteps_straightline_ret hf hfn hb hDec hLt32
        rest (pc + 1) st' fuel' rv arenas' snaps hDrop' hAllOk.2
        (hF'.trans hF) (hB'.trans hB) hPcNat' (hFr'.trans hFr) hRun
      simpa [evalBodyRegs, hRegs'] using hRec

/-! ### 2. ARM64 (`LNSym` / `Arm.Exec`) Universal Compositional Simulation -/

/-- Existential multi-step reachability over `runArm64Steps`. -/
def Arm64Reach (s : ArmState) (P : ArmState → Prop) : Prop :=
  ∃ n, P (runArm64Steps n s)

theorem Arm64Reach.refl {s : ArmState} {P : ArmState → Prop} (h : P s) : Arm64Reach s P :=
  ⟨0, h⟩

theorem Arm64Reach.one {s : ArmState} {P : ArmState → Prop} (h : P (stepi s)) : Arm64Reach s P :=
  ⟨1, h⟩

theorem Arm64Reach.mono {s : ArmState} {P Q : ArmState → Prop}
    (h : Arm64Reach s P) (himp : ∀ s', P s' → Q s') : Arm64Reach s Q :=
  let ⟨n, hn⟩ := h; ⟨n, himp _ hn⟩

theorem Arm64Reach.trans {s : ArmState} {P Q : ArmState → Prop}
    (h1 : Arm64Reach s P) (h2 : ∀ s', P s' → Arm64Reach s' Q) : Arm64Reach s Q := by
  obtain ⟨n1, hP⟩ := h1
  obtain ⟨n2, hQ⟩ := h2 _ hP
  exact ⟨n1 + n2, by rw [runArm64Steps_add]; exact hQ⟩

#trjitt_verify_axioms Arm64Reach.refl
#trjitt_verify_axioms Arm64Reach.one
#trjitt_verify_axioms Arm64Reach.mono
#trjitt_verify_axioms Arm64Reach.trans

/-- 4-byte little-endian ARM64 machine-word footprint loaded in `s.program` starting at `base`. -/
def ArmBytesAt (s : ArmState) (base : Nat) (bs : List UInt8) : Prop :=
  base % 4 = 0 ∧ bs.length % 4 = 0 ∧
  ∀ (k : Nat), 4 * k + 4 ≤ bs.length →
    let b0 := bs[4 * k]?.getD 0
    let b1 := bs[4 * k + 1]?.getD 0
    let b2 := bs[4 * k + 2]?.getD 0
    let b3 := bs[4 * k + 3]?.getD 0
    let w : UInt32 := b0.toUInt32 ||| (b1.toUInt32 <<< 8) ||| (b2.toUInt32 <<< 16) ||| (b3.toUInt32 <<< 24)
    fetch_inst (BitVec.ofNat 64 (base + 4 * k)) s = some w.toBitVec

theorem ArmBytesAt.of_program_eq {s1 s2 : ArmState} {base : Nat} {bs : List UInt8}
    (h : ArmBytesAt s1 base bs) (hp : s2.program = s1.program) : ArmBytesAt s2 base bs := by
  refine ⟨h.1, h.2.1, fun k hk => ?_⟩
  have h1 := h.2.2 k hk
  unfold fetch_inst at h1 ⊢
  rwa [hp]

theorem ArmBytesAt.of_w {s : ArmState} {base : Nat} {bs : List UInt8}
    {fld : StateField} {v : state_value fld}
    (h : ArmBytesAt s base bs) : ArmBytesAt (w fld v s) base bs :=
  h.of_program_eq w_program

theorem ArmBytesAt.of_write_mem_bytes {s : ArmState} {base : Nat} {bs : List UInt8}
    {n : Nat} {addr : BitVec 64} {v : BitVec (n * 8)}
    (h : ArmBytesAt s base bs) : ArmBytesAt (write_mem_bytes n addr v s) base bs :=
  h.of_program_eq (write_mem_bytes_program addr v)

theorem ArmBytesAt.append_left {s : ArmState} {base : Nat} {bs1 bs2 : List UInt8}
    (h : ArmBytesAt s base (bs1 ++ bs2)) (h4 : bs1.length % 4 = 0) :
    ArmBytesAt s base bs1 := by
  refine ⟨h.1, h4, fun k hk => ?_⟩
  have hk' : 4 * k + 4 ≤ (bs1 ++ bs2).length := by simp; omega
  have hAt := h.2.2 k hk'
  have hget (j : Nat) (hj : j < 4) : (bs1 ++ bs2)[4 * k + j]? = bs1[4 * k + j]? :=
    List.getElem?_append_left (by omega)
  have h0 := hget 0 (by omega)
  simp only [Nat.add_zero] at h0
  simpa only [h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)] using hAt

theorem ArmBytesAt.append_right {s : ArmState} {base : Nat} {bs1 bs2 : List UInt8}
    (h : ArmBytesAt s base (bs1 ++ bs2)) (h4 : bs1.length % 4 = 0) :
    ArmBytesAt s (base + bs1.length) bs2 := by
  have h42 : bs2.length % 4 = 0 := by
    have hsum := h.2.1; rw [List.length_append] at hsum; omega
  refine ⟨by have := h.1; omega, h42, fun k hk => ?_⟩
  let q := bs1.length / 4
  have hq : 4 * q = bs1.length := by omega
  have hk' : 4 * (q + k) + 4 ≤ (bs1 ++ bs2).length := by simp; omega
  have hAt := h.2.2 (q + k) hk'
  have hget (j : Nat) (hj : j < 4) : (bs1 ++ bs2)[4 * (q + k) + j]? = bs2[4 * k + j]? := by
    rw [List.getElem?_append_right (by omega)]
    congr 1; omega
  have haddr : base + 4 * (q + k) = base + bs1.length + 4 * k := by omega
  have h0 := hget 0 (by omega)
  simp only [Nat.add_zero] at h0
  simpa only [haddr, h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)] using hAt

private theorem u32_of_wBytes (w : UInt32) :
    let bs := Arm64.wBytes w
    let b (i : Nat) := bs[i]?.getD 0
    ((b 0).toUInt32 ||| ((b 1).toUInt32 <<< 8) ||| ((b 2).toUInt32 <<< 16) ||| ((b 3).toUInt32 <<< 24)) = w := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hff : ∀ k : Nat, k < 8 → (0xFF#32).getLsbD k = true := by
    intro k hk
    change (BitVec.allOnes 8 |>.setWidth 32).getLsbD k = true
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, hk, show k < 32 by omega,
      decide_true, Bool.true_and]
  simp only [Arm64.wBytes, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
             UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, UInt8.toBitVec_toUInt32,
             UInt32.toBitVec_toUInt8, UInt32.toBitVec_and, UInt32.toBitVec_shiftRight,
             BitVec.getLsbD_or, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_and]
  by_cases h : i < 8
  · simp [h, hi, show i < 16 by omega, show i < 24 by omega, hff i h]
  by_cases h' : i < 16
  · simp (disch := omega) [h, hi, h', show i < 24 by omega]
    intro _; exact hff (i - 8) (by omega)
  by_cases h'' : i < 24
  · simp (disch := omega) [h, hi, h', h'']
    intro _; exact hff (i - 16) (by omega)
  · simp (disch := omega) [h, hi, h', h'']
    intro _; exact hff (i - 24) (by omega)

theorem ArmBytesAt.head_wBytes {s : ArmState} {base : Nat} {w : UInt32} {rest : List UInt8}
    (h : ArmBytesAt s base (Arm64.wBytes w ++ rest)) :
    fetch_inst (BitVec.ofNat 64 base) s = some w.toBitVec ∧
    ArmBytesAt s (base + 4) rest := by
  have hlen4 : (Arm64.wBytes w).length = 4 := rfl
  have hL := h.append_left (by rw [hlen4])
  have hR := h.append_right (by rw [hlen4])
  rw [hlen4] at hR
  refine ⟨?_, hR⟩
  have h0 := hL.2.2 0 (by rw [hlen4]; decide)
  simp only [Nat.mul_zero, Nat.add_zero] at h0
  rw [u32_of_wBytes] at h0
  exact h0

theorem ArmBytesAt.single_wBytes {s : ArmState} {base : Nat} {w : UInt32}
    (h : ArmBytesAt s base (Arm64.wBytes w)) :
    fetch_inst (BitVec.ofNat 64 base) s = some w.toBitVec := by
  have h0 := h.2.2 0 (by simp [Arm64.wBytes])
  simp only [Nat.mul_zero, Nat.add_zero] at h0
  rw [u32_of_wBytes] at h0
  exact h0

/-- Any 4-byte-aligned `ByteArray` `< 2^64` satisfies `ArmBytesAt` under `Scalar.armImage`. -/
theorem ArmBytesAt.of_armImage (s : ArmState) (code : ByteArray)
    (hAlign : code.size % 4 = 0) (hSz : code.size < 2 ^ 64) :
    ArmBytesAt (set_program s (Scalar.armImage code)) 0 code.data.toList := by
  have hLenEq : code.data.toList.length = code.size := Array.length_toList
  refine ⟨rfl, by rw [hLenEq]; exact hAlign, fun k hk => ?_⟩
  rw [hLenEq] at hk
  have hkDiv : k < code.size / 4 := by omega
  -- Helper: `Program.find?` on `List.map (fun i => (BitVec.ofNat 64 (4*i), f i)) (List.range n)`
  have hFindRange : ∀ (n : Nat) (f : Nat → BitVec 32) (j : Nat),
      4 * n < 2 ^ 64 → j < n →
      Map.find? ((List.range n).map fun i => (BitVec.ofNat 64 (4 * i), f i)) (BitVec.ofNat 64 (4 * j)) =
        some (f j) := by
    intro n f j h4n hj
    have hGen : ∀ (start len : Nat),
        4 * (start + len) < 2 ^ 64 → start ≤ j → j < start + len →
        Map.find? ((List.range' start len).map fun i => (BitVec.ofNat 64 (4 * i), f i))
          (BitVec.ofNat 64 (4 * j)) = some (f j) := by
      intro start len
      induction len generalizing start with
      | zero => intros; omega
      | succ len' ih =>
        intro hB hLo hHi
        rw [List.range'_succ, List.map_cons]
        unfold Map.find?
        by_cases hEq : start = j
        · subst hEq; simp
        · have hNe : BitVec.ofNat 64 (4 * start) ≠ BitVec.ofNat 64 (4 * j) := by
            intro hc
            have hn := congrArg BitVec.toNat hc
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 4 * j < 2 ^ 64),
                       Nat.mod_eq_of_lt (by omega : 4 * start < 2 ^ 64)] at hn
            omega
          rw [ite_eq_right hNe]
          exact ih (start + 1) (by omega) (by omega) (by omega)
    rw [List.range_eq_range']
    exact hGen 0 n (by omega) (Nat.zero_le _) (by omega)
  have hFetch : fetch_inst (BitVec.ofNat 64 (0 + 4 * k)) (set_program s (Scalar.armImage code)) =
      some (baReadU32LE code (4 * k)).toBitVec := by
    simp only [Nat.zero_add, fetch_inst, set_program, Scalar.armImage]
    exact hFindRange (code.size / 4) (fun i => (baReadU32LE code (4 * i)).toBitVec) k (by omega) hkDiv
  rw [hFetch]
  congr 1
  apply congrArg UInt32.toBitVec
  unfold baReadU32LE
  rw [ite_eq_left hk]
  have hget (j : Nat) (hj : j < 4) :
      code.get! (4 * k + j) = code.data.toList[4 * k + j]?.getD 0 := by
    have hlt : 4 * k + j < code.size := by omega
    have hltL : 4 * k + j < code.data.toList.length := by simpa using hlt
    rw [baGetBang_eq_list _ _ hlt, List.getElem?_eq_getElem hltL, Option.getD_some]
  have h0 := hget 0 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [h0, hget 1 (by omega), hget 2 (by omega), hget 3 (by omega)]

#trjitt_verify_axioms ArmBytesAt.of_program_eq
#trjitt_verify_axioms ArmBytesAt.of_w
#trjitt_verify_axioms ArmBytesAt.of_write_mem_bytes
#trjitt_verify_axioms ArmBytesAt.append_left
#trjitt_verify_axioms ArmBytesAt.append_right
#trjitt_verify_axioms ArmBytesAt.head_wBytes
#trjitt_verify_axioms ArmBytesAt.single_wBytes
#trjitt_verify_axioms ArmBytesAt.of_armImage

/-! ### 2a. ARM64 8-Byte & 16-Byte Stack Memory Read/Write Lemmas -/

private theorem mem_read8_write8_same (m : _root_.Memory) (base : BitVec 64) (v : BitVec 64)
    (hBound : base.toNat + 8 ≤ 2 ^ 64) :
    (m.write_bytes 8 base v).read_bytes 8 base = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hSmall : (BitVec.ofNat 64 (i / 8)).toNat = i / 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAddr : (base + BitVec.ofNat 64 (i / 8)).toNat = base.toNat + i / 8 := by
    rw [BitVec.toNat_add, hSmall, Nat.mod_eq_of_lt (by omega)]
  rw [Memory.getLsbD_read_bytes (by decide),
      Memory.write_bytes_eq_extractLsByte (by omega) (by omega) hBound,
      BitVec.add_comm base, BitVec.add_sub_cancel, hSmall]
  simp [hi, BitVec.getLsbD_extractLsByte, show i % 8 ≤ 7 by omega, show i / 8 * 8 + i % 8 = i by omega]

private theorem mem_read_write_disjoint (m : _root_.Memory) (n1 n2 : Nat)
    (a1 a2 : BitVec 64) (v : BitVec (n1 * 8))
    (_hn1 : n1 ≤ 2 ^ 64) (hn2 : n2 ≤ 2 ^ 64)
    (hb1 : a1.toNat + n1 ≤ 2 ^ 64) (hb2 : a2.toNat + n2 ≤ 2 ^ 64)
    (hDisj : a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat) :
    (m.write_bytes n1 a1 v).read_bytes n2 a2 = m.read_bytes n2 a2 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hSmall : (BitVec.ofNat 64 (i / 8)).toNat = i / 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAddr : (a2 + BitVec.ofNat 64 (i / 8)).toNat = a2.toNat + i / 8 := by
    rw [BitVec.toNat_add, hSmall, Nat.mod_eq_of_lt (by omega)]
  rw [Memory.getLsbD_read_bytes hn2, Memory.getLsbD_read_bytes hn2]
  rcases hDisj with h1 | h2
  · rw [Memory.write_bytes_eq_of_ge (by omega) hb1]
  · rw [Memory.write_bytes_eq_of_le (by omega) hb1]

private theorem mem_read16_write16_pair (m : _root_.Memory) (base : BitVec 64) (v1 v2 : BitVec 64)
    (hBound : base.toNat + 16 ≤ 2 ^ 64) :
    ((m.write_bytes 16 base (v2 ++ v1)).read_bytes 16 base).extractLsb' 0 64 = v1 ∧
    ((m.write_bytes 16 base (v2 ++ v1)).read_bytes 16 base).extractLsb' 64 64 = v2 := by
  have hFull : (m.write_bytes 16 base (v2 ++ v1)).read_bytes 16 base = v2 ++ v1 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hSmall : (BitVec.ofNat 64 (i / 8)).toNat = i / 8 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hAddr : (base + BitVec.ofNat 64 (i / 8)).toNat = base.toNat + i / 8 := by
      rw [BitVec.toNat_add, hSmall, Nat.mod_eq_of_lt (by omega)]
    rw [Memory.getLsbD_read_bytes (by decide),
        Memory.write_bytes_eq_extractLsByte (by omega) (by omega) hBound,
        BitVec.add_comm base, BitVec.add_sub_cancel, hSmall]
    simp [hi, BitVec.getLsbD_extractLsByte, show i % 8 ≤ 7 by omega, show i / 8 * 8 + i % 8 = i by omega]
  rw [hFull]
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', Nat.zero_add, BitVec.getLsbD_append]
    simp [hi]
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [hi]

/-! ### 2b. The 9 Universal ARM64 Primitive Instruction Step Lemmas -/

private theorem u32_rField_toBitVec (r : Arm64.AReg) (hr : r.toNat < 32) :
    ((r &&& 31).toUInt32).toBitVec = (BitVec.ofNat 5 r.toNat).setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [UInt32.toNat_toBitVec, UInt8.toNat_toUInt32, UInt8.toNat_and,
             show (31 : UInt8).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
             BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt (by omega)]

private theorem arm_physGprOf_lt_31 (p : UInt8) : (Arm64.physGprOf p).toNat < 31 := by
  unfold Arm64.physGprOf
  by_cases h : p < 12
  · simp only [h, ↓reduceIte]
    have hp : p.toNat < 12 := by simpa [UInt8.lt_iff_toNat_lt] using h
    rw [UInt8.toNat_add, show (1 : UInt8).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [h, ↓reduceIte]
    have hand : ((p - 12) &&& 3).toNat ≤ 3 := by
      rw [UInt8.toNat_and, show (3 : UInt8).toNat = 3 from rfl]; exact Nat.and_le_right
    rw [UInt8.toNat_add, show (20 : UInt8).toNat = 20 from rfl, Nat.mod_eq_of_lt (by omega)]; omega

private theorem arm_physGprOf_ne_scratch (p : UInt8) :
    Arm64.physGprOf p ≠ 0 ∧ Arm64.physGprOf p ≠ 13 ∧ Arm64.physGprOf p ≠ 14 ∧
    Arm64.physGprOf p ≠ 15 ∧ Arm64.physGprOf p ≠ 19 ∧ Arm64.physGprOf p ≠ 29 ∧
    Arm64.physGprOf p ≠ 30 ∧ Arm64.physGprOf p ≠ 31 := by
  have all : ∀ i : Fin 256, let q := Arm64.physGprOf i.val.toUInt8
      q ≠ 0 ∧ q ≠ 13 ∧ q ≠ 14 ∧ q ≠ 15 ∧ q ≠ 19 ∧ q ≠ 29 ∧ q ≠ 30 ∧ q ≠ 31 := by
    decide +kernel
  simpa using all ⟨p.toNat, p.toBitVec.isLt⟩

private theorem arm_physGprOf_inj {p1 p2 : UInt8} (h1 : p1.toNat < 16) (h2 : p2.toNat < 16)
    (heq : Arm64.physGprOf p1 = Arm64.physGprOf p2) : p1 = p2 := by
  have inj : ∀ i j : Fin 16, Arm64.physGprOf i.val.toUInt8 = Arm64.physGprOf j.val.toUInt8 →
      i.val.toUInt8 = j.val.toUInt8 := by decide +kernel
  simpa using inj ⟨_, h1⟩ ⟨_, h2⟩ (by simpa using heq)

/-- Decode `encAddSubImm true isSub rd rn imm12` for any `rd, rn < 32` and `imm12 < 4096`. -/
private theorem decode_arm_addSubImm64 (isSub : Bool) (rd rn : Arm64.AReg) (imm12 : UInt32)
    (hrd : rd.toNat < 32) (hrn : rn.toNat < 32) (himm : imm12.toNat < 4096) :
    decode_raw_inst (Arm64.encAddSubImm true isSub rd rn imm12).toBitVec =
      some (.DPI (.Add_sub_imm {
        sf := 1#1, op := if isSub then 1#1 else 0#1, S := 0#1, sh := 0#1,
        imm12 := BitVec.ofNat 12 imm12.toNat,
        Rn := BitVec.ofNat 5 rn.toNat, Rd := BitVec.ofNat 5 rd.toNat })) := by
  have h12 : (imm12 &&& 0xFFF).toBitVec = (BitVec.ofNat 12 imm12.toNat).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [UInt32.toNat_toBitVec, UInt32.toNat_and, show (0xFFF : UInt32).toNat = 2 ^ 12 - 1 from rfl,
               Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt himm, Nat.mod_eq_of_lt (by omega)]
  have hrdBv := u32_rField_toBitVec rd hrd
  have hrnBv := u32_rField_toBitVec rn hrn
  cases isSub
  · have hEq : (Arm64.encAddSubImm true false rd rn imm12).toBitVec =
        (0x91000000#32 ||| ((BitVec.ofNat 12 imm12.toNat).setWidth 32 <<< 10) |||
         ((BitVec.ofNat 5 rn.toNat).setWidth 32 <<< 5) ||| (BitVec.ofNat 5 rd.toNat).setWidth 32) := by
      change ((0x91000000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) |||
        ((rn &&& 31).toUInt32 <<< 5) ||| (rd &&& 31).toUInt32).toBitVec = _
      simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
                 h12, hrdBv, hrnBv]
      rfl
    rw [hEq]
    generalize BitVec.ofNat 12 imm12.toNat = i12
    generalize BitVec.ofNat 5 rn.toNat = rnv
    generalize BitVec.ofNat 5 rd.toNat = rdv
    trjitt_lnsym_decode
  · have hEq : (Arm64.encAddSubImm true true rd rn imm12).toBitVec =
        (0xD1000000#32 ||| ((BitVec.ofNat 12 imm12.toNat).setWidth 32 <<< 10) |||
         ((BitVec.ofNat 5 rn.toNat).setWidth 32 <<< 5) ||| (BitVec.ofNat 5 rd.toNat).setWidth 32) := by
      change ((0xD1000000 : UInt32) ||| ((imm12 &&& 0xFFF) <<< 10) |||
        ((rn &&& 31).toUInt32 <<< 5) ||| (rd &&& 31).toUInt32).toBitVec = _
      simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft,
                 h12, hrdBv, hrnBv]
      rfl
    rw [hEq]
    generalize BitVec.ofNat 12 imm12.toNat = i12
    generalize BitVec.ofNat 5 rn.toNat = rnv
    generalize BitVec.ofNat 5 rd.toNat = rdv
    trjitt_lnsym_decode

/-- Decode `ORR Xd, XZR, Xm` (`encMov64` when `rd ≠ rm`, `rd < 31`, `rm < 31`). -/
private theorem decode_arm_mov64 (rd rm : Arm64.AReg)
    (hrd : rd.toNat < 31) (hrm : rm.toNat < 31) :
    decode_raw_inst ((0xAA0003E0 : UInt32) ||| ((rm &&& 31).toUInt32 <<< 16) ||| (rd &&& 31).toUInt32).toBitVec =
      some (.DPR (.Logical_shifted_reg {
        sf := 1#1, opc := 0b01#2, shift := 0b00#2, N := 0#1,
        Rm := BitVec.ofNat 5 rm.toNat, imm6 := 0#6, Rn := 31#5, Rd := BitVec.ofNat 5 rd.toNat })) := by
  have hrdBv := u32_rField_toBitVec rd (by omega)
  have hrmBv := u32_rField_toBitVec rm (by omega)
  have hEq : ((0xAA0003E0 : UInt32) ||| ((rm &&& 31).toUInt32 <<< 16) ||| (rd &&& 31).toUInt32).toBitVec =
      (0xAA0003E0#32 ||| ((BitVec.ofNat 5 rm.toNat).setWidth 32 <<< 16) |||
       (BitVec.ofNat 5 rd.toNat).setWidth 32) := by
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, hrdBv, hrmBv]
    rfl
  rw [hEq]
  generalize BitVec.ofNat 5 rm.toNat = rmv
  generalize BitVec.ofNat 5 rd.toNat = rdv
  trjitt_lnsym_decode

/-- Decode `MOVZ Xd, #h0` (`hw = 0`). -/
private theorem decode_arm_movz0 (rd : Arm64.AReg) (h0 : UInt32)
    (hrd : rd.toNat < 31) (hh : h0.toNat < 65536) :
    decode_raw_inst ((0xD2800000 : UInt32) ||| (h0 <<< 5) ||| (rd &&& 31).toUInt32).toBitVec =
      some (.DPI (.Move_wide_imm {
        sf := 1#1, opc := 0b10#2, hw := 0#2,
        imm16 := BitVec.ofNat 16 h0.toNat, Rd := BitVec.ofNat 5 rd.toNat })) := by
  have hrdBv := u32_rField_toBitVec rd (by omega)
  have hhBv : h0.toBitVec = (BitVec.ofNat 16 h0.toNat).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh, Nat.mod_eq_of_lt (by omega : h0.toNat < 2 ^ 32)]
  have hEq : ((0xD2800000 : UInt32) ||| (h0 <<< 5) ||| (rd &&& 31).toUInt32).toBitVec =
      (0xD2800000#32 ||| ((BitVec.ofNat 16 h0.toNat).setWidth 32 <<< 5) |||
       (BitVec.ofNat 5 rd.toNat).setWidth 32) := by
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, hhBv, hrdBv]
    rfl
  rw [hEq]
  generalize BitVec.ofNat 16 h0.toNat = hv
  generalize BitVec.ofNat 5 rd.toNat = rdv
  trjitt_lnsym_decode

/-- Decode `MOVK Xd, #hk, LSL #(16 * hw)` for `hw < 4`. -/
private theorem decode_arm_movk (rd : Arm64.AReg) (hw hk : UInt32)
    (hrd : rd.toNat < 31) (hhw : hw.toNat < 4) (hhk : hk.toNat < 65536) :
    decode_raw_inst ((0xF2800000 : UInt32) ||| (hw <<< 21) ||| (hk <<< 5) ||| (rd &&& 31).toUInt32).toBitVec =
      some (.DPI (.Move_wide_imm {
        sf := 1#1, opc := 0b11#2, hw := BitVec.ofNat 2 hw.toNat,
        imm16 := BitVec.ofNat 16 hk.toNat, Rd := BitVec.ofNat 5 rd.toNat })) := by
  have hrdBv := u32_rField_toBitVec rd (by omega)
  have hhwBv : hw.toBitVec = (BitVec.ofNat 2 hw.toNat).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhw, Nat.mod_eq_of_lt (by omega : hw.toNat < 2 ^ 32)]
  have hhkBv : hk.toBitVec = (BitVec.ofNat 16 hk.toNat).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhk, Nat.mod_eq_of_lt (by omega : hk.toNat < 2 ^ 32)]
  have hEq : ((0xF2800000 : UInt32) ||| (hw <<< 21) ||| (hk <<< 5) ||| (rd &&& 31).toUInt32).toBitVec =
      (0xF2800000#32 ||| ((BitVec.ofNat 2 hw.toNat).setWidth 32 <<< 21) |||
       ((BitVec.ofNat 16 hk.toNat).setWidth 32 <<< 5) |||
       (BitVec.ofNat 5 rd.toNat).setWidth 32) := by
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, hhwBv, hhkBv, hrdBv]
    rfl
  rw [hEq]
  generalize BitVec.ofNat 2 hw.toNat = hwv
  generalize BitVec.ofNat 16 hk.toNat = hkv
  generalize BitVec.ofNat 5 rd.toNat = rdv
  trjitt_lnsym_decode

/-- Decode `LDR/STR Xt, [Xn, #byteOff]` (`encLdr64UOff` / `encStr64UOff`, `byteOff = 8 * k`, `k < 4096`). -/
private theorem decode_arm_ldr64UOff (rt rn : Arm64.AReg) (byteOff : Nat)
    (hrt : rt.toNat < 32) (hrn : rn.toNat < 32) (_hoff : byteOff / 8 < 4096) :
    decode_raw_inst (Arm64.encLdr64UOff rt rn byteOff).toBitVec =
      some (.LDST (.Reg_unsigned_imm {
        size := 0b11#2, V := 0#1, opc := 0b01#2,
        imm12 := BitVec.ofNat 12 (byteOff / 8),
        Rn := BitVec.ofNat 5 rn.toNat, Rt := BitVec.ofNat 5 rt.toNat })) := by
  have hrtBv := u32_rField_toBitVec rt hrt
  have hrnBv := u32_rField_toBitVec rn hrn
  have hiBv : (((byteOff / 8) &&& 0xFFF).toUInt32).toBitVec = (BitVec.ofNat 12 (byteOff / 8)).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [UInt32.toNat_toBitVec, Nat.toUInt32, UInt32.toNat_ofNat',
               show (0xFFF : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
               BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hEq : (Arm64.encLdr64UOff rt rn byteOff).toBitVec =
      (0xF9400000#32 ||| ((BitVec.ofNat 12 (byteOff / 8)).setWidth 32 <<< 10) |||
       ((BitVec.ofNat 5 rn.toNat).setWidth 32 <<< 5) ||| (BitVec.ofNat 5 rt.toNat).setWidth 32) := by
    change ((0xF9400000 : UInt32) ||| (((byteOff / 8) &&& 0xFFF).toUInt32 <<< 10) |||
      ((rn &&& 31).toUInt32 <<< 5) ||| (rt &&& 31).toUInt32).toBitVec = _
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, hiBv, hrnBv, hrtBv]
    rfl
  rw [hEq]
  generalize BitVec.ofNat 12 (byteOff / 8) = iv
  generalize BitVec.ofNat 5 rn.toNat = rnv
  generalize BitVec.ofNat 5 rt.toNat = rtv
  trjitt_lnsym_decode

private theorem decode_arm_str64UOff (rt rn : Arm64.AReg) (byteOff : Nat)
    (hrt : rt.toNat < 32) (hrn : rn.toNat < 32) (_hoff : byteOff / 8 < 4096) :
    decode_raw_inst (Arm64.encStr64UOff rt rn byteOff).toBitVec =
      some (.LDST (.Reg_unsigned_imm {
        size := 0b11#2, V := 0#1, opc := 0b00#2,
        imm12 := BitVec.ofNat 12 (byteOff / 8),
        Rn := BitVec.ofNat 5 rn.toNat, Rt := BitVec.ofNat 5 rt.toNat })) := by
  have hrtBv := u32_rField_toBitVec rt hrt
  have hrnBv := u32_rField_toBitVec rn hrn
  have hiBv : (((byteOff / 8) &&& 0xFFF).toUInt32).toBitVec = (BitVec.ofNat 12 (byteOff / 8)).setWidth 32 := by
    apply BitVec.eq_of_toNat_eq
    simp only [UInt32.toNat_toBitVec, Nat.toUInt32, UInt32.toNat_ofNat',
               show (0xFFF : Nat) = 2 ^ 12 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
               BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hEq : (Arm64.encStr64UOff rt rn byteOff).toBitVec =
      (0xF9000000#32 ||| ((BitVec.ofNat 12 (byteOff / 8)).setWidth 32 <<< 10) |||
       ((BitVec.ofNat 5 rn.toNat).setWidth 32 <<< 5) ||| (BitVec.ofNat 5 rt.toNat).setWidth 32) := by
    change ((0xF9000000 : UInt32) ||| (((byteOff / 8) &&& 0xFFF).toUInt32 <<< 10) |||
      ((rn &&& 31).toUInt32 <<< 5) ||| (rt &&& 31).toUInt32).toBitVec = _
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, hiBv, hrnBv, hrtBv]
    rfl
  rw [hEq]
  generalize BitVec.ofNat 12 (byteOff / 8) = iv
  generalize BitVec.ofNat 5 rn.toNat = rnv
  generalize BitVec.ofNat 5 rt.toNat = rtv
  trjitt_lnsym_decode

/-- Decode `STP Xt, Xt, [SP, #-16]!` for any `rt < 31`. -/
private theorem decode_arm_stp64_pre16 (rt : Arm64.AReg) (hrt : rt.toNat < 31) :
    decode_raw_inst (Arm64.encStp64 3 rt rt Arm64.xsp (-16)).toBitVec =
      some (.LDST (.Reg_pair_pre_indexed {
        opc := 0b10#2, V := 0#1, L := 0#1, imm7 := 126#7,
        Rt2 := BitVec.ofNat 5 rt.toNat, Rn := 31#5, Rt := BitVec.ofNat 5 rt.toNat })) := by
  have hrtBv := u32_rField_toBitVec rt (by omega)
  have hEq : (Arm64.encStp64 3 rt rt Arm64.xsp (-16)).toBitVec =
      (0xA9BF03E0#32 ||| ((BitVec.ofNat 5 rt.toNat).setWidth 32 <<< 10) |||
       (BitVec.ofNat 5 rt.toNat).setWidth 32) := by
    change ((0xA9BF0000 : UInt32) ||| ((rt &&& 31).toUInt32 <<< 10) |||
      0x3E0 ||| (rt &&& 31).toUInt32).toBitVec = _
    rw [UInt32.or_assoc _ _ 0x3E0, UInt32.or_comm _ (0x3E0 : UInt32), ← UInt32.or_assoc _ 0x3E0]
    simp only [UInt32.toBitVec_or, UInt32.toBitVec_shiftLeft, hrtBv]
    rfl
  rw [hEq]
  generalize BitVec.ofNat 5 rt.toNat = rtv
  trjitt_lnsym_decode

open BitVec (partInstall)

private theorem gpr_write (s : ArmState) (i j : BitVec 5) (v : BitVec 64) :
    r (.GPR i) (w (.GPR j) v s) = if i = j then v else r (.GPR i) s := by
  split
  · subst i; exact r_of_w_same
  · exact r_of_w_different (by simp [*])

private theorem mem_write_bytes (n : Nat) (addr : BitVec 64) (val : BitVec (n * 8)) (s : ArmState) :
    (write_mem_bytes n addr val s).mem = s.mem.write_bytes n addr val := by
  rw [Memory.write_mem_bytes_eq_mem_write_bytes]

-- Normalize instruction execution and the projections used by the slot invariant.
local macro "arm_project" : tactic =>
  `(tactic| (simp [exec_inst, state_simp_rules, minimal_theory, bitvec_rules,
      gpr_write, Memory.State.read_mem_bytes_eq_mem_read_bytes,
      mem_write_bytes, BitVec.ofNat_add,
      Arm64.wBytes, Arm64.xsp, Arm64.x29, Arm64.x30, Arm64.x19, Arm64.x20,
      Arm64.x21, Arm64.x22, *] <;> try (intros; rfl)))

/-- Step `encMov64 rd rm` (`rd < 31, rm < 31`). -/
private theorem step_arm_encMov64 (s : ArmState) (pc : Nat) (rd rm : Arm64.AReg)
    (hrd : rd.toNat < 31) (hrm : rm.toNat < 31)
    (herr : read_err s = .None)
    (hpc : read_pc s = BitVec.ofNat 64 pc)
    (hbytes : ArmBytesAt s pc (Arm64.encMov64 rd rm)) :
    Arm64Reach s fun s' =>
      read_err s' = .None ∧
      read_pc s' = BitVec.ofNat 64 (pc + (Arm64.encMov64 rd rm).length) ∧
      s'.program = s.program ∧
      s'.mem = s.mem ∧
      (∀ reg : BitVec 5,
        r (.GPR reg) s' = if reg = BitVec.ofNat 5 rd.toNat then r (.GPR (BitVec.ofNat 5 rm.toNat)) s else r (.GPR reg) s) := by
  unfold Arm64.encMov64 at hbytes ⊢
  by_cases hEq : rd == rm
  · have hEq' : rd = rm := beq_iff_eq.mp hEq
    subst hEq'
    simp only [beq_self_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
    exact Arm64Reach.refl ⟨herr, hpc, rfl, rfl, fun reg => by split <;> grind⟩
  · have hne31d : (rd == Arm64.xsp) = false := beq_eq_false_iff_ne.mpr (fun h => by subst h; simp [Arm64.xsp] at hrd)
    have hne31m : (rm == Arm64.xsp) = false := beq_eq_false_iff_ne.mpr (fun h => by subst h; simp [Arm64.xsp] at hrm)
    simp only [hEq, hne31d, hne31m, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hbytes ⊢
    have hFetch := hbytes.single_wBytes
    have hDec := decode_arm_mov64 rd rm hrd hrm
    have hRdNe31 : BitVec.ofNat 5 rd.toNat ≠ 31#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : rd.toNat < 32)] at this; omega
    have hRmNe31 : BitVec.ofNat 5 rm.toNat ≠ 31#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : rm.toNat < 32)] at this; omega
    have hStep : stepi s = exec_inst (.DPR (.Logical_shifted_reg {
        sf := 1#1, opc := 0b01#2, shift := 0b00#2, N := 0#1,
        Rm := BitVec.ofNat 5 rm.toNat, imm6 := 0#6, Rn := 31#5, Rd := BitVec.ofNat 5 rd.toNat })) s :=
      stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hFetch hDec
    apply Arm64Reach.one
    rw [hStep]
    unfold read_err at herr
    unfold read_pc at hpc
    arm_project

private theorem getLsbD_partInstall16 (start : Nat) (val : BitVec 16) (x : BitVec 64)
    (i : Nat) (hi : i < 64) :
    (partInstall start 16 val x).getLsbD i =
      if start ≤ i ∧ i < start + 16 then val.getLsbD (i - start) else x.getLsbD i := by
  simp only [partInstall, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or, BitVec.getLsbD_and,
             BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
             BitVec.getLsbD_allOnes, hi, decide_true, Bool.true_and,
             show i - start < 64 by omega]
  by_cases h1 : start ≤ i
  · have hlt : ¬ (i < start) := by omega
    by_cases h2 : i - start < 16
    · have h12 : start ≤ i ∧ i < start + 16 := by omega
      simp [hlt, h2, h12]
    · have h12 : ¬ (start ≤ i ∧ i < start + 16) := by omega
      rw [BitVec.getLsbD_of_ge val _ (by omega)]
      simp [hlt, h2, h12]
  · have hlt : i < start := by omega
    have h12 : ¬ (start ≤ i ∧ i < start + 16) := by omega
    simp [hlt, h12]

private theorem step_arm_movz0 (s : ArmState) (pc : Nat) (rd : Arm64.AReg) (h0 : UInt32)
    (hrd : rd.toNat < 31) (hh0 : h0.toNat < 65536)
    (herr : read_err s = .None) (hpc : read_pc s = BitVec.ofNat 64 pc)
    (hfetch : fetch_inst (BitVec.ofNat 64 pc) s =
      some ((0xD2800000 : UInt32) ||| (h0 <<< 5) ||| (rd &&& 31).toUInt32).toBitVec) :
    let s' := stepi s
    read_err s' = .None ∧
    read_pc s' = BitVec.ofNat 64 (pc + 4) ∧
    s'.program = s.program ∧
    s'.mem = s.mem ∧
    (∀ reg : BitVec 5,
      r (.GPR reg) s' = if reg = BitVec.ofNat 5 rd.toNat
        then partInstall 0 16 (BitVec.ofNat 16 h0.toNat) (BitVec.zero 64) else r (.GPR reg) s) := by
  have hRdNe31 : BitVec.ofNat 5 rd.toNat ≠ 31#5 := by
    intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : rd.toNat < 32)] at this; omega
  have hStep := stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch
    (decode_arm_movz0 rd h0 hrd hh0)
  dsimp only
  rw [hStep]
  unfold read_err at herr
  unfold read_pc at hpc
  arm_project

private theorem step_arm_movk_opt (s : ArmState) (pc : Nat) (rd : Arm64.AReg) (hw hk : UInt32)
    (hrd : rd.toNat < 31) (hhw : hw.toNat < 4) (hhk : hk.toNat < 65536)
    (herr : read_err s = .None) (hpc : read_pc s = BitVec.ofNat 64 pc)
    (hbytes : ArmBytesAt s pc
      (if hk == 0 then [] else Arm64.wBytes ((0xF2800000 : UInt32) ||| (hw <<< 21) ||| (hk <<< 5) ||| (rd &&& 31).toUInt32))) :
    Arm64Reach s fun s' =>
      read_err s' = .None ∧
      read_pc s' = BitVec.ofNat 64 (pc + (if hk == 0 then [] else Arm64.wBytes ((0xF2800000 : UInt32) ||| (hw <<< 21) ||| (hk <<< 5) ||| (rd &&& 31).toUInt32)).length) ∧
      s'.program = s.program ∧
      s'.mem = s.mem ∧
      (∀ reg : BitVec 5,
        r (.GPR reg) s' = if reg = BitVec.ofNat 5 rd.toNat
          then (if hk == 0 then r (.GPR (BitVec.ofNat 5 rd.toNat)) s
                else partInstall (16 * hw.toNat) 16 (BitVec.ofNat 16 hk.toNat) (r (.GPR (BitVec.ofNat 5 rd.toNat)) s))
          else r (.GPR reg) s) := by
  by_cases hz : hk == 0
  · simp only [hz, ↓reduceIte, List.length_nil, Nat.add_zero]
    exact Arm64Reach.refl ⟨herr, hpc, rfl, rfl, fun reg => by split <;> grind⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hbytes ⊢
    have hRdNe31 : BitVec.ofNat 5 rd.toNat ≠ 31#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : rd.toNat < 32)] at this; omega
    have hFetch := hbytes.single_wBytes
    have hDec := decode_arm_movk rd hw hk hrd hhw hhk
    have hStep := stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hFetch hDec
    have hPos : (BitVec.ofNat 2 hw.toNat ++ 0#4).toNat = 16 * hw.toNat := by
      simp [BitVec.toNat_append, Nat.mod_eq_of_lt hhw]; omega
    apply Arm64Reach.one
    rw [hStep]
    unfold read_err at herr
    unfold read_pc at hpc
    arm_project

/-- Step `encMovImm64 rd imm` (`rd < 31`, ANY `imm : UInt64`). -/
private theorem step_arm_encMovImm64 (s : ArmState) (pc : Nat) (rd : Arm64.AReg) (imm : UInt64)
    (hrd : rd.toNat < 31)
    (herr : read_err s = .None)
    (hpc : read_pc s = BitVec.ofNat 64 pc)
    (hbytes : ArmBytesAt s pc (Arm64.encMovImm64 rd imm)) :
    Arm64Reach s fun s' =>
      read_err s' = .None ∧
      read_pc s' = BitVec.ofNat 64 (pc + (Arm64.encMovImm64 rd imm).length) ∧
      s'.program = s.program ∧
      s'.mem = s.mem ∧
      (∀ reg : BitVec 5,
        r (.GPR reg) s' = if reg = BitVec.ofNat 5 rd.toNat then imm.toBitVec else r (.GPR reg) s) := by
  let h0 := (imm &&& 0xFFFF).toUInt32
  let h1 := ((imm >>> 16) &&& 0xFFFF).toUInt32
  let h2 := ((imm >>> 32) &&& 0xFFFF).toUInt32
  let h3 := ((imm >>> 48) &&& 0xFFFF).toUInt32
  have hChunkLt : ∀ (x : UInt64), ((x &&& 0xFFFF).toUInt32).toNat < 65536 := by
    intro x
    rw [UInt64.toNat_toUInt32, UInt64.toNat_and, show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    have hm := Nat.mod_lt x.toNat (show 0 < 2 ^ 16 by decide)
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hm
  have hBitChunk : ∀ (sh : Nat), sh < 64 → ∀ (i : Nat), i < 16 →
      (BitVec.ofNat 16 (((imm >>> sh.toUInt64) &&& 0xFFFF).toUInt32).toNat).getLsbD i =
        imm.toBitVec.getLsbD (sh + i) := by
    intro sh hsh i hi
    have hsh64 : sh.toUInt64.toNat % 64 = sh := by
      rw [Nat.toUInt64, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : sh < 2 ^ 64),
          Nat.mod_eq_of_lt hsh]
    simp only [BitVec.getLsbD_ofNat, UInt64.toNat_toUInt32, UInt64.toNat_and,
               show (0xFFFF : UInt64).toNat = 2 ^ 16 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
               UInt64.toNat_shiftRight, hsh64]
    have hm := Nat.mod_lt (imm.toNat >>> sh) (show 0 < 2 ^ 16 by decide)
    rw [Nat.mod_eq_of_lt (by omega : (imm.toNat >>> sh) % 2 ^ 16 < 2 ^ 32)]
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    simp [hi, BitVec.getLsbD]
  let chunk (start : Nat) := ((imm >>> start.toUInt64) &&& 0xFFFF).toUInt32
  let extend (start : Nat) (x : BitVec 64) :=
    if chunk start == 0 then x
    else partInstall start 16 (BitVec.ofNat 16 (chunk start).toNat) x
  let partialWord (n : Nat) (x : BitVec 64) := ∀ i, i < 64 →
    x.getLsbD i = if i < n then imm.toBitVec.getLsbD i else false
  have hNext (start : Nat) (hs : start < 64) (x : BitVec 64) (hx : partialWord start x) :
      partialWord (start + 16) (extend start x) := by
    intro i hi
    have hPut : (partInstall start 16 (BitVec.ofNat 16 (chunk start).toNat) x).getLsbD i =
        (if i < start + 16 then imm.toBitVec.getLsbD i else false) := by
      rw [getLsbD_partInstall16 _ _ _ i hi, hx i hi]
      split
      · rename_i h
        rw [ite_eq_left h.2, hBitChunk start hs _ (by omega), Nat.add_sub_of_le h.1]
      · split <;> split <;> first | rfl | omega
    unfold extend
    split
    · rename_i hz
      rw [beq_iff_eq.mp hz] at hPut
      rw [← hPut, getLsbD_partInstall16 _ _ _ i hi]
      split
      · rw [hx i hi, ite_eq_right (by omega)]
        simp
      · rfl
    · exact hPut
  let b0 := Arm64.wBytes ((0xD2800000 : UInt32) ||| (h0 <<< 5) ||| (rd &&& 31).toUInt32)
  let b1 := if h1 == 0 then [] else Arm64.wBytes ((0xF2800000 : UInt32) ||| ((1 : UInt32) <<< 21) ||| (h1 <<< 5) ||| (rd &&& 31).toUInt32)
  let b2 := if h2 == 0 then [] else Arm64.wBytes ((0xF2800000 : UInt32) ||| ((2 : UInt32) <<< 21) ||| (h2 <<< 5) ||| (rd &&& 31).toUInt32)
  let b3 := if h3 == 0 then [] else Arm64.wBytes ((0xF2800000 : UInt32) ||| ((3 : UInt32) <<< 21) ||| (h3 <<< 5) ||| (rd &&& 31).toUInt32)
  have hEqEnc : Arm64.encMovImm64 rd imm = b0 ++ (b1 ++ (b2 ++ b3)) := by
    change b0 ++ b1 ++ b2 ++ b3 = _
    simp only [List.append_assoc]
  have h4b1 : b1.length % 4 = 0 := by unfold b1; split <;> simp [Arm64.wBytes]
  have h4b2 : b2.length % 4 = 0 := by unfold b2; split <;> simp [Arm64.wBytes]
  rw [hEqEnc] at hbytes ⊢
  obtain ⟨hFetch0, hRest1⟩ := hbytes.head_wBytes
  have h1s := step_arm_movz0 s pc rd h0 hrd (hChunkLt imm) herr hpc hFetch0
  obtain ⟨herr1, hpc1, hprog1, hmem1, hregs1⟩ := h1s
  have hBytes1 : ArmBytesAt (stepi s) (pc + 4) (b1 ++ (b2 ++ b3)) := hRest1.of_program_eq hprog1
  have hStep1 := step_arm_movk_opt (stepi s) (pc + 4) rd 1 h1 hrd (by decide) (hChunkLt _)
    herr1 hpc1 (hBytes1.append_left h4b1)
  let v0 := partInstall 0 16 (BitVec.ofNat 16 h0.toNat) (BitVec.zero 64)
  have hv0 : partialWord 16 v0 := by
    intro i hi
    rw [getLsbD_partInstall16 _ _ _ i hi]
    by_cases h : i < 16
    · have hbit := hBitChunk 0 (by decide) i h
      simp only [Nat.zero_le, true_and, h, ↓reduceIte, Nat.sub_zero]
      simpa [h0] using hbit
    · simp [h]
  have hv := hNext 48 (by decide) _ (hNext 32 (by decide) _ (hNext 16 (by decide) _ hv0))
  have heq : extend 48 (extend 32 (extend 16 v0)) = imm.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    exact (hv i hi).trans (ite_eq_left hi)
  apply Arm64Reach.trans (Arm64Reach.one (P := fun x => x = stepi s) rfl)
  rintro _ rfl
  apply hStep1.trans
  rintro s1 ⟨he1, hp1, hpr1, hm1, hrg1⟩
  have hby1 := (hBytes1.append_right h4b1).of_program_eq hpr1
  have hStep2 := step_arm_movk_opt s1 (pc + 4 + b1.length) rd 2 h2 hrd (by decide) (hChunkLt _)
    he1 hp1 (hby1.append_left h4b2)
  apply hStep2.trans
  rintro s2 ⟨he2, hp2, hpr2, hm2, hrg2⟩
  have hby2 := (hby1.append_right h4b2).of_program_eq hpr2
  have hStep3 := step_arm_movk_opt s2 (pc + 4 + b1.length + b2.length) rd 3 h3 hrd (by decide) (hChunkLt _)
    he2 hp2 hby2
  apply hStep3.mono
  rintro s3 ⟨he3, hp3, hpr3, hm3, hrg3⟩
  have hLenSum : pc + 4 + b1.length + b2.length + b3.length = pc + (b0 ++ (b1 ++ (b2 ++ b3))).length := by
    simp [b0, Arm64.wBytes]; omega
  refine ⟨he3, hp3.trans (congrArg _ hLenSum), hpr3.trans (hpr2.trans (hpr1.trans hprog1)),
    hm3.trans (hm2.trans (hm1.trans hmem1)), fun reg => ?_⟩
  by_cases hreg : reg = BitVec.ofNat 5 rd.toNat
  · subst reg
    simp only [hrg3, hrg2, hrg1, hregs1, ↓reduceIte]
    exact heq
  · simp only [hrg3, hreg, ↓reduceIte, hrg2, hrg1, hregs1]

/-- Step `ADD`/`SUB`/`AND`/`ORR`/`EOR X0, X13, X14` on `Arm.Exec`. -/
private theorem step_arm_alu64 (s : ArmState) (pc : Nat) (op : AluOp)
    (hop : isStraightlineAluOp op = true)
    (herr : read_err s = .None) (hpc : read_pc s = BitVec.ofNat 64 pc)
    (hfetch : fetch_inst (BitVec.ofNat 64 pc) s =
      some (match op with
        | .add64 => Arm64.encAddReg true Arm64.x0 Arm64.x13 Arm64.x14
        | .sub64 => Arm64.encSubReg true Arm64.x0 Arm64.x13 Arm64.x14
        | .and64 => Arm64.encAndReg true Arm64.x0 Arm64.x13 Arm64.x14
        | .or64  => Arm64.encOrrReg true Arm64.x0 Arm64.x13 Arm64.x14
        | _      => Arm64.encEorReg true Arm64.x0 Arm64.x13 Arm64.x14).toBitVec) :
    let s' := stepi s
    let a := r (.GPR 13#5) s
    let b := r (.GPR 14#5) s
    let res := match op with
      | .add64 => a + b
      | .sub64 => a - b
      | .and64 => a &&& b
      | .or64  => a ||| b
      | _      => a ^^^ b
    read_err s' = .None ∧
    read_pc s' = BitVec.ofNat 64 (pc + 4) ∧
    s'.program = s.program ∧
    s'.mem = s.mem ∧
    (∀ reg : BitVec 5, r (.GPR reg) s' = if reg = 0#5 then res else r (.GPR reg) s) := by
  have hDecAdd : decode_raw_inst (Arm64.encAddReg true Arm64.x0 Arm64.x13 Arm64.x14).toBitVec =
      some (.DPR (.Add_sub_shifted_reg { sf := 1#1, op := 0#1, S := 0#1, shift := 0#2, Rm := 14#5, imm6 := 0#6, Rn := 13#5, Rd := 0#5 })) :=
    Arm64.decode_arm64_add64_x0_x13_x14
  have hDecSub : decode_raw_inst (Arm64.encSubReg true Arm64.x0 Arm64.x13 Arm64.x14).toBitVec =
      some (.DPR (.Add_sub_shifted_reg { sf := 1#1, op := 1#1, S := 0#1, shift := 0#2, Rm := 14#5, imm6 := 0#6, Rn := 13#5, Rd := 0#5 })) :=
    Arm64.decode_arm64_sub64_x0_x13_x14
  have hDecAnd : decode_raw_inst (Arm64.encAndReg true Arm64.x0 Arm64.x13 Arm64.x14).toBitVec =
      some (.DPR (.Logical_shifted_reg { sf := 1#1, opc := 0b00#2, shift := 0#2, N := 0#1, Rm := 14#5, imm6 := 0#6, Rn := 13#5, Rd := 0#5 })) := by
    decide +kernel
  have hDecOrr : decode_raw_inst (Arm64.encOrrReg true Arm64.x0 Arm64.x13 Arm64.x14).toBitVec =
      some (.DPR (.Logical_shifted_reg { sf := 1#1, opc := 0b01#2, shift := 0#2, N := 0#1, Rm := 14#5, imm6 := 0#6, Rn := 13#5, Rd := 0#5 })) := by
    decide +kernel
  have hDecEor : decode_raw_inst (Arm64.encEorReg true Arm64.x0 Arm64.x13 Arm64.x14).toBitVec =
      some (.DPR (.Logical_shifted_reg { sf := 1#1, opc := 0b10#2, shift := 0#2, N := 0#1, Rm := 14#5, imm6 := 0#6, Rn := 13#5, Rd := 0#5 })) := by
    decide +kernel
  cases op <;> simp [isStraightlineAluOp] at hop
  · dsimp only
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch hDecAdd]
    unfold read_err at herr
    unfold read_pc at hpc
    arm_project
  · dsimp only
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch hDecSub]
    unfold read_err at herr
    unfold read_pc at hpc
    arm_project
  · dsimp only
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch hDecAnd]
    unfold read_err at herr
    unfold read_pc at hpc
    arm_project
  · dsimp only
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch hDecOrr]
    unfold read_err at herr
    unfold read_pc at hpc
    arm_project
  · dsimp only
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch hDecEor]
    unfold read_err at herr
    unfold read_pc at hpc
    arm_project

/-- Step `LDR Xt, [Xn, #byteOff]` (`rt < 31`, `rn < 32`, `byteOff = 8 * k`, `k < 4096`). -/
private theorem step_arm_ldr64UOff (s : ArmState) (pc : Nat) (rt rn : Arm64.AReg) (byteOff : Nat)
    (hrt : rt.toNat < 31) (hrn : rn.toNat < 32)
    (hdiv : byteOff % 8 = 0) (hk : byteOff / 8 < 4096)
    (hAlign : rn = Arm64.xsp → CheckSPAlignment s)
    (herr : read_err s = .None) (hpc : read_pc s = BitVec.ofNat 64 pc)
    (hfetch : fetch_inst (BitVec.ofNat 64 pc) s = some (Arm64.encLdr64UOff rt rn byteOff).toBitVec) :
    let s' := stepi s
    read_err s' = .None ∧
    read_pc s' = BitVec.ofNat 64 (pc + 4) ∧
    s'.program = s.program ∧
    s'.mem = s.mem ∧
    (∀ reg : BitVec 5,
      r (.GPR reg) s' = if reg = BitVec.ofNat 5 rt.toNat
        then s.mem.read_bytes 8 (r (.GPR (BitVec.ofNat 5 rn.toNat)) s + BitVec.ofNat 64 byteOff)
        else r (.GPR reg) s) := by
  have hRtNe31 : BitVec.ofNat 5 rt.toNat ≠ 31#5 := by
    intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : rt.toNat < 32)] at this; omega
  have hNotSpFault : ¬ (BitVec.ofNat 5 rn.toNat = 31#5 ∧ ¬ CheckSPAlignment s) := by
    rintro ⟨hsp, hna⟩
    have hrn31 : rn = Arm64.xsp := by
      have := congrArg BitVec.toNat hsp
      simp [Nat.mod_eq_of_lt hrn] at this
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)
    exact hna (hAlign hrn31)
  have hOffEq : (BitVec.zeroExtend 64 (BitVec.ofNat 12 (byteOff / 8))) <<< 3 = BitVec.ofNat 64 byteOff := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
               BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  have hscaled : BitVec.ofNat 64 (byteOff / 8) <<< 3 = BitVec.ofNat 64 byteOff := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : byteOff / 8 < 2 ^ 64)]
    congr 1; omega
  dsimp only
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch
        (decode_arm_ldr64UOff rt rn byteOff (by omega) hrn hk)]
  unfold read_err at herr
  unfold read_pc at hpc
  arm_project

/-- Step `STR Xt, [Xn, #byteOff]` (`rt < 31`, `rn < 32`, `byteOff = 8 * k`, `k < 4096`). -/
private theorem step_arm_str64UOff (s : ArmState) (pc : Nat) (rt rn : Arm64.AReg) (byteOff : Nat)
    (hrt : rt.toNat < 31) (hrn : rn.toNat < 32)
    (hdiv : byteOff % 8 = 0) (hk : byteOff / 8 < 4096)
    (hAlign : rn = Arm64.xsp → CheckSPAlignment s)
    (herr : read_err s = .None) (hpc : read_pc s = BitVec.ofNat 64 pc)
    (hfetch : fetch_inst (BitVec.ofNat 64 pc) s = some (Arm64.encStr64UOff rt rn byteOff).toBitVec) :
    let s' := stepi s
    read_err s' = .None ∧
    read_pc s' = BitVec.ofNat 64 (pc + 4) ∧
    s'.program = s.program ∧
    s'.mem = s.mem.write_bytes 8 (r (.GPR (BitVec.ofNat 5 rn.toNat)) s + BitVec.ofNat 64 byteOff)
               (r (.GPR (BitVec.ofNat 5 rt.toNat)) s) ∧
    (∀ reg : BitVec 5, r (.GPR reg) s' = r (.GPR reg) s) := by
  have hRtNe31 : BitVec.ofNat 5 rt.toNat ≠ 31#5 := by
    intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : rt.toNat < 32)] at this; omega
  have hNotSpFault : ¬ (BitVec.ofNat 5 rn.toNat = 31#5 ∧ ¬ CheckSPAlignment s) := by
    rintro ⟨hsp, hna⟩
    have hrn31 : rn = Arm64.xsp := by
      have := congrArg BitVec.toNat hsp
      simp [Nat.mod_eq_of_lt hrn] at this
      exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)
    exact hna (hAlign hrn31)
  have hOffEq : (BitVec.zeroExtend 64 (BitVec.ofNat 12 (byteOff / 8))) <<< 3 = BitVec.ofNat 64 byteOff := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
               BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]
    omega
  have hscaled : BitVec.ofNat 64 (byteOff / 8) <<< 3 = BitVec.ofNat 64 byteOff := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt (by omega : byteOff / 8 < 2 ^ 64)]
    congr 1; omega
  dsimp only
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch
        (decode_arm_str64UOff rt rn byteOff (by omega) hrn hk)]
  unfold read_err at herr
  unfold read_pc at hpc
  arm_project

/-- Step `ADD/SUB SP, SP, #fb` (`fb ≤ 4080`). -/
private theorem step_arm_addSubImm_sp (s : ArmState) (pc : Nat) (isSub : Bool) (fb : Nat)
    (hfb : fb ≤ 4080)
    (herr : read_err s = .None) (hpc : read_pc s = BitVec.ofNat 64 pc)
    (hfetch : fetch_inst (BitVec.ofNat 64 pc) s = some (Arm64.encAddSubImm true isSub Arm64.xsp Arm64.xsp fb.toUInt32).toBitVec) :
    let s' := stepi s
    read_err s' = .None ∧
    read_pc s' = BitVec.ofNat 64 (pc + 4) ∧
    s'.program = s.program ∧
    s'.mem = s.mem ∧
    (∀ reg : BitVec 5, r (.GPR reg) s' =
      if reg = 31#5 then (if isSub then r (.GPR 31#5) s - BitVec.ofNat 64 fb else r (.GPR 31#5) s + BitVec.ofNat 64 fb)
      else r (.GPR reg) s) := by
  have hfbNat : fb.toUInt32.toNat = fb := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have hImm : (0#52 ++ BitVec.ofNat 12 fb.toUInt32.toNat) = BitVec.ofNat 64 fb := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_append, hfbNat, Nat.mod_eq_of_lt (by omega : fb < 4096), Nat.mod_eq_of_lt (by omega : fb < 2 ^ 64)]
  dsimp only
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch
        (decode_arm_addSubImm64 isSub Arm64.xsp Arm64.xsp fb.toUInt32 (by decide) (by decide) (by omega))]
  unfold read_err at herr
  unfold read_pc at hpc
  rw [hfbNat] at hImm
  cases isSub <;> arm_project

/-- Step `MOV X29, SP` (`ADD X29, SP, #0`). -/
private theorem step_arm_mov_x29_sp (s : ArmState) (pc : Nat)
    (herr : read_err s = .None) (hpc : read_pc s = BitVec.ofNat 64 pc)
    (hfetch : fetch_inst (BitVec.ofNat 64 pc) s = some (Arm64.encAddSubImm true false Arm64.x29 Arm64.xsp 0).toBitVec) :
    let s' := stepi s
    read_err s' = .None ∧
    read_pc s' = BitVec.ofNat 64 (pc + 4) ∧
    s'.program = s.program ∧
    s'.mem = s.mem ∧
    (∀ reg : BitVec 5, r (.GPR reg) s' = if reg = 29#5 then r (.GPR 31#5) s else r (.GPR reg) s) := by
  dsimp only
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch
        (decode_arm_addSubImm64 false Arm64.x29 Arm64.xsp 0 (by decide) (by decide) (by decide))]
  unfold read_err at herr
  unfold read_pc at hpc
  arm_project

/-- Step `STP Xt1, Xt2, [SP, #off]` (signed offset, `off ∈ {0, 16, 32}`). -/
private theorem step_arm_stp64_signed (s : ArmState) (pc : Nat) (rt1 rt2 : Arm64.AReg) (off : Nat)
    (hCase : (rt1 = Arm64.x29 ∧ rt2 = Arm64.x30 ∧ off = 0) ∨
             (rt1 = Arm64.x19 ∧ rt2 = Arm64.x20 ∧ off = 16) ∨
             (rt1 = Arm64.x21 ∧ rt2 = Arm64.x22 ∧ off = 32))
    (hAlign : CheckSPAlignment s)
    (herr : read_err s = .None) (hpc : read_pc s = BitVec.ofNat 64 pc)
    (hfetch : fetch_inst (BitVec.ofNat 64 pc) s = some (Arm64.encStp64 2 rt1 rt2 Arm64.xsp (off : Int)).toBitVec) :
    let s' := stepi s
    read_err s' = .None ∧
    read_pc s' = BitVec.ofNat 64 (pc + 4) ∧
    s'.program = s.program ∧
    s'.mem = s.mem.write_bytes 16 (r (.GPR 31#5) s + BitVec.ofNat 64 off)
               (r (.GPR (BitVec.ofNat 5 rt2.toNat)) s ++ r (.GPR (BitVec.ofNat 5 rt1.toNat)) s) ∧
    (∀ reg : BitVec 5, r (.GPR reg) s' = r (.GPR reg) s) := by
  have d0 : decode_raw_inst (Arm64.encStp64 2 Arm64.x29 Arm64.x30 Arm64.xsp 0).toBitVec =
      some (.LDST (.Reg_pair_signed_offset { opc := 2#2, V := 0#1, L := 0#1, imm7 := 0#7, Rt2 := 30#5, Rn := 31#5, Rt := 29#5 })) := by decide +kernel
  have d1 : decode_raw_inst (Arm64.encStp64 2 Arm64.x19 Arm64.x20 Arm64.xsp 16).toBitVec =
      some (.LDST (.Reg_pair_signed_offset { opc := 2#2, V := 0#1, L := 0#1, imm7 := 2#7, Rt2 := 20#5, Rn := 31#5, Rt := 19#5 })) := by decide +kernel
  have d2 : decode_raw_inst (Arm64.encStp64 2 Arm64.x21 Arm64.x22 Arm64.xsp 32).toBitVec =
      some (.LDST (.Reg_pair_signed_offset { opc := 2#2, V := 0#1, L := 0#1, imm7 := 4#7, Rt2 := 22#5, Rn := 31#5, Rt := 21#5 })) := by decide +kernel
  rcases hCase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · dsimp only
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch d0]
    unfold read_err at herr
    unfold read_pc at hpc
    arm_project
  · dsimp only
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch d1]
    unfold read_err at herr
    unfold read_pc at hpc
    arm_project
  · dsimp only
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch d2]
    unfold read_err at herr
    unfold read_pc at hpc
    arm_project

/-- Step `LDP Xt1, Xt2, [SP, #off]` (signed offset, `off ∈ {0, 16, 32}`). -/
private theorem step_arm_ldp64_signed (s : ArmState) (pc : Nat) (rt1 rt2 : Arm64.AReg) (off : Nat)
    (hCase : (rt1 = Arm64.x29 ∧ rt2 = Arm64.x30 ∧ off = 0) ∨
             (rt1 = Arm64.x19 ∧ rt2 = Arm64.x20 ∧ off = 16) ∨
             (rt1 = Arm64.x21 ∧ rt2 = Arm64.x22 ∧ off = 32))
    (hAlign : CheckSPAlignment s)
    (herr : read_err s = .None) (hpc : read_pc s = BitVec.ofNat 64 pc)
    (hfetch : fetch_inst (BitVec.ofNat 64 pc) s = some (Arm64.encLdp64 2 rt1 rt2 Arm64.xsp (off : Int)).toBitVec) :
    let s' := stepi s
    let full := s.mem.read_bytes 16 (r (.GPR 31#5) s + BitVec.ofNat 64 off)
    read_err s' = .None ∧
    read_pc s' = BitVec.ofNat 64 (pc + 4) ∧
    s'.program = s.program ∧
    s'.mem = s.mem ∧
    (∀ reg : BitVec 5, r (.GPR reg) s' =
      if reg = BitVec.ofNat 5 rt2.toNat then full.extractLsb' 64 64
      else if reg = BitVec.ofNat 5 rt1.toNat then full.extractLsb' 0 64
      else r (.GPR reg) s) := by
  have d0 : decode_raw_inst (Arm64.encLdp64 2 Arm64.x29 Arm64.x30 Arm64.xsp 0).toBitVec =
      some (.LDST (.Reg_pair_signed_offset { opc := 2#2, V := 0#1, L := 1#1, imm7 := 0#7, Rt2 := 30#5, Rn := 31#5, Rt := 29#5 })) := by decide +kernel
  have d1 : decode_raw_inst (Arm64.encLdp64 2 Arm64.x19 Arm64.x20 Arm64.xsp 16).toBitVec =
      some (.LDST (.Reg_pair_signed_offset { opc := 2#2, V := 0#1, L := 1#1, imm7 := 2#7, Rt2 := 20#5, Rn := 31#5, Rt := 19#5 })) := by decide +kernel
  have d2 : decode_raw_inst (Arm64.encLdp64 2 Arm64.x21 Arm64.x22 Arm64.xsp 32).toBitVec =
      some (.LDST (.Reg_pair_signed_offset { opc := 2#2, V := 0#1, L := 1#1, imm7 := 4#7, Rt2 := 22#5, Rn := 31#5, Rt := 21#5 })) := by decide +kernel
  rcases hCase with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · dsimp only
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch d0]
    unfold read_err at herr
    unfold read_pc at hpc
    arm_project
  · dsimp only
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch d1]
    unfold read_err at herr
    unfold read_pc at hpc
    arm_project
  · dsimp only
    rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch d2]
    unfold read_err at herr
    unfold read_pc at hpc
    arm_project

/-- Step `STP Xt, Xt, [SP, #-16]!` (pre-indexed arg push). -/
private theorem step_arm_stp64_pre16 (s : ArmState) (pc : Nat) (rt : Arm64.AReg)
    (hrt : rt.toNat < 31) (hAlign : CheckSPAlignment s)
    (herr : read_err s = .None) (hpc : read_pc s = BitVec.ofNat 64 pc)
    (hfetch : fetch_inst (BitVec.ofNat 64 pc) s = some (Arm64.encStp64 3 rt rt Arm64.xsp (-16)).toBitVec) :
    let s' := stepi s
    read_err s' = .None ∧
    read_pc s' = BitVec.ofNat 64 (pc + 4) ∧
    s'.program = s.program ∧
    s'.mem = s.mem.write_bytes 16 (r (.GPR 31#5) s - 16#64)
               (r (.GPR (BitVec.ofNat 5 rt.toNat)) s ++ r (.GPR (BitVec.ofNat 5 rt.toNat)) s) ∧
    (∀ reg : BitVec 5, r (.GPR reg) s' =
      if reg = 31#5 then r (.GPR 31#5) s - 16#64 else r (.GPR reg) s) := by
  have hRtNe31 : BitVec.ofNat 5 rt.toNat ≠ 31#5 := by
    intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : rt.toNat < 32)] at this; omega
  dsimp only
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch
        (decode_arm_stp64_pre16 rt hrt)]
  unfold read_err at herr
  unfold read_pc at hpc
  -- Reduce the decoded access width before expanding the dependent pair store.
  simp [exec_inst, LDST.exec_reg_pair_pre_indexed, LDST.exec_reg_pair_common,
    LDST.reg_pair_constrain_unpredictable, bitvec_rules, *]
  simp only [BitVec.sub_eq_add_neg]
  arm_project

/-- Step `LDP X13, X14, [SP], #16` (post-indexed arg pop). -/
private theorem step_arm_ldp64_post16 (s : ArmState) (pc : Nat)
    (hAlign : CheckSPAlignment s)
    (herr : read_err s = .None) (hpc : read_pc s = BitVec.ofNat 64 pc)
    (hfetch : fetch_inst (BitVec.ofNat 64 pc) s = some (Arm64.encLdp64 1 Arm64.x13 Arm64.x14 Arm64.xsp 16).toBitVec) :
    let s' := stepi s
    let full := s.mem.read_bytes 16 (r (.GPR 31#5) s)
    read_err s' = .None ∧
    read_pc s' = BitVec.ofNat 64 (pc + 4) ∧
    s'.program = s.program ∧
    s'.mem = s.mem ∧
    (∀ reg : BitVec 5, r (.GPR reg) s' =
      if reg = 31#5 then r (.GPR 31#5) s + 16#64
      else if reg = 14#5 then full.extractLsb' 64 64
      else if reg = 13#5 then full.extractLsb' 0 64
      else r (.GPR reg) s) := by
  have dPost : decode_raw_inst (Arm64.encLdp64 1 Arm64.x13 Arm64.x14 Arm64.xsp 16).toBitVec =
      some (.LDST (.Reg_pair_post_indexed { opc := 2#2, V := 0#1, L := 1#1, imm7 := 2#7, Rt2 := 14#5, Rn := 31#5, Rt := 13#5 })) := by
    decide +kernel
  dsimp only
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch dPost]
  unfold read_err at herr
  unfold read_pc at hpc
  arm_project

/-- Step `RET` (`0xD65F03C0`). -/
private theorem step_arm_ret (s : ArmState) (pc : Nat)
    (herr : read_err s = .None) (hpc : read_pc s = BitVec.ofNat 64 pc)
    (hfetch : fetch_inst (BitVec.ofNat 64 pc) s = some Arm64.encRet.toBitVec) :
    let s' := stepi s
    read_err s' = .None ∧
    read_pc s' = r (.GPR 30#5) s ∧
    s'.program = s.program ∧
    s'.mem = s.mem ∧
    (∀ reg : BitVec 5, r (.GPR reg) s' = r (.GPR reg) s) := by
  dsimp only
  rw [stepi_eq_of_fetch_inst_of_decode_raw_inst s (BitVec.ofNat 64 pc) _ _ herr hpc hfetch Arm64.decode_arm64_ret]
  unfold read_err at herr
  unfold read_pc at hpc
  arm_project

/-! ### 2c. ARM64 Straight-Line Invariant, Per-Slot & Arbitrary-Length Body Simulation -/

/-- Read the 64-bit value of SSA register `r` from `ArmState` `s` under `plan` (`physGpr` or `spill`). -/
def locValArm64 (plan : AllocPlan) (s : ArmState) (r : VReg) : Option (BitVec 64) :=
  match plan.locOf r with
  | .physGpr p =>
    if p < 16 then some (_root_.r (.GPR (BitVec.ofNat 5 (Arm64.physGprOf p).toNat)) s) else none
  | .spill sl =>
    if sl < plan.numSpills then
      some (s.mem.read_bytes 8 (_root_.r (.GPR 29#5) s + BitVec.ofNat 64 (Arm64.spillByteOff sl)))
    else none
  | _ => none

/-- Invariant maintained between every pair of body slots during ARM64 straight-line execution. -/
structure ArmBodyInv (plan : AllocPlan) (fb : Nat) (ssaRegs : Array UInt64)
    (live : List VReg) (pc : Nat) (s : ArmState) : Prop where
  err       : read_err s = .None
  pcEq      : read_pc s = BitVec.ofNat 64 pc
  spEq      : _root_.r (.GPR 31#5) s = armStackTop - BitVec.ofNat 64 fb
  fpEq      : _root_.r (.GPR 29#5) s = armStackTop - BitVec.ofNat 64 fb
  savedLr   : (s.mem.read_bytes 16 (armStackTop - BitVec.ofNat 64 fb)).extractLsb' 64 64 = 0x100#64
  liveAgree : ∀ r ∈ live, ∃ v, ssaRegs[r.toNat]?.map UInt64.toBitVec = some v ∧ locValArm64 plan s r = some v

private theorem arm_sp_aligned_of_fb {fb : Nat} (hfb16 : fb % 16 = 0) (hfbLe : fb ≤ 4080)
    (s : ArmState) (hsp : _root_.r (.GPR 31#5) s = armStackTop - BitVec.ofNat 64 fb) :
    CheckSPAlignment s := by
  unfold CheckSPAlignment
  simp only [read_gpr, hsp, BitVec.setWidth_eq, Aligned]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb', Nat.shiftRight_zero]
  unfold armStackTop
  rw [BitVec.toNat_sub_of_le]
  · simp [Nat.mod_eq_of_lt (by omega : fb < 2 ^ 64)]
    omega
  · rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt (by omega : fb < 2 ^ 64)]; omega

private theorem arm_frameBytes_props (numSpills numSpill128 : UInt16) :
    Arm64.frameBytes numSpills numSpill128 % 16 = 0 ∧
    64 + 8 * numSpills.toNat ≤ Arm64.frameBytes numSpills numSpill128 := by
  unfold Arm64.frameBytes
  dsimp only
  rw [Nat.add_mul_mod_self_left]
  generalize numSpills.toNat = k
  simp only [beq_iff_eq]
  split
  · exact ⟨by assumption, by omega⟩
  · constructor
    · rw [Nat.add_mod]
      have h : (64 + 8 * k) % 16 = 8 := by omega
      rw [h]
    · omega

private theorem arm_encMovImm64_len4 (rd : Arm64.AReg) (imm : UInt64) :
    (Arm64.encMovImm64 rd imm).length % 4 = 0 := by
  unfold Arm64.encMovImm64
  simp only [List.length_append, Arm64.wBytes]
  split <;> split <;> split <;> simp

private theorem arm_loadVRegInto_len4 (plan : AllocPlan) (r : VReg) (dst : Arm64.AReg)
    (_hScalar : match plan.locOf r with | .physGpr _ | .spill _ | .erased => True | _ => False) :
    (Arm64.loadVRegInto plan r dst).length % 4 = 0 := by
  unfold Arm64.loadVRegInto
  cases h : plan.locOf r <;> simp only [Arm64.encMov64, Arm64.wBytes, arm_encMovImm64_len4, List.length_cons, List.length_nil]
  all_goals repeat' first | rfl | split | simp

private theorem arm_storeFromIntoVReg_len4 (plan : AllocPlan) (src : Arm64.AReg) (r : VReg)
    (_hScalar : match plan.locOf r with | .physGpr _ | .spill _ | .erased => True | _ => False) :
    (Arm64.storeFromIntoVReg plan src r).length % 4 = 0 := by
  unfold Arm64.storeFromIntoVReg
  cases h : plan.locOf r <;> simp only [Arm64.encMov64, Arm64.wBytes, List.length_append, List.length_cons, List.length_nil]
  all_goals repeat' first | rfl | split | simp

/-- Step `Arm64.loadVRegInto plan r dst` for any scalar-allocated `r` (`physGpr` or `spill`). -/
private theorem step_arm_loadVRegInto (plan : AllocPlan) (s : ArmState) (pc : Nat)
    (r : VReg) (dst : Arm64.AReg) (v : BitVec 64)
    (hdst : dst.toNat < 31)
    (hloc : locValArm64 plan s r = some v)
    (hSpillK : match plan.locOf r with | .spill sl => Arm64.spillByteOff sl / 8 < 4096 | _ => True)
    (herr : read_err s = .None) (hpc : read_pc s = BitVec.ofNat 64 pc)
    (hbytes : ArmBytesAt s pc (Arm64.loadVRegInto plan r dst)) :
    Arm64Reach s fun s' =>
      read_err s' = .None ∧
      read_pc s' = BitVec.ofNat 64 (pc + (Arm64.loadVRegInto plan r dst).length) ∧
      s'.program = s.program ∧
      s'.mem = s.mem ∧
      (∀ reg : BitVec 5,
        _root_.r (.GPR reg) s' = if reg = BitVec.ofNat 5 dst.toNat then v else _root_.r (.GPR reg) s) := by
  unfold locValArm64 at hloc
  unfold Arm64.loadVRegInto at hbytes ⊢
  cases hl : plan.locOf r with
  | physGpr p =>
    rw [hl] at hloc hbytes
    by_cases hp : p < 16
    · simp only [hp, ↓reduceIte, Option.some.injEq] at hloc
      subst hloc
      exact step_arm_encMov64 s pc dst (Arm64.physGprOf p) hdst (arm_physGprOf_lt_31 p) herr hpc hbytes
    · simp [hp] at hloc
  | spill sl =>
    rw [hl] at hloc hbytes hSpillK
    by_cases hsl : sl < plan.numSpills
    · simp only [hsl, ↓reduceIte, Option.some.injEq] at hloc
      subst hloc
      have hFetch := hbytes.single_wBytes
      have hDiv : Arm64.spillByteOff sl % 8 = 0 := by unfold Arm64.spillByteOff; omega
      have hSt := step_arm_ldr64UOff s pc dst Arm64.x29 (Arm64.spillByteOff sl) hdst (by decide)
        hDiv hSpillK (fun hc => by cases hc) herr hpc hFetch
      apply Arm64Reach.one
      simpa [Arm64.wBytes, Arm64.x29] using hSt
    · simp [hsl] at hloc
  | physSimd _ => rw [hl] at hloc; cases hloc
  | spill128 _ => rw [hl] at hloc; cases hloc
  | erased => rw [hl] at hloc; cases hloc

/-- Step `Arm64.storeFromIntoVReg plan src d` for any `d` (`physGpr`, `spill`, or `erased`),
    preserving `savedLr`, `sp`, `fp`, and every live register `r' ≠ d` whose location differs from `d`. -/
private theorem step_arm_storeFromIntoVReg (plan : AllocPlan) (fb : Nat) (s : ArmState) (pc : Nat)
    (src : Arm64.AReg) (d : VReg)
    (hsrc : src.toNat < 31)
    (hfbLe : fb ≤ 4080)
    (hBounds : match plan.locOf d with
      | .physGpr p => p.toNat < 16
      | .spill sl => sl < plan.numSpills ∧ 64 + 8 * sl.toNat + 8 ≤ fb
      | .erased => True
      | _ => False)
    (herr : read_err s = .None) (hpc : read_pc s = BitVec.ofNat 64 pc)
    (_hsp : _root_.r (.GPR 31#5) s = armStackTop - BitVec.ofNat 64 fb)
    (hfp : _root_.r (.GPR 29#5) s = armStackTop - BitVec.ofNat 64 fb)
    (hbytes : ArmBytesAt s pc (Arm64.storeFromIntoVReg plan src d)) :
    Arm64Reach s fun s' =>
      read_err s' = .None ∧
      read_pc s' = BitVec.ofNat 64 (pc + (Arm64.storeFromIntoVReg plan src d).length) ∧
      s'.program = s.program ∧
      _root_.r (.GPR 31#5) s' = _root_.r (.GPR 31#5) s ∧
      _root_.r (.GPR 29#5) s' = _root_.r (.GPR 29#5) s ∧
      s'.mem.read_bytes 16 (armStackTop - BitVec.ofNat 64 fb) = s.mem.read_bytes 16 (armStackTop - BitVec.ofNat 64 fb) ∧
      (plan.locOf d ≠ .erased → locValArm64 plan s' d = some (_root_.r (.GPR (BitVec.ofNat 5 src.toNat)) s)) ∧
      (∀ r' : VReg, plan.locOf r' ≠ plan.locOf d →
        (match plan.locOf r' with | .physGpr p' => p'.toNat < 16 | .spill sl' => sl' < plan.numSpills ∧ 64 + 8 * sl'.toNat + 8 ≤ fb | _ => True) →
        locValArm64 plan s' r' = locValArm64 plan s r') := by
  unfold Arm64.storeFromIntoVReg at hbytes ⊢
  have hBaseNat : (armStackTop - BitVec.ofNat 64 fb).toNat = 0x20000 - fb := by
    unfold armStackTop
    rw [BitVec.toNat_sub_of_le]
    · simp [Nat.mod_eq_of_lt (by omega : fb < 2 ^ 64)]
    · rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt (by omega : fb < 2 ^ 64)]; omega
  cases hd : plan.locOf d with
  | erased =>
    rw [hd] at hbytes
    exact Arm64Reach.refl ⟨herr, by simp [hpc], rfl, rfl, rfl, rfl, fun hne => absurd rfl hne, fun _ _ _ => rfl⟩
  | physGpr p =>
    rw [hd] at hBounds hbytes
    have hNe := arm_physGprOf_ne_scratch p
    have hStep := step_arm_encMov64 s pc (Arm64.physGprOf p) src (arm_physGprOf_lt_31 p) hsrc herr hpc hbytes
    apply hStep.mono
    rintro s' ⟨he', hp', hpr', hm', hrg'⟩
    have hpLt : p < 16 := by rw [UInt8.lt_iff_toNat_lt]; exact hBounds
    have hNe31 : (31#5 : BitVec 5) ≠ BitVec.ofNat 5 (Arm64.physGprOf p).toNat := by
      intro hc; have := congrArg BitVec.toNat hc
      simp [Nat.mod_eq_of_lt (by have := arm_physGprOf_lt_31 p; omega : (Arm64.physGprOf p).toNat < 32)] at this
      have := arm_physGprOf_lt_31 p; omega
    have hNe29 : (29#5 : BitVec 5) ≠ BitVec.ofNat 5 (Arm64.physGprOf p).toNat := by
      intro hc; have := congrArg BitVec.toNat hc
      simp [Nat.mod_eq_of_lt (by have := arm_physGprOf_lt_31 p; omega : (Arm64.physGprOf p).toNat < 32)] at this
      exact hNe.2.2.2.2.2.1 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this.symm))
    refine ⟨he', hp', hpr', by rw [hrg' 31#5, ite_eq_right hNe31], by rw [hrg' 29#5, ite_eq_right hNe29],
            by rw [hm'], ?_, ?_⟩
    · intro _; unfold locValArm64; simp only [hd, hpLt, ↓reduceIte, hrg']
    · intro r' hne hB'
      unfold locValArm64
      cases hr' : plan.locOf r' with
      | physGpr p' =>
        rw [hr'] at hne hB'
        have hpNe : p' ≠ p := fun h => hne (by rw [h])
        have hRegNe : BitVec.ofNat 5 (Arm64.physGprOf p').toNat ≠ BitVec.ofNat 5 (Arm64.physGprOf p).toNat := by
          intro hc
          have := congrArg BitVec.toNat hc
          simp [Nat.mod_eq_of_lt (by have := arm_physGprOf_lt_31 p'; omega : (Arm64.physGprOf p').toNat < 32),
                Nat.mod_eq_of_lt (by have := arm_physGprOf_lt_31 p; omega : (Arm64.physGprOf p).toNat < 32)] at this
          exact hpNe (arm_physGprOf_inj hB' hBounds (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)))
        simp [hrg' _, hRegNe]
      | spill sl' =>
        simp [hm', hrg' 29#5, hNe29]
      | _ => rfl
  | spill sl =>
    rw [hd] at hBounds hbytes
    obtain ⟨hslLt, hslFb⟩ := hBounds
    have hDiv : Arm64.spillByteOff sl % 8 = 0 := by unfold Arm64.spillByteOff; omega
    have hK : Arm64.spillByteOff sl / 8 < 4096 := by unfold Arm64.spillByteOff; omega
    have hFetch := hbytes.single_wBytes
    have hSt := step_arm_str64UOff s pc src Arm64.x29 (Arm64.spillByteOff sl) hsrc (by decide)
      hDiv hK (fun hc => by cases hc) herr hpc hFetch
    apply Arm64Reach.one
    obtain ⟨he', hp', hpr', hm', hrg'⟩ := hSt
    have hAddrNat : (armStackTop - BitVec.ofNat 64 fb + BitVec.ofNat 64 (Arm64.spillByteOff sl)).toNat =
        0x20000 - fb + Arm64.spillByteOff sl := by
      rw [BitVec.toNat_add, hBaseNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by unfold Arm64.spillByteOff; omega : Arm64.spillByteOff sl < 2 ^ 64),
          Nat.mod_eq_of_lt (by unfold Arm64.spillByteOff; omega)]
    simp [Arm64.x29, hfp] at hm'
    refine ⟨he', by simpa [Arm64.wBytes] using hp', hpr', hrg' 31#5, hrg' 29#5, ?_, ?_, ?_⟩
    · rw [hm']
      exact mem_read_write_disjoint s.mem 8 16 _ _ _ (by decide) (by decide)
        (by rw [hAddrNat]; unfold Arm64.spillByteOff; omega)
        (by rw [hBaseNat]; omega)
        (Or.inr (by rw [hBaseNat, hAddrNat]; unfold Arm64.spillByteOff; omega))
    · intro _
      unfold locValArm64
      simp only [hd, hslLt, ↓reduceIte, hrg' 29#5, hfp, hm']
      exact congrArg some (mem_read8_write8_same s.mem _ _ (by rw [hAddrNat]; unfold Arm64.spillByteOff; omega))
    · intro r' hne hB'
      unfold locValArm64
      cases hr' : plan.locOf r' with
      | physGpr p' => simp [hrg']
      | spill sl' =>
        rw [hr'] at hne hB'
        by_cases hsl' : sl' < plan.numSpills
        · simp only [hsl', ↓reduceIte, hrg' 29#5, hfp, hm']
          have hslNe : sl'.toNat ≠ sl.toNat := fun h => hne (by
            have : sl' = sl := UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)
            rw [this])
          have hAddr' : (armStackTop - BitVec.ofNat 64 fb + BitVec.ofNat 64 (Arm64.spillByteOff sl')).toNat =
              0x20000 - fb + Arm64.spillByteOff sl' := by
            rw [BitVec.toNat_add, hBaseNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by unfold Arm64.spillByteOff; omega : Arm64.spillByteOff sl' < 2 ^ 64),
                Nat.mod_eq_of_lt (by unfold Arm64.spillByteOff; omega)]
          have hDisj : (armStackTop - BitVec.ofNat 64 fb + BitVec.ofNat 64 (Arm64.spillByteOff sl)).toNat + 8 ≤
                (armStackTop - BitVec.ofNat 64 fb + BitVec.ofNat 64 (Arm64.spillByteOff sl')).toNat ∨
              (armStackTop - BitVec.ofNat 64 fb + BitVec.ofNat 64 (Arm64.spillByteOff sl')).toNat + 8 ≤
                (armStackTop - BitVec.ofNat 64 fb + BitVec.ofNat 64 (Arm64.spillByteOff sl)).toNat := by
            rw [hAddrNat, hAddr']; unfold Arm64.spillByteOff; omega
          exact congrArg some (mem_read_write_disjoint s.mem 8 8 _ _ _ (by decide) (by decide)
            (by rw [hAddrNat]; unfold Arm64.spillByteOff; omega)
            (by rw [hAddr']; unfold Arm64.spillByteOff; omega) hDisj)
        · simp [hsl']
      | _ => rfl
  | physSimd _ => rw [hd] at hBounds; cases hBounds
  | spill128 _ => rw [hd] at hBounds; cases hBounds

private theorem locValArm64_pres_of_scratch {plan : AllocPlan} {s s' : ArmState} {r : VReg}
    {scratch : Arm64.AReg}
    (hMem : s'.mem = s.mem)
    (hScratch : scratch = 0 ∨ scratch = 13 ∨ scratch = 14)
    (hRegs : ∀ reg : BitVec 5, reg ≠ BitVec.ofNat 5 scratch.toNat → _root_.r (.GPR reg) s' = _root_.r (.GPR reg) s) :
    locValArm64 plan s' r = locValArm64 plan s r := by
  have hNe29 : (29#5 : BitVec 5) ≠ BitVec.ofNat 5 scratch.toNat := by
    rcases hScratch with rfl | rfl | rfl <;> decide
  unfold locValArm64
  cases hl : plan.locOf r with
  | physGpr p =>
    have hNeP : BitVec.ofNat 5 (Arm64.physGprOf p).toNat ≠ BitVec.ofNat 5 scratch.toNat := by
      have hns := arm_physGprOf_ne_scratch p
      have hlt := arm_physGprOf_lt_31 p
      intro hc
      have hn := congrArg BitVec.toNat hc
      rcases hScratch with rfl | rfl | rfl
      · simp [Nat.mod_eq_of_lt (by omega : (Arm64.physGprOf p).toNat < 32)] at hn
        exact hns.1 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn))
      · simp [Nat.mod_eq_of_lt (by omega : (Arm64.physGprOf p).toNat < 32)] at hn
        exact hns.2.1 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn))
      · simp [Nat.mod_eq_of_lt (by omega : (Arm64.physGprOf p).toNat < 32)] at hn
        exact hns.2.2.1 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hn))
    simp [hRegs _ hNeP]
  | spill sl => simp [hMem, hRegs 29#5 hNe29]
  | _ => rfl

private theorem arm_loc_scalar_bound {fn : SinterFunc} {plan : AllocPlan} {fb : Nat}
    (hTyAll : fn.regTypes.toList.all (fun ty => ty == .i64 || ty == .tok) = true)
    (hSz : plan.locs.size = fn.numRegs.toNat)
    (hFb : 64 + 8 * plan.numSpills.toNat ≤ fb)
    (hBounds : ∀ r : VReg, match plan.locOf r with
      | .physGpr p => p < plan.numPhysUsed ∧ p.toNat < 16
      | .physSimd p => p < plan.numSimdUsed ∧ p.toNat < 16
      | .spill s => s < plan.numSpills
      | .spill128 s => s < plan.numSpill128
      | .erased => True)
    (hWr : ∀ r : VReg, r.toNat < fn.numRegs.toNat → plan.locOf r ≠ .erased →
      ∃ rty, regTy? fn r = some rty ∧ rty ≠ .tok ∧ rty ≠ .shapeGuard ∧
        (plan.locOf r).isSimd = (rty == .f32 || rty == .f64 || rty == .v128))
    (r : VReg) :
    match plan.locOf r with
    | .physGpr p => p.toNat < 16
    | .spill sl => sl < plan.numSpills ∧ 64 + 8 * sl.toNat + 8 ≤ fb
    | .erased => True
    | _ => False := by
  have hb := hBounds r
  cases hl : plan.locOf r with
  | erased => trivial
  | physGpr p => rw [hl] at hb; exact hb.2
  | spill sl =>
    rw [hl] at hb
    have hsl : sl.toNat < plan.numSpills.toNat := by simpa [UInt16.lt_iff_toNat_lt] using hb
    exact ⟨hb, by omega⟩
  | physSimd p =>
    exfalso
    have hlt : r.toNat < fn.numRegs.toNat := by
      apply Decidable.byContradiction; intro hge
      unfold AllocPlan.locOf at hl
      rw [dite_eq_right (by omega)] at hl; cases hl
    obtain ⟨rty, hrt, _, _, hSimd⟩ := hWr r hlt (by rw [hl]; intro h; cases h)
    unfold regTy? at hrt
    split at hrt
    · rename_i hrtyLt
      cases hrt
      have hmem : fn.regTypes[r.toNat] ∈ fn.regTypes.toList := by
        rw [← Array.getElem_toList]; exact List.getElem_mem (by simpa using hrtyLt)
      have hty := List.all_eq_true.mp hTyAll _ hmem
      rw [hl] at hSimd
      cases hrty : fn.regTypes[r.toNat] <;> simp [hrty, RegLoc.isSimd] at hty hSimd
    · cases hrt
  | spill128 sl =>
    exfalso
    have hlt : r.toNat < fn.numRegs.toNat := by
      apply Decidable.byContradiction; intro hge
      unfold AllocPlan.locOf at hl
      rw [dite_eq_right (by omega)] at hl; cases hl
    obtain ⟨rty, hrt, _, _, hSimd⟩ := hWr r hlt (by rw [hl]; intro h; cases h)
    unfold regTy? at hrt
    split at hrt
    · rename_i hrtyLt
      cases hrt
      have hmem : fn.regTypes[r.toNat] ∈ fn.regTypes.toList := by
        rw [← Array.getElem_toList]; exact List.getElem_mem (by simpa using hrtyLt)
      have hty := List.all_eq_true.mp hTyAll _ hmem
      rw [hl] at hSimd
      cases hrty : fn.regTypes[r.toNat] <;> simp [hrty, RegLoc.isSimd] at hty hSimd
    · cases hrt

private theorem array_getElem?_wrRegAt_self (regs : Array UInt64) (r : VReg) (v : UInt64)
    (hr : r.toNat < regs.size) :
    (wrRegAt regs r v)[r.toNat]?.map UInt64.toBitVec = some v.toBitVec := by
  have hsz : (wrRegAt regs r v).size = regs.size := wrRegAt_size regs r v
  rw [getElem?_pos (wrRegAt regs r v) r.toNat (by omega)]
  have h1 := rdRegAt_wrRegAt_self regs r v hr
  unfold rdRegAt at h1
  rw [dite_eq_left (by omega)] at h1
  simp [h1]

private theorem array_getElem?_wrRegAt_ne (regs : Array UInt64) {r1 r2 : VReg} (hne : r1 ≠ r2)
    (v : UInt64) :
    (wrRegAt regs r1 v)[r2.toNat]? = regs[r2.toNat]? := by
  have hsz : (wrRegAt regs r1 v).size = regs.size := wrRegAt_size regs r1 v
  by_cases h2 : r2.toNat < regs.size
  · rw [getElem?_pos _ r2.toNat (by omega), getElem?_pos _ r2.toNat h2]
    have h1 := rdRegAt_wrRegAt_ne regs hne v
    unfold rdRegAt at h1
    rw [dite_eq_left (by omega), dite_eq_left h2] at h1
    exact congrArg some h1
  · rw [getElem?_neg _ r2.toNat (by omega), getElem?_neg _ r2.toNat h2]

private theorem arm_liveAgree_after_write {plan : AllocPlan} {ssaRegs : Array UInt64}
    {liveAfter : List VReg} {dst : VReg} {v : UInt64} {s s' : ArmState}
    (hAfterNonErased : ∀ r ∈ liveAfter, plan.locOf r ≠ .erased ∧ r.toNat < ssaRegs.size)
    (hNoAlias : noDupLocs ((joinRegs liveAfter [dst]).map plan.locOf) = true)
    (hLiveBefore : ∀ r ∈ liveAfter, r ≠ dst →
      ∃ w, ssaRegs[r.toNat]?.map UInt64.toBitVec = some w ∧ locValArm64 plan s r = some w)
    (hDst : plan.locOf dst ≠ .erased → locValArm64 plan s' dst = some v.toBitVec)
    (hOther : ∀ r' : VReg, plan.locOf r' ≠ plan.locOf dst → locValArm64 plan s' r' = locValArm64 plan s r') :
    ∀ r ∈ liveAfter, ∃ w, (wrRegAt ssaRegs dst v)[r.toNat]?.map UInt64.toBitVec = some w ∧
      locValArm64 plan s' r = some w := by
  intro r hr
  obtain ⟨hNeE, hRLt⟩ := hAfterNonErased r hr
  by_cases hrd : r = dst
  · subst hrd
    exact ⟨v.toBitVec, array_getElem?_wrRegAt_self ssaRegs r v hRLt, hDst hNeE⟩
  · obtain ⟨w, hSsa, hLoc⟩ := hLiveBefore r hr hrd
    have hMemR : r ∈ joinRegs liveAfter [dst] := mem_joinRegs.mpr (Or.inl hr)
    have hMemD : dst ∈ joinRegs liveAfter [dst] := mem_joinRegs.mpr (Or.inr (List.mem_cons_self ..))
    have hLocNe : plan.locOf r ≠ plan.locOf dst :=
      noDupLocs_map_ne hNoAlias hMemR hMemD hrd hNeE
    refine ⟨w, ?_, ?_⟩
    · rw [array_getElem?_wrRegAt_ne ssaRegs (Ne.symm hrd) v]; exact hSsa
    · rw [hOther r hLocNe]; exact hLoc

/-- **Per-Slot Universal ARM64 Simulation Theorem**:
    Any body slot `sl` in the straight-line fragment (`const64 .i64`, `mov .i64`,
    `alu`/`aluImm` over `{add64, sub64, and64, or64, xor64}`, `observePt`) simulated
    under `ArmBodyInv` advances `ArmState` deterministically through `emitBodySlot?` bytes
    to a state satisfying `ArmBodyInv` for `stepBodyRegs ssaRegs sl` and `liveAfter`! -/
theorem simulates_body_slot_arm64 {fn : SinterFunc} {plan : AllocPlan} {funcOffs : Array Nat}
    {fb : Nat} {sl : SinterSlot} {bs : List UInt8}
    {ssaRegs : Array UInt64} {liveAfter : List VReg} {pc : Nat} {s : ArmState}
    (hfbLe : fb ≤ 4080)
    (hRegsSz : ssaRegs.size = fn.numRegs.toNat)
    (hSlotOk : isIsaSimBodySlot sl = true)
    (hEmit : Arm64.emitBodySlot? fn plan funcOffs pc sl = some bs)
    (hScalar : ∀ r : VReg, match plan.locOf r with
      | .physGpr p => p.toNat < 16
      | .spill sl => sl < plan.numSpills ∧ 64 + 8 * sl.toNat + 8 ≤ fb
      | .erased => True
      | _ => False)
    (hAfterNonErased : ∀ r ∈ liveAfter, plan.locOf r ≠ .erased ∧ r.toNat < fn.numRegs.toNat)
    (hNoAlias : noDupLocs ((joinRegs liveAfter (slotDefs sl)).map plan.locOf) = true)
    (hInv : ArmBodyInv plan fb ssaRegs
      (joinRegs (liveAfter.filter fun r => !(slotDefs sl).contains r) (slotUses fn sl)) pc s)
    (hBytes : ArmBytesAt s pc bs) :
    Arm64Reach s (fun s' =>
      s'.program = s.program ∧
      ArmBodyInv plan fb (stepBodyRegs ssaRegs sl) liveAfter (pc + bs.length) s') := by
  have hScalarSimple : ∀ r : VReg, match plan.locOf r with | .physGpr _ | .spill _ | .erased => True | _ => False := by
    intro r; have hloc := hScalar r; cases heq : plan.locOf r <;> simp [heq] at hloc ⊢ <;> assumption
  have hSpillK : ∀ r : VReg, match plan.locOf r with | .spill sl => Arm64.spillByteOff sl / 8 < 4096 | _ => True := by
    intro r; have h := hScalar r; cases hl : plan.locOf r <;> rw [hl] at h
    · trivial
    · cases h
    · unfold Arm64.spillByteOff; omega
    · cases h
    · trivial
  have hAfterSz : ∀ r ∈ liveAfter, plan.locOf r ≠ .erased ∧ r.toNat < ssaRegs.size := by
    intro r hr; obtain ⟨h1, h2⟩ := hAfterNonErased r hr; exact ⟨h1, by omega⟩
  have hKeepBefore : ∀ r ∈ liveAfter, r ∉ slotDefs sl →
      ∃ w, ssaRegs[r.toNat]?.map UInt64.toBitVec = some w ∧ locValArm64 plan s r = some w := by
    intro r hr hnd
    apply hInv.liveAgree r
    apply mem_joinRegs.mpr; left
    apply List.mem_filter.mpr
    exact ⟨hr, by simp [List.contains_eq_mem, hnd]⟩
  have hReadUse : ∀ r ∈ slotUses fn sl,
      ssaRegs[r.toNat]?.map UInt64.toBitVec = some (rdRegAt ssaRegs r).toBitVec ∧
      locValArm64 plan s r = some (rdRegAt ssaRegs r).toBitVec := by
    intro r hr
    obtain ⟨v, hSsa, hLoc⟩ := hInv.liveAgree r (mem_joinRegs.mpr (Or.inr hr))
    have hvEq : v = (rdRegAt ssaRegs r).toBitVec := by
      unfold rdRegAt
      by_cases hlt : r.toNat < ssaRegs.size
      · rw [getElem?_pos ssaRegs r.toNat hlt] at hSsa
        rw [dite_eq_left hlt]
        exact (Option.some.inj hSsa).symm
      · rw [getElem?_neg ssaRegs r.toNat hlt] at hSsa; cases hSsa
    rw [← hvEq]; exact ⟨hSsa, hLoc⟩
  cases sl with
  | observePt obsId tok =>
    simp only [Arm64.emitBodySlot?, Arm64.emitBodySlotWith?, Option.some.injEq] at hEmit
    subst hEmit
    refine Arm64Reach.refl ⟨rfl, hInv.err, by simp [hInv.pcEq], hInv.spEq, hInv.fpEq, hInv.savedLr, ?_⟩
    intro r hr
    exact hKeepBefore r hr (by simp [slotDefs])
  | const64 ty dst imm =>
    cases ty <;> simp [isIsaSimBodySlot] at hSlotOk
    unfold Arm64.emitBodySlot? Arm64.emitBodySlotWith? at hEmit
    simp only [Option.some.injEq] at hEmit
    subst hEmit
    have hD := hScalar dst
    cases hd : plan.locOf dst with
    | erased =>
      rw [hd] at hBytes
      refine Arm64Reach.refl ⟨rfl, hInv.err, by simp [hInv.pcEq], hInv.spEq, hInv.fpEq, hInv.savedLr, ?_⟩
      exact arm_liveAgree_after_write hAfterSz hNoAlias
        (fun r hr hne => hKeepBefore r hr (by simpa [slotDefs] using hne))
        (fun hne => absurd hd hne) (fun _ _ => rfl)
    | physGpr p =>
      rw [hd] at hD hBytes
      have hStep := step_arm_encMovImm64 s pc (Arm64.physGprOf p) imm (arm_physGprOf_lt_31 p)
        hInv.err hInv.pcEq hBytes
      apply hStep.mono
      rintro s' ⟨he', hp', hpr', hm', hrg'⟩
      have hNe := arm_physGprOf_ne_scratch p
      have hNe31 : (31#5 : BitVec 5) ≠ BitVec.ofNat 5 (Arm64.physGprOf p).toNat := by
        intro hc; have := congrArg BitVec.toNat hc
        simp [Nat.mod_eq_of_lt (by have := arm_physGprOf_lt_31 p; omega : (Arm64.physGprOf p).toNat < 32)] at this
        have := arm_physGprOf_lt_31 p; omega
      have hNe29 : (29#5 : BitVec 5) ≠ BitVec.ofNat 5 (Arm64.physGprOf p).toNat := by
        intro hc; have := congrArg BitVec.toNat hc
        simp [Nat.mod_eq_of_lt (by have := arm_physGprOf_lt_31 p; omega : (Arm64.physGprOf p).toNat < 32)] at this
        exact hNe.2.2.2.2.2.1 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this.symm))
      have hpLt : p < 16 := by rw [UInt8.lt_iff_toNat_lt]; exact hD
      refine ⟨hpr', he', hp', by rw [hrg' 31#5, ite_eq_right hNe31, hInv.spEq],
              by rw [hrg' 29#5, ite_eq_right hNe29, hInv.fpEq], by rw [hm', hInv.savedLr], ?_⟩
      apply arm_liveAgree_after_write hAfterSz hNoAlias
        (fun r hr hne => hKeepBefore r hr (by simpa [slotDefs] using hne))
      · intro _; unfold locValArm64; simp only [hd, hpLt, ↓reduceIte, hrg']
      · intro r' hne
        have hB' := hScalar r'
        unfold locValArm64
        cases hr' : plan.locOf r' with
        | physGpr p' =>
          rw [hr'] at hne hB'
          have hpNe : p' ≠ p := fun h => hne (by rw [h, hd])
          have hRegNe : BitVec.ofNat 5 (Arm64.physGprOf p').toNat ≠ BitVec.ofNat 5 (Arm64.physGprOf p).toNat := by
            intro hc; have := congrArg BitVec.toNat hc
            simp [Nat.mod_eq_of_lt (by have := arm_physGprOf_lt_31 p'; omega : (Arm64.physGprOf p').toNat < 32),
                  Nat.mod_eq_of_lt (by have := arm_physGprOf_lt_31 p; omega : (Arm64.physGprOf p).toNat < 32)] at this
            exact hpNe (arm_physGprOf_inj hB' hD (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)))
          simp [hrg' _, hRegNe]
        | spill sl' => simp [hm', hrg' 29#5, hNe29]
        | _ => rfl
    | spill sl =>
      rw [hd] at hD hBytes
      have hLen4 := arm_encMovImm64_len4 Arm64.x0 imm
      have hStep1 := step_arm_encMovImm64 s pc Arm64.x0 imm (by decide) hInv.err hInv.pcEq
        (hBytes.append_left hLen4)
      apply hStep1.trans
      rintro s1 ⟨he1, hp1, hpr1, hm1, hrg1⟩
      have hBy2 : ArmBytesAt s1 (pc + (Arm64.encMovImm64 Arm64.x0 imm).length) (Arm64.storeFromIntoVReg plan Arm64.x0 dst) := by
        unfold Arm64.storeFromIntoVReg; rw [hd]; exact (hBytes.append_right hLen4).of_program_eq hpr1
      have hSp1 : _root_.r (.GPR 31#5) s1 = armStackTop - BitVec.ofNat 64 fb := by
        rw [hrg1 31#5, ite_eq_right (by decide), hInv.spEq]
      have hFp1 : _root_.r (.GPR 29#5) s1 = armStackTop - BitVec.ofNat 64 fb := by
        rw [hrg1 29#5, ite_eq_right (by decide), hInv.fpEq]
      have hStep2 := step_arm_storeFromIntoVReg plan fb s1 (pc + (Arm64.encMovImm64 Arm64.x0 imm).length)
        Arm64.x0 dst (by decide) hfbLe (hScalar dst) he1 hp1 hSp1 hFp1 hBy2
      apply hStep2.mono
      rintro s2 ⟨he2, hp2, hpr2, hsp2, hfp2, hlr2, hdst2, hoth2⟩
      have hStoreEq : Arm64.storeFromIntoVReg plan Arm64.x0 dst = Arm64.wBytes (Arm64.encStr64UOff Arm64.x0 Arm64.x29 (Arm64.spillByteOff sl)) := by
        unfold Arm64.storeFromIntoVReg; rw [hd]
      rw [hStoreEq] at hp2
      refine ⟨hpr2.trans hpr1, he2, by simpa [List.length_append, Nat.add_assoc] using hp2,
              hsp2.trans hSp1, hfp2.trans hFp1, by rw [hlr2, hm1, hInv.savedLr], ?_⟩
      apply arm_liveAgree_after_write hAfterSz hNoAlias
        (fun r hr hne => hKeepBefore r hr (by simpa [slotDefs] using hne))
      · intro hne
        have h0 := hdst2 hne
        simpa [hrg1, Arm64.x0] using h0
      · intro r' hne
        have h2 := hoth2 r' hne (by
          have hloc := hScalar r'; cases heq : plan.locOf r' <;> simp [heq] at hloc ⊢ <;> assumption)
        rw [h2]
        exact locValArm64_pres_of_scratch hm1 (Or.inl rfl) (fun reg hne0 => by change reg ≠ 0#5 at hne0; simp [hrg1, Arm64.x0, hne0])
    | physSimd _ => rw [hd] at hD; cases hD
    | spill128 _ => rw [hd] at hD; cases hD
  | mov ty dst src =>
    cases ty <;> simp [isIsaSimBodySlot] at hSlotOk
    unfold Arm64.emitBodySlot? Arm64.emitBodySlotWith? at hEmit
    let copy := match plan.locOf src, plan.locOf dst with
      | .physGpr p, _ => Arm64.storeFromIntoVReg plan (Arm64.physGprOf p) dst
      | _, .physGpr p => Arm64.loadVRegInto plan src (Arm64.physGprOf p)
      | _, _ => Arm64.loadVRegInto plan src Arm64.x13 ++ Arm64.storeFromIntoVReg plan Arm64.x13 dst
    change some copy = some bs at hEmit
    obtain rfl := Option.some.inj hEmit
    unfold copy at hBytes ⊢
    have ⟨_, hSrcLoc⟩ := hReadUse src (by simp [slotUses])
    have hSrcB := hScalar src
    have hDstB := hScalar dst
    -- Match on `Arm64.copyGpr plan plan src dst` (unfolding via `locOf src`, `locOf dst`)
    cases hs : plan.locOf src with
    | physGpr pS =>
      have hBytes' : ArmBytesAt s pc (Arm64.storeFromIntoVReg plan (Arm64.physGprOf pS) dst) := by
        simpa only [hs] using hBytes
      have hStep := step_arm_storeFromIntoVReg plan fb s pc (Arm64.physGprOf pS) dst
        (arm_physGprOf_lt_31 pS) hfbLe hDstB hInv.err hInv.pcEq hInv.spEq hInv.fpEq hBytes'
      apply hStep.mono
      rintro s' ⟨he', hp', hpr', hsp', hfp', hlr', hdst', hoth'⟩
      have hSrcVal : _root_.r (.GPR (BitVec.ofNat 5 (Arm64.physGprOf pS).toNat)) s = (rdRegAt ssaRegs src).toBitVec := by
        unfold locValArm64 at hSrcLoc
        rw [hs] at hSrcLoc hSrcB
        have hpLt : pS < 16 := by rw [UInt8.lt_iff_toNat_lt]; exact hSrcB
        simp only [hpLt, ↓reduceIte] at hSrcLoc
        exact Option.some.inj hSrcLoc
      refine ⟨hpr', he', hp',
              hsp'.trans hInv.spEq, hfp'.trans hInv.fpEq, by rw [hlr', hInv.savedLr], ?_⟩
      apply arm_liveAgree_after_write hAfterSz hNoAlias
        (fun r hr hne => hKeepBefore r hr (by simpa [slotDefs] using hne))
      · intro hne; rw [← hSrcVal]; exact hdst' hne
      · intro r' hne; exact hoth' r' hne (by have hloc := hScalar r'; cases heq : plan.locOf r' <;> simp [heq] at hloc ⊢ <;> assumption)
    | spill slS =>
      cases hd : plan.locOf dst with
      | physGpr pD =>
        have hBytes' : ArmBytesAt s pc (Arm64.loadVRegInto plan src (Arm64.physGprOf pD)) := by
          simpa [hs, hd] using hBytes
        have hStep := step_arm_loadVRegInto plan s pc src (Arm64.physGprOf pD) (rdRegAt ssaRegs src).toBitVec
          (arm_physGprOf_lt_31 pD) hSrcLoc (hSpillK src) hInv.err hInv.pcEq hBytes'
        apply hStep.mono
        rintro s' ⟨he', hp', hpr', hm', hrg'⟩
        rw [hd] at hDstB
        have hNe := arm_physGprOf_ne_scratch pD
        have hNe31 : (31#5 : BitVec 5) ≠ BitVec.ofNat 5 (Arm64.physGprOf pD).toNat := by
          intro hc; have := congrArg BitVec.toNat hc
          simp [Nat.mod_eq_of_lt (by have := arm_physGprOf_lt_31 pD; omega : (Arm64.physGprOf pD).toNat < 32)] at this
          have := arm_physGprOf_lt_31 pD; omega
        have hNe29 : (29#5 : BitVec 5) ≠ BitVec.ofNat 5 (Arm64.physGprOf pD).toNat := by
          intro hc; have := congrArg BitVec.toNat hc
          simp [Nat.mod_eq_of_lt (by have := arm_physGprOf_lt_31 pD; omega : (Arm64.physGprOf pD).toNat < 32)] at this
          exact hNe.2.2.2.2.2.1 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this.symm))
        have hpLt : pD < 16 := by rw [UInt8.lt_iff_toNat_lt]; exact hDstB
        refine ⟨hpr', he', hp',
                by rw [hrg' 31#5, ite_eq_right hNe31, hInv.spEq],
                by rw [hrg' 29#5, ite_eq_right hNe29, hInv.fpEq],
                by rw [hm', hInv.savedLr], ?_⟩
        apply arm_liveAgree_after_write hAfterSz hNoAlias
          (fun r hr hne => hKeepBefore r hr (by simpa [slotDefs] using hne))
        · intro _; unfold locValArm64; simp only [hd, hpLt, ↓reduceIte, hrg']
        · intro r' hne
          have hB' := hScalar r'
          unfold locValArm64
          cases hr' : plan.locOf r' with
          | physGpr p' =>
            rw [hr'] at hne hB'
            have hpNe : p' ≠ pD := fun h => hne (by rw [h, hd])
            have hRegNe : BitVec.ofNat 5 (Arm64.physGprOf p').toNat ≠ BitVec.ofNat 5 (Arm64.physGprOf pD).toNat := by
              intro hc; have := congrArg BitVec.toNat hc
              simp [Nat.mod_eq_of_lt (by have := arm_physGprOf_lt_31 p'; omega : (Arm64.physGprOf p').toNat < 32),
                    Nat.mod_eq_of_lt (by have := arm_physGprOf_lt_31 pD; omega : (Arm64.physGprOf pD).toNat < 32)] at this
              exact hpNe (arm_physGprOf_inj hB' hDstB (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)))
            simp [hrg' _, hRegNe]
          | spill sl' => simp [hm', hrg' 29#5, hNe29]
          | _ => rfl
      | spill _ | erased =>
        have hBytes' : ArmBytesAt s pc (Arm64.loadVRegInto plan src Arm64.x13 ++ Arm64.storeFromIntoVReg plan Arm64.x13 dst) := by
          simpa [hs, hd] using hBytes
        have hLen1 := arm_loadVRegInto_len4 plan src Arm64.x13 (hScalarSimple src)
        have hStep1 := step_arm_loadVRegInto plan s pc src Arm64.x13 (rdRegAt ssaRegs src).toBitVec
          (by decide) hSrcLoc (hSpillK src) hInv.err hInv.pcEq (hBytes'.append_left hLen1)
        apply hStep1.trans
        rintro s1 ⟨he1, hp1, hpr1, hm1, hrg1⟩
        have hSp1 : _root_.r (.GPR 31#5) s1 = armStackTop - BitVec.ofNat 64 fb := by
          rw [hrg1 31#5, ite_eq_right (by decide), hInv.spEq]
        have hFp1 : _root_.r (.GPR 29#5) s1 = armStackTop - BitVec.ofNat 64 fb := by
          rw [hrg1 29#5, ite_eq_right (by decide), hInv.fpEq]
        have hStep2 := step_arm_storeFromIntoVReg plan fb s1 (pc + (Arm64.loadVRegInto plan src Arm64.x13).length)
          Arm64.x13 dst (by decide) hfbLe hDstB he1 hp1 hSp1 hFp1 ((hBytes'.append_right hLen1).of_program_eq hpr1)
        apply hStep2.mono
        rintro s2 ⟨he2, hp2, hpr2, hsp2, hfp2, hlr2, hdst2, hoth2⟩
        refine ⟨hpr2.trans hpr1, he2, by simpa [Nat.add_assoc] using hp2,
                hsp2.trans hSp1, hfp2.trans hFp1, by rw [hlr2, hm1, hInv.savedLr], ?_⟩
        apply arm_liveAgree_after_write hAfterSz hNoAlias
          (fun r hr hne => hKeepBefore r hr (by simpa [slotDefs] using hne))
        · intro hne; have h0 := hdst2 hne; simpa [hrg1, Arm64.x13] using h0
        · intro r' hne
          rw [hoth2 r' hne (by have hloc := hScalar r'; cases heq : plan.locOf r' <;> simp [heq] at hloc ⊢ <;> assumption)]
          exact locValArm64_pres_of_scratch hm1 (Or.inr (Or.inl rfl)) (fun reg hne13 => by change reg ≠ 13#5 at hne13; simp [hrg1, Arm64.x13, hne13])
      | physSimd _ => rw [hd] at hDstB; cases hDstB
      | spill128 _ => rw [hd] at hDstB; cases hDstB
    | erased => unfold locValArm64 at hSrcLoc; rw [hs] at hSrcLoc; cases hSrcLoc
    | physSimd _ => rw [hs] at hSrcB; cases hSrcB
    | spill128 _ => rw [hs] at hSrcB; cases hSrcB
  | alu op dst s1 s2 =>
    have hop : isStraightlineAluOp op = true := hSlotOk
    have ⟨_, hLoc1⟩ := hReadUse s1 (by simp [slotUses])
    have ⟨_, hLoc2⟩ := hReadUse s2 (by simp [slotUses])
    let opWord : UInt32 := match op with
      | .add64 => Arm64.encAddReg true Arm64.x0 Arm64.x13 Arm64.x14
      | .sub64 => Arm64.encSubReg true Arm64.x0 Arm64.x13 Arm64.x14
      | .and64 => Arm64.encAndReg true Arm64.x0 Arm64.x13 Arm64.x14
      | .or64  => Arm64.encOrrReg true Arm64.x0 Arm64.x13 Arm64.x14
      | _      => Arm64.encEorReg true Arm64.x0 Arm64.x13 Arm64.x14
    have hBsEq : bs = Arm64.loadVRegInto plan s1 Arm64.x13 ++
        Arm64.loadVRegInto plan s2 Arm64.x14 ++
        Arm64.wBytes opWord ++
        Arm64.storeFromIntoVReg plan Arm64.x0 dst := by
      cases op <;> simp [isStraightlineAluOp] at hop <;>
        (unfold Arm64.emitBodySlot? Arm64.emitBodySlotWith? at hEmit; simp only [Option.some.injEq] at hEmit;
         rw [← hEmit] <;> simp [opWord, List.append_assoc])
    rw [hBsEq] at hBytes ⊢
    have hL1 := arm_loadVRegInto_len4 plan s1 Arm64.x13 (hScalarSimple s1)
    have hL2 := arm_loadVRegInto_len4 plan s2 Arm64.x14 (hScalarSimple s2)
    rw [List.append_assoc, List.append_assoc] at hBytes
    have hStep1 := step_arm_loadVRegInto plan s pc s1 Arm64.x13 (rdRegAt ssaRegs s1).toBitVec
      (by decide) hLoc1 (hSpillK s1) hInv.err hInv.pcEq (hBytes.append_left hL1)
    apply hStep1.trans
    rintro s1st ⟨he1, hp1, hpr1, hm1, hrg1⟩
    have hBy1 := (hBytes.append_right hL1).of_program_eq hpr1
    have hLoc2' : locValArm64 plan s1st s2 = some (rdRegAt ssaRegs s2).toBitVec := by
      rw [locValArm64_pres_of_scratch hm1 (Or.inr (Or.inl rfl)) (fun reg hne => by change reg ≠ 13#5 at hne; simp [hrg1, Arm64.x13, hne])]
      exact hLoc2
    have hStep2 := step_arm_loadVRegInto plan s1st (pc + (Arm64.loadVRegInto plan s1 Arm64.x13).length)
      s2 Arm64.x14 (rdRegAt ssaRegs s2).toBitVec (by decide) hLoc2' (hSpillK s2) he1 hp1 (hBy1.append_left hL2)
    apply hStep2.trans
    rintro s2st ⟨he2, hp2, hpr2, hm2, hrg2⟩
    have hBy2 := (hBy1.append_right hL2).of_program_eq hpr2
    obtain ⟨hFetchOp, hBy3⟩ := hBy2.head_wBytes
    have hOpStep := step_arm_alu64 s2st _ op hop he2 hp2 (by cases op <;> exact hFetchOp)
    apply Arm64Reach.trans (Arm64Reach.one (P := fun x => x = stepi s2st) rfl)
    rintro _ rfl
    obtain ⟨he3, hp3, hpr3, hm3, hrg3⟩ := hOpStep
    have hSp3 : _root_.r (.GPR 31#5) (stepi s2st) = armStackTop - BitVec.ofNat 64 fb := by
      rw [hrg3 31#5, ite_eq_right (by decide), hrg2 31#5, ite_eq_right (by decide), hrg1 31#5, ite_eq_right (by decide), hInv.spEq]
    have hFp3 : _root_.r (.GPR 29#5) (stepi s2st) = armStackTop - BitVec.ofNat 64 fb := by
      rw [hrg3 29#5, ite_eq_right (by decide), hrg2 29#5, ite_eq_right (by decide), hrg1 29#5, ite_eq_right (by decide), hInv.fpEq]
    have hStep4 := step_arm_storeFromIntoVReg plan fb (stepi s2st) _ Arm64.x0 dst
      (by decide) hfbLe (hScalar dst) he3 hp3 hSp3 hFp3 (hBy3.of_program_eq hpr3)
    apply hStep4.mono
    rintro s4 ⟨he4, hp4, hpr4, hsp4, hfp4, hlr4, hdst4, hoth4⟩
    have hPcFinal : pc + (Arm64.loadVRegInto plan s1 Arm64.x13).length +
        (Arm64.loadVRegInto plan s2 Arm64.x14).length + 4 +
        (Arm64.storeFromIntoVReg plan Arm64.x0 dst).length =
        pc + (Arm64.loadVRegInto plan s1 Arm64.x13 ++ Arm64.loadVRegInto plan s2 Arm64.x14 ++
              Arm64.wBytes opWord ++ Arm64.storeFromIntoVReg plan Arm64.x0 dst).length := by
      simp [Arm64.wBytes]; omega
    refine ⟨hpr4.trans (hpr3.trans (hpr2.trans hpr1)), he4, by rw [hp4, hPcFinal],
            hsp4.trans hSp3, hfp4.trans hFp3, by rw [hlr4, hm3, hm2, hm1, hInv.savedLr], ?_⟩
    apply arm_liveAgree_after_write hAfterSz hNoAlias
      (fun r hr hne => hKeepBefore r hr (by simpa [slotDefs] using hne))
    · intro hne
      have h0 := hdst4 hne
      simp [hrg3, hrg2, hrg1, Arm64.x0, Arm64.x13, Arm64.x14] at h0
      cases op <;> simp [isStraightlineAluOp] at hop <;> exact h0
    · intro r' hne
      rw [hoth4 r' hne (by have hloc := hScalar r'; cases heq : plan.locOf r' <;> simp [heq] at hloc ⊢ <;> assumption),
          locValArm64_pres_of_scratch hm3 (Or.inl rfl) (fun reg hne0 => by change reg ≠ 0#5 at hne0; rw [hrg3 reg, ite_eq_right hne0]),
          locValArm64_pres_of_scratch hm2 (Or.inr (Or.inr rfl)) (fun reg hne14 => by change reg ≠ 14#5 at hne14; simp [hrg2, Arm64.x14, hne14]),
          locValArm64_pres_of_scratch hm1 (Or.inr (Or.inl rfl)) (fun reg hne13 => by change reg ≠ 13#5 at hne13; simp [hrg1, Arm64.x13, hne13])]
  | aluImm op dst s1 imm32 =>
    have hop : isStraightlineAluOp op = true := hSlotOk
    have ⟨_, hLoc1⟩ := hReadUse s1 (by simp [slotUses])
    let imm64 := UInt64.ofBitVec ((Int32.ofBitVec imm32.toBitVec).toBitVec.signExtend 64)
    let opWord : UInt32 := match op with
      | .add64 => Arm64.encAddReg true Arm64.x0 Arm64.x13 Arm64.x14
      | .sub64 => Arm64.encSubReg true Arm64.x0 Arm64.x13 Arm64.x14
      | .and64 => Arm64.encAndReg true Arm64.x0 Arm64.x13 Arm64.x14
      | .or64  => Arm64.encOrrReg true Arm64.x0 Arm64.x13 Arm64.x14
      | _      => Arm64.encEorReg true Arm64.x0 Arm64.x13 Arm64.x14
    have hBsEq : bs = Arm64.loadVRegInto plan s1 Arm64.x13 ++
        Arm64.encMovImm64 Arm64.x14 imm64 ++
        Arm64.wBytes opWord ++
        Arm64.storeFromIntoVReg plan Arm64.x0 dst := by
      cases op <;> simp [isStraightlineAluOp] at hop <;>
        (unfold Arm64.emitBodySlot? Arm64.emitBodySlotWith? at hEmit; simp only [aluOpSupportsImm, Bool.not_true,
           Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at hEmit;
         rw [← hEmit] <;> simp [opWord, imm64, List.append_assoc])
    rw [hBsEq] at hBytes ⊢
    have hL1 := arm_loadVRegInto_len4 plan s1 Arm64.x13 (hScalarSimple s1)
    have hL2 := arm_encMovImm64_len4 Arm64.x14 imm64
    rw [List.append_assoc, List.append_assoc] at hBytes
    have hStep1 := step_arm_loadVRegInto plan s pc s1 Arm64.x13 (rdRegAt ssaRegs s1).toBitVec
      (by decide) hLoc1 (hSpillK s1) hInv.err hInv.pcEq (hBytes.append_left hL1)
    apply hStep1.trans
    rintro s1st ⟨he1, hp1, hpr1, hm1, hrg1⟩
    have hBy1 := (hBytes.append_right hL1).of_program_eq hpr1
    have hStep2 := step_arm_encMovImm64 s1st (pc + (Arm64.loadVRegInto plan s1 Arm64.x13).length)
      Arm64.x14 imm64 (by decide) he1 hp1 (hBy1.append_left hL2)
    apply hStep2.trans
    rintro s2st ⟨he2, hp2, hpr2, hm2, hrg2⟩
    have hBy2 := (hBy1.append_right hL2).of_program_eq hpr2
    obtain ⟨hFetchOp, hBy3⟩ := hBy2.head_wBytes
    have hOpStep := step_arm_alu64 s2st _ op hop he2 hp2 (by cases op <;> exact hFetchOp)
    apply Arm64Reach.trans (Arm64Reach.one (P := fun x => x = stepi s2st) rfl)
    rintro _ rfl
    obtain ⟨he3, hp3, hpr3, hm3, hrg3⟩ := hOpStep
    have hSp3 : _root_.r (.GPR 31#5) (stepi s2st) = armStackTop - BitVec.ofNat 64 fb := by
      rw [hrg3 31#5, ite_eq_right (by decide), hrg2 31#5, ite_eq_right (by decide), hrg1 31#5, ite_eq_right (by decide), hInv.spEq]
    have hFp3 : _root_.r (.GPR 29#5) (stepi s2st) = armStackTop - BitVec.ofNat 64 fb := by
      rw [hrg3 29#5, ite_eq_right (by decide), hrg2 29#5, ite_eq_right (by decide), hrg1 29#5, ite_eq_right (by decide), hInv.fpEq]
    have hStep4 := step_arm_storeFromIntoVReg plan fb (stepi s2st) _ Arm64.x0 dst
      (by decide) hfbLe (hScalar dst) he3 hp3 hSp3 hFp3 (hBy3.of_program_eq hpr3)
    apply hStep4.mono
    rintro s4 ⟨he4, hp4, hpr4, hsp4, hfp4, hlr4, hdst4, hoth4⟩
    have hPcFinal : pc + (Arm64.loadVRegInto plan s1 Arm64.x13).length +
        (Arm64.encMovImm64 Arm64.x14 imm64).length + 4 +
        (Arm64.storeFromIntoVReg plan Arm64.x0 dst).length =
        pc + (Arm64.loadVRegInto plan s1 Arm64.x13 ++ Arm64.encMovImm64 Arm64.x14 imm64 ++
              Arm64.wBytes opWord ++ Arm64.storeFromIntoVReg plan Arm64.x0 dst).length := by
      simp [Arm64.wBytes]; omega
    refine ⟨hpr4.trans (hpr3.trans (hpr2.trans hpr1)), he4, by rw [hp4, hPcFinal],
            hsp4.trans hSp3, hfp4.trans hFp3, by rw [hlr4, hm3, hm2, hm1, hInv.savedLr], ?_⟩
    apply arm_liveAgree_after_write hAfterSz hNoAlias
      (fun r hr hne => hKeepBefore r hr (by simpa [slotDefs] using hne))
    · intro hne
      have h0 := hdst4 hne
      simp [hrg3, hrg2, hrg1, Arm64.x0, Arm64.x13, Arm64.x14] at h0
      cases op <;> simp [isStraightlineAluOp] at hop <;> exact h0
    · intro r' hne
      rw [hoth4 r' hne (by have hloc := hScalar r'; cases heq : plan.locOf r' <;> simp [heq] at hloc ⊢ <;> assumption),
          locValArm64_pres_of_scratch hm3 (Or.inl rfl) (fun reg hne0 => by change reg ≠ 0#5 at hne0; rw [hrg3 reg, ite_eq_right hne0]),
          locValArm64_pres_of_scratch hm2 (Or.inr (Or.inr rfl)) (fun reg hne14 => by change reg ≠ 14#5 at hne14; simp [hrg2, Arm64.x14, hne14]),
          locValArm64_pres_of_scratch hm1 (Or.inr (Or.inl rfl)) (fun reg hne13 => by change reg ≠ 13#5 at hne13; simp [hrg1, Arm64.x13, hne13])]
  | _ => simp [isIsaSimBodySlot] at hSlotOk

private theorem live_has_use {fn : SinterFunc} {plan : AllocPlan} {r : VReg}
    {slots : List SinterSlot} (hr : r ∈ (singleBlockLiveCheck fn plan slots).1) :
    ∃ sl ∈ slots, r ∈ slotUses fn sl := by
  induction slots with
  | nil => simp [singleBlockLiveCheck] at hr
  | cons a tl ih =>
    rw [singleBlockLiveCheck_cons] at hr
    dsimp only at hr
    rcases mem_joinRegs.mp hr with h | h
    · obtain ⟨sl, hm, hu⟩ := ih (List.mem_filter.mp h).1
      exact ⟨sl, List.mem_cons_of_mem _ hm, hu⟩
    · exact ⟨a, List.mem_cons_self .., h⟩

/-- **Arbitrary-Length `N`-Slot Compositional ARM64 Body Simulation Theorem**:
    Composes `simulates_body_slot_arm64` inductively across ANY straight-line body `bodySlots`
    of arbitrary length `N` ending in `.ret .i64 valReg tok`. -/
theorem simulates_body_slots_arm64 {fn : SinterFunc} {plan : AllocPlan} {funcOffs : Array Nat}
    {fb : Nat} {valReg tok : VReg}
    (hfbLe : fb ≤ 4080)
    (hScalar : ∀ r : VReg, match plan.locOf r with
      | .physGpr p => p.toNat < 16
      | .spill sl => sl < plan.numSpills ∧ 64 + 8 * sl.toNat + 8 ≤ fb
      | .erased => True
      | _ => False)
    (hUseNonErased : ∀ sl : SinterSlot, ∀ r ∈ slotUses fn sl, sl ∈ ([] : List SinterSlot) → True)
    :
    ∀ (bodySlots : List SinterSlot) (bodyBytes : List UInt8) (ssaRegs : Array UInt64)
      (pc : Nat) (s : ArmState),
      ssaRegs.size = fn.numRegs.toNat →
      bodySlots.all isIsaSimBodySlot = true →
      (∀ sl ∈ bodySlots ++ [.ret .i64 valReg tok], ∀ r ∈ slotUses fn sl,
        plan.locOf r ≠ .erased ∧ r.toNat < fn.numRegs.toNat) →
      emitBodySlotsBytes (Arm64.emitBodySlot? fn plan funcOffs) 4 pc bodySlots = some bodyBytes →
      (singleBlockLiveCheck fn plan (bodySlots ++ [.ret .i64 valReg tok])).2 = true →
      ArmBodyInv plan fb ssaRegs (singleBlockLiveCheck fn plan (bodySlots ++ [.ret .i64 valReg tok])).1 pc s →
      ArmBytesAt s pc bodyBytes →
      Arm64Reach s (fun s' =>
        s'.program = s.program ∧
        ArmBodyInv plan fb (evalBodyRegs bodySlots ssaRegs) [valReg] (pc + bodyBytes.length) s') := by
  -- Retain the original empty-list premise for callers using named arguments.
  -- The non-erasure bound for actual operands comes from hUses below.
  have _ := hUseNonErased
  intro bodySlots
  induction bodySlots with
  | nil =>
    intro bodyBytes ssaRegs pc s _ _ _ hEmit _ hInv _
    simp only [emitBodySlotsBytes, Option.some.injEq] at hEmit
    subst hEmit
    have hLive : (singleBlockLiveCheck fn plan [.ret .i64 valReg tok]).1 = [valReg] := by
      simp [singleBlockLiveCheck, slotDefs, slotUses, joinRegs]
    rw [List.nil_append, hLive] at hInv
    exact Arm64Reach.refl ⟨rfl, by simpa [evalBodyRegs] using hInv⟩
  | cons sl rest ih =>
    intro bodyBytes ssaRegs pc s hSz hAllOk hUses hEmit hLiveOk hInv hBytes
    simp only [List.all_cons, Bool.and_eq_true] at hAllOk
    simp only [emitBodySlotsBytes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hEmit
    obtain ⟨_, _, bsSl, hEmitSl, _, hAlG, tailBytes, hEmitTail, hEqBytes⟩ := hEmit
    cases hEqBytes
    have hAl4 : bsSl.length % 4 = 0 := by
      have h1 : ((bsSl.length % 4 == 0) = true) := by
        cases h : (bsSl.length % 4 == 0)
        · rw [h] at hAlG; simp [guard] at hAlG
        · rfl
      exact beq_iff_eq.mp h1
    rw [List.cons_append] at hLiveOk hInv
    rw [singleBlockLiveCheck_cons] at hLiveOk hInv
    dsimp only at hLiveOk hInv
    simp only [Bool.and_eq_true] at hLiveOk
    have hAfterNonErased : ∀ r ∈ (singleBlockLiveCheck fn plan (rest ++ [.ret .i64 valReg tok])).1,
        plan.locOf r ≠ .erased ∧ r.toNat < fn.numRegs.toNat := by
      intro r hr
      obtain ⟨sl', hMem, hU⟩ := live_has_use hr
      exact hUses sl' (List.mem_cons_of_mem _ hMem) r hU
    have hStep1 := simulates_body_slot_arm64 hfbLe hSz hAllOk.1 hEmitSl hScalar hAfterNonErased
      hLiveOk.1.2 hInv (hBytes.append_left hAl4)
    apply hStep1.trans
    rintro s1 ⟨hpr1, hInv1⟩
    have hStep2 := ih tailBytes (stepBodyRegs ssaRegs sl) (pc + bsSl.length) s1
      (by rw [stepBodyRegs_size, hSz]) hAllOk.2
      (fun sl' hmem => hUses sl' (List.mem_cons_of_mem _ hmem))
      hEmitTail hLiveOk.1.1 hInv1 ((hBytes.append_right hAl4).of_program_eq hpr1)
    apply hStep2.mono
    rintro s2 ⟨hpr2, hInv2⟩
    refine ⟨hpr2.trans hpr1, ?_⟩
    simpa [evalBodyRegs, List.length_append, Nat.add_assoc] using hInv2

#trjitt_verify_axioms simulates_body_slot_arm64
#trjitt_verify_axioms simulates_body_slots_arm64

/-- Step `emitFrameTeardown plan ++ wBytes encRet` after loading return value into `x0`. -/
private theorem simulates_ret_arm64 {fn : SinterFunc} {plan : AllocPlan} {funcOffs blkOffs : Array Nat}
    {valReg tok : VReg} {ssaRegs : Array UInt64} {pc : Nat} {s : ArmState} {termBytes : List UInt8}
    (hfbLe : Arm64.frameBytes plan.numSpills plan.numSpill128 ≤ 4080)
    (hScalar : ∀ r : VReg, match plan.locOf r with
      | .physGpr p => p.toNat < 16
      | .spill sl => sl < plan.numSpills ∧ 64 + 8 * sl.toNat + 8 ≤ Arm64.frameBytes plan.numSpills plan.numSpill128
      | .erased => True
      | _ => False)
    (hEmit : Arm64.emitTermSlot? fn plan funcOffs blkOffs pc (.ret .i64 valReg tok) = some termBytes)
    (hInv : ArmBodyInv plan (Arm64.frameBytes plan.numSpills plan.numSpill128) ssaRegs [valReg] pc s)
    (hBytes : ArmBytesAt s pc termBytes) :
    Arm64Reach s fun s' =>
      read_err s' = .None ∧
      read_gpr 64 0 s' = (rdRegAt ssaRegs valReg).toBitVec ∧
      read_pc s' = 0x100#64 ∧
      read_gpr 64 31 s' = armStackTop := by
  let fb := Arm64.frameBytes plan.numSpills plan.numSpill128
  obtain ⟨hfb16, hfb64⟩ := arm_frameBytes_props plan.numSpills plan.numSpill128
  have hScalarSimple : match plan.locOf valReg with | .physGpr _ | .spill _ | .erased => True | _ => False := by
    have hloc := hScalar valReg; cases heq : plan.locOf valReg <;> simp [heq] at hloc ⊢ <;> assumption
  have hSpillK : match plan.locOf valReg with | .spill sl => Arm64.spillByteOff sl / 8 < 4096 | _ => True := by
    have h := hScalar valReg; cases hl : plan.locOf valReg <;> rw [hl] at h
    · trivial
    · cases h
    · unfold Arm64.spillByteOff; omega
    · cases h
    · trivial
  obtain ⟨v, hSsa, hLoc⟩ := hInv.liveAgree valReg (List.mem_cons_self ..)
  have hvEq : v = (rdRegAt ssaRegs valReg).toBitVec := by
    unfold rdRegAt
    by_cases hlt : valReg.toNat < ssaRegs.size
    · rw [getElem?_pos ssaRegs valReg.toNat hlt] at hSsa; rw [dite_eq_left hlt]; exact (Option.some.inj hSsa).symm
    · rw [getElem?_neg ssaRegs valReg.toNat hlt] at hSsa; cases hSsa
  rw [hvEq] at hLoc
  unfold Arm64.emitTermSlot? Arm64.emitFrameTeardown Arm64.emitAddSp at hEmit
  simp only [↓reduceIte, hfbLe, Option.some.injEq] at hEmit
  subst hEmit
  have hL0 := arm_loadVRegInto_len4 plan valReg Arm64.x0 hScalarSimple
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at hBytes
  have hStep0 := step_arm_loadVRegInto plan s pc valReg Arm64.x0 (rdRegAt ssaRegs valReg).toBitVec
    (by decide) hLoc hSpillK hInv.err hInv.pcEq (hBytes.append_left hL0)
  apply hStep0.trans
  rintro s1 ⟨he1, hp1, hpr1, hm1, hrg1⟩
  have hBy1 := (hBytes.append_right hL0).of_program_eq hpr1
  have hSp1 : _root_.r (.GPR 31#5) s1 = armStackTop - BitVec.ofNat 64 fb := by
    rw [hrg1 31#5, ite_eq_right (by decide), hInv.spEq]
  have hAl1 : CheckSPAlignment s1 := arm_sp_aligned_of_fb hfb16 hfbLe s1 hSp1
  -- LDR x23, [sp, #48]
  obtain ⟨hF1, hBy2⟩ := hBy1.head_wBytes
  have hSt1 := step_arm_ldr64UOff s1 _ Arm64.x23 Arm64.xsp 48 (by decide) (by decide) rfl (by decide)
    (fun _ => hAl1) he1 hp1 hF1
  apply Arm64Reach.trans (Arm64Reach.one (P := fun x => x = stepi s1) rfl)
  rintro _ rfl
  obtain ⟨he2, hp2, hpr2, hm2, hrg2⟩ := hSt1
  have hSp2 : _root_.r (.GPR 31#5) (stepi s1) = armStackTop - BitVec.ofNat 64 fb := by
    rw [hrg2 31#5, ite_eq_right (by decide), hSp1]
  have hAl2 : CheckSPAlignment (stepi s1) := arm_sp_aligned_of_fb hfb16 hfbLe _ hSp2
  -- LDP x21, x22, [sp, #32]
  obtain ⟨hF2, hBy3⟩ := (hBy2.of_program_eq hpr2).head_wBytes
  have hSt2 := step_arm_ldp64_signed (stepi s1) _ Arm64.x21 Arm64.x22 32 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    hAl2 he2 hp2 hF2
  apply Arm64Reach.trans (Arm64Reach.one (P := fun x => x = stepi (stepi s1)) rfl)
  rintro _ rfl
  obtain ⟨he3, hp3, hpr3, hm3, hrg3⟩ := hSt2
  have hSp3 : _root_.r (.GPR 31#5) (stepi (stepi s1)) = armStackTop - BitVec.ofNat 64 fb := by
    rw [hrg3 31#5, ite_eq_right (by decide), ite_eq_right (by decide), hSp2]
  have hAl3 : CheckSPAlignment _ := arm_sp_aligned_of_fb hfb16 hfbLe _ hSp3
  -- LDP x19, x20, [sp, #16]
  obtain ⟨hF3, hBy4⟩ := (hBy3.of_program_eq hpr3).head_wBytes
  have hSt3 := step_arm_ldp64_signed _ _ Arm64.x19 Arm64.x20 16 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    hAl3 he3 hp3 hF3
  apply Arm64Reach.trans (Arm64Reach.one (P := fun x => x = (stepi (stepi (stepi s1)))) rfl)
  rintro _ rfl
  obtain ⟨he4, hp4, hpr4, hm4, hrg4⟩ := hSt3
  have hSp4 : _root_.r (.GPR 31#5) (stepi (stepi (stepi s1))) = armStackTop - BitVec.ofNat 64 fb := by
    rw [hrg4 31#5, ite_eq_right (by decide), ite_eq_right (by decide), hSp3]
  have hAl4 : CheckSPAlignment _ := arm_sp_aligned_of_fb hfb16 hfbLe _ hSp4
  -- LDP x29, x30, [sp, #0]
  obtain ⟨hF4, hBy5⟩ := (hBy4.of_program_eq hpr4).head_wBytes
  have hSt4 := step_arm_ldp64_signed _ _ Arm64.x29 Arm64.x30 0 (Or.inl ⟨rfl, rfl, rfl⟩)
    hAl4 he4 hp4 hF4
  apply Arm64Reach.trans (Arm64Reach.one (P := fun x => x = (stepi (stepi (stepi (stepi s1))))) rfl)
  rintro _ rfl
  obtain ⟨he5, hp5, hpr5, hm5, hrg5⟩ := hSt4
  -- ADD sp, sp, #fb
  obtain ⟨hF5, hBy6⟩ := (hBy5.of_program_eq hpr5).head_wBytes
  have hSt5 := step_arm_addSubImm_sp _ _ false fb hfbLe he5 hp5 hF5
  apply Arm64Reach.trans (Arm64Reach.one (P := fun x => x = (stepi (stepi (stepi (stepi (stepi s1)))))) rfl)
  rintro _ rfl
  obtain ⟨he6, hp6, hpr6, hm6, hrg6⟩ := hSt5
  -- RET
  have hF6 := (hBy6.of_program_eq hpr6).single_wBytes
  have hSt6 := step_arm_ret _ _ he6 hp6 hF6
  apply Arm64Reach.one
  obtain ⟨he7, hp7, _, _, hrg7⟩ := hSt6
  refine ⟨he7, ?_, ?_, ?_⟩
  · change _root_.r (.GPR 0#5) _ = _
    rw [hrg7, hrg6, ite_eq_right (by decide), hrg5, ite_eq_right (by decide), ite_eq_right (by decide),
      hrg4, ite_eq_right (by decide), ite_eq_right (by decide), hrg3, ite_eq_right (by decide),
      ite_eq_right (by decide), hrg2, ite_eq_right (by decide), hrg1, ite_eq_left (by decide)]
  · rw [hp7, hrg6, ite_eq_right (by decide), hrg5, ite_eq_left (by decide),
      hSp4, BitVec.add_zero, hm4, hm3, hm2, hm1, hInv.savedLr]
  · change _root_.r (.GPR 31#5) _ = _
    rw [hrg7, hrg6, ite_eq_left rfl, ite_eq_right (by decide), hrg5, ite_eq_right (by decide), ite_eq_right (by decide), hSp4, BitVec.sub_add_cancel]

/-- Step `Arm64.emitPrologue fn plan` from `armCallEntry` (`≤ 5` args) into `ArmBodyInv`. -/
private theorem simulates_prologue_arm64 {fn : SinterFunc} {plan : AllocPlan}
    {code : ByteArray} {args : List UInt64} {formals entryLive : List VReg}
    (hBlks : fn.blocks.size = 1)
    (hParams : fn.getArgs fn.blocks[0]!.paramsOff fn.blocks[0]!.paramsCnt = some formals)
    (hArity : formals.length ≤ 5)
    (hArgsLen : formals.length = args.length)
    (hNodup : formals.Nodup)
    (hfbLe : Arm64.frameBytes plan.numSpills plan.numSpill128 ≤ 4080)
    (hScalar : ∀ r : VReg, match plan.locOf r with
      | .physGpr p => p.toNat < 16
      | .spill sl => sl < plan.numSpills ∧ 64 + 8 * sl.toNat + 8 ≤ Arm64.frameBytes plan.numSpills plan.numSpill128
      | .erased => True
      | _ => False)
    (hEntrySub : ∀ r ∈ entryLive, r ∈ formals ∧ plan.locOf r ≠ .erased ∧ r.toNat < fn.numRegs.toNat)
    (hNoAlias : noDupLocs ((joinRegs entryLive formals).map plan.locOf) = true)
    (hBytes : ArmBytesAt (armCallEntry code 0 args) 0 (Arm64.emitPrologue fn plan)) :
    Arm64Reach (armCallEntry code 0 args) fun s' =>
      s'.program = (armCallEntry code 0 args).program ∧
      ArmBodyInv plan (Arm64.frameBytes plan.numSpills plan.numSpill128)
        ((formals.zip args).foldl (fun acc (f, v) => wrRegAt acc f v) (Array.replicate fn.numRegs.toNat 0))
        entryLive (Arm64.emitPrologue fn plan).length s' := by
  let fb := Arm64.frameBytes plan.numSpills plan.numSpill128
  obtain ⟨hfb16, hfb64⟩ := arm_frameBytes_props plan.numSpills plan.numSpill128
  let s0 := armCallEntry code 0 args
  -- Verify initial registers of `s0 = armCallEntry code 0 args`
  have hInitFold : ∀ (xs : List (UInt64 × Nat)) (st : ArmState),
      let st' := xs.foldl (init := st) fun s (v, i) =>
        if i < 5 then write_gpr 64 (BitVec.ofNat 5 (i + 1)) v.toBitVec s else s
      read_err st' = read_err st ∧ read_pc st' = read_pc st ∧ st'.program = st.program ∧
      _root_.r (.GPR 31#5) st' = _root_.r (.GPR 31#5) st ∧ _root_.r (.GPR 30#5) st' = _root_.r (.GPR 30#5) st ∧
      (∀ (j : Nat), j < 5 → (∀ p ∈ xs, p.2 ≠ j) →
        _root_.r (.GPR (BitVec.ofNat 5 (j + 1))) st' = _root_.r (.GPR (BitVec.ofNat 5 (j + 1))) st) := by
    intro xs
    induction xs with
    | nil => intro st; exact ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ => rfl⟩
    | cons p tl ih =>
      intro st
      rcases p with ⟨v, idx⟩
      rw [List.foldl_cons]
      have hRec := ih (if idx < 5 then write_gpr 64 (BitVec.ofNat 5 (idx + 1)) v.toBitVec st else st)
      dsimp only at hRec ⊢
      by_cases h5 : idx < 5
      · simp only [h5, ↓reduceIte] at hRec ⊢
        have hNe31 : (31#5 : BitVec 5) ≠ BitVec.ofNat 5 (idx + 1) := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : idx + 1 < 32)] at this; omega
        have hNe30 : (30#5 : BitVec 5) ≠ BitVec.ofNat 5 (idx + 1) := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : idx + 1 < 32)] at this; omega
        refine ⟨by simpa [write_gpr, read_err, r_of_w_different] using hRec.1,
                by simpa [write_gpr, read_pc, r_of_w_different] using hRec.2.1,
                by simpa [write_gpr, w_program] using hRec.2.2.1,
                by simpa [write_gpr, r_of_w_different, hNe31] using hRec.2.2.2.1,
                by simpa [write_gpr, r_of_w_different, hNe30] using hRec.2.2.2.2.1, ?_⟩
        intro j hj hNotIn
        have hneIdx : j ≠ idx := (hNotIn (v, idx) (List.mem_cons_self ..)).symm
        have hBvNe : BitVec.ofNat 5 (j + 1) ≠ BitVec.ofNat 5 (idx + 1) := by
          intro h; have := congrArg BitVec.toNat h
          simp [Nat.mod_eq_of_lt (by omega : j + 1 < 32), Nat.mod_eq_of_lt (by omega : idx + 1 < 32)] at this; omega
        rw [hRec.2.2.2.2.2 j hj (fun q hq => hNotIn q (List.mem_cons_of_mem _ hq))]
        simp [write_gpr, r_of_w_different, hBvNe]
      · simp only [h5, ↓reduceIte] at hRec ⊢
        exact ⟨hRec.1, hRec.2.1, hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2.1,
               fun j hj hni => hRec.2.2.2.2.2 j hj (fun q hq => hni q (List.mem_cons_of_mem _ hq))⟩
  have hArgRegAt : ∀ (xs : List UInt64) (st : ArmState) (k : Nat) (hk : k < xs.length),
      k < 5 →
      _root_.r (.GPR (BitVec.ofNat 5 (k + 1)))
        (xs.zipIdx.foldl (init := st) fun s (v, i) =>
          if i < 5 then write_gpr 64 (BitVec.ofNat 5 (i + 1)) v.toBitVec s else s) =
        (xs[k]'hk).toBitVec := by
    intro xs st k hk hk5
    have hGen : ∀ (off : Nat) (ys : List UInt64) (st0 : ArmState) (j : Nat) (hj : j < ys.length),
        off + j < 5 →
        _root_.r (.GPR (BitVec.ofNat 5 (off + j + 1)))
          ((ys.zipIdx off).foldl (init := st0) fun s (v, i) =>
            if i < 5 then write_gpr 64 (BitVec.ofNat 5 (i + 1)) v.toBitVec s else s) =
          (ys[j]'hj).toBitVec := by
      intro off ys
      induction ys generalizing off with
      | nil => intro _ _ hj; cases hj
      | cons y tl ihY =>
        intro st0 j hj h5
        rw [List.zipIdx_cons, List.foldl_cons]
        cases j with
        | zero =>
          simp only [Nat.add_zero] at h5 ⊢
          have hNotMem : ∀ p ∈ tl.zipIdx (off + 1), p.2 ≠ off := by
            intro p hp
            have hge := (List.mem_zipIdx hp).1
            omega
          have hPres := (hInitFold (tl.zipIdx (off + 1)) (if off < 5 then write_gpr 64 (BitVec.ofNat 5 (off + 1)) y.toBitVec st0 else st0)).2.2.2.2.2
            off h5 hNotMem
          rw [hPres, ite_eq_left h5]
          simp [write_gpr, r_of_w_same]
        | succ j' =>
          have hj' : j' < tl.length := Nat.lt_of_succ_lt_succ hj
          have hAdd : off + (j' + 1) = (off + 1) + j' := by omega
          have h := ihY (off + 1)
            (if off < 5 then write_gpr 64 (BitVec.ofNat 5 (off + 1)) y.toBitVec st0 else st0) j' hj' (by omega)
          exact (congrArg (fun i => _root_.r (.GPR (BitVec.ofNat 5 (i + 1))) _) hAdd).trans h
    have h := hGen 0 xs st k hk (by omega)
    exact (congrArg (fun i => _root_.r (.GPR (BitVec.ofNat 5 (i + 1))) _) (Nat.zero_add k).symm).trans h
  have hS0Init := hInitFold args.zipIdx (write_pc 0#64 <| write_gpr 64 0 0#64 <|
    write_gpr 64 31 armStackTop <| write_gpr 64 30 0x100#64 <| set_program ArmState.default (Scalar.armImage code))
  have hS0Err : read_err s0 = .None := by
    refine hS0Init.1.trans ?_
    simp [state_simp_rules]
    unfold r read_base_error
    rfl
  have hS0Pc : read_pc s0 = 0#64 := by simpa [s0, armCallEntry, state_simp_rules] using hS0Init.2.1
  have hS0Sp : _root_.r (.GPR 31#5) s0 = armStackTop := by simpa [s0, armCallEntry, state_simp_rules] using hS0Init.2.2.2.1
  have hS0Lr : _root_.r (.GPR 30#5) s0 = 0x100#64 := by simpa [s0, armCallEntry, state_simp_rules] using hS0Init.2.2.2.2.1
  have hS0Arg : ∀ (k : Nat) (hk : k < args.length), k < 5 →
      _root_.r (.GPR (BitVec.ofNat 5 (k + 1))) s0 = (args[k]'hk).toBitVec :=
    fun k hk hk5 => hArgRegAt args _ k hk hk5
  -- Unfold `Arm64.emitPrologue`
  have hProUnfold : Arm64.emitPrologue fn plan =
      Arm64.wBytes (Arm64.encAddSubImm true true Arm64.xsp Arm64.xsp fb.toUInt32) ++
      Arm64.wBytes (Arm64.encStp64 2 Arm64.x29 Arm64.x30 Arm64.xsp 0) ++
      Arm64.wBytes (Arm64.encStp64 2 Arm64.x19 Arm64.x20 Arm64.xsp 16) ++
      Arm64.wBytes (Arm64.encStp64 2 Arm64.x21 Arm64.x22 Arm64.xsp 32) ++
      Arm64.wBytes (Arm64.encStr64UOff Arm64.x23 Arm64.xsp 48) ++
      Arm64.wBytes (Arm64.encAddSubImm true false Arm64.x29 Arm64.xsp 0) ++
      Arm64.wBytes ((0xAA0003E0 : UInt32) ||| ((Arm64.x0 &&& 31).toUInt32 <<< 16) ||| (Arm64.x19 &&& 31).toUInt32) ++
      (((List.range formals.length).map Arm64.abiArgReg).foldl
        (fun acc ar => acc ++ Arm64.wBytes (Arm64.encStp64 3 ar ar Arm64.xsp (-16))) []) ++
      (formals.reverse.foldl (fun acc f =>
        acc ++ Arm64.wBytes (Arm64.encLdp64 1 Arm64.x13 Arm64.x14 Arm64.xsp 16) ++
        Arm64.storeFromIntoVReg plan Arm64.x13 f) []) := by
    unfold Arm64.emitPrologue Arm64.emitSubSp
    have hPos : 0 < fn.blocks.size := by omega
    simp only [hPos, ↓reduceIte, hParams, Option.getD_some, hfbLe]
    rfl
  rw [hProUnfold] at hBytes ⊢
  simp only [List.append_assoc] at hBytes
  -- Fixed 7-instruction prologue prefix: SUB sp, 3x STP, STR, MOV x29, MOV x19
  obtain ⟨hF0, hB1⟩ := hBytes.head_wBytes
  have hSt0 := step_arm_addSubImm_sp s0 0 true fb hfbLe hS0Err hS0Pc hF0
  apply Arm64Reach.trans (Arm64Reach.one (P := fun x => x = stepi s0) rfl)
  rintro _ rfl
  obtain ⟨he1, hp1, hpr1, hm1, hrg1⟩ := hSt0
  have hSp1 : _root_.r (.GPR 31#5) (stepi s0) = armStackTop - BitVec.ofNat 64 fb := by
    rw [hrg1 31#5, ite_eq_left rfl, hS0Sp]; rfl
  have hAl1 := arm_sp_aligned_of_fb hfb16 hfbLe _ hSp1
  obtain ⟨hF1, hB2⟩ := (hB1.of_program_eq hpr1).head_wBytes
  have hSt1 := step_arm_stp64_signed (stepi s0) 4 Arm64.x29 Arm64.x30 0 (Or.inl ⟨rfl, rfl, rfl⟩)
    hAl1 he1 hp1 hF1
  apply Arm64Reach.trans (Arm64Reach.one (P := fun x => x = stepi (stepi s0)) rfl)
  rintro _ rfl
  obtain ⟨he2, hp2, hpr2, hm2, hrg2⟩ := hSt1
  have hSp2 : _root_.r (.GPR 31#5) (stepi (stepi s0)) = armStackTop - BitVec.ofNat 64 fb := by rw [hrg2 31#5, hSp1]
  have hAl2 := arm_sp_aligned_of_fb hfb16 hfbLe _ hSp2
  obtain ⟨hF2, hB3⟩ := (hB2.of_program_eq hpr2).head_wBytes
  have hSt2 := step_arm_stp64_signed _ 8 Arm64.x19 Arm64.x20 16 (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    hAl2 he2 hp2 hF2
  apply Arm64Reach.trans (Arm64Reach.one (P := fun x => x = (stepi (stepi (stepi s0)))) rfl)
  rintro _ rfl
  obtain ⟨he3, hp3, hpr3, hm3, hrg3⟩ := hSt2
  have hSp3 : _root_.r (.GPR 31#5) (stepi (stepi (stepi s0))) = armStackTop - BitVec.ofNat 64 fb := by rw [hrg3 31#5, hSp2]
  have hAl3 := arm_sp_aligned_of_fb hfb16 hfbLe _ hSp3
  obtain ⟨hF3, hB4⟩ := (hB3.of_program_eq hpr3).head_wBytes
  have hSt3 := step_arm_stp64_signed _ 12 Arm64.x21 Arm64.x22 32 (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩))
    hAl3 he3 hp3 hF3
  apply Arm64Reach.trans (Arm64Reach.one (P := fun x => x = (stepi (stepi (stepi (stepi s0))))) rfl)
  rintro _ rfl
  obtain ⟨he4, hp4, hpr4, hm4, hrg4⟩ := hSt3
  have hSp4 : _root_.r (.GPR 31#5) (stepi (stepi (stepi (stepi s0)))) = armStackTop - BitVec.ofNat 64 fb := by rw [hrg4 31#5, hSp3]
  have hAl4 := arm_sp_aligned_of_fb hfb16 hfbLe _ hSp4
  obtain ⟨hF4, hB5⟩ := (hB4.of_program_eq hpr4).head_wBytes
  have hSt4 := step_arm_str64UOff _ 16 Arm64.x23 Arm64.xsp 48 (by decide) (by decide) rfl (by decide)
    (fun _ => hAl4) he4 hp4 hF4
  apply Arm64Reach.trans (Arm64Reach.one (P := fun x => x = (stepi (stepi (stepi (stepi (stepi s0)))))) rfl)
  rintro _ rfl
  obtain ⟨he5, hp5, hpr5, hm5, hrg5⟩ := hSt4
  have hSp5 : _root_.r (.GPR 31#5) (stepi (stepi (stepi (stepi (stepi s0))))) = armStackTop - BitVec.ofNat 64 fb := by rw [hrg5 31#5, hSp4]
  obtain ⟨hF5, hB6⟩ := (hB5.of_program_eq hpr5).head_wBytes
  have hSt5 := step_arm_mov_x29_sp _ 20 he5 hp5 hF5
  apply Arm64Reach.trans (Arm64Reach.one (P := fun x => x = (stepi (stepi (stepi (stepi (stepi (stepi s0))))))) rfl)
  rintro _ rfl
  obtain ⟨he6, hp6, hpr6, hm6, hrg6⟩ := hSt5
  have hSp6 : _root_.r (.GPR 31#5) (stepi (stepi (stepi (stepi (stepi (stepi s0)))))) = armStackTop - BitVec.ofNat 64 fb := by
    rw [hrg6 31#5, ite_eq_right (by decide), hSp5]
  have hFp6 : _root_.r (.GPR 29#5) (stepi (stepi (stepi (stepi (stepi (stepi s0)))))) = armStackTop - BitVec.ofNat 64 fb := by
    rw [hrg6 29#5, ite_eq_left rfl, hSp5]
  have hB7 := ((hB6.of_program_eq hpr6).append_right (by rfl))
  have hMov19 := (hB6.of_program_eq hpr6).append_left (by rfl)
  have hSt6 := step_arm_encMov64 _ 24 Arm64.x19 Arm64.x0 (by decide) (by decide) he6 hp6 hMov19
  apply hSt6.trans
  rintro s7 ⟨he7, hp7, hpr7, hm7, hrg7⟩
  simp [Arm64.xsp] at hm5
  simp only [show BitVec.ofNat 5 Arm64.x19.toNat = 19#5 from rfl] at hrg7
  have hBaseNat : (armStackTop - BitVec.ofNat 64 fb).toNat = 0x20000 - fb := by
    unfold armStackTop
    rw [BitVec.toNat_sub_of_le]
    · simp [Nat.mod_eq_of_lt (by omega : fb < 2 ^ 64)]
    · rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt (by omega : fb < 2 ^ 64)]; omega
  have hSavedLr7 : (s7.mem.read_bytes 16 (armStackTop - BitVec.ofNat 64 fb)).extractLsb' 64 64 = 0x100#64 := by
    rw [hm7, hm6, hm5, hm4, hm3, hm2]
    have hD1 : (armStackTop - BitVec.ofNat 64 fb + 48#64).toNat = 0x20000 - fb + 48 := by
      rw [BitVec.toNat_add, hBaseNat]; simp; omega
    have hD2 : (armStackTop - BitVec.ofNat 64 fb + 32#64).toNat = 0x20000 - fb + 32 := by
      rw [BitVec.toNat_add, hBaseNat]; simp; omega
    have hD3 : (armStackTop - BitVec.ofNat 64 fb + 16#64).toNat = 0x20000 - fb + 16 := by
      rw [BitVec.toNat_add, hBaseNat]; simp; omega
    rw [hSp4, hSp3, hSp2, hSp1, BitVec.add_zero]
    rw [mem_read_write_disjoint _ 8 16 _ _ _ (by decide) (by decide) (by rw [hD1]; omega) (by rw [hBaseNat]; omega) (Or.inr (by rw [hBaseNat, hD1]; omega))]
    rw [mem_read_write_disjoint _ 16 16 _ _ _ (by decide) (by decide) (by rw [hD2]; omega) (by rw [hBaseNat]; omega) (Or.inr (by rw [hBaseNat, hD2]; omega))]
    rw [mem_read_write_disjoint _ 16 16 _ _ _ (by decide) (by decide) (by rw [hD3]; omega) (by rw [hBaseNat]; omega) (Or.inr (by rw [hBaseNat, hD3]; omega))]
    rw [(mem_read16_write16_pair _ _ _ _ (by rw [hBaseNat]; omega)).2]
    change _root_.r (.GPR 30#5) (stepi s0) = _
    rw [hrg1, ite_eq_right (by decide), hS0Lr]
  have hArg7 : ∀ (k : Nat) (hk : k < args.length), k < 5 →
      _root_.r (.GPR (BitVec.ofNat 5 (k + 1))) s7 = (args[k]'hk).toBitVec := by
    intro k hk hk5
    have hNe19 : BitVec.ofNat 5 (k + 1) ≠ 19#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k + 1 < 32)] at this; omega
    have hNe29 : BitVec.ofNat 5 (k + 1) ≠ 29#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k + 1 < 32)] at this; omega
    have hNe31 : BitVec.ofNat 5 (k + 1) ≠ 31#5 := by
      intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k + 1 < 32)] at this; omega
    rw [hrg7 _ , ite_eq_right hNe19, hrg6 _, ite_eq_right hNe29, hrg5 _, hrg4 _, hrg3 _, hrg2 _, hrg1 _, ite_eq_right hNe31]
    exact hS0Arg k hk hk5
  have hSp7 : _root_.r (.GPR 31#5) s7 = armStackTop - BitVec.ofNat 64 fb := by
    rw [hrg7 31#5, ite_eq_right (by decide), hSp6]
  have hFp7 : _root_.r (.GPR 29#5) s7 = armStackTop - BitVec.ofNat 64 fb := by
    rw [hrg7 29#5, ite_eq_right (by decide), hFp6]
  have hPr7 : s7.program = s0.program := hpr7.trans (hpr6.trans (hpr5.trans (hpr4.trans (hpr3.trans (hpr2.trans hpr1)))))
  have hBy7 := hB7.of_program_eq hpr7
  -- Phase 2: Push `args[0..k-1]` (`k = formals.length ≤ 5`) via `STP abiArgReg(i), abiArgReg(i), [SP, #-16]!`
  have hFoldPushEq : ∀ (xs : List Arm64.AReg) (init : List UInt8),
      xs.foldl (fun acc ar => acc ++ Arm64.wBytes (Arm64.encStp64 3 ar ar Arm64.xsp (-16))) init =
        init ++ xs.flatMap (fun ar => Arm64.wBytes (Arm64.encStp64 3 ar ar Arm64.xsp (-16))) := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x tl ih => intro init; simp [List.foldl_cons, ih, List.append_assoc]
  have hFoldPopEq : ∀ (fs : List VReg) (init : List UInt8),
      fs.foldl (fun acc f => acc ++ Arm64.wBytes (Arm64.encLdp64 1 Arm64.x13 Arm64.x14 Arm64.xsp 16) ++
          Arm64.storeFromIntoVReg plan Arm64.x13 f) init =
        init ++ fs.flatMap (fun f => Arm64.wBytes (Arm64.encLdp64 1 Arm64.x13 Arm64.x14 Arm64.xsp 16) ++
          Arm64.storeFromIntoVReg plan Arm64.x13 f) := by
    intro fs
    induction fs with
    | nil => intro init; simp
    | cons f tl ih => intro init; rw [List.foldl_cons, ih, List.flatMap_cons]; simp only [List.append_assoc]
  let pushBytes := ((List.range formals.length).map Arm64.abiArgReg).flatMap
    (fun ar => Arm64.wBytes (Arm64.encStp64 3 ar ar Arm64.xsp (-16)))
  let popBytes := formals.reverse.flatMap
    (fun f => Arm64.wBytes (Arm64.encLdp64 1 Arm64.x13 Arm64.x14 Arm64.xsp 16) ++
      Arm64.storeFromIntoVReg plan Arm64.x13 f)
  have hPushLen4 : pushBytes.length % 4 = 0 := by
    have hLen : ∀ (xs : List Arm64.AReg),
        (xs.flatMap fun ar => Arm64.wBytes (Arm64.encStp64 3 ar ar Arm64.xsp (-16))).length = 4 * xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons x tl ih => rw [List.flatMap_cons, List.length_append, ih]; simp [Arm64.wBytes]; omega
    rw [hLen]; omega
  rw [hFoldPushEq, hFoldPopEq, List.nil_append, List.nil_append]
  have hPop := hFoldPopEq formals.reverse []
  simp only [List.append_assoc] at hPop
  rw [hFoldPushEq, hPop, List.nil_append, List.nil_append] at hBy7
  change ArmBytesAt s7 28 (pushBytes ++ popBytes) at hBy7
  -- Induction on prefix of pushed args `0 .. m` (`m ≤ formals.length`)
  have hPushLoop : ∀ (m : Nat) (hm : m ≤ formals.length),
      Arm64Reach s7 fun sm =>
        read_err sm = .None ∧
        read_pc sm = BitVec.ofNat 64 (28 + 4 * m) ∧
        sm.program = s0.program ∧
        _root_.r (.GPR 31#5) sm = armStackTop - BitVec.ofNat 64 fb - BitVec.ofNat 64 (16 * m) ∧
        _root_.r (.GPR 29#5) sm = armStackTop - BitVec.ofNat 64 fb ∧
        (sm.mem.read_bytes 16 (armStackTop - BitVec.ofNat 64 fb)).extractLsb' 64 64 = 0x100#64 ∧
        (∀ (k : Nat) (hk : k < args.length), k < 5 → _root_.r (.GPR (BitVec.ofNat 5 (k + 1))) sm = (args[k]'hk).toBitVec) ∧
        (∀ (j : Nat) (hj : j < m),
          (sm.mem.read_bytes 16 (armStackTop - BitVec.ofNat 64 fb - BitVec.ofNat 64 (16 * (j + 1)))).extractLsb' 0 64 =
            (args[j]'(by omega)).toBitVec) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine Arm64Reach.refl ⟨he7, ?_, hPr7, by simpa using hSp7, hFp7, hSavedLr7, hArg7, fun _ hj => nomatch hj⟩
      exact hp7
    | succ m' ih =>
      intro hm
      have hPrev := ih (by omega)
      apply hPrev.trans
      rintro sm ⟨hem, hpm, hprm, hspm, hfpm, hlrm, hargm, hstkm⟩
      have hAlM : CheckSPAlignment sm := by
        unfold CheckSPAlignment; simp only [read_gpr, hspm, BitVec.setWidth_eq, Aligned]
        apply BitVec.eq_of_toNat_eq
        have hSub : (armStackTop - BitVec.ofNat 64 fb - BitVec.ofNat 64 (16 * m')).toNat = 0x20000 - fb - 16 * m' := by
          rw [BitVec.toNat_sub_of_le]
          · rw [hBaseNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * m' < 2 ^ 64)]
          · rw [BitVec.le_def, hBaseNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * m' < 2 ^ 64)]; omega
        simp only [BitVec.extractLsb', Nat.shiftRight_zero]
        rw [hSub]; simp; omega
      have hFetchM : fetch_inst (BitVec.ofNat 64 (28 + 4 * m')) sm =
          some (Arm64.encStp64 3 (Arm64.abiArgReg m') (Arm64.abiArgReg m') Arm64.xsp (-16)).toBitVec := by
        have hByM := (hBy7.append_left hPushLen4).of_program_eq (hprm.trans hPr7.symm)
        have hTake : pushBytes =
            ((List.range m').map Arm64.abiArgReg).flatMap (fun ar => Arm64.wBytes (Arm64.encStp64 3 ar ar Arm64.xsp (-16))) ++
            (Arm64.wBytes (Arm64.encStp64 3 (Arm64.abiArgReg m') (Arm64.abiArgReg m') Arm64.xsp (-16)) ++
            ((List.range' (m' + 1) (formals.length - (m' + 1))).map Arm64.abiArgReg).flatMap
              (fun ar => Arm64.wBytes (Arm64.encStp64 3 ar ar Arm64.xsp (-16)))) := by
          have hSplit : List.range formals.length = List.range m' ++ m' :: List.range' (m' + 1) (formals.length - (m' + 1)) := by
            rw [List.range_eq_range', List.range_eq_range']
            have h := List.range'_append_1 (s := 0) (m := m') (n := formals.length - (m' + 1) + 1)
            rw [show m' + (formals.length - (m' + 1) + 1) = formals.length by omega,
              Nat.zero_add, List.range'_succ] at h
            exact h.symm
          simp only [pushBytes, hSplit, List.map_append, List.map_cons, List.flatMap_append, List.flatMap_cons]
        have hPrefLen : (((List.range m').map Arm64.abiArgReg).flatMap
            (fun ar => Arm64.wBytes (Arm64.encStp64 3 ar ar Arm64.xsp (-16)))).length = 4 * m' := by
          have hLen : ∀ (xs : List Arm64.AReg),
              (xs.flatMap fun ar => Arm64.wBytes (Arm64.encStp64 3 ar ar Arm64.xsp (-16))).length = 4 * xs.length := by
            intro xs; induction xs with
            | nil => rfl
            | cons x tl ihL => rw [List.flatMap_cons, List.length_append, ihL]; simp [Arm64.wBytes]; omega
          simp [hLen]
        rw [hTake] at hByM
        have hR := hByM.append_right (by rw [hPrefLen]; omega)
        rw [hPrefLen] at hR
        exact hR.head_wBytes.1
      have hArLt : (Arm64.abiArgReg m').toNat = m' + 1 := by
        unfold Arm64.abiArgReg
        rw [Nat.mod_eq_of_lt (by omega : m' < 7), Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
        omega
      have hStepM := step_arm_stp64_pre16 sm (28 + 4 * m') (Arm64.abiArgReg m') (by omega)
        hAlM hem hpm hFetchM
      apply Arm64Reach.one
      obtain ⟨he', hp', hpr', hm', hrg'⟩ := hStepM
      have hSpSub : armStackTop - BitVec.ofNat 64 fb - BitVec.ofNat 64 (16 * m') - 16#64 =
          armStackTop - BitVec.ofNat 64 fb - BitVec.ofNat 64 (16 * (m' + 1)) := by
        rw [BitVec.sub_sub, ← BitVec.ofNat_add]; congr 1
      have hSlotNat : ∀ j : Nat, j ≤ 5 →
          (armStackTop - BitVec.ofNat 64 fb - BitVec.ofNat 64 (16 * j)).toNat = 0x20000 - fb - 16 * j := by
        intro j hj
        rw [BitVec.toNat_sub_of_le]
        · rw [hBaseNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * j < 2 ^ 64)]
        · rw [BitVec.le_def, hBaseNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * j < 2 ^ 64)]; omega
      rw [hspm, hSpSub] at hm'
      refine ⟨he', by rw [hp']; congr 1, hpr'.trans hprm,
              by rw [hrg' 31#5, ite_eq_left rfl, hspm, hSpSub],
              by rw [hrg' 29#5, ite_eq_right (by decide), hfpm], ?_, ?_, ?_⟩
      · rw [hm', mem_read_write_disjoint _ 16 16 _ _ _ (by decide) (by decide)
            (by rw [hSlotNat (m' + 1) (by omega)]; omega)
            (by rw [hBaseNat]; omega)
            (Or.inl (by rw [hSlotNat (m' + 1) (by omega), hBaseNat]; omega)), hlrm]
      · intro k hk hk5
        have hNe31 : BitVec.ofNat 5 (k + 1) ≠ 31#5 := by
          intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : k + 1 < 32)] at this; omega
        rw [hrg' _, ite_eq_right hNe31]; exact hargm k hk hk5
      · intro j hj
        by_cases hjm : j = m'
        · subst hjm
          rw [hm', (mem_read16_write16_pair _ _ _ _ (by rw [hSlotNat (j + 1) (by omega)]; omega)).1, hArLt]
          exact hargm j (by omega) (by omega)
        · have hjlt : j < m' := by omega
          rw [hm', mem_read_write_disjoint _ 16 16 _ _ _ (by decide) (by decide)
              (by rw [hSlotNat (m' + 1) (by omega)]; omega)
              (by rw [hSlotNat (j + 1) (by omega)]; omega)
              (Or.inl (by rw [hSlotNat (m' + 1) (by omega), hSlotNat (j + 1) (by omega)]; omega))]
          exact hstkm j hjlt
  -- Run the push loop for `m = formals.length`
  have hAfterPush := hPushLoop formals.length (Nat.le_refl _)
  apply hAfterPush.trans
  rintro sPushed ⟨heP, hpP, hprP, hspP, hfpP, hlrP, _, hstkP⟩
  -- Phase 3: Pop `formals.reverse` from `[SP]` into their `plan` locations!
  have hPopLoop : ∀ (rem : List VReg) (done : List (VReg × UInt64)) (pcCur : Nat) (sCur : ArmState),
      ∀ (_hLen : rem.length ≤ formals.length),
      rem.reverse = formals.take rem.length →
      done = (formals.zip args).drop rem.length →
      read_err sCur = .None →
      read_pc sCur = BitVec.ofNat 64 pcCur →
      sCur.program = s0.program →
      _root_.r (.GPR 31#5) sCur = armStackTop - BitVec.ofNat 64 fb - BitVec.ofNat 64 (16 * rem.length) →
      _root_.r (.GPR 29#5) sCur = armStackTop - BitVec.ofNat 64 fb →
      (sCur.mem.read_bytes 16 (armStackTop - BitVec.ofNat 64 fb)).extractLsb' 64 64 = 0x100#64 →
      (∀ (j : Nat) (hj : j < rem.length),
        (sCur.mem.read_bytes 16 (armStackTop - BitVec.ofNat 64 fb - BitVec.ofNat 64 (16 * (j + 1)))).extractLsb' 0 64 =
          (args[j]'(by omega)).toBitVec) →
      (∀ p ∈ done, plan.locOf p.1 ≠ .erased → locValArm64 plan sCur p.1 = some p.2.toBitVec) →
      ArmBytesAt sCur pcCur (rem.flatMap fun f =>
        Arm64.wBytes (Arm64.encLdp64 1 Arm64.x13 Arm64.x14 Arm64.xsp 16) ++ Arm64.storeFromIntoVReg plan Arm64.x13 f) →
      Arm64Reach sCur fun sEnd =>
        read_err sEnd = .None ∧
        read_pc sEnd = BitVec.ofNat 64 (pcCur + (rem.flatMap fun f =>
          Arm64.wBytes (Arm64.encLdp64 1 Arm64.x13 Arm64.x14 Arm64.xsp 16) ++ Arm64.storeFromIntoVReg plan Arm64.x13 f).length) ∧
        sEnd.program = s0.program ∧
        _root_.r (.GPR 31#5) sEnd = armStackTop - BitVec.ofNat 64 fb ∧
        _root_.r (.GPR 29#5) sEnd = armStackTop - BitVec.ofNat 64 fb ∧
        (sEnd.mem.read_bytes 16 (armStackTop - BitVec.ofNat 64 fb)).extractLsb' 64 64 = 0x100#64 ∧
        (∀ p ∈ formals.zip args, plan.locOf p.1 ≠ .erased → locValArm64 plan sEnd p.1 = some p.2.toBitVec) := by
    intro rem
    induction rem with
    | nil =>
      intro done pcCur sCur _ _ hDone heC hpC hprC hspC hfpC hlrC _ hDoneLoc _
      refine Arm64Reach.refl ⟨heC, by simpa using hpC, hprC, by simpa using hspC, hfpC, hlrC, ?_⟩
      intro p hp hne
      have hpInDone : p ∈ done := by simpa [hDone] using hp
      exact hDoneLoc p hpInDone hne
    | cons f rest ih =>
      intro done pcCur sCur hLenLe hTake hDone heC hpC hprC hspC hfpC hlrC hStk hDoneLoc hByRem
      have hRestLt : rest.length < formals.length := hLenLe
      have hAlC : CheckSPAlignment sCur := by
        unfold CheckSPAlignment; simp only [read_gpr, hspC, BitVec.setWidth_eq, Aligned, List.length_cons]
        apply BitVec.eq_of_toNat_eq
        have hSub : (armStackTop - BitVec.ofNat 64 fb - BitVec.ofNat 64 (16 * (rest.length + 1))).toNat =
            0x20000 - fb - 16 * (rest.length + 1) := by
          rw [BitVec.toNat_sub_of_le]
          · rw [hBaseNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * (rest.length + 1) < 2 ^ 64)]
          · rw [BitVec.le_def, hBaseNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * (rest.length + 1) < 2 ^ 64)]; omega
        simp only [BitVec.extractLsb', Nat.shiftRight_zero]
        rw [hSub]; simp; omega
      simp only [List.flatMap_cons, List.append_assoc] at hByRem ⊢
      obtain ⟨hFetchLdp, hByAfterLdp⟩ := hByRem.head_wBytes
      have hLdp := step_arm_ldp64_post16 sCur pcCur hAlC heC hpC hFetchLdp
      apply Arm64Reach.trans (Arm64Reach.one (P := fun x => x = stepi sCur) rfl)
      rintro _ rfl
      obtain ⟨he1, hp1, hpr1, hm1, hrg1⟩ := hLdp
      have hSp1 : _root_.r (.GPR 31#5) (stepi sCur) = armStackTop - BitVec.ofNat 64 fb - BitVec.ofNat 64 (16 * rest.length) := by
        rw [hrg1 31#5, ite_eq_left rfl, hspC, List.length_cons]
        have hAdd16 : armStackTop - BitVec.ofNat 64 fb - BitVec.ofNat 64 (16 * (rest.length + 1)) + 16#64 =
            armStackTop - BitVec.ofNat 64 fb - BitVec.ofNat 64 (16 * rest.length) := by
          have : BitVec.ofNat 64 (16 * (rest.length + 1)) = BitVec.ofNat 64 (16 * rest.length) + 16#64 := by
            rw [← BitVec.ofNat_add]; congr 1
          rw [this, ← BitVec.sub_sub, BitVec.sub_add_cancel]
        exact hAdd16
      have hFp1 : _root_.r (.GPR 29#5) (stepi sCur) = armStackTop - BitVec.ofNat 64 fb := by
        rw [hrg1 29#5, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide), hfpC]
      have hX13 : _root_.r (.GPR 13#5) (stepi sCur) = (args[rest.length]'(by simp at hLenLe; omega)).toBitVec := by
        rw [hrg1 13#5, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl, hspC, List.length_cons]
        exact hStk rest.length (by simp)
      have hStLen4 := arm_storeFromIntoVReg_len4 plan Arm64.x13 f (by have hloc := hScalar f; cases heq : plan.locOf f <;> simp [heq] at hloc ⊢ <;> assumption)
      have hByStore := (hByAfterLdp.of_program_eq hpr1).append_left hStLen4
      have hStoreStep : Arm64Reach (stepi sCur) fun s2 =>
          read_err s2 = .None ∧
          read_pc s2 = BitVec.ofNat 64 (pcCur + 4 + (Arm64.storeFromIntoVReg plan Arm64.x13 f).length) ∧
          s2.program = s0.program ∧
          _root_.r (.GPR 31#5) s2 = armStackTop - BitVec.ofNat 64 fb - BitVec.ofNat 64 (16 * rest.length) ∧
          _root_.r (.GPR 29#5) s2 = armStackTop - BitVec.ofNat 64 fb ∧
          (s2.mem.read_bytes 16 (armStackTop - BitVec.ofNat 64 fb)).extractLsb' 64 64 = 0x100#64 ∧
          (∀ (j : Nat) (hj : j < rest.length),
            (s2.mem.read_bytes 16 (armStackTop - BitVec.ofNat 64 fb - BitVec.ofNat 64 (16 * (j + 1)))).extractLsb' 0 64 =
              (args[j]'(by simp at hLenLe; omega)).toBitVec) ∧
          (plan.locOf f ≠ .erased → locValArm64 plan s2 f = some (args[rest.length]'(by simp at hLenLe; omega)).toBitVec) ∧
          (∀ r' : VReg, plan.locOf r' ≠ plan.locOf f → locValArm64 plan s2 r' = locValArm64 plan sCur r') := by
        have hPresLdp : ∀ r' : VReg, locValArm64 plan (stepi sCur) r' = locValArm64 plan sCur r' := by
          intro r'
          unfold locValArm64
          cases hr' : plan.locOf r' with
          | physGpr p' =>
            have hns := arm_physGprOf_ne_scratch p'
            have hlt := arm_physGprOf_lt_31 p'
            have hNe31 : BitVec.ofNat 5 (Arm64.physGprOf p').toNat ≠ 31#5 := by
              intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : (Arm64.physGprOf p').toNat < 32)] at this; omega
            have hNe14 : BitVec.ofNat 5 (Arm64.physGprOf p').toNat ≠ 14#5 := by
              intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : (Arm64.physGprOf p').toNat < 32)] at this
              exact hns.2.2.1 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this))
            have hNe13 : BitVec.ofNat 5 (Arm64.physGprOf p').toNat ≠ 13#5 := by
              intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt (by omega : (Arm64.physGprOf p').toNat < 32)] at this
              exact hns.2.1 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this))
            simp [hrg1 _, hNe31, hNe14, hNe13]
          | spill _ => simp [hm1, hFp1, hfpC]
          | _ => rfl
        have hFB := hScalar f
        unfold Arm64.storeFromIntoVReg at hByStore ⊢
        cases hf : plan.locOf f with
        | erased =>
          rw [hf] at hByStore
          exact Arm64Reach.refl ⟨he1, by simpa using hp1, hpr1.trans hprC, hSp1, hFp1,
            by rw [hm1, hlrC], fun j hj => by rw [hm1]; exact hStk j (by simp; omega),
            fun hne => absurd rfl hne, fun r' _ => hPresLdp r'⟩
        | physGpr pF =>
          rw [hf] at hFB hByStore
          have hSt := step_arm_encMov64 (stepi sCur) (pcCur + 4) (Arm64.physGprOf pF) Arm64.x13
            (arm_physGprOf_lt_31 pF) (by decide) he1 hp1 hByStore
          apply hSt.mono
          rintro s2 ⟨he2, hp2, hpr2, hm2, hrg2⟩
          have hNe := arm_physGprOf_ne_scratch pF
          have hNe31 : (31#5 : BitVec 5) ≠ BitVec.ofNat 5 (Arm64.physGprOf pF).toNat := by
            intro hc; have := congrArg BitVec.toNat hc
            simp [Nat.mod_eq_of_lt (by have := arm_physGprOf_lt_31 pF; omega : (Arm64.physGprOf pF).toNat < 32)] at this
            have := arm_physGprOf_lt_31 pF; omega
          have hNe29 : (29#5 : BitVec 5) ≠ BitVec.ofNat 5 (Arm64.physGprOf pF).toNat := by
            intro hc; have := congrArg BitVec.toNat hc
            simp [Nat.mod_eq_of_lt (by have := arm_physGprOf_lt_31 pF; omega : (Arm64.physGprOf pF).toNat < 32)] at this
            exact hNe.2.2.2.2.2.1 (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this.symm))
          have hpLt : pF < 16 := by rw [UInt8.lt_iff_toNat_lt]; exact hFB
          refine ⟨he2, hp2, hpr2.trans (hpr1.trans hprC),
                  by rw [hrg2 31#5, ite_eq_right hNe31, hSp1], by rw [hrg2 29#5, ite_eq_right hNe29, hFp1],
                  by rw [hm2, hm1, hlrC], fun j hj => by rw [hm2, hm1]; exact hStk j (by simp; omega),
                  fun _ => by unfold locValArm64; simp only [hf, hpLt, ↓reduceIte, hrg2]; exact congrArg some hX13, ?_⟩
          intro r' hne
          rw [← hPresLdp r']
          have hB' := hScalar r'
          unfold locValArm64
          cases hr' : plan.locOf r' with
          | physGpr p' =>
            rw [hr'] at hne hB'
            have hpNe : p' ≠ pF := fun h => hne (by rw [h])
            have hRegNe : BitVec.ofNat 5 (Arm64.physGprOf p').toNat ≠ BitVec.ofNat 5 (Arm64.physGprOf pF).toNat := by
              intro hc; have := congrArg BitVec.toNat hc
              simp [Nat.mod_eq_of_lt (by have := arm_physGprOf_lt_31 p'; omega : (Arm64.physGprOf p').toNat < 32),
                    Nat.mod_eq_of_lt (by have := arm_physGprOf_lt_31 pF; omega : (Arm64.physGprOf pF).toNat < 32)] at this
              exact hpNe (arm_physGprOf_inj hB' hFB (UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)))
            simp [hrg2 _, hRegNe]
          | spill _ => simp [hm2, hrg2 29#5, hNe29]
          | _ => rfl
        | spill slF =>
          rw [hf] at hFB hByStore
          obtain ⟨hslLt, hslFb⟩ := hFB
          have hDiv : Arm64.spillByteOff slF % 8 = 0 := by unfold Arm64.spillByteOff; omega
          have hK : Arm64.spillByteOff slF / 8 < 4096 := by unfold Arm64.spillByteOff; omega
          have hSt := step_arm_str64UOff (stepi sCur) (pcCur + 4) Arm64.x13 Arm64.x29 (Arm64.spillByteOff slF)
            (by decide) (by decide) hDiv hK (fun hc => by cases hc) he1 hp1 hByStore.single_wBytes
          apply Arm64Reach.one
          obtain ⟨he2, hp2, hpr2, hm2, hrg2⟩ := hSt
          have hAddrNat : (armStackTop - BitVec.ofNat 64 fb + BitVec.ofNat 64 (Arm64.spillByteOff slF)).toNat =
              0x20000 - fb + Arm64.spillByteOff slF := by
            rw [BitVec.toNat_add, hBaseNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by unfold Arm64.spillByteOff; omega : Arm64.spillByteOff slF < 2 ^ 64),
                Nat.mod_eq_of_lt (by unfold Arm64.spillByteOff; omega)]
          change (stepi (stepi sCur)).mem = (stepi sCur).mem.write_bytes 8
            (_root_.r (.GPR 29#5) (stepi sCur) + BitVec.ofNat 64 (Arm64.spillByteOff slF))
            (_root_.r (.GPR 13#5) (stepi sCur)) at hm2
          rw [hFp1] at hm2
          refine ⟨he2, by simpa [Arm64.wBytes] using hp2, hpr2.trans (hpr1.trans hprC),
                  by rw [hrg2 31#5, hSp1], by rw [hrg2 29#5, hFp1], ?_, ?_, ?_, ?_⟩
          · rw [hm2, mem_read_write_disjoint _ 8 16 _ _ _ (by decide) (by decide)
                (by rw [hAddrNat]; unfold Arm64.spillByteOff; omega)
                (by rw [hBaseNat]; omega)
                (Or.inr (by rw [hBaseNat, hAddrNat]; unfold Arm64.spillByteOff; omega)), hm1, hlrC]
          · intro j hj
            have hSlotNat : (armStackTop - BitVec.ofNat 64 fb - BitVec.ofNat 64 (16 * (j + 1))).toNat =
                0x20000 - fb - 16 * (j + 1) := by
              rw [BitVec.toNat_sub_of_le]
              · rw [hBaseNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * (j + 1) < 2 ^ 64)]
              · rw [BitVec.le_def, hBaseNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 * (j + 1) < 2 ^ 64)]; simp at hLenLe; omega
            rw [hm2, mem_read_write_disjoint _ 8 16 _ _ _ (by decide) (by decide)
                (by rw [hAddrNat]; unfold Arm64.spillByteOff; omega)
                (by rw [hSlotNat]; simp at hLenLe; omega)
                (Or.inr (by rw [hSlotNat, hAddrNat]; unfold Arm64.spillByteOff; simp at hLenLe; omega)), hm1]
            exact hStk j (by simp; omega)
          · intro _
            unfold locValArm64
            simp only [hf, hslLt, ↓reduceIte]
            rw [hrg2 29#5, hFp1, hm2, mem_read8_write8_same _ _ _ (by rw [hAddrNat]; unfold Arm64.spillByteOff; omega), hX13]
          · intro r' hne
            rw [← hPresLdp r']
            have hB' := hScalar r'
            unfold locValArm64
            cases hr' : plan.locOf r' with
            | physGpr _ => simp [hrg2]
            | spill sl' =>
              rw [hr'] at hne hB'
              by_cases hsl' : sl' < plan.numSpills
              · simp only [hsl', ↓reduceIte, hrg2 29#5, hFp1, hm2]
                have hslNe : sl'.toNat ≠ slF.toNat := fun h => hne (by
                  have : sl' = slF := UInt16.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h); rw [this])
                have hAddr' : (armStackTop - BitVec.ofNat 64 fb + BitVec.ofNat 64 (Arm64.spillByteOff sl')).toNat =
                    0x20000 - fb + Arm64.spillByteOff sl' := by
                  rw [BitVec.toNat_add, hBaseNat, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by unfold Arm64.spillByteOff; omega : Arm64.spillByteOff sl' < 2 ^ 64),
                      Nat.mod_eq_of_lt (by unfold Arm64.spillByteOff; omega)]
                exact congrArg some (mem_read_write_disjoint _ 8 8 _ _ _ (by decide) (by decide)
                  (by rw [hAddrNat]; unfold Arm64.spillByteOff; omega)
                  (by rw [hAddr']; unfold Arm64.spillByteOff; omega)
                  (by rw [hAddrNat, hAddr']; unfold Arm64.spillByteOff; omega))
              · simp [hsl']
            | _ => rfl
        | physSimd _ => rw [hf] at hFB; cases hFB
        | spill128 _ => rw [hf] at hFB; cases hFB
      apply hStoreStep.trans
      rintro s2 ⟨he2, hp2, hpr2, hsp2, hfp2, hlr2, hstk2, hf2, hoth2⟩
      have hRestLen : rest.length < formals.length := by simp at hLenLe; omega
      have hfEq : formals[rest.length]'hRestLen = f := by
        have hRev := congrArg List.getLast? hTake
        rw [List.reverse_cons, List.length_cons, List.take_succ_eq_append_getElem hRestLen] at hRev
        have hg (xs : List VReg) (y : VReg) : (xs ++ [y]).getLast? = some y := by simp
        rw [hg, hg] at hRev
        exact Option.some.inj hRev.symm
      have hTake' : rest.reverse = formals.take rest.length := by
        have h1 : rest.reverse ++ [f] = formals.take rest.length ++ [formals[rest.length]'hRestLen] := by
          rw [← List.reverse_cons, hTake, List.length_cons, List.take_succ_eq_append_getElem hRestLen]
        rw [hfEq] at h1
        exact List.append_inj_left' h1 rfl
      have hDone' : (f, args[rest.length]'(by omega)) :: done = (formals.zip args).drop rest.length := by
        rw [hDone, List.length_cons]
        have hltZ : rest.length < (formals.zip args).length := by simp [hArgsLen]; omega
        rw [List.drop_eq_getElem_cons hltZ]
        simp [List.getElem_zip, hfEq]
      have hDoneLoc' : ∀ p ∈ (f, args[rest.length]'(by omega)) :: done,
          plan.locOf p.1 ≠ .erased → locValArm64 plan s2 p.1 = some p.2.toBitVec := by
        intro p hp hneP
        rcases List.mem_cons.mp hp with rfl | hpOld
        · exact hf2 hneP
        · have hMemDrop : p ∈ (formals.zip args).drop (rest.length + 1) := by
            simpa [hDone] using hpOld
          obtain ⟨j, hjLt, hjEq⟩ := List.mem_iff_getElem.mp hMemDrop
          have hjTot : rest.length + 1 + j < formals.length := by
            simp only [List.length_drop, List.length_zip, hArgsLen, Nat.min_self] at hjLt; omega
          have hp1Eq : p.1 = formals[rest.length + 1 + j]'hjTot := by
            have h1 := congrArg Prod.fst hjEq
            simp [List.getElem_drop, List.getElem_zip] at h1
            exact h1.symm
          have hPNeF : p.1 ≠ f := by
            rw [hp1Eq, ← hfEq]
            exact Ne.symm (List.pairwise_iff_getElem.mp hNodup _ _ hRestLen hjTot (by omega))
          have hPInF : p.1 ∈ formals := by rw [hp1Eq]; exact List.getElem_mem hjTot
          have hFInF : f ∈ formals := by rw [← hfEq]; exact List.getElem_mem hRestLen
          have hLocNe : plan.locOf p.1 ≠ plan.locOf f :=
            noDupLocs_map_ne hNoAlias (mem_joinRegs.mpr (Or.inr hPInF)) (mem_joinRegs.mpr (Or.inr hFInF)) hPNeF hneP
          rw [hoth2 p.1 hLocNe]
          exact hDoneLoc p hpOld hneP
      have hByNext : ArmBytesAt s2 (pcCur + 4 + (Arm64.storeFromIntoVReg plan Arm64.x13 f).length)
          (rest.flatMap fun f =>
            Arm64.wBytes (Arm64.encLdp64 1 Arm64.x13 Arm64.x14 Arm64.xsp 16) ++ Arm64.storeFromIntoVReg plan Arm64.x13 f) :=
        ((hByAfterLdp.of_program_eq hpr1).append_right hStLen4).of_program_eq (hpr2.trans (hpr1.trans hprC).symm)
      have hRec := ih ((f, args[rest.length]'(by omega)) :: done)
        (pcCur + 4 + (Arm64.storeFromIntoVReg plan Arm64.x13 f).length) s2
        (by omega) hTake' hDone' he2 hp2 hpr2 hsp2 hfp2 hlr2 hstk2 hDoneLoc' hByNext
      apply hRec.mono
      rintro sEnd ⟨heE, hpE, hprE, hspE, hfpE, hlrE, hAllE⟩
      refine ⟨heE, ?_, hprE, hspE, hfpE, hlrE, hAllE⟩
      rw [hpE, List.length_append, List.length_append, show (Arm64.wBytes _).length = 4 from rfl]
      simp only [Nat.add_assoc]
  -- Instantiate `hPopLoop` with `rem = formals.reverse`, `done = []`
  have hPushLen : pushBytes.length = 4 * formals.length := by
    have hLen : ∀ (xs : List Arm64.AReg),
        (xs.flatMap fun ar => Arm64.wBytes (Arm64.encStp64 3 ar ar Arm64.xsp (-16))).length = 4 * xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons x tl ihL => rw [List.flatMap_cons, List.length_append, ihL]; simp [Arm64.wBytes]; omega
    simp [pushBytes, hLen]
  have hByPop : ArmBytesAt sPushed (28 + 4 * formals.length) popBytes := by
    have hR := (hBy7.append_right hPushLen4).of_program_eq (hprP.trans hPr7.symm)
    simpa [hPushLen] using hR
  have hDoneNil : ([] : List (VReg × UInt64)) = (formals.zip args).drop formals.reverse.length := by
    simp [hArgsLen]
  have hFinalPop := hPopLoop formals.reverse [] (28 + 4 * formals.length) sPushed
    (by simp) (by simp) hDoneNil heP hpP hprP (by simpa using hspP) hfpP hlrP
    (by simpa using hstkP) (fun _ hp => nomatch hp) hByPop
  have hBindAt : ∀ (pairs : List (VReg × UInt64)) (init : Array UInt64),
      (pairs.map Prod.fst).Nodup →
      ∀ p ∈ pairs, p.1.toNat < init.size →
        (pairs.foldl (fun acc (f, v) => wrRegAt acc f v) init)[p.1.toNat]?.map UInt64.toBitVec = some p.2.toBitVec := by
    intro pairs
    induction pairs with
    | nil => intro _ _ _ hp; nomatch hp
    | cons hd tl ihB =>
      intro init hnd p hp hpLt
      rcases hd with ⟨f0, v0⟩
      rcases List.nodup_cons.mp hnd with ⟨hNotIn, hndTl⟩
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hp with rfl | hpTl
      · have hPresNotMem : ∀ (ps : List (VReg × UInt64)) (arr : Array UInt64) (r : VReg),
            r ∉ ps.map Prod.fst →
            (ps.foldl (fun acc (f, v) => wrRegAt acc f v) arr)[r.toNat]? = arr[r.toNat]? := by
          intro ps
          induction ps with
          | nil => intro _ _ _; rfl
          | cons q qs ihP =>
            intro arr r hnm
            rw [List.foldl_cons, ihP _ r (fun hm => hnm (List.mem_cons_of_mem _ hm))]
            have hne : q.1 ≠ r := fun heq => hnm (by rw [← heq]; exact List.mem_cons_self ..)
            exact array_getElem?_wrRegAt_ne arr hne q.2
        rw [hPresNotMem tl (wrRegAt init f0 v0) f0 hNotIn]
        exact array_getElem?_wrRegAt_self init f0 v0 hpLt
      · exact ihB (wrRegAt init f0 v0) hndTl p hpTl (by rw [wrRegAt_size]; exact hpLt)
  apply hFinalPop.mono
  rintro sEnd ⟨heE, hpE, hprE, hspE, hfpE, hlrE, hAllE⟩
  have hProLen : 28 + 4 * formals.length + popBytes.length =
      (Arm64.wBytes (Arm64.encAddSubImm true true Arm64.xsp Arm64.xsp fb.toUInt32) ++
       Arm64.wBytes (Arm64.encStp64 2 Arm64.x29 Arm64.x30 Arm64.xsp 0) ++
       Arm64.wBytes (Arm64.encStp64 2 Arm64.x19 Arm64.x20 Arm64.xsp 16) ++
       Arm64.wBytes (Arm64.encStp64 2 Arm64.x21 Arm64.x22 Arm64.xsp 32) ++
       Arm64.wBytes (Arm64.encStr64UOff Arm64.x23 Arm64.xsp 48) ++
       Arm64.wBytes (Arm64.encAddSubImm true false Arm64.x29 Arm64.xsp 0) ++
       Arm64.wBytes ((0xAA0003E0 : UInt32) ||| ((Arm64.x0 &&& 31).toUInt32 <<< 16) ||| (Arm64.x19 &&& 31).toUInt32) ++
       pushBytes ++ popBytes).length := by
    simp [Arm64.wBytes, hPushLen]; omega
  refine ⟨hprE, heE, by rw [hpE, hProLen], hspE, hfpE, hlrE, ?_⟩
  intro r hr
  obtain ⟨hRInF, hRNeE, hRLt⟩ := hEntrySub r hr
  obtain ⟨i, hi, hiEq⟩ := List.mem_iff_getElem.mp hRInF
  have hpMem : (r, args[i]'(by omega)) ∈ formals.zip args := by
    have hltZ : i < (formals.zip args).length := by simp [hArgsLen]; omega
    have hg : (formals.zip args)[i]'hltZ = (r, args[i]'(by omega)) := by
      simp [List.getElem_zip, hiEq]
    rw [← hg]; exact List.getElem_mem hltZ
  have hMapFst : (formals.zip args).map Prod.fst = formals := List.map_fst_zip (by omega)
  refine ⟨(args[i]'(by omega)).toBitVec, ?_, hAllE _ hpMem hRNeE⟩
  exact hBindAt (formals.zip args) (Array.replicate fn.numRegs.toNat 0)
    (by rw [hMapFst]; exact hNodup) _ hpMem (by simpa using hRLt)

/-! ### 2d. End-to-End Universal ARM64 Straight-Line Theorem -/

private theorem checkFuncWf_singleBlock_facts {mods : Array SinterFunc} {fn : SinterFunc}
    {formals : List VReg} {bodySlots : List SinterSlot} {valReg tok : VReg}
    (hWf : checkFuncWf mods fn = true)
    (hBlks : fn.blocks.size = 1)
    (hDec : fn.decodeAllSlots = some (bodySlots ++ [.ret .i64 valReg tok]))
    (hStart : fn.blocks[0]!.startOp = 0) (hEnd : fn.blocks[0]!.endOp = fn.numOps)
    (hLen : bodySlots.length + 1 = fn.numOps.toNat)
    (hParams : fn.getArgs fn.blocks[0]!.paramsOff fn.blocks[0]!.paramsCnt = some formals)
    (hAllOk : bodySlots.all isIsaSimBodySlot = true) :
    fn.regTypes.size = fn.numRegs.toNat ∧
    fn.blocks[0]!.paramsCnt = fn.arity ∧
    formals.Nodup ∧
    (∀ sl ∈ bodySlots ++ [.ret .i64 valReg tok], ∀ r ∈ slotUses fn sl,
      regTy? fn r ≠ some .tok ∧ regTy? fn r ≠ some .shapeGuard) ∧
    (∀ plan, ∀ r ∈ (singleBlockLiveCheck fn plan (bodySlots ++ [.ret .i64 valReg tok])).1, r ∈ formals) := by
  have hSlices : fn.blockSlices = some #[bodySlots ++ [.ret .i64 valReg tok]] := by
    unfold SinterFunc.blockSlices; rw [hDec]
    simp only [hBlks, List.range_succ, List.range_zero, List.nil_append, List.foldlM_cons, List.foldlM_nil]
    have h0 : fn.blocks[0]!.startOp.toNat = 0 := by rw [hStart]; rfl
    have h1 : fn.blocks[0]!.endOp.toNat = bodySlots.length + 1 := by rw [hEnd, hLen]
    have hPos : 0 < bodySlots.length + 1 := by omega
    have hLenAll : (bodySlots ++ [SinterSlot.ret .i64 valReg tok]).length = bodySlots.length + 1 := by simp
    simp [h0, h1, hPos, show bodySlots.length + 1 ≤ fn.numOps.toNat by omega,
          List.take_of_length_le (Nat.le_of_eq hLenAll)]; rfl
  unfold checkFuncWf at hWf
  rw [hSlices] at hWf
  simp only [Bool.and_eq_true, beq_iff_eq] at hWf
  obtain ⟨⟨⟨_, hRTySz⟩, _⟩, _, hDomBlk⟩ := hWf
  cases hDom : computeDomDefsFromSlices fn #[bodySlots ++ [.ret .i64 valReg tok]] with
  | none => rw [hDom] at hDomBlk; cases hDomBlk
  | some domIn =>
    rw [hDom] at hDomBlk
    have hDom0 : domIn[0]! = [] := by
      unfold computeDomDefsFromSlices at hDom
      have hp : blockPredsFromSlices 1 #[bodySlots ++ [.ret .i64 valReg tok]] = #[[]] := by
        simp [blockPredsFromSlices, List.range_succ]
      simp only [hBlks, hp] at hDom
      split at hDom
      · cases hDom
      split at hDom
      · cases hDom
      change some #[([] : List VReg)] = some domIn at hDom
      cases hDom
      rfl
    have hBlk0Wf := List.all_eq_true.mp hDomBlk 0 (List.mem_range.mpr (by omega))
    unfold checkBlockWfSlice at hBlk0Wf
    rw [hParams, hDom0] at hBlk0Wf
    have cont {c b : Bool} (h : (if c then false else b) = true) : c = false ∧ b = true := by
      cases c <;> simp at h ⊢; exact h
    obtain ⟨_, h1⟩ := cont hBlk0Wf
    obtain ⟨hc, h2⟩ := cont h1
    obtain ⟨ht, h3⟩ := cont h2
    have hCntEq : fn.blocks[0]!.paramsCnt = fn.arity := by simpa using hc
    have hTokTy : regTy? fn fn.blocks[0]!.tokParam = some .tok := by simpa using ht
    obtain ⟨hnd, h⟩ := cont h3
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hnd
    have hNodup : formals.Nodup := by
      have hrec := hnd.2
      clear h hnd h1 h2 h3 hBlk0Wf hParams
      induction formals with
      | nil => exact List.nodup_nil
      | cons x xs ih =>
        apply List.nodup_cons.mpr
        apply And.intro
        · intro hm
          have hh := List.contains_iff_mem.mpr hm
          exact (show xs.contains x = false from (Bool.not_eq_true' _).mp
            (Bool.and_eq_true_iff.mp hrec).1) |>.symm.trans hh |> Bool.false_ne_true
        · exact ih (Bool.and_eq_true_iff.mp hrec).2
    obtain ⟨_, h⟩ := cont h
    obtain ⟨_, h⟩ := cont h
    have hBlk0Wf := h
    simp [SinterSlot.isTerminator] at hBlk0Wf
    cases hOps : checkBlockOps mods fn bodySlots fn.blocks[0]!.tokParam (fn.blocks[0]!.tokParam :: formals) [] with
    | none => rw [hOps] at hBlk0Wf; cases hBlk0Wf
    | some outOps =>
      rcases outOps with ⟨liveTok, finalDef, finalG⟩
      rw [hOps] at hBlk0Wf
      simp only [Bool.and_eq_true, isDefinedTy] at hBlk0Wf
      have hValDef : valReg ∈ finalDef := List.contains_iff_mem.mp hBlk0Wf.2.1
      have hValTy : regTy? fn valReg = some .i64 := beq_iff_eq.mp hBlk0Wf.2.2
      have hOpsBoth : ∀ (sls : List SinterSlot) (curTok : VReg) (defined : List VReg) (guards : List GuardFact)
          (liveTok' : VReg) (finalDef' : List VReg) (finalG' : List GuardFact),
          sls.all isIsaSimBodySlot = true →
          checkBlockOps mods fn sls curTok defined guards = some (liveTok', finalDef', finalG') →
          (∀ sl ∈ sls, ∀ r ∈ slotUses fn sl, regTy? fn r ≠ some .tok ∧ regTy? fn r ≠ some .shapeGuard) ∧
          (∀ plan, (∀ r ∈ (singleBlockLiveCheck fn plan [.ret .i64 valReg tok]).1, r ∈ finalDef' ∧ regTy? fn r ≠ some .tok) →
            ∀ r ∈ (singleBlockLiveCheck fn plan (sls ++ [.ret .i64 valReg tok])).1, r ∈ defined ∧ regTy? fn r ≠ some .tok) := by
        intro sls
        induction sls with
        | nil =>
          intro _ defined _ _ _ _ _ hC
          simp only [checkBlockOps, Option.some.injEq, Prod.mk.injEq] at hC
          rcases hC with ⟨_, rfl, _⟩
          exact ⟨by simp, fun _ hFin => hFin⟩
        | cons s tl ihO =>
          intro curTok defined guards liveTok' finalDef' finalG' hOk hC
          simp only [List.all_cons, Bool.and_eq_true] at hOk
          have hIsDefNonTok : ∀ {defL : List VReg} {r : VReg},
              isDefinedNonTok fn defL r = true → r ∈ defL ∧ regTy? fn r ≠ some .tok ∧ regTy? fn r ≠ some .shapeGuard := by
            intro defL r hd
            unfold isDefinedNonTok at hd
            simp only [Bool.and_eq_true, List.contains_iff_mem] at hd
            cases hrt : regTy? fn r with
            | none => rw [hrt] at hd; cases hd.2
            | some ty =>
              rw [hrt] at hd
              simp only [Bool.and_eq_true, bne_iff_ne] at hd
              exact ⟨hd.1, fun hc => hd.2.1 (Option.some.inj hc), fun hc => hd.2.2 (Option.some.inj hc)⟩
          have hDefEq : ∀ {defL d' : List VReg} {dst : VReg} {ty : ValTy},
              checkDefineNonTok fn defL dst ty = some d' → d' = dst :: defL := by
            intro defL d' dst ty h1; unfold checkDefineNonTok at h1; split at h1 <;> cases h1; rfl
          unfold checkBlockOps at hC
          cases s with
          | observePt obsId t =>
            simp only [SinterSlot.isTerminator, Bool.false_eq_true, ↓reduceIte] at hC
            split at hC
            · obtain ⟨hUTl, hLTl⟩ := ihO _ _ _ _ _ _ hOk.2 hC
              refine ⟨fun sl hsl => ?_, fun plan hFin r hr => ?_⟩
              · rcases List.mem_cons.mp hsl with rfl | hsl'
                · intro r hr; simp [slotUses] at hr
                · exact hUTl sl hsl'
              · rw [List.cons_append, singleBlockLiveCheck_cons] at hr; dsimp only at hr
                rcases mem_joinRegs.mp hr with hF | hU
                · exact hLTl plan hFin r (List.mem_filter.mp hF).1
                · simp [slotUses] at hU
            · cases hC
          | const64 ty dst imm =>
            have hTail := hOk.2
            cases ty <;> simp [isIsaSimBodySlot] at hOk
            simp only [SinterSlot.isTerminator, Bool.false_eq_true, ↓reduceIte] at hC
            cases hD : checkDefineNonTok fn defined dst .i64 with
            | none => rw [hD] at hC; cases hC
            | some def' =>
              rw [hD] at hC; have hEq := hDefEq hD; subst hEq
              obtain ⟨hUTl, hLTl⟩ := ihO _ _ _ _ _ _ hTail hC
              refine ⟨fun sl hsl => ?_, fun plan hFin r hr => ?_⟩
              · rcases List.mem_cons.mp hsl with rfl | hsl'
                · intro r hr; simp [slotUses] at hr
                · exact hUTl sl hsl'
              · rw [List.cons_append, singleBlockLiveCheck_cons] at hr; dsimp only at hr
                rcases mem_joinRegs.mp hr with hF | hU
                · obtain ⟨hm, hnd⟩ := List.mem_filter.mp hF
                  have hne : r ≠ dst := by simp [slotDefs] at hnd; exact hnd
                  obtain ⟨hIn, hnt⟩ := hLTl plan hFin r hm
                  rcases List.mem_cons.mp hIn with rfl | hIn'
                  · exact absurd rfl hne
                  · exact ⟨hIn', hnt⟩
                · simp [slotUses] at hU
          | mov ty dst src =>
            have hTail := hOk.2
            cases ty <;> simp [isIsaSimBodySlot] at hOk
            simp only [SinterSlot.isTerminator, Bool.false_eq_true, ↓reduceIte] at hC
            split at hC
            · rename_i hSrcDef
              cases hD : checkDefineNonTok fn defined dst .i64 with
              | none => rw [hD] at hC; cases hC
              | some def' =>
                rw [hD] at hC; have hEq := hDefEq hD; subst hEq
                obtain ⟨hUTl, hLTl⟩ := ihO _ _ _ _ _ _ hTail hC
                unfold isDefinedTy at hSrcDef
                simp only [Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq] at hSrcDef
                refine ⟨fun sl hsl => ?_, fun plan hFin r hr => ?_⟩
                · rcases List.mem_cons.mp hsl with rfl | hsl'
                  · intro r hr; simp only [slotUses, List.mem_singleton] at hr; subst hr
                    rw [hSrcDef.2]; exact ⟨by decide, by decide⟩
                  · exact hUTl sl hsl'
                · rw [List.cons_append, singleBlockLiveCheck_cons] at hr; dsimp only at hr
                  rcases mem_joinRegs.mp hr with hF | hU
                  · obtain ⟨hm, hnd⟩ := List.mem_filter.mp hF
                    have hne : r ≠ dst := by simp [slotDefs] at hnd; exact hnd
                    obtain ⟨hIn, hnt⟩ := hLTl plan hFin r hm
                    rcases List.mem_cons.mp hIn with rfl | hIn'
                    · exact absurd rfl hne
                    · exact ⟨hIn', hnt⟩
                  · simp only [slotUses, List.mem_singleton] at hU; subst hU
                    exact ⟨hSrcDef.1, by rw [hSrcDef.2]; decide⟩
            · cases hC
          | alu op dst s1 s2 =>
            simp only [SinterSlot.isTerminator, Bool.false_eq_true, ↓reduceIte] at hC
            split at hC
            · rename_i hUsesDef
              simp only [Bool.and_eq_true] at hUsesDef
              cases hRt : regTy? fn dst with
              | none => rw [hRt] at hC; cases hC
              | some ty =>
                simp only [hRt] at hC
                cases hD : checkDefineNonTok fn defined dst ty with
                | none => rw [hD] at hC; cases hC
                | some def' =>
                  rw [hD] at hC; have hEq := hDefEq hD; subst hEq
                  obtain ⟨hUTl, hLTl⟩ := ihO _ _ _ _ _ _ hOk.2 hC
                  obtain ⟨h1In, h1nt, h1ns⟩ := hIsDefNonTok hUsesDef.1
                  obtain ⟨h2In, h2nt, h2ns⟩ := hIsDefNonTok hUsesDef.2
                  refine ⟨fun sl hsl => ?_, fun plan hFin r hr => ?_⟩
                  · rcases List.mem_cons.mp hsl with rfl | hsl'
                    · intro r hr; simp only [slotUses, List.mem_cons, List.mem_nil_iff, or_false] at hr
                      rcases hr with rfl | rfl
                      · exact ⟨h1nt, h1ns⟩
                      · exact ⟨h2nt, h2ns⟩
                    · exact hUTl sl hsl'
                  · rw [List.cons_append, singleBlockLiveCheck_cons] at hr; dsimp only at hr
                    rcases mem_joinRegs.mp hr with hF | hU
                    · obtain ⟨hm, hnd⟩ := List.mem_filter.mp hF
                      have hne : r ≠ dst := by simp [slotDefs] at hnd; exact hnd
                      obtain ⟨hIn, hnt⟩ := hLTl plan hFin r hm
                      rcases List.mem_cons.mp hIn with rfl | hIn'
                      · exact absurd rfl hne
                      · exact ⟨hIn', hnt⟩
                    · simp only [slotUses, List.mem_cons, List.mem_nil_iff, or_false] at hU
                      rcases hU with rfl | rfl
                      · exact ⟨h1In, h1nt⟩
                      · exact ⟨h2In, h2nt⟩
            · cases hC
          | aluImm op dst s1 imm32 =>
            simp only [SinterSlot.isTerminator, Bool.false_eq_true, ↓reduceIte] at hC
            split at hC
            · rename_i hUseDef
              cases hRt : regTy? fn dst with
              | none => rw [hRt] at hC; cases hC
              | some ty =>
                simp only [hRt] at hC
                cases hD : checkDefineNonTok fn defined dst ty with
                | none => rw [hD] at hC; cases hC
                | some def' =>
                  rw [hD] at hC; have hEq := hDefEq hD; subst hEq
                  obtain ⟨hUTl, hLTl⟩ := ihO _ _ _ _ _ _ hOk.2 hC
                  obtain ⟨h1In, h1nt, h1ns⟩ := hIsDefNonTok hUseDef
                  refine ⟨fun sl hsl => ?_, fun plan hFin r hr => ?_⟩
                  · rcases List.mem_cons.mp hsl with rfl | hsl'
                    · intro r hr; simp only [slotUses, List.mem_singleton] at hr; subst hr
                      exact ⟨h1nt, h1ns⟩
                    · exact hUTl sl hsl'
                  · rw [List.cons_append, singleBlockLiveCheck_cons] at hr; dsimp only at hr
                    rcases mem_joinRegs.mp hr with hF | hU
                    · obtain ⟨hm, hnd⟩ := List.mem_filter.mp hF
                      have hne : r ≠ dst := by simp [slotDefs] at hnd; exact hnd
                      obtain ⟨hIn, hnt⟩ := hLTl plan hFin r hm
                      rcases List.mem_cons.mp hIn with rfl | hIn'
                      · exact absurd rfl hne
                      · exact ⟨hIn', hnt⟩
                    · simp only [slotUses, List.mem_singleton] at hU; subst hU
                      exact ⟨h1In, h1nt⟩
            · cases hC
          | _ => simp [isIsaSimBodySlot] at hOk
      obtain ⟨hUsesBody, hLiveEntry⟩ :=
        hOpsBoth bodySlots fn.blocks[0]!.tokParam (fn.blocks[0]!.tokParam :: formals) []
          liveTok finalDef finalG hAllOk hOps
      refine ⟨hRTySz, hCntEq, hNodup, ?_, ?_⟩
      · intro sl hsl r hr
        rcases List.mem_append.mp hsl with hB | hT
        · exact hUsesBody sl hB r hr
        · simp only [List.mem_singleton] at hT; subst hT
          simp only [slotUses, List.mem_singleton] at hr; subst hr
          rw [hValTy]; exact ⟨by decide, by decide⟩
      · intro plan r hr
        have hFin1 : ∀ x ∈ (singleBlockLiveCheck fn plan [.ret .i64 valReg tok]).1,
            x ∈ finalDef ∧ regTy? fn x ≠ some .tok := by
          intro x hx
          simp only [singleBlockLiveCheck, slotDefs, slotUses, joinRegs, List.reverse_cons,
                     List.reverse_nil, List.nil_append, List.foldl_cons, List.foldl_nil,
                     List.filter_nil, List.contains_nil, Bool.false_eq_true, ↓reduceIte,
                     List.mem_singleton] at hx
          subst hx
          exact ⟨hValDef, by rw [hValTy]; decide⟩
        obtain ⟨hIn, hnt⟩ := hLiveEntry plan hFin1 r hr
        rcases List.mem_cons.mp hIn with rfl | hInF
        · exact absurd hTokTy hnt
        · exact hInF

private theorem emitBodySlotsBytes_align {body : Nat → SinterSlot → Option (List UInt8)}
    {align : Nat} :
    ∀ (sls : List SinterSlot) (cur : Nat) (bs : List UInt8),
      emitBodySlotsBytes body align cur sls = some bs → bs.length % align = 0
  | [], _, bs, h => by simp [emitBodySlotsBytes] at h; subst h; simp
  | sl :: rest, cur, bs, h => by
    simp only [emitBodySlotsBytes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
    obtain ⟨_, _, b1, _, _, hAlG, b2, h2, heq⟩ := h
    cases heq
    have h1 : b1.length % align = 0 := by
      have hb : (b1.length % align == 0) = true := by
        cases hc : (b1.length % align == 0)
        · rw [hc] at hAlG; simp [guard] at hAlG
        · rfl
      exact beq_iff_eq.mp hb
    have h2' := emitBodySlotsBytes_align rest _ b2 h2
    rw [List.length_append, Nat.add_mod, h1, h2']; simp

private theorem arm_straightline_code_lt_2_64 {blkOffs : Array Nat} {fn : SinterFunc} {plan : AllocPlan} {code : ByteArray}
    {bodySlots : List SinterSlot} {valReg tok : VReg} {bodyBytes termBytes : List UInt8}
    (hBlks : fn.blocks.size = 1)
    (hParamsLen : ((fn.getArgs fn.blocks[0]!.paramsOff fn.blocks[0]!.paramsCnt).getD []).length ≤ 5)
    (hLen : bodySlots.length + 1 = fn.numOps.toNat)
    (hfbLe : Arm64.frameBytes plan.numSpills plan.numSpill128 ≤ 4080)
    (hAllOk : bodySlots.all isIsaSimBodySlot = true)
    (hScalar : ∀ r : VReg, match plan.locOf r with
      | .physGpr _ | .spill _ | .erased => True | _ => False)
    (hEmitBody : emitBodySlotsBytes (Arm64.emitBodySlot? fn plan #[0]) 4
      (Arm64.emitPrologue fn plan).length bodySlots = some bodyBytes)
    (hEmitTerm : Arm64.emitTermSlot? fn plan #[0] blkOffs
      ((Arm64.emitPrologue fn plan).length + bodyBytes.length) (.ret .i64 valReg tok) = some termBytes)
    (hCodeEq : code.data.toList = Arm64.emitPrologue fn plan ++ bodyBytes ++ termBytes) :
    code.size < 2 ^ 64 := by
  have hMovImmLe : ∀ (d : Arm64.AReg) (imm : UInt64), (Arm64.encMovImm64 d imm).length ≤ 16 := by
    intro d imm; unfold Arm64.encMovImm64
    simp only [List.length_append, Arm64.wBytes]
    split <;> split <;> split <;> simp
  have hLoadLe : ∀ (r : VReg) (d : Arm64.AReg), (Arm64.loadVRegInto plan r d).length ≤ 16 := by
    intro r d
    have hs := hScalar r
    unfold Arm64.loadVRegInto
    cases hl : plan.locOf r with
    | physGpr p => simp only [Arm64.encMov64]; split <;> simp [Arm64.wBytes] <;> split <;> simp
    | spill sl => simp [Arm64.wBytes]
    | erased => exact hMovImmLe d 0
    | physSimd _ => rw [hl] at hs; cases hs
    | spill128 _ => rw [hl] at hs; cases hs
  have hStoreLe : ∀ (s : Arm64.AReg) (r : VReg), (Arm64.storeFromIntoVReg plan s r).length ≤ 4 := by
    intro s r
    have hs := hScalar r
    unfold Arm64.storeFromIntoVReg
    cases hl : plan.locOf r with
    | physGpr p => simp only [Arm64.encMov64]; split <;> simp [Arm64.wBytes] <;> split <;> simp
    | spill sl => simp [Arm64.wBytes]
    | erased => simp
    | physSimd _ => rw [hl] at hs; cases hs
    | spill128 _ => rw [hl] at hs; cases hs
  have hSlotLe : ∀ (sl : SinterSlot) (cur : Nat) (bs : List UInt8),
      isIsaSimBodySlot sl = true →
      Arm64.emitBodySlot? fn plan #[0] cur sl = some bs → bs.length ≤ 48 := by
    intro sl cur bs hok he
    cases sl with
    | observePt _ _ => simp [Arm64.emitBodySlot?, Arm64.emitBodySlotWith?] at he; subst he; decide
    | const64 ty dst imm =>
      cases ty <;> simp [isIsaSimBodySlot] at hok
      have hs := hScalar dst
      unfold Arm64.emitBodySlot? Arm64.emitBodySlotWith? at he; simp only [Option.some.injEq] at he; subst he
      cases hd : plan.locOf dst with
      | physGpr p => exact Nat.le_trans (hMovImmLe _ _) (by decide)
      | spill sl =>
        have h := hMovImmLe Arm64.x0 imm
        rw [List.length_append]
        simp [Arm64.wBytes]; omega
      | erased => exact Nat.zero_le _
      | physSimd _ => rw [hd] at hs; cases hs
      | spill128 _ => rw [hd] at hs; cases hs
    | mov ty dst src =>
      cases ty <;> simp [isIsaSimBodySlot] at hok
      let copy := match plan.locOf src, plan.locOf dst with
        | .physGpr p, _ => Arm64.storeFromIntoVReg plan (Arm64.physGprOf p) dst
        | _, .physGpr p => Arm64.loadVRegInto plan src (Arm64.physGprOf p)
        | _, _ => Arm64.loadVRegInto plan src Arm64.x13 ++ Arm64.storeFromIntoVReg plan Arm64.x13 dst
      change some copy = some bs at he
      obtain rfl := Option.some.inj he
      unfold copy
      split
      · exact Nat.le_trans (hStoreLe _ _) (by decide)
      · exact Nat.le_trans (hLoadLe _ _) (by decide)
      · rw [List.length_append]
        have := hLoadLe src Arm64.x13
        have := hStoreLe Arm64.x13 dst
        omega
    | alu op dst s1 s2 =>
      unfold Arm64.emitBodySlot? Arm64.emitBodySlotWith? at he; simp only [Option.some.injEq] at he; subst he
      have h1 := hLoadLe s1 Arm64.x13; have h2 := hLoadLe s2 Arm64.x14; have h3 := hStoreLe Arm64.x0 dst
      cases op <;> simp [isIsaSimBodySlot, isStraightlineAluOp] at hok <;> (simp [Arm64.wBytes]; omega)
    | aluImm op dst s1 imm32 =>
      have hop : isStraightlineAluOp op = true := hok
      cases op <;> simp [isStraightlineAluOp] at hop <;>
        (unfold Arm64.emitBodySlot? Arm64.emitBodySlotWith? at he; simp only [aluOpSupportsImm, Bool.not_true,
           Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.some.injEq] at he; subst he;
         have h1 := hLoadLe s1 Arm64.x13; have h2 := hMovImmLe Arm64.x14 (UInt64.ofBitVec (imm32.toBitVec.signExtend 64)); have h3 := hStoreLe Arm64.x0 dst;
         simp [Arm64.wBytes]; omega)
    | _ => simp [isIsaSimBodySlot] at hok
  have hBodyLe : ∀ (sls : List SinterSlot) (cur : Nat) (bs : List UInt8),
      sls.all isIsaSimBodySlot = true →
      emitBodySlotsBytes (Arm64.emitBodySlot? fn plan #[0]) 4 cur sls = some bs →
      bs.length ≤ 48 * sls.length := by
    intro sls
    induction sls with
    | nil => intro _ bs _ h; simp [emitBodySlotsBytes] at h; subst h; omega
    | cons s tl ih =>
      intro cur bs hok h
      simp only [List.all_cons, Bool.and_eq_true] at hok
      simp only [emitBodySlotsBytes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
      obtain ⟨_, _, b1, hb1, _, _, b2, hb2, heq⟩ := h
      cases heq
      have h1 := hSlotLe s cur b1 hok.1 hb1
      have h2 := ih _ b2 hok.2 hb2
      simp only [List.length_append, List.length_cons]; omega
  have hProLe : (Arm64.emitPrologue fn plan).length ≤ 200 := by
    unfold Arm64.emitPrologue Arm64.emitSubSp
    have hPos : 0 < fn.blocks.size := by omega
    simp only [hPos, ↓reduceIte, hfbLe]
    have hFPush : ∀ (xs : List Arm64.AReg) (init : List UInt8),
        (xs.foldl (fun acc ar => acc ++ Arm64.wBytes (Arm64.encStp64 3 ar ar Arm64.xsp (-16))) init).length =
          init.length + 4 * xs.length := by
      intro xs; induction xs with
      | nil => intro init; simp
      | cons x tl ih => intro init; rw [List.foldl_cons, ih]; simp [Arm64.wBytes]; omega
    have hFPop : ∀ (fs : List VReg) (init : List UInt8),
        (fs.foldl (fun acc f => acc ++ Arm64.wBytes (Arm64.encLdp64 1 Arm64.x13 Arm64.x14 Arm64.xsp 16) ++
            Arm64.storeFromIntoVReg plan Arm64.x13 f) init).length ≤ init.length + 8 * fs.length := by
      intro fs; induction fs with
      | nil => intro init; simp
      | cons f tl ih =>
        intro init; rw [List.foldl_cons]
        have h1 := ih (init ++ Arm64.wBytes (Arm64.encLdp64 1 Arm64.x13 Arm64.x14 Arm64.xsp 16) ++ Arm64.storeFromIntoVReg plan Arm64.x13 f)
        have h2 := hStoreLe Arm64.x13 f
        simp only [List.length_append, Arm64.wBytes, List.length_cons, List.length_nil] at h1 ⊢; omega
    have h1 := hFPush ((List.range ((fn.getArgs fn.blocks[0]!.paramsOff fn.blocks[0]!.paramsCnt).getD []).length).map Arm64.abiArgReg) []
    have h2 := hFPop ((fn.getArgs fn.blocks[0]!.paramsOff fn.blocks[0]!.paramsCnt).getD []).reverse []
    simp only [List.length_append, Arm64.wBytes, List.length_cons, List.length_map, List.length_range,
               List.length_reverse, List.length_nil] at h1 h2 ⊢
    have hm1 : (Arm64.encMov64 Arm64.x29 Arm64.xsp).length = 4 := rfl
    have hm2 : (Arm64.encMov64 Arm64.x19 Arm64.x0).length = 4 := rfl
    omega
  have hTermLe : termBytes.length ≤ 40 := by
    unfold Arm64.emitTermSlot? Arm64.emitFrameTeardown Arm64.emitAddSp at hEmitTerm
    simp only [↓reduceIte, hfbLe, Option.some.injEq] at hEmitTerm
    subst hEmitTerm
    have h1 := hLoadLe valReg Arm64.x0
    simp only [List.length_append, Arm64.wBytes, List.length_cons, List.length_nil,
      show (ValTy.i64 == .f32 || ValTy.i64 == .f64 || ValTy.i64 == .v128) = false from rfl,
      Bool.false_eq_true, ↓reduceIte]; omega
  have hBL := hBodyLe bodySlots _ bodyBytes hAllOk hEmitBody
  have hOpsLt : fn.numOps.toNat < 2 ^ 32 := fn.numOps.toBitVec.isLt
  have hSzEq : code.size = code.data.toList.length := Array.length_toList.symm
  rw [hSzEq, hCodeEq]
  simp only [List.length_append]
  omega

private theorem getArgs_length {fn : SinterFunc} {off : UInt16} {cnt : UInt8} {rs : List VReg}
    (h : fn.getArgs off cnt = some rs) : rs.length = cnt.toNat := by
  -- Infer the private stream decoder from getArgs and check its equations by reduction.
  have aux (decode : Nat → List UInt8 → Option (List VReg)) (bs : List UInt8)
      (ok : decode cnt.toNat bs = some rs)
      (zero : ∀ xs, decode 0 xs = some [])
      (short : ∀ n, decode (n+1) [] = none)
      (odd : ∀ n b, decode (n+1) [b] = none)
      (step : ∀ n b0 b1 tl, decode (n+1) (b0 :: b1 :: tl) =
        match decode n tl with
        | some tail => some ((b0.toUInt16 ||| (b1.toUInt16 <<< 8)) :: tail)
        | none => none) : rs.length = cnt.toNat := by
    clear h
    generalize cnt.toNat = n at ok ⊢
    induction n generalizing bs rs with
    | zero => rw [zero] at ok; cases ok; rfl
    | succ n ih =>
      match bs with
      | [] => rw [short] at ok; cases ok
      | [_] => rw [odd] at ok; cases ok
      | _ :: _ :: tl =>
        rw [step] at ok
        cases ht : decode n tl with
        | none => rw [ht] at ok; cases ok
        | some tail =>
          simp only [ht, Option.some.injEq] at ok
          subst rs
          exact congrArg Nat.succ (ih (bs := tl) (rs := tail) ht)
  simp only [SinterFunc.getArgs] at h
  split at h
  · exact aux _ _ h (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
  · cases h

private def initialRegs (fn : SinterFunc) (formals : List VReg) (args : List UInt64) : Array UInt64 :=
  (formals.zip args).foldl (fun acc (f, v) => wrRegAt acc f v) (Array.replicate fn.numRegs.toNat 0)

private theorem straightline_eval {m : SinterModule} {args : List UInt64} {arenas arenas' : Array ArenaView}
    {fuel : Nat} {rv : UInt64} {snaps : List ObserveSnap}
    {body : List SinterSlot} {valReg tok : VReg}
    (hEnt : m.entryFunc = 0) (hSz : m.funcs.size = 1)
    (hBlks : m.funcs[0]!.blocks.size = 1)
    (hStart : m.funcs[0]!.blocks[0]!.startOp = 0)
    (hDec : m.funcs[0]!.decodeAllSlots = some (body ++ [.ret .i64 valReg tok]))
    (hLen : body.length + 1 = m.funcs[0]!.numOps.toNat)
    (hAll : body.all isIsaSimBodySlot = true)
    (heval : evalModule fuel m args arenas = some (.returned rv arenas' snaps)) :
    let fn := m.funcs[0]!
    ∃ formals, fn.getArgs fn.blocks[0]!.paramsOff fn.blocks[0]!.paramsCnt = some formals ∧
      formals.length = args.length ∧
      rv = rdRegAt (evalBodyRegs body (initialRegs fn formals args)) valReg := by
  let fn := m.funcs[0]!
  have hf : m.entryFunc.toNat < m.funcs.size := by rw [hEnt, hSz]; decide
  have hfn : m.funcs[m.entryFunc.toNat] = fn := by
    rw [← getElem!_pos m.funcs _ hf, hEnt]
    rfl
  have hb : 0 < fn.blocks.size := by unfold fn; omega
  have hblk : fn.blocks[0] = fn.blocks[0]! := (getElem!_pos fn.blocks 0 hb).symm
  unfold evalModule at heval
  simp only [dite_eq_left hf, hfn, dite_eq_left hb, hblk] at heval
  cases hp : fn.getArgs fn.blocks[0]!.paramsOff fn.blocks[0]!.paramsCnt with
  | none => rw [hp] at heval; cases heval
  | some formals =>
    simp only [hp] at heval
    split at heval
    · rename_i heq
      refine ⟨formals, hp, beq_iff_eq.mp heq, ?_⟩
      have hlt : (body ++ [SinterSlot.ret .i64 valReg tok]).length < 2 ^ 32 := by
        simp only [List.length_append, List.length_singleton, hLen]
        exact fn.numOps.toBitVec.isLt
      exact runSteps_straightline_ret (tok := tok) hf hfn hb hDec hlt body 0
        { funcId := m.entryFunc, blkId := 0, pc := fn.blocks[0]!.startOp,
          regs := initialRegs fn formals args, frames := [], arenas, snaps := [] }
        fuel rv arenas' snaps (by simp) hAll rfl rfl (by change fn.blocks[0]!.startOp.toNat = 0; rw [hStart]; rfl) rfl heval
    · cases heval

-- Shared decomposition of a checked single block and its successful IR execution.
private theorem straightline_inputs {m : SinterModule} {plan : AllocPlan} {maxPhys maxSimd : Nat}
    {args : List UInt64} {arenas arenas' : Array ArenaView} {fuel : Nat}
    {rv : UInt64} {snaps : List ObserveSnap}
    (hWf : checkModuleWf m = true)
    (hAlloc : 0 < m.funcs.size → checkAllocNonAliasing m.funcs[0]! plan maxPhys maxSimd = true)
    (hfrag : checkIsaSimFragment m = true)
    (heval : evalModule fuel m args arenas = some (.returned rv arenas' snaps)) :
    let fn := m.funcs[0]!
    ∃ body valReg tok formals,
      m.funcs.size = 1 ∧ fn.blocks.size = 1 ∧
      fn.blocks[0]!.startOp = 0 ∧ fn.blocks[0]!.endOp = fn.numOps ∧
      fn.regTypes.toList.all (fun ty => ty == .i64 || ty == .tok) = true ∧
      fn.decodeAllSlots = some (body ++ [.ret .i64 valReg tok]) ∧
      body.length + 1 = fn.numOps.toNat ∧ body.all isIsaSimBodySlot = true ∧
      fn.getArgs fn.blocks[0]!.paramsOff fn.blocks[0]!.paramsCnt = some formals ∧
      formals.length ≤ 5 ∧ formals.length = args.length ∧ formals.Nodup ∧
      rv = rdRegAt (evalBodyRegs body (initialRegs fn formals args)) valReg ∧
      (initialRegs fn formals args).size = fn.numRegs.toNat ∧
      (∀ sl ∈ body ++ [.ret .i64 valReg tok], ∀ r ∈ slotUses fn sl,
        plan.locOf r ≠ .erased ∧ r.toNat < fn.numRegs.toNat) ∧
      (singleBlockLiveCheck fn plan (body ++ [.ret .i64 valReg tok])).2 = true ∧
      (∀ r ∈ (singleBlockLiveCheck fn plan (body ++ [.ret .i64 valReg tok])).1, r ∈ formals) := by
  unfold checkIsaSimFragment at hfrag
  simp only [Bool.and_eq_true, beq_iff_eq] at hfrag
  obtain ⟨⟨hSz1, hEnt0⟩, hFn0Frag⟩ := hfrag
  have h0Lt : 0 < m.funcs.size := by omega
  have hFn0Some : m.funcs[0]? = some m.funcs[0]! := by
    rw [getElem?_pos m.funcs 0 h0Lt, getElem!_pos m.funcs 0 h0Lt]
  rw [hFn0Some] at hFn0Frag
  let fn := m.funcs[0]!
  change checkIsaSimFunc fn = true at hFn0Frag
  unfold checkIsaSimFunc at hFn0Frag
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hFn0Frag
  obtain ⟨⟨⟨⟨⟨hBlks, hArity⟩, hRetTy⟩, hNumRegsLt⟩, hTyAll⟩, hMatch⟩ := hFn0Frag
  have hBlk0Some : fn.blocks[0]? = some fn.blocks[0]! := by
    rw [getElem?_pos fn.blocks 0 (by omega), getElem!_pos fn.blocks 0 (by omega)]
  rw [hBlk0Some] at hMatch
  cases hDec : fn.decodeAllSlots with
  | none => rw [hDec] at hMatch; cases hMatch
  | some slots =>
    rw [hDec] at hMatch
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hMatch
    obtain ⟨⟨⟨⟨⟨hStart, hEnd⟩, hLen⟩, hPos⟩, hAllBody⟩, hLastMatch⟩ := hMatch
    cases hLast : slots.getLast? with
    | none => rw [hLast] at hLastMatch; cases hLastMatch
    | some term =>
      rw [hLast] at hLastMatch
      cases term with
      | ret rty valReg tok =>
        cases rty <;> try contradiction
        let bodySlots := slots.take (slots.length - 1)
        have hSlotsSplit : slots = bodySlots ++ [.ret .i64 valReg tok] := by
          obtain ⟨pre, hpre⟩ := List.getLast?_eq_some_iff.mp hLast
          unfold bodySlots
          rw [hpre]
          simp
        have hBodyLen : bodySlots.length + 1 = fn.numOps.toNat := by
          have h1 := congrArg List.length hSlotsSplit; simp at h1; omega
        have hDecSplit : fn.decodeAllSlots = some (bodySlots ++ [.ret .i64 valReg tok]) := by
          rwa [← hSlotsSplit]
        obtain ⟨_, _, _, _, _, hPlanUses, hLiveOk, _⟩ :=
          checkAllocNonAliasing_singleBlock (hAlloc h0Lt) hBlks hDec hStart hEnd hLen hPos hLast
        obtain ⟨formals, hParams, hArgsLen, hRvEq⟩ :=
          straightline_eval hEnt0 hSz1 hBlks hStart hDecSplit hBodyLen hAllBody heval
        have hFuncWf : checkFuncWf m.funcs fn = true := by
          unfold checkModuleWf at hWf
          exact List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hWf).2 fn
            (by unfold fn; rw [getElem!_pos m.funcs _ h0Lt]; exact Array.mem_toList_iff.mpr (Array.getElem_mem h0Lt))
        obtain ⟨hRTySz, hCntEq, hNodup, hUsesNotTok, hEntryInFormals⟩ :=
          checkFuncWf_singleBlock_facts hFuncWf hBlks hDecSplit hStart hEnd hBodyLen hParams hAllBody
        have hFormalsLe5 : formals.length ≤ 5 := by
          have hParLen := getArgs_length hParams
          have hArNat : fn.arity.toNat ≤ 5 := by simpa [UInt8.le_iff_toNat_le] using hArity
          rw [hParLen, hCntEq]; exact hArNat
        let regs0 := initialRegs fn formals args
        have hRegs0Sz : regs0.size = fn.numRegs.toNat := by
          have hFoldSz : ∀ (ps : List (VReg × UInt64)) (arr : Array UInt64),
              (ps.foldl (fun acc (f, v) => wrRegAt acc f v) arr).size = arr.size := by
            intro ps; induction ps with
            | nil => intro _; rfl
            | cons _ tl ih => intro arr; rw [List.foldl_cons, ih, wrRegAt_size]
          simpa [regs0, initialRegs] using hFoldSz (formals.zip args) (Array.replicate fn.numRegs.toNat 0)
        have hUsesNonErased : ∀ sl ∈ bodySlots ++ [.ret .i64 valReg tok], ∀ r ∈ slotUses fn sl,
            plan.locOf r ≠ .erased ∧ r.toNat < fn.numRegs.toNat := by
          intro sl hsl r hr
          have hNotT := hUsesNotTok sl hsl r hr
          rw [← hSlotsSplit] at hsl
          obtain ⟨rty, hrt, hdisj⟩ := hPlanUses sl hsl r hr
          have hrLt : r.toNat < fn.numRegs.toNat := by
            unfold regTy? at hrt; split at hrt
            · rw [← hRTySz]; assumption
            · cases hrt
          rcases hdisj with rfl | rfl | ⟨hne, _⟩
          · exact absurd hrt hNotT.1
          · exact absurd hrt hNotT.2
          · exact ⟨hne, hrLt⟩
        rw [hSlotsSplit] at hLiveOk
        exact ⟨bodySlots, valReg, tok, formals, hSz1, hBlks, hStart, hEnd, hTyAll,
          hDecSplit, hBodyLen, hAllBody, hParams, hFormalsLe5, hArgsLen, hNodup,
          hRvEq, hRegs0Sz, hUsesNonErased, hLiveOk, hEntryInFormals plan⟩
      | _ => cases hLastMatch

/-- **End-to-End Universal ARM64 (`Arm.Exec`) Straight-Line Simulation Theorem (`#trjitt_verify_axioms`)**:
    For EVERY single-function straight-line module `m` satisfying `checkIsaSimFragment m = true`
    (arbitrary length `N` of `const64 .i64`, `mov .i64`, `alu`/`aluImm` over
    `.add64`/`.sub64`/`.and64`/`.or64`/`.xor64`, `observePt`, ending in `.ret .i64`),
    EVERY certified ARM64 machine-code image `(code, wit)` accepted by `checkNativeModuleArm64`
    (whose stack frame fits `frameBytes ≤ 4080`), and EVERY input vector `args` (`≤ 5` args):
    running `code` on `Arm.Exec.stepi` from `armCallEntry` steps deterministically through
    prologue → all `N` body slots → epilogue/RET and places the exact `Sinter.Ir.evalModule`
    return word in `X0`, returning to `0x100` with `SP = armStackTop` restored! -/
theorem simulates_straightline_func_arm64
    (m : SinterModule) (code : ByteArray) (wit : Arm64.Arm64ModWitness)
    (args : List UInt64) (arenas : Array ArenaView) (fuel : Nat)
    (rv : UInt64) (arenas' : Array ArenaView) (snaps : List ObserveSnap)
    (hcert : checkNativeModuleArm64 m code wit = true)
    (hfrag : checkIsaSimFragment m = true)
    (hframe : Arm64.frameBytes (wit.funcs[0]!.alloc.numSpills)
                (wit.funcs[0]!.alloc.numSpill128) ≤ 4080)
    (heval : evalModule fuel m args arenas = some (.returned rv arenas' snaps)) :
    ∃ n, let s := runArm64Steps n (armCallEntry code wit.funcs[0]!.entryOff args)
      read_err s = .None ∧
      read_gpr 64 0 s = rv.toBitVec ∧
      read_pc s = 0x100#64 ∧
      read_gpr 64 31 s = armStackTop := by
  let fn := m.funcs[0]!
  let plan := wit.funcs[0]!.alloc
  obtain ⟨hWf, _, hCodeAl, _, _, hAllocAll, _, _⟩ := checkNativeModuleArm64_sound m code wit hcert
  obtain ⟨bodySlots, valReg, tok, formals, hSz1, hBlks, hStart, hEnd, hTyAll,
    hDecSplit, hBodyLen, hAllBody, hParams, hFormalsLe5, hArgsLen, hNodup, hRvEq,
    hRegs0Sz, hUsesNonErased, hLiveOk, hEntryInFormals⟩ :=
      straightline_inputs hWf (hAllocAll 0) hfrag heval
  let regs0 := initialRegs fn formals args
  obtain ⟨hPlanSz, _, _, hPlanBounds, hPlanWr, _, _, hEntryNoAlias⟩ :=
    checkAllocNonAliasing_singleBlock (ty := .i64) (vr := valReg) (tok := tok)
      (hAllocAll 0 (by omega)) hBlks hDecSplit hStart hEnd (by simpa using hBodyLen) (by simp) (by simp)
  obtain ⟨bodyBytes, termBytes, hEntOff0, hProAl, hEmitBody, _, hEmitTerm, _, hCodeEq⟩ :=
    layoutArm64_singleFunc_exact hcert hSz1 hBlks hDecSplit hStart hEnd hBodyLen
  obtain ⟨_, hfb64⟩ := arm_frameBytes_props plan.numSpills plan.numSpill128
  have hScalar := arm_loc_scalar_bound hTyAll hPlanSz hfb64 hPlanBounds hPlanWr
  have hScalarSimple : ∀ r : VReg, match plan.locOf r with | .physGpr _ | .spill _ | .erased => True | _ => False := by
    intro r; have hloc := hScalar r; unfold plan; cases heq : wit.funcs[0]!.alloc.locOf r <;> simp [heq] at hloc ⊢ <;> assumption
  have hEntrySub : ∀ r ∈ (singleBlockLiveCheck fn plan (bodySlots ++ [.ret .i64 valReg tok])).1,
      r ∈ formals ∧ plan.locOf r ≠ .erased ∧ r.toNat < fn.numRegs.toNat := by
    intro r hr
    obtain ⟨sl', hMem, hU⟩ := live_has_use hr
    obtain ⟨hne, hlt⟩ := hUsesNonErased sl' hMem r hU
    exact ⟨hEntryInFormals r hr, hne, hlt⟩
  have hCodeSz : code.size < 2 ^ 64 :=
    arm_straightline_code_lt_2_64 hBlks (by rw [hParams]; exact hFormalsLe5)
      hBodyLen hframe hAllBody hScalarSimple hEmitBody hEmitTerm hCodeEq
  have hFullBytes : ArmBytesAt (armCallEntry code 0 args) 0
      (Arm64.emitPrologue fn plan ++ bodyBytes ++ termBytes) := by
    have hBase := ArmBytesAt.of_armImage ArmState.default code hCodeAl hCodeSz
    have hInitProg : (armCallEntry code 0 args).program = (set_program ArmState.default (Scalar.armImage code)).program := by
      unfold armCallEntry
      have hFoldProg : ∀ (xs : List (UInt64 × Nat)) (st : ArmState),
          (xs.foldl (init := st) fun s (v, i) => if i < 5 then write_gpr 64 (BitVec.ofNat 5 (i + 1)) v.toBitVec s else s).program = st.program := by
        intro xs; induction xs with
        | nil => intro _; rfl
        | cons p tl ih =>
          intro st
          rcases p with ⟨v, i⟩
          rw [List.foldl_cons, ih]
          change (if i < 5 then write_gpr 64 (BitVec.ofNat 5 (i + 1)) v.toBitVec st else st).program = st.program
          split <;> simp [write_gpr, w_program]
      rw [hFoldProg]; simp [write_pc, write_gpr, w_program]
    have hAll := hBase.of_program_eq hInitProg
    rwa [hCodeEq] at hAll
  have hBodyAl4 := emitBodySlotsBytes_align bodySlots _ bodyBytes hEmitBody
  -- Compose Prologue → Body → Epilogue/RET!
  rw [hEntOff0]
  rw [hParams, Option.getD_some] at hEntryNoAlias
  rw [List.append_assoc] at hFullBytes
  have hStepPro := simulates_prologue_arm64 hBlks hParams hFormalsLe5 hArgsLen hNodup
    hframe hScalar hEntrySub hEntryNoAlias (hFullBytes.append_left hProAl)
  have hReachAll : Arm64Reach (armCallEntry code 0 args) fun s' =>
      read_err s' = .None ∧ read_gpr 64 0 s' = rv.toBitVec ∧
      read_pc s' = 0x100#64 ∧ read_gpr 64 31 s' = armStackTop := by
    apply hStepPro.trans
    rintro s1 ⟨hpr1, hInv1⟩
    have hByBodyTerm := (hFullBytes.append_right hProAl).of_program_eq hpr1
    rw [Nat.zero_add] at hByBodyTerm
    have hStepBody := simulates_body_slots_arm64 hframe hScalar (fun _ _ _ _ => trivial)
      bodySlots bodyBytes regs0 (Arm64.emitPrologue fn plan).length s1 hRegs0Sz hAllBody
      hUsesNonErased hEmitBody hLiveOk hInv1 (hByBodyTerm.append_left hBodyAl4)
    apply hStepBody.trans
    rintro s2 ⟨hpr2, hInv2⟩
    have hStepRet := simulates_ret_arm64 hframe hScalar hEmitTerm hInv2
      ((hByBodyTerm.append_right hBodyAl4).of_program_eq hpr2)
    apply hStepRet.mono
    rintro s3 ⟨he3, hx0, hpc3, hsp3⟩
    exact ⟨he3, by rw [hx0, ← hRvEq], hpc3, hsp3⟩
  exact hReachAll

#trjitt_verify_axioms simulates_straightline_func_arm64

/-! ### 3. Composing checked ZellicX86 instruction segments

The x86 machine has a partial step and an oracle cursor. Replay stops at each
emitted byte boundary and checks the destination and preservation of other live
locations against the *incoming machine operands*. It takes no SSA result or
instruction counts as input. A failed fetch, trap, wrong PC, or wrong bank
rejects the replay. The lifting theorem below uses allocator non-aliasing to
turn these local effects into agreement with the SSA register file. -/

def x64CallEntry (code : ByteArray) (args : List UInt64) : State :=
  let s := Scalar.x64Entry code (args[0]?.getD 0) (args[1]?.getD 0)
  let count := (code.size + 4095) / 4096
  let pages := [(17, 2), (32, count)]
  let map := mapOn pages fun p =>
    let rights : Prot := if p.toNat ≥ 32 then ⟨true, false, true⟩ else ⟨true, true, false⟩
    some { prot := rights, backing := p.toNat, pkey := 0, special := false,
           origin := none, area := p.toNat, maxProt := rights, growsDown := false }
  let mem : ZellicX86.Memory := {
    map, cover := pages, covers := mapOn_covers, fresh := 32 + count, growsDown := []
    files := s.proc.mm.mem.files
    backings := fun page =>
      if page ≥ 32 then .priv fun off =>
        (code.data[4096 * (page - 32) + off.toNat]?.getD 0).toBitVec
      else s.proc.mm.mem.backings page }
  let cpu := { s.cpu with rip := 0x20000, gpr := { s.cpu.gpr with
    rcx := (args[2]?.getD 0).toBitVec, r8 := (args[3]?.getD 0).toBitVec, r9 := (args[4]?.getD 0).toBitVec } }
  { s with cpu, proc := { s.proc with mm := { s.proc.mm with mem } } }

def locValX64 (plan : AllocPlan) (s : State) (r : VReg) : Option UInt64 :=
  match plan.locOf r with
  | .physGpr p => if p < 10 then
      some (UInt64.ofBitVec (s.cpu.gpr.get (regOf (X64.physGprOf p).toNat))) else none
  | .spill sl => if sl < plan.numSpills then
      let addr := s.cpu.gpr.rbp + BitVec.ofInt 64 (X64.spillDisp sl)
      some (UInt64.ofBitVec (ZellicX86.ofBytesLE 64 (readBytes s.proc.mm.mem addr 8))) else none
  | _ => none

def X64Live (plan : AllocPlan) (s : State) (regs : Array UInt64) (live : List VReg) : Prop :=
  ∀ r ∈ live, locValX64 plan s r = some (rdRegAt regs r)

-- Straight-line code consumes at most one instruction per emitted byte.
private def x64Until (o : Oracle) (target : BitVec 64) : Nat → State → Nat → Option (State × Nat)
  | 0, s, t => if s.cpu.rip == target then some (s,t) else none
  | n + 1, s, t => if s.cpu.rip == target then some (s,t) else
    (nextX64 Scalar.baseProfile o s t).bind fun p => x64Until o target n p.1 p.2

private theorem x64Until_sound {o : Oracle} {target : BitVec 64} {s s' : State} {t t' n : Nat}
    (h : x64Until o target n s t = some (s',t')) :
    s'.cpu.rip = target ∧ ∃ k, runX64Steps Scalar.baseProfile o k s t = some (s',t') := by
  induction n generalizing s t with
  | zero =>
    rw [x64Until] at h
    split at h
    · rename_i he; cases h; exact ⟨beq_iff_eq.mp he, 0, rfl⟩
    · cases h
  | succ n ih =>
    rw [x64Until] at h
    split at h
    · rename_i he; cases h; exact ⟨beq_iff_eq.mp he, 0, rfl⟩
    · obtain ⟨⟨s₁, t₁⟩, hs, ht⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hp, k, hk⟩ := ih ht
      refine ⟨hp, 1 + k, ?_⟩
      have h1 : runX64Steps Scalar.baseProfile o 1 s t = some (s₁,t₁) := hs
      rw [runX64Steps_add, h1]
      exact hk

private def x64WriteOK (plan : AllocPlan) (s s' : State) (live : List VReg)
    (dst : VReg) (v : UInt64) : Bool :=
  (plan.locOf dst == .erased || locValX64 plan s' dst == some v) &&
  live.all fun r => plan.locOf r == plan.locOf dst || locValX64 plan s' r == locValX64 plan s r

private def x64Alu (op : AluOp) (a b : UInt64) : UInt64 :=
  match op with
  | .add64 => a + b
  | .sub64 => a - b
  | .and64 => a &&& b
  | .or64 => a ||| b
  | .xor64 => a ^^^ b
  | _ => a

def checkX64SlotEffect (plan : AllocPlan) (s s' : State) (live : List VReg) : SinterSlot → Bool
  | .observePt .. => live.all fun r => locValX64 plan s' r == locValX64 plan s r
  | .const64 .i64 d v => x64WriteOK plan s s' live d v
  | .mov .i64 d a => (locValX64 plan s a).any (x64WriteOK plan s s' live d)
  | .alu op d a b => isStraightlineAluOp op && (locValX64 plan s a).any fun x =>
      (locValX64 plan s b).any fun y => x64WriteOK plan s s' live d (x64Alu op x y)
  | .aluImm op d a imm => isStraightlineAluOp op && (locValX64 plan s a).any fun x =>
      x64WriteOK plan s s' live d (x64Alu op x (UInt64.ofBitVec (imm.toBitVec.signExtend 64)))
  | _ => false

theorem simulates_body_slot_x64 {fn : SinterFunc} {plan : AllocPlan} {sl : SinterSlot}
    {regs : Array UInt64} {live : List VReg} {s s' : State}
    (hValid : ∀ r ∈ live, plan.locOf r ≠ .erased ∧ r.toNat < regs.size)
    (hAlias : noDupLocs ((joinRegs live (slotDefs sl)).map plan.locOf) = true)
    (hIn : X64Live plan s regs
      (joinRegs (live.filter fun r => !(slotDefs sl).contains r) (slotUses fn sl)))
    (hEff : checkX64SlotEffect plan s s' live sl = true) :
    X64Live plan s' (stepBodyRegs regs sl) live := by
  have read (r : VReg) (hr : r ∈ slotUses fn sl) :=
    hIn r (mem_joinRegs.mpr (Or.inr hr))
  have keep (r : VReg) (hr : r ∈ live) (hne : r ∉ slotDefs sl) :=
    hIn r (mem_joinRegs.mpr (Or.inl (List.mem_filter.mpr ⟨hr, by simp [hne]⟩)))
  have write (d : VReg) (v : UInt64) (hd : slotDefs sl = [d])
      (hw : x64WriteOK plan s s' live d v = true) :
      X64Live plan s' (wrRegAt regs d v) live := by
    simp only [x64WriteOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true] at hw
    rw [hd] at hAlias keep
    intro r hr
    obtain ⟨hne, hlt⟩ := hValid r hr
    by_cases he : r = d
    · subst d
      rw [rdRegAt_wrRegAt_self regs r v hlt]
      exact hw.1.resolve_left hne
    · have hloc := noDupLocs_map_ne hAlias (mem_joinRegs.mpr (Or.inl hr))
        (mem_joinRegs.mpr (Or.inr (List.mem_singleton.mpr rfl))) he hne
      rw [rdRegAt_wrRegAt_ne regs (Ne.symm he), (hw.2 r hr).resolve_left hloc]
      exact keep r hr (by simpa using he)
  cases sl with
  | observePt _ _ =>
    intro r hr
    rw [beq_iff_eq.mp (List.all_eq_true.mp hEff r hr)]
    exact keep r hr (by simp [slotDefs])
  | const64 ty d v =>
    cases ty <;> try contradiction
    exact write d v rfl hEff
  | mov ty d a =>
    cases ty <;> try contradiction
    simp only [checkX64SlotEffect, read a (by simp [slotUses])] at hEff
    exact write d (rdRegAt regs a) rfl hEff
  | alu op d a b =>
    simp only [checkX64SlotEffect, Bool.and_eq_true, read a (by simp [slotUses]),
      read b (by simp [slotUses])] at hEff
    exact write d (x64Alu op (rdRegAt regs a) (rdRegAt regs b)) rfl hEff.2
  | aluImm op d a imm =>
    simp only [checkX64SlotEffect, Bool.and_eq_true, read a (by simp [slotUses])] at hEff
    exact write d (x64Alu op (rdRegAt regs a) (UInt64.ofBitVec (imm.toBitVec.signExtend 64))) rfl hEff.2
  | _ => contradiction

#trjitt_verify_axioms simulates_body_slot_x64

def replayX64Body (o : Oracle) (fn : SinterFunc) (plan : AllocPlan) (ret tok : VReg) :
    List SinterSlot → Nat → State → Nat → Option (State × Nat)
  | [], _, s, t => some (s,t)
  | sl :: tail, pc, s, t => do
    let bytes ← X64.emitBodySlot? fn plan #[0] pc sl
    let stop := pc + bytes.length
    let p ← x64Until o (BitVec.ofNat 64 (0x20000 + stop)) bytes.length s t
    let live := (singleBlockLiveCheck fn plan (tail ++ [.ret .i64 ret tok])).1
    if checkX64SlotEffect plan s p.1 live sl then
      replayX64Body o fn plan ret tok tail stop p.1 p.2
    else none

theorem simulates_body_slots_x64 {o : Oracle} {fn : SinterFunc} {plan : AllocPlan}
    {ret tok : VReg} {s s' : State} {t t' pc : Nat} {body : List SinterSlot}
    {regs : Array UInt64} {bytes : List UInt8}
    (hUses : ∀ sl ∈ body ++ [.ret .i64 ret tok], ∀ r ∈ slotUses fn sl,
      plan.locOf r ≠ .erased ∧ r.toNat < regs.size)
    (hEmit : emitBodySlotsBytes (X64.emitBodySlot? fn plan #[0]) 1 pc body = some bytes)
    (hOk : (singleBlockLiveCheck fn plan (body ++ [.ret .i64 ret tok])).2 = true)
    (hIn : X64Live plan s regs (singleBlockLiveCheck fn plan (body ++ [.ret .i64 ret tok])).1)
    (hPc : s.cpu.rip = BitVec.ofNat 64 (0x20000 + pc))
    (hRun : replayX64Body o fn plan ret tok body pc s t = some (s',t')) :
    (∃ n, runX64Steps Scalar.baseProfile o n s t = some (s',t')) ∧
    s'.cpu.rip = BitVec.ofNat 64 (0x20000 + (pc + bytes.length)) ∧
    X64Live plan s' (evalBodyRegs body regs) [ret] := by
  induction body generalizing regs bytes pc s t with
  | nil =>
    simp only [emitBodySlotsBytes, Option.some.injEq] at hEmit
    subst bytes
    rw [replayX64Body] at hRun
    cases hRun
    have hLive : (singleBlockLiveCheck fn plan [.ret .i64 ret tok]).1 = [ret] := by
      simp [singleBlockLiveCheck, slotDefs, slotUses, joinRegs]
    rw [List.nil_append, hLive] at hIn
    exact ⟨⟨0, rfl⟩, hPc, hIn⟩
  | cons sl tail ih =>
    simp only [emitBodySlotsBytes, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hEmit
    obtain ⟨_, _, part, hPart, _, _, rest, hRest, hEq⟩ := hEmit
    cases hEq
    simp only [replayX64Body, hPart, Option.bind_eq_bind, Option.bind_some] at hRun
    obtain ⟨⟨mid, u⟩, hStep, hRun⟩ := Option.bind_eq_some_iff.mp hRun
    dsimp only at hRun
    split at hRun
    · rename_i heff
      rw [List.cons_append, singleBlockLiveCheck_cons] at hIn hOk
      dsimp only at hIn hOk
      simp only [Bool.and_eq_true] at hOk
      have hOut := simulates_body_slot_x64 (fn := fn) (regs := regs) (by
        intro r hr
        obtain ⟨use, hm, hu⟩ := live_has_use hr
        exact hUses use (List.mem_cons_of_mem _ hm) r hu) hOk.1.2 hIn heff
      obtain ⟨hMid, n, hn⟩ := x64Until_sound hStep
      obtain ⟨⟨k, hk⟩, hp, hl⟩ := ih (by
        intro use hm r hr
        rw [stepBodyRegs_size]
        exact hUses use (List.mem_cons_of_mem _ hm) r hr) hRest hOk.1.1 hOut hMid hRun
      refine ⟨⟨n + k, ?_⟩, ?_, hl⟩
      · rw [runX64Steps_add, hn]; exact hk
      · simpa only [List.length_append, Nat.add_assoc] using hp
    · cases hRun

#trjitt_verify_axioms simulates_body_slots_x64

private def replayX64Block (o : Oracle) (fn : SinterFunc) (code : ByteArray) (plan : AllocPlan)
    (args : List UInt64) (body : List SinterSlot) (ret tok : VReg) (formals : List VReg) : Bool :=
  let pc := (X64.emitPrologue fn plan).length
  let live := (singleBlockLiveCheck fn plan (body ++ [.ret .i64 ret tok])).1
  (x64Until o (BitVec.ofNat 64 (0x20000 + pc)) pc (x64CallEntry code args) 0).any fun p =>
    (live.all fun r => locValX64 plan p.1 r == some (rdRegAt (initialRegs fn formals args) r)) &&
    (replayX64Body o fn plan ret tok body pc p.1 p.2).any fun q =>
      (x64Until o 0x100 (code.size - (q.1.cpu.rip.toNat - 0x20000)) q.1 q.2).any fun z =>
        z.1.cpu.gpr.rsp == 0x12000 && locValX64 plan q.1 ret == some (UInt64.ofBitVec z.1.cpu.gpr.rax)

/-- Additional input-specific machine validation for a checked x86 image.
    The native certificate supplies the layout and allocation. This check runs
    the machine from the ABI entry and validates the emitted segments. -/
def checkX64Replay (o : Oracle) (m : SinterModule) (code : ByteArray) (wit : X64.X64ModWitness)
    (args : List UInt64) : Bool :=
  let fn := m.funcs[0]!
  match fn.decodeAllSlots, fn.getArgs fn.blocks[0]!.paramsOff fn.blocks[0]!.paramsCnt with
  | some slots, some formals =>
    match slots.getLast? with
    | some (.ret .i64 r tok) =>
      replayX64Block o fn code wit.funcs[0]!.alloc args (slots.take (slots.length - 1)) r tok formals
    | _ => false
  | _, _ => false

private theorem any_segment {a : Option (State × Nat)} {f : State × Nat → Bool}
    (h : a.any f = true) : ∃ s t, a = some (s,t) ∧ f (s,t) = true := by
  cases a with
  | none => cases h
  | some p => exact ⟨p.1, p.2, rfl, h⟩

/-- Checked x86 segment replay implies a single execution from ABI entry through RET.
    This requires successful local machine checks for the given inputs and oracle. The replay never receives the IR return value. -/
theorem simulates_straightline_func_x64
    (m : SinterModule) (code : ByteArray) (wit : X64.X64ModWitness) (o : Oracle)
    (args : List UInt64) (arenas : Array ArenaView) (fuel : Nat)
    (rv : UInt64) (arenas' : Array ArenaView) (snaps : List ObserveSnap)
    (hcert : checkNativeModuleX64 m code wit = true)
    (hfrag : checkIsaSimFragment m = true)
    (hreplay : checkX64Replay o m code wit args = true)
    (heval : evalModule fuel m args arenas = some (.returned rv arenas' snaps)) :
    ∃ n s t, runX64Steps Scalar.baseProfile o n (x64CallEntry code args) 0 = some (s,t) ∧
      s.cpu.gpr.rax = rv.toBitVec ∧ s.cpu.rip = 0x100 ∧ s.cpu.gpr.rsp = 0x12000 := by
  obtain ⟨hWf, _, hAlloc, _, _⟩ := checkNativeModuleX64_sound m code wit hcert
  obtain ⟨body, r, tok, formals, hSz, hb, hstart, hend, _, hDec, hLen, _, hParams,
    _, _, _, hRv, hRegs, hUses, hLive, _⟩ := straightline_inputs hWf (hAlloc 0) hfrag heval
  obtain ⟨bs, _, _, _, _, hEmit, _⟩ :=
    layoutX64_singleFunc_exact hcert hSz hb hDec hstart hend hLen
  simp only [checkX64Replay, hDec, hParams, List.length_append, List.length_singleton,
    Nat.add_sub_cancel, List.take_left, List.getLast?_append, List.getLast?_singleton] at hreplay
  change replayX64Block o m.funcs[0]! code wit.funcs[0]!.alloc args body r tok formals = true at hreplay
  unfold replayX64Block at hreplay
  obtain ⟨s₁, t₁, hp, h⟩ := any_segment hreplay
  obtain ⟨hin, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨s₂, t₂, hbody, h⟩ := any_segment h
  obtain ⟨s₃, t₃, hret, hout⟩ := any_segment h
  obtain ⟨hpc, k, hk⟩ := x64Until_sound hp
  obtain ⟨⟨j, hj⟩, _, hl⟩ := simulates_body_slots_x64
    (regs := initialRegs m.funcs[0]! formals args) (by rw [hRegs]; exact hUses)
    hEmit hLive (fun v hv => beq_iff_eq.mp (List.all_eq_true.mp hin v hv)) hpc hbody
  obtain ⟨hrip, l, hl'⟩ := x64Until_sound hret
  obtain ⟨hsp, hval⟩ := Bool.and_eq_true_iff.mp hout
  refine ⟨k + (j + l), s₃, t₃, ?_, ?_, hrip, beq_iff_eq.mp hsp⟩
  · rw [runX64Steps_add, hk]
    change runX64Steps _ _ (j + l) s₁ t₁ = _
    rw [runX64Steps_add, hj]
    exact hl'
  · have he := (beq_iff_eq.mp hval).symm.trans (hl r (List.mem_singleton.mpr rfl))
    rw [hRv]
    exact congrArg UInt64.toBitVec (Option.some.inj he)

#trjitt_verify_axioms simulates_straightline_func_x64

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
/-- The seven-slot example passes all boundary checks at inputs 13 and 255 for any oracle stream. -/
theorem replay_maskedSum_x64 (o : Oracle) :
    checkX64Replay o Scalar.aluModule Scalar.xCode
      (((X64.emitModuleX64 Scalar.aluModule).map Prod.snd).getD default) [13, 255] = true := by
  machine_rfl

#trjitt_verify_axioms replay_maskedSum_x64

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
/-- The x86 replay detects a changed immediate in the seven-slot example. -/
theorem tooth_x64_wrong_immediate_refused (o : Oracle) :
    checkX64Replay o Scalar.aluModule
      ⟨Scalar.xCode.data.map (fun b => if b == 27 then 28 else b)⟩
      (((X64.emitModuleX64 Scalar.aluModule).map Prod.snd).getD default) [13, 255] = false := by
  machine_rfl

#trjitt_verify_axioms tooth_x64_wrong_immediate_refused

end Compositional
end Sinter.Cert
