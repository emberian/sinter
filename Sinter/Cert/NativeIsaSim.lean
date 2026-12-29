/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CheckNative
import ZellicX86.Spec.MemoryEval
import ZellicX86.Spec.Linux.Exec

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
end Sinter.Cert
