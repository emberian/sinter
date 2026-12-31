/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.MemCap
import Sinter.Core.IsleCodec
import Sinter.Core.IsleFusion
import Sinter.Cert.CfgX86Cmp

/-! Certified, fixed-register instruction selection. Match complete windows
    including flag dependencies. The inverse accepts a window only after
    replaying the same forward rules. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

namespace Sinter.Core
open Sinter.Ir Sinter.Backend Native

macro "#sinter_isle " name:ident " := " first:term " then " second:term : command =>
  `(def $name := chainRules $first $second)

namespace Isle
open Sinter.Cert Sinter.Cert.Cfg ZellicX86
open ZellicX86.Decode hiding gpr
open Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

def CondCode.x (c : CondCode) := X.condition c.ir

def CondCode.arm : CondCode → BitVec 4
  | .ult => 3 | .eq => 0 | .ne => 1

structure Regs where
  a : Word
  b : Word
  yes : Word
  no : Word

structure Flags where
  zero : Bool
  below : Bool

structure MemCapState where
  read : Word → Word
  writable : Word → Prop

structure IsleState where
  regs : Regs
  flags : Flags
  mem : MemCapState
  trap : Option UInt32

/-- Operand binding at a tile boundary. V4 names the condition in the
    structured IR only. Physical selection consumes flags directly. -/
def Regs.env (v : Regs) (cond : UInt64 := 0) : ExecState :=
  {funcId := 0,blkId := 0,pc := 0,regs := #[.ofBitVec v.a,.ofBitVec v.b,
    .ofBitVec v.yes,.ofBitVec v.no,cond,0],frames := [],arenas := #[],snaps := []}

def test (c : CondCode) (v : Regs) :=
  evalCmp c.ir false (.ofBitVec v.a) (.ofBitVec v.b) != 0

def pick (c : CondCode) (v : Regs) := if test c v then v.yes else v.no

theorem cmp_eval (v : Regs) (c : CondCode) :
    (cmpExpr c).eval v.env = some (evalCmp c.ir false (.ofBitVec v.a) (.ofBitVec v.b),none) := rfl

theorem mux_eval (v : Regs) (c : CondCode) :
    muxExpr.eval (v.env (evalCmp c.ir false (.ofBitVec v.a) (.ofBitVec v.b))) =
      some (.ofBitVec (pick c v),some 0) := by
  change (let i : VReg := if test c v then 2 else 3
          some (rdReg (v.env _).regs i, some (rdReg (v.env _).regsHi i))) = _
  unfold pick
  cases test c v <;> rfl

def xRegs (s : State) : Regs := ⟨s.cpu.gpr.rax,s.cpu.gpr.rcx,s.cpu.gpr.rdx,s.cpu.gpr.rbx⟩
def aRegs (s : ArmState) : Regs := ⟨gpr s 1#5,gpr s 3#5,gpr s 2#5,gpr s 4#5⟩

def cmov (c : CondCode) : Bytes := [0x48,0x0f,BitVec.ofNat 8 (0x40 + c.x.code),0xda]
def cmpX := X.cmpBytes false rax rcx
def jump (c : CondCode) := X.jcc c.x (.inl 4)
def chooseX (c : CondCode) := cmpX ++ cmov c
def branchX (c : CondCode) := cmpX ++ jump c

theorem cmovStep {s : State} (c : CondCode) (tf : s.cpu.rflags.tf = false)
    (bs : AtX s (cmov c)) :
    X.One s fun t =>
      t.cpu.gpr.rbx = (if s.cpu.rflags.cond c.x.code then s.cpu.gpr.rdx else s.cpu.gpr.rbx) ∧
      t.proc = s.proc ∧ t.cpu.rip = s.cpu.rip.add 4 := by
  refine X.decodeStep (i := ⟨.cmovcc c.x.code,64,[.reg ⟨64,3,false⟩,.reg ⟨64,2,false⟩],
      4,none,false,none,false,0⟩) tf bs ?_ ?_
  · intro f h
    rw [← feed_eq h]
    cases c <;> rfl
  · have eq : {s.cpu.rflags with rf := false}.cond c.x.code = s.cpu.rflags.cond c.x.code := by
      cases c <;> rfl
    dsimp only [exec,Sem.cmovcc]
    trjitt_x86_req
    rw [eq]
    cases s.cpu.rflags.cond c.x.code <;> trjitt_x86_req <;>
      refine ⟨_,rfl,?_,rfl,rfl⟩ <;> simp <;> rfl

theorem flagX {s t : State} {c : CondCode}
    (eq : X.bit (t.cpu.rflags.cond c.x.code) =
      (evalCmp c.ir false (X.file s rax) (X.file s rcx)).toBitVec) :
    t.cpu.rflags.cond c.x.code = test c (xRegs s) := by
  change _ = (evalCmp c.ir false (X.file s rax) (X.file s rcx) != 0)
  have h := congrArg (fun x => x != (0 : Word)) eq
  change (X.bit _ != 0) = _ at h
  rw [← show ∀ v : UInt64, (v.toBitVec != 0) = (v != 0) from fun _ => rfl]
  rw [← h]
  cases t.cpu.rflags.cond c.x.code <;> rfl

def selectSpecX (c : CondCode) (s t : State) :=
  t.cpu.gpr.rbx = pick c (xRegs s) ∧ t.proc = s.proc ∧ t.cpu.rip = s.cpu.rip.add 7

theorem selectRunX {s : State} (c : CondCode) (tf : s.cpu.rflags.tf = false)
    (bs : AtX s (chooseX c)) : XRun s 2 (selectSpecX c s) := by
  unfold chooseX cmpX AtX at bs
  refine consX (n := 1) (X.compareRegs tf c.ir false rax rcx bs.append_left) ?_
  rintro u ⟨hu,hf⟩ o k
  obtain ⟨t,j,rt,ht,pr,pc⟩ := cmovStep c hu.tf_false (moreX hu bs) o k
  rw [flagX (c := c) hf,hu.gprs_eq] at ht
  rw [hu.rip_eq,addr_add_add] at pc
  exact ⟨t,j,rt,ht,pr.trans hu.proc_eq,pc⟩

def jumpSpecX (s : State) (n : Nat) (take : Bool) (t : State) :=
  t.cpu.rip = (if take then s.cpu.rip.add n + 4 else s.cpu.rip.add n) ∧
  t.cpu.gpr = s.cpu.gpr ∧ t.proc = s.proc

theorem branchRunX {s : State} (c : CondCode) (tf : s.cpu.rflags.tf = false)
    (bs : AtX s (branchX c)) (can : (s.cpu.rip.add 5 + 4).canonical X.prof.feat.la57 = true) :
    XRun s 2 (jumpSpecX s 5 (test c (xRegs s))) := by
  unfold branchX cmpX AtX at bs
  refine consX (n := 1) (X.compareRegs tf c.ir false rax rcx bs.append_left) ?_
  rintro u ⟨hu,hf⟩ o k
  obtain ⟨t,j,ht,g⟩ := X.conditional hu.tf_false c.x (.inl 4) (moreX hu bs)
    (by rw [hu.rip_eq,addr_add_add]; exact can) o k
  have eq : {u.cpu.rflags with rf := false}.cond c.x.code = test c (xRegs s) :=
    Eq.trans (by cases c <;> rfl) (flagX (c := c) hf)
  rw [eq,hu.rip_eq,addr_add_add,hu.gprs_eq] at g
  exact ⟨t,j,ht,g.rip_eq,g.gprs_eq,g.proc_eq.trans hu.proc_eq⟩


def tag (x : Word) := x &&& 1#64 != 0#64
def tagX : Bytes := [0xa8,1] ++ jump .ne
def zeroX := test64rr rax rax ++ jump .eq

theorem tagStepX {s : State} (tf : s.cpu.rflags.tf = false)
    (bs : AtX s [0xa8,1]) :
    X.One s fun t => StateAt s t (s.cpu.rip.add 2) s.cpu.gpr ∧
      (!t.cpu.rflags.zf) = tag s.cpu.gpr.rax := by
  refine X.decodeStep (i := ⟨.test,8,[.reg ⟨8,0,false⟩,.imm 8 1],
      2,none,false,none,false,0⟩) tf bs ?_ ?_
  · intro f h; rw [← feed_eq h]; rfl
  · trjitt_x86_req
    refine ⟨_,rfl,⟨rfl,rfl,rfl,tf,rfl,rfl,rfl,rfl⟩,?_⟩
    change (!(((s.cpu.gpr.rax.setWidth 8) &&& 1#8) == 0#8)) = _
    have bit : ∀ x : Word, (x.setWidth 8 &&& 1#8 = 0#8) ↔ (x &&& 1#64 = 0#64) := by
      intro x
      rw [← BitVec.toNat_inj,← BitVec.toNat_inj (x := x &&& 1#64)]
      simp only [BitVec.toNat_and,BitVec.toNat_setWidth,BitVec.toNat_ofNat,
        show 1 % 2^8 = 2^1-1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
      omega
    simp [tag,bne]
    apply Bool.eq_iff_iff.mpr
    simp [bit]

theorem tagRunX {s : State} (tf : s.cpu.rflags.tf = false) (bs : AtX s tagX)
    (can : (s.cpu.rip.add 4 + 4).canonical X.prof.feat.la57 = true) :
    XRun s 2 (jumpSpecX s 4 (tag s.cpu.gpr.rax)) := by
  unfold tagX AtX at bs
  refine consX (n := 1) (tagStepX tf bs.append_left) ?_
  rintro u ⟨hu,hf⟩ o k
  obtain ⟨t,j,ht,g⟩ := X.conditional hu.tf_false .ne (.inl 4) (moreX hu bs)
    (by rw [hu.rip_eq,addr_add_add]; exact can) o k
  change {u.cpu.rflags with rf := false}.cond X64Cond.ne.code = _ at hf
  rw [hf,hu.rip_eq,addr_add_add,hu.gprs_eq] at g
  exact ⟨t,j,ht,g.rip_eq,g.gprs_eq,g.proc_eq.trans hu.proc_eq⟩

theorem zeroRunX {s : State} (tf : s.cpu.rflags.tf = false) (bs : AtX s zeroX)
    (can : (s.cpu.rip.add 5 + 4).canonical X.prof.feat.la57 = true) :
    XRun s 2 (jumpSpecX s 5 (s.cpu.gpr.rax == 0)) := by
  unfold zeroX AtX at bs
  refine consX (n := 1) (X.testReg tf rax bs.append_left) ?_
  rintro u ⟨hu,hf⟩ o k
  obtain ⟨t,j,ht,g⟩ := X.conditional hu.tf_false .e (.inl 4) (moreX hu bs)
    (by rw [hu.rip_eq,addr_add_add]; exact can) o k
  change {u.cpu.rflags with rf := false}.cond X64Cond.e.code = _ at hf
  rw [hf,hu.rip_eq,addr_add_add,hu.gprs_eq] at g
  exact ⟨t,j,ht,g.rip_eq,g.gprs_eq,g.proc_eq.trans hu.proc_eq⟩

def cmpA : ArmInst :=
  .DPR (.Add_sub_shifted_reg {sf := 1,op := 1,S := 1,shift := 0,Rm := 3,imm6 := 0,Rn := 1,Rd := 31})
def cselA (c : CondCode) : ArmInst :=
  .DPR (.Conditional_select {sf := 1,op := 0,S := 0,Rm := 4,cond := c.arm,op2 := 0,Rn := 2,Rd := 4})
def bccA (c : CondCode) : ArmInst := .BR (.Cond_branch_imm {imm19 := 2,o0 := 0,cond := c.arm})
def chooseA (c : CondCode) : Words :=
  [Arm64.encCmpReg true 1 3,Arm64.encCsel64 4 2 4 c.arm.toNat.toUInt32]
def branchA (c : CondCode) : Words :=
  [Arm64.encCmpReg true 1 3,0x54000040 + c.arm.toNat.toUInt32]
def tagA : Words := [0xf240003f,0x54000041]
def zeroA : Words := [Arm64.encCbz64 1 8]

def subFlags (x y : Word) := (AddWithCarry x (~~~y) 1#1).2

theorem subZero (x y : Word) : (subFlags x y).z = 1#1 ↔ x = y := by
  change (if (AddWithCarry x (~~~y) 1#1).1 = 0#64 then 1#1 else 0#1) = _ ↔ _
  rw [fst_AddWithCarry_eq_sub_neg,BitVec.not_not]
  have h : (x - y = 0#64) ↔ x = y := by
    have eq := congrArg (· = true) (bitvec_sub_eq_zero_iff x y)
    simpa using eq
  simp [h]

theorem subCarry (x y : Word) : (subFlags x y).c = 1#1 ↔ ¬ x < y := by
  let total := x.setWidth 65 + (~~~y).setWidth 65 + 1#65
  change (if (total.setWidth 64).setWidth 65 = total then 0#1 else 1#1) = 1#1 ↔ _
  have a := x.isLt
  have b := y.isLt
  have h : (total.setWidth 64).setWidth 65 = total ↔ x < y := by
    rw [← BitVec.toNat_inj,BitVec.lt_def]
    simp only [total,BitVec.toNat_setWidth,BitVec.toNat_add,BitVec.toNat_not,BitVec.toNat_ofNat]
    omega
  simp [h]

theorem cmpEffect (s : ArmState) : exec_inst cmpA s =
    write_pstate (subFlags (gpr s 1#5) (gpr s 3#5)) (write_pc (read_pc s + 4) s) := by
  simp [cmpA,subFlags,exec_inst,state_simp_rules,minimal_theory,bitvec_rules,gpr]

theorem holds (s : ArmState) (c : CondCode) :
    ConditionHolds c.arm (exec_inst cmpA s) = test c (aRegs s) := by
  rw [cmpEffect]
  cases c <;> simp [CondCode.arm,ConditionHolds,state_simp_rules,minimal_theory,bitvec_rules,
    BitVec.lsb,subZero,subCarry,test,CondCode.ir,aRegs,evalCmp,bne,UInt64.lt_iff_toNat_lt] <;>
    split <;> simp_all <;> omega

theorem selectRunA {s : ArmState} (c : CondCode) (bs : AtA s (chooseA c)) :
    let t := runA s (chooseA c)
    read_err t = .None ∧ read_pc t = read_pc s + 8 ∧ t.mem = s.mem ∧
      gpr t 4#5 = pick c (aRegs s) := by
  have he := bs.1
  unfold read_err at he
  unfold chooseA at bs ⊢
  obtain ⟨e,h⟩ := advanceA (i := cmpA) bs rfl
    (by intro a; rw [cmpEffect]; simp [state_simp_rules])
  rw [e,lastA (i := cselA c) h (by cases c <;> rfl)]
  have sel (u : ArmState) : exec_inst (cselA c) u =
      write_gpr 64 4#5 (if ConditionHolds c.arm u then gpr u 2#5 else gpr u 4#5)
        (write_pc (read_pc u + 4) u) := by
    simp [cselA,exec_inst,DPR.exec_conditional_select,gpr,read_gpr_zr,write_gpr_zr,read_gpr]
  rw [sel,holds,cmpEffect]
  simp [state_simp_rules,minimal_theory,bitvec_rules,he,gpr,pick,aRegs,BitVec.add_assoc] <;> rfl

def jumpSpecA (s : ArmState) (n : Word) (take : Bool) (t : ArmState) :=
  read_err t = .None ∧ read_pc t = (if take then read_pc s + n + 4 else read_pc s + n) ∧
    t.mem = s.mem

theorem jumpArm (s : ArmState) (c : CondCode) :
    exec_inst (bccA c) s =
      write_pc (if ConditionHolds c.arm s then read_pc s + 8 else read_pc s + 4) s := by
  cases c <;> cases h : ConditionHolds _ s <;>
    simp [bccA,exec_inst,BR.exec_cond_branch_imm,BR.Cond_branch_imm_inst.condition_holds,
      BR.Cond_branch_imm_inst.branch_taken_pc,ConditionHolds,CondCode.arm,BitVec.lsb] at h ⊢ <;>
    simp [h] <;> rfl

theorem branchRunA {s : ArmState} (c : CondCode) (bs : AtA s (branchA c)) :
    jumpSpecA s 8 (test c (aRegs s)) (runA s (branchA c)) := by
  have he := bs.1
  unfold read_err at he
  unfold branchA at bs ⊢
  obtain ⟨e,h⟩ := advanceA (i := cmpA) bs rfl
    (by intro a; rw [cmpEffect]; simp [state_simp_rules])
  rw [e,lastA (i := bccA c) h (by cases c <;> rfl),jumpArm,holds,cmpEffect]
  simp [jumpSpecA,state_simp_rules,he,BitVec.add_assoc] <;> rfl

theorem zeroRunA {s : ArmState} (bs : AtA s zeroA) :
    jumpSpecA s 4 (gpr s 1#5 == 0) (runA s zeroA) := by
  have he := bs.1
  unfold read_err at he
  unfold zeroA at bs ⊢
  rw [lastA (i := .BR (.Compare_branch {sf := 1,op := 0,Rt := 1,imm19 := 2})) bs rfl]
  by_cases z : r (.GPR 1#5) s = 0#64 <;>
    simp [jumpSpecA,exec_inst,BR.exec_compare_branch,BR.Compare_branch_inst.condition_holds,
      BR.Compare_branch_inst.branch_taken_pc,state_simp_rules,minimal_theory,bitvec_rules,
      he,gpr,z,BitVec.add_assoc] <;> rfl

def tstA : ArmInst :=
  .DPI (.Logical_imm {sf := 1,opc := 3,N := 1,immr := 0,imms := 0,Rn := 1,Rd := 31})

theorem tstEffect (s : ArmState) :
    exec_inst tstA s = write_pstate (DPI.update_logical_imm_pstate (gpr s 1#5 &&& 1#64))
      (write_pc (read_pc s + 4) s) := by
  have mask : decode_bit_masks 1#1 0#6 0#6 true 64 = some (1#64,1#64) := by decide +kernel
  simp [tstA,exec_inst,state_simp_rules,minimal_theory,bitvec_rules,mask,gpr] <;> rfl

theorem tagRunA {s : ArmState} (bs : AtA s tagA) :
    jumpSpecA s 8 (tag (gpr s 1#5)) (runA s tagA) := by
  have he := bs.1
  unfold read_err at he
  unfold tagA at bs ⊢
  obtain ⟨e,h⟩ := advanceA (i := tstA) bs rfl
    (by intro a; rw [tstEffect]; simp [state_simp_rules])
  rw [e,lastA (i := bccA .ne) h rfl,jumpArm,tstEffect]
  by_cases z : (r (.GPR 1#5) s &&& 1#64) = 0#64 <;>
    simp [jumpSpecA,state_simp_rules,he,BitVec.add_assoc,ConditionHolds,CondCode.arm,
      DPI.update_logical_imm_pstate,zero_flag_spec,BitVec.lsb,gpr,tag,z,BitVec.zero] <;> rfl

def fieldsA (store : Bool) : Words :=
  [if store then Arm64.encStp64 2 2 3 1 8 else Arm64.encLdp64 2 2 3 1 8]

def pairSpec (s : ArmState) (store : Bool) (t : ArmState) :=
  let a := gpr s 1#5 + 8
  let both := s.mem.read_bytes 16 a
  read_err t = .None ∧ read_pc t = read_pc s + 4 ∧
    if store then t.mem = s.mem.write_bytes 16 a (gpr s 3#5 ++ gpr s 2#5)
    else gpr t 2#5 = both.extractLsb' 0 64 ∧ gpr t 3#5 = both.extractLsb' 64 64 ∧ t.mem = s.mem

theorem fieldsRun {s : ArmState} (w : Bool) (bs : AtA s (fieldsA w)) :
    pairSpec s w (runA s (fieldsA w)) := by
  have he := bs.1
  unfold read_err at he
  unfold fieldsA at bs ⊢
  rw [lastA (i := pairA w 1 2 3 1) bs (by cases w <;> rfl)]
  cases w <;> simp [pairSpec,gpr,pairA,exec_inst,state_simp_rules,minimal_theory,
    bitvec_rules,Memory.State.read_mem_bytes_eq_mem_read_bytes,memWrite,he] <;> rfl

/-- Widen a zero-extended 32-bit dividend. The low 32 bits of the
    product and one further bit are discarded. -/
def magic (x : Word) := (0xaaaaaaab#64 * x) >>> 33

def divValue (rem : Bool) (x : Word) := if rem then x % 3#64 else x / 3#64

theorem magic_eq (x : Word) (small : x.toNat < 2^32) : magic x = x / 3#64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [magic,BitVec.toNat_ushiftRight,BitVec.toNat_mul,BitVec.toNat_ofNat,
    BitVec.toNat_udiv,Nat.shiftRight_eq_div_pow,show 3 % 2^64 = 3 from rfl]
  change (2863311531 * x.toNat % 2^64) / 8589934592 = x.toNat / 3
  rw [Nat.mod_eq_of_lt (by omega)]
  apply Nat.div_eq_of_lt_le <;> omega

theorem mod_of_div (x : Word) :
    x - (x / 3#64 + ((x / 3#64) <<< 1)) = x % 3#64 := by
  have := x.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub,BitVec.toNat_add,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,
    BitVec.toNat_udiv,BitVec.toNat_ofNat,BitVec.toNat_umod,show 3 % 2^64 = 3 from rfl]
  omega

theorem div_eval (v : Regs) (w : Bool) :
    (divExpr w).eval v.env = some (.ofBitVec (divValue w v.a),none) := by
  cases w <;> rfl

def wideProduct (a b : Word) : BitVec 128 := a.setWidth 128 * b.setWidth 128
def magic64 (x : Word) := (wideProduct x factor64.toBitVec).extractLsb' 64 64 >>> 1

private theorem div3Nat (x : Nat) (h : x < 2^64) :
    (((x % 2^128 * 12297829382473034411 % 2^128) / 2^64) % 2^64) / 2 = x / 3 := by
  have bound : x * 12297829382473034411 < 2^128 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h (by decide)) (by decide)
  have hi : x * 12297829382473034411 / 2^64 < 2^64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mpr bound
  rw [Nat.mod_eq_of_lt (Nat.lt_trans h (by decide : 2^64 < 2^128)),Nat.mod_eq_of_lt bound,
    Nat.mod_eq_of_lt hi,Nat.div_div_eq_div_mul]
  clear bound hi
  apply Nat.div_eq_of_lt_le <;> omega

set_option maxHeartbeats 80000 in
theorem magic64_eq (x : Word) : magic64 x = x / 3#64 := by
  have bound := x.isLt
  apply BitVec.eq_of_toNat_eq
  change (((x.setWidth 128 * 12297829382473034411#128).extractLsb' 64 64) >>> 1).toNat =
    (x / 3#64).toNat
  rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,BitVec.extractLsb',
    BitVec.toNat_ofNat,Nat.shiftRight_eq_div_pow,BitVec.toNat_mul,
    BitVec.toNat_setWidth,BitVec.toNat_ofNat,BitVec.toNat_udiv,BitVec.toNat_ofNat]
  exact div3Nat _ bound

def quotientX : Bytes := mov64ri rdx factor64 ++ (mul64 rdx ++ shift64imm .shr rdx 1)
def suffixX : Bytes := [0x48,0x8d,0x14,0x52] ++ alu64rr .sub rcx rdx
def divX (w : Bool) := if w then mov64rr rcx rax ++ (quotientX ++ suffixX) else quotientX

def mulRegs (g : Gprs) : Gprs :=
  let p := wideProduct g.rax g.rdx
  (g.set rax (p.setWidth 64)).set rdx (p.extractLsb' 64 64)

theorem mulStepX {s : State} (tf : s.cpu.rflags.tf = false) (bs : AtX s (mul64 rdx)) :
    X.One s (fun t => StateAt s t (s.cpu.rip.add (mul64 rdx).length) (mulRegs s.cpu.gpr)) := by
  refine X.decodeStep tf bs (fun f => decode_mul64 _ f rdx) ?_
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simp [mulRegs,wideProduct,rax,rdx] <;> rfl

theorem quotientRun {s : State} (tf : s.cpu.rflags.tf = false) (bs : AtX s quotientX) :
    XRun s 3 fun t => StateAt s t (s.cpu.rip.add quotientX.length)
      ((mulRegs (s.cpu.gpr.set rdx factor64.toBitVec)).set rdx (magic64 s.cpu.gpr.rax)) := by
  unfold quotientX AtX at bs
  refine consX (n := 2) (X.literal tf rdx factor64 bs.append_left) ?_
  intro u hu
  have bu := moreX hu bs
  refine consX (n := 1) (mulStepX hu.tf_false bu.append_left) ?_
  intro v hv o i
  obtain ⟨t,j,h,g⟩ := X.byImm hv.tf_false .shr rdx 1 (moreX hv bu) o i
  rw [hv.gprs_eq,hu.gprs_eq,hv.rip_eq,hu.rip_eq,addr_add_add,addr_add_add] at g
  exact ⟨t,j,h,hu.trans (hv.trans g)⟩

theorem tripleStep {s : State} (tf : s.cpu.rflags.tf = false)
    (bs : AtX s [0x48,0x8d,0x14,0x52]) :
    X.Update s [0x48,0x8d,0x14,0x52] rdx (s.cpu.gpr.rdx + (s.cpu.gpr.rdx <<< 1)) := by
  refine X.decodeStep (i := ⟨.lea,64,[.reg ⟨64,2,false⟩,
    .mem ⟨none,some 2,some 2,2,0,false,false,0⟩],4,none,false,none,false,0⟩) tf bs ?_ ?_
  · intro f h; rw [← feed_eq h]; rfl
  · dsimp only [exec,Sem.lea,effOffset]
    trjitt_x86_req
    refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
    have eq : ∀ x : Word, x * 2#64 = x <<< 1 := by
      intro x
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
    simp [eq] <;> rfl

/-- The register-parametric LEA emitter specializes to the instruction
    stepped above, including the no-displacement ModRM choice. -/
theorem scaledLeaStep {s : State} (tf : s.cpu.rflags.tf = false)
    (bs : AtX s ((X64.scaledLea 2 2 2 1 0).view.map UInt8.toBitVec)) :
    X.Update s ((X64.scaledLea 2 2 2 1 0).view.map UInt8.toBitVec) rdx
      (s.cpu.gpr.rdx + (s.cpu.gpr.rdx <<< 1)) :=
  tripleStep tf bs

def divSpecX (s : State) (w : Bool) (t : State) :=
  t.proc = s.proc ∧ t.cpu.rip = s.cpu.rip.add (divX w).length ∧
  (if w then t.cpu.gpr.rcx else t.cpu.gpr.rdx) = divValue w s.cpu.gpr.rax

theorem divRunX {s : State} (w : Bool) (tf : s.cpu.rflags.tf = false)
    (bs : AtX s (divX w)) :
    XRun s (if w then 6 else 3) (divSpecX s w) := by
  cases w
  · intro o i
    obtain ⟨u,j,h,g⟩ := quotientRun tf bs o i
    exact ⟨u,j,h,g.proc_eq,g.rip_eq,by rw [g.gprs_eq]; exact magic64_eq _⟩
  · change AtX s (mov64rr rcx rax ++ (quotientX ++ suffixX)) at bs
    refine consX (n := 5) (X.move tf rcx rax bs.append_left) ?_
    intro p hp o i
    have bp := moreX hp bs
    obtain ⟨u,j,h,g⟩ := quotientRun hp.tf_false bp.append_left o i
    have bu := moreX g bp
    unfold suffixX AtX at bu
    obtain ⟨v,k,hv,gv⟩ := tripleStep g.tf_false bu.append_left o j
    obtain ⟨t,m,ht,gt⟩ := X.binary gv.tf_false .sub (by decide) rcx rdx (moreX gv bu) o k
    rw [gv.gprs_eq,g.gprs_eq,hp.gprs_eq,gv.rip_eq,g.rip_eq,hp.rip_eq,addr_add_add,addr_add_add,addr_add_add] at gt
    refine ⟨t,m,?_,(hp.trans (g.trans (gv.trans gt))).proc_eq,gt.rip_eq,?_⟩
    · change runX64Steps _ _ (3 + (1+1)) _ _ = _
      rw [runX64Steps_add,h]
      change runX64Steps _ _ (1+1) _ _ = _
      rw [runX64Steps_add,hv]
      exact ht
    · rw [gt.gprs_eq]
      change s.cpu.gpr.rax - (magic64 s.cpu.gpr.rax + (magic64 s.cpu.gpr.rax <<< 1)) =
        s.cpu.gpr.rax % 3#64
      rw [magic64_eq,mod_of_div]

/-- MOVZ/MOVK X2, MUL X2,X2,X1, ADD X2,XZR,X2,LSR #33.
    The remainder tail forms 3q in X13 and subtracts it from X1. -/
def divA (w : Bool) : Words :=
  0xd2955562 :: 0xf2b55542 :: Arm64.encMulReg true 2 2 1 :: 0x8b4287e2 ::
    (if w then [0x8b02044d,Arm64.encSubReg true 2 1 13] else [])

def loA : ArmInst := .DPI (.Move_wide_imm {sf := 1,opc := 2,hw := 0,imm16 := 0xaaab,Rd := 2})
def hiA : ArmInst := .DPI (.Move_wide_imm {sf := 1,opc := 3,hw := 1,imm16 := 0xaaaa,Rd := 2})
def mulA : ArmInst := .DPR (.Data_processing_three_source
  {sf := 1,op54 := 0,op31 := 0,Rm := 1,o0 := 0,Ra := 31,Rn := 2,Rd := 2})
def shrA : ArmInst := .DPR (.Add_sub_shifted_reg
  {sf := 1,op := 0,S := 0,shift := 1,Rm := 2,imm6 := 33,Rn := 31,Rd := 2})
def subA : ArmInst := .DPR (.Add_sub_shifted_reg
  {sf := 1,op := 1,S := 0,shift := 0,Rm := 13,imm6 := 0,Rn := 1,Rd := 2})

theorem shiftedStep {s : ArmState} (bs : AtA s [Arm64.shiftedWord false 13 1 3 3]) :
    gpr (runA s [Arm64.shiftedWord false 13 1 3 3]) 13#5 =
      gpr s 1#5 + (gpr s 3#5 <<< 3) := by
  rw [lastA (i := addA 1 3 3) bs rfl]
  simp [gpr,addA,exec_inst,state_simp_rules,minimal_theory,bitvec_rules] <;> rfl

def accumulateA (sub : Bool) : ArmInst := .DPR (.Data_processing_three_source
  {sf := 1,op54 := 0,op31 := 0,Rm := 3,o0 := if sub then 1 else 0,Ra := 1,Rn := 2,Rd := 4})

theorem multiplyDecode (sub : Bool) :
    decode_raw_inst (Arm64.multiplyWord sub 4 1 2 3).toBitVec = some (accumulateA sub) := by
  cases sub <;> rfl

theorem multiplyStep {s : ArmState} (bs : AtA s [Arm64.multiplyWord false 4 1 2 3]) :
    gpr (runA s [Arm64.multiplyWord false 4 1 2 3]) 4#5 =
      gpr s 1#5 + gpr s 2#5 * gpr s 3#5 := by
  rw [lastA bs (multiplyDecode false)]
  simp [gpr,accumulateA,exec_inst,state_simp_rules,minimal_theory,bitvec_rules] <;> rfl

/-- The imported three-source executor decodes MSUB but reports it
    unimplemented. Its word-level refinement is covered by Fusion.sound. -/
theorem msub_unimplemented {s : ArmState} (bs : AtA s [Arm64.multiplyWord true 4 1 2 3]) :
    read_err (runA s [Arm64.multiplyWord true 4 1 2 3]) ≠ .None := by
  rw [lastA bs (multiplyDecode true)]
  simp [accumulateA,exec_inst,DPR.exec_data_processing_three_source,state_simp_rules]

def divSpecA (s : ArmState) (w : Bool) (t : ArmState) :=
  read_err t = .None ∧ t.mem = s.mem ∧ read_pc t = read_pc s + (if w then 24 else 16) ∧
    gpr t 2#5 = divValue w (gpr s 1#5)

local macro "arithA" : tactic =>
  `(tactic| (simp [loA,hiA,mulA,shrA,addA,subA,exec_inst,state_simp_rules,minimal_theory,
    bitvec_rules,BitVec.add_assoc] <;> try rfl))

theorem divRunA {s : ArmState} (w : Bool) (small : (gpr s 1#5).toNat < 2^32)
    (bs : AtA s (divA w)) : divSpecA s w (runA s (divA w)) := by
  have he := bs.1
  unfold read_err at he
  unfold divA at bs ⊢
  obtain ⟨e₁,h₁⟩ := advanceA (i := loA) bs rfl (by intro a; arithA)
  rw [e₁]
  generalize u₁ : exec_inst loA s = a at h₁ ⊢
  obtain ⟨e₂,h₂⟩ := advanceA (i := hiA) h₁ rfl (by intro a; arithA)
  rw [e₂]
  generalize u₂ : exec_inst hiA a = b at h₂ ⊢
  obtain ⟨e₃,h₃⟩ := advanceA (i := mulA) h₂ rfl (by intro a; arithA)
  rw [e₃]
  generalize u₃ : exec_inst mulA b = c at h₃ ⊢
  obtain ⟨e₄,h₄⟩ := advanceA (i := shrA) h₃ rfl (by intro a; arithA)
  rw [e₄]
  generalize u₄ : exec_inst shrA c = d at h₄ ⊢
  have q : d.mem = s.mem ∧ read_pc d = read_pc s + 16 ∧ gpr d 1#5 = gpr s 1#5 ∧
      gpr d 2#5 = magic (gpr s 1#5) := by
    unfold gpr magic
    rw [← u₄]; arithA
    rw [← u₃]; arithA
    rw [← u₂]; arithA
    rw [← u₁]; arithA
  have hd := h₄.1
  cases w
  · exact ⟨hd,q.1,q.2.1,q.2.2.2.trans (magic_eq _ small)⟩
  · change AtA d [0x8b02044d,Arm64.encSubReg true 2 1 13] at h₄
    obtain ⟨e₅,h₅⟩ := advanceA (i := addA 2 2 1) h₄ rfl (by intro a; arithA)
    change divSpecA s true (runA d [0x8b02044d,Arm64.encSubReg true 2 1 13])
    rw [e₅,lastA (i := subA) h₅ rfl]
    unfold gpr read_pc at q
    unfold read_err at hd
    simp [divSpecA,gpr,subA,addA,exec_inst,state_simp_rules,minimal_theory,bitvec_rules,
      BitVec.add_assoc,q.1,q.2.1,q.2.2.1,q.2.2.2,hd]
    rw [magic_eq _ small]
    exact mod_of_div _

/-! Observable values and actual structured steps. The control result of a
    branch window is its exit (1 for taken, 0 for fall-through). -/

def lensX (s : State) : IsleState :=
  ⟨xRegs s,⟨s.cpu.rflags.zf,s.cpu.rflags.cf⟩,
    ⟨X.word s.proc.mm.mem,fun a => X.Access8 s a .write⟩,none⟩

def lensA (s : ArmState) : IsleState :=
  ⟨aRegs s,⟨read_flag .Z s == 1,read_flag .C s == 0⟩,
    ⟨fun a => s.mem.read_bytes 8 a,fun a => a.toNat + 8 ≤ 2^64⟩,
    if read_err s = .None then none else some 1⟩

def Flags.holds (f : Flags) : CondCode → Bool
  | .ult => f.below
  | .eq => f.zero
  | .ne => !f.zero

theorem flagsX (s : State) (c : CondCode) :
    (lensX s).flags.holds c = s.cpu.rflags.cond c.x.code := by
  cases c <;> rfl

theorem flagsA (s : ArmState) (c : CondCode) :
    (lensA s).flags.holds c = ConditionHolds c.arm s := by
  have carry : (read_flag .C s == 0#1) = !(decide (read_flag .C s = 1#1)) := by
    generalize read_flag .C s = b
    revert b
    decide +kernel
  cases c <;> simp [lensA,Flags.holds,ConditionHolds,CondCode.arm,BitVec.lsb,carry] <;> rfl

theorem flagTransferX {s u : State} {c : CondCode}
    (h : X.bit (u.cpu.rflags.cond c.x.code) =
      (evalCmp c.ir false (X.file s rax) (X.file s rcx)).toBitVec) :
    (lensX u).flags.holds c = test c (lensX s).regs := by
  rw [flagsX]; exact flagX h

theorem flagTransferA (s : ArmState) (c : CondCode) :
    (lensA (exec_inst cmpA s)).flags.holds c = test c (lensA s).regs := by
  rw [flagsA,holds]; rfl

def result (m : SinterModule) (d : ExprDAG) (s : IsleState) : Option Word := do
  if s.trap.isSome then none else
  let region ← d.region?
  let some (_, .next t) := evalRegion m emptyCache region 2 s.regs.env | none
  return (rdReg t.regs 3).toBitVec

def indicator (b : Bool) : Word := if b then 1 else 0

theorem regionSelect (m : SinterModule) (s : IsleState) (ok : s.trap = none) (c : CondCode) :
    result m (Op.select c).dag s = some (pick c s.regs) := by
  simp only [result,ok,Op.dag,Option.isSome_none,Bool.false_eq_true,↓reduceIte,ExprDAG.region?,
    Option.bind_eq_bind,Option.bind_some,assign,evalRegion,atomRun,Assign.value,thenRun,cmp_eval]
  have val : muxExpr.eval (put s.regs.env 4
      (evalCmp c.ir false (.ofBitVec s.regs.a) (.ofBitVec s.regs.b),none)) =
      some (.ofBitVec (pick c s.regs),some 0) := mux_eval s.regs c
  rw [val]
  rfl

theorem regionBranch (m : SinterModule) (s : IsleState) (ok : s.trap = none) (e : Expr)
    (x : UInt64) (h : e.eval s.regs.env = some (x,none)) :
    result m (.branch e) s = some (indicator (x != 0)) := by
  simp only [result,ok,Option.isSome_none,Bool.false_eq_true,↓reduceIte,ExprDAG.region?,
    Option.bind_eq_bind,Option.bind_some,assign,evalRegion,atomRun,Assign.value,h,thenRun]
  have value : rdReg (put s.regs.env 4 (x,none)).regs 4 = x := rfl
  rw [value]
  cases x != 0 <;> rfl

theorem regionDiv (m : SinterModule) (s : IsleState) (ok : s.trap = none) (w : Bool) :
    result m (Op.divide w).dag s = some (divValue w s.regs.a) := by
  simp only [result,ok,Op.dag,Option.isSome_none,Bool.false_eq_true,↓reduceIte,ExprDAG.region?,
    Option.bind_eq_bind,Option.bind_some,assign,evalRegion,atomRun,Assign.value,div_eval]
  rfl

theorem regionArray (m : SinterModule) (s : IsleState) (ok : s.trap = none) (w : Bool) :
    result m (Op.array w).dag s = some (s.regs.a + (s.regs.b <<< 3)) := by
  simp only [result,ok,Op.dag,Option.isSome_none,Bool.false_eq_true,↓reduceIte,ExprDAG.region?,
    Option.bind_eq_bind,Option.bind_some,assign,evalRegion,atomRun,Assign.value,thenRun,Expr.eval,indexExpr,evalAlu]
  rfl

def arrayLensX (s : State) : IsleState :=
  {lensX s with regs := ⟨s.cpu.gpr.rbx,s.cpu.gpr.rsi,s.cpu.gpr.r12,0⟩}

theorem projectLoadX {s t : State} {a pc : Word} (h : resultX s false a pc t) :
    (arrayLensX t).regs.yes = (arrayLensX s).mem.read a := (projectX h).1

theorem projectLoadA {s t : ArmState} {a : Word} (h : resultA s false a t) :
    (lensA t).regs.yes = (lensA s).mem.read a := h.2.1

theorem arrayAddressX (s : State) :
    Mode.array.addr s = (arrayLensX s).regs.a + ((arrayLensX s).regs.b <<< 3) + 24 := by
  change s.cpu.gpr.rbx + s.cpu.gpr.rsi * 8#64 + 24#64 = _
  have eq : ∀ x : Word, x * 8#64 = x <<< 3 := by
    intro x
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_mul,BitVec.toNat_shiftLeft,Nat.shiftLeft_eq]
  rw [eq]
  rfl

def Op.value (s : IsleState) : Op → Option Word
  | .header _ | .field _ | .pair _ => none
  | .array _ => some (s.regs.a + (s.regs.b <<< 3))
  | .select c => some (pick c s.regs)
  | .branch c => some (indicator (test c s.regs))
  | .tagBranch => some (indicator (tag s.regs.a))
  | .zeroBranch => some (indicator (s.regs.a == 0))
  | .divide w => some (divValue w s.regs.a)

theorem regionValue (m : SinterModule) (s : IsleState) (ok : s.trap = none) (op : Op) :
    result m op.dag s = op.value s := by
  cases op with
  | header | field | pair => simp [result,ok,Op.dag,ExprDAG.region?,Op.value]
  | array w => exact regionArray m s ok w
  | select c => exact regionSelect m s ok c
  | branch c => exact regionBranch m s ok _ _ (cmp_eval s.regs c)
  | tagBranch =>
    exact regionBranch m s ok tagExpr (.ofBitVec (s.regs.a &&& 1#64)) rfl
  | zeroBranch =>
    have eq := regionBranch m s ok zeroExpr (if s.regs.a == 0 then 1 else 0) rfl
    rw [Op.dag,eq,Op.value]
    cases s.regs.a == 0 <;> rfl
  | divide w => exact regionDiv m s ok w

/-- Observable effects of an instruction selection. A computed address
    is a region value. Loads and stores additionally specify native memory.
    Only live outputs are compared (e.g. no final flags after a branch). -/
def xPre (s : State) : Op → Prop
  | .array w => X.Access8 s (Mode.array.addr s) (accessKind w)
  | .header w => ∃ (v : ArenaView) (p : HeapWord v 0), s.cpu.gpr.rbx = p.ptr.offset.toBitVec ∧
      s.cpu.gpr.r11 = v.basePtr.toBitVec ∧ X.Access8 s p.addr (accessKind w)
  | .field w => ∃ (v : ArenaView) (p : HeapWord v 8), s.cpu.gpr.rbx = p.ptr.offset.toBitVec ∧
      s.cpu.gpr.r11 = v.basePtr.toBitVec ∧ X.Access8 s p.addr (accessKind w)
  | .pair _ => True
  | .branch _ | .zeroBranch => (s.cpu.rip.add 5 + 4).canonical X.prof.feat.la57 = true
  | .tagBranch => (s.cpu.rip.add 4 + 4).canonical X.prof.feat.la57 = true
  | .select _ => True
  | .divide _ => True

def xSteps : Op → Nat
  | .array _ | .field _ | .header _ => 1
  | .divide w => if w then 6 else 3
  | _ => 2

def xPost (s t : State) : Op → Prop
  | .array w => resultX s w ((arrayLensX s).regs.a + ((arrayLensX s).regs.b <<< 3) + 24)
      (s.cpu.rip.add 5) t
  | .header w => resultX s w (s.cpu.gpr.r11 + s.cpu.gpr.rbx) (s.cpu.rip.add 4) t
  | .field w => resultX s w (s.cpu.gpr.r11 + s.cpu.gpr.rbx + 8) (s.cpu.rip.add 5) t
  | .pair _ => False
  | .select c => selectSpecX c s t
  | .branch c => jumpSpecX s 5 (test c (lensX s).regs) t
  | .tagBranch => jumpSpecX s 4 (tag (lensX s).regs.a) t
  | .zeroBranch => jumpSpecX s 5 ((lensX s).regs.a == 0) t
  | .divide w => divSpecX s w t

def aPre (s : ArmState) : Op → Prop
  | .header _ => ∃ (v : ArenaView) (p : HeapWord v 0), gpr s 1#5 = p.ptr.offset.toBitVec ∧
      gpr s 16#5 = v.basePtr.toBitVec
  | .field _ => ∃ (v : ArenaView) (p : HeapWord v 8), gpr s 1#5 = p.ptr.offset.toBitVec ∧
      gpr s 16#5 = v.basePtr.toBitVec
  | .divide _ => (gpr s 1#5).toNat < 2^32
  | _ => True

def aPost (s t : ArmState) : Op → Prop
  | .header w => resultA s w (gpr s 16#5 + gpr s 1#5) t ∧ read_pc t = read_pc s + 8
  | .field w => resultA s w (gpr s 16#5 + gpr s 1#5 + 8) t ∧ read_pc t = read_pc s + 8
  | .array w => resultA s w ((lensA s).regs.a + ((lensA s).regs.b <<< 3) + 24) t ∧
      read_pc t = read_pc s + 8
  | .pair w => pairSpec s w t
  | .select c => read_err t = .None ∧ read_pc t = read_pc s + 8 ∧ t.mem = s.mem ∧
      gpr t 4#5 = pick c (lensA s).regs
  | .branch c => jumpSpecA s 8 (test c (lensA s).regs) t
  | .tagBranch => jumpSpecA s 8 (tag (lensA s).regs.a) t
  | .zeroBranch => jumpSpecA s 4 ((lensA s).regs.a == 0) t
  | .divide w => divSpecA s w t

def XCorrect (op : Op) (xs : Bytes) :=
  ∀ s : State, AtX s xs → s.cpu.rflags.tf = false → s.cpu.rflags.ac = false → xPre s op →
    XRun s (xSteps op) (fun t => xPost s t op)

def ACorrect (op : Op) (xs : Words) :=
  ∀ s : ArmState, AtA s xs → aPre s op → aPost s (runA s xs) op

def emitX : Op → Option Bytes
  | .header w => some (sibBytes .header w)
  | .field w => some (sibBytes .field w)
  | .array w => some (sibBytes .array w)
  | .pair _ => none
  | .select c => some (chooseX c)
  | .branch c => some (branchX c)
  | .tagBranch => some tagX
  | .zeroBranch => some zeroX
  | .divide w => some (divX w)

def emitA : Op → Words
  | .header w => headerA w
  | .field w => fastA false w
  | .array w => fastA true w
  | .pair w => fieldsA w
  | .select c => chooseA c
  | .branch c => branchA c
  | .tagBranch => tagA
  | .zeroBranch => zeroA
  | .divide w => divA w

theorem emitX_sound {op : Op} {xs : Bytes} (h : emitX op = some xs) : XCorrect op xs := by
  intro s bs tf ac pre
  cases op <;> simp only [emitX,Option.some.injEq,reduceCtorEq] at h <;> first | contradiction | subst xs
  case header w =>
    obtain ⟨v,p,i,b,ok⟩ := pre
    have a : Mode.header.addr s = s.cpu.gpr.r11 + s.cpu.gpr.rbx := by
      change s.cpu.gpr.r11 + s.cpu.gpr.rbx * 1#64 + 0#64 = _
      rw [BitVec.mul_one,BitVec.add_zero]
    have perm : X.Access8 s (Mode.header.addr s) (accessKind w) := by
      rw [a,b,i]
      unfold HeapWord.addr at ok
      change X.Access8 s (v.basePtr.toBitVec + p.ptr.offset.toBitVec + 0#64) _ at ok
      rw [BitVec.add_zero] at ok
      exact ok
    have step := sibStep .header w tf ac perm bs
    rw [a] at step
    exact step
  case field w =>
    obtain ⟨v,p,i,b,ok⟩ := pre
    have a : Mode.field.addr s = s.cpu.gpr.r11 + s.cpu.gpr.rbx + 8 := by
      change s.cpu.gpr.r11 + s.cpu.gpr.rbx * 1#64 + 8 = _
      rw [BitVec.mul_one]
    have perm : X.Access8 s (Mode.field.addr s) (accessKind w) := by
      rw [a,b,i]; exact ok
    have step := sibStep .field w tf ac perm bs
    rw [a] at step
    exact step
  case array w =>
    have step := sibStep .array w tf ac pre bs
    rw [arrayAddressX] at step
    exact step
  case select c => exact selectRunX c tf bs
  case branch c => exact branchRunX c tf bs pre
  case tagBranch => exact tagRunX tf bs pre
  case zeroBranch => exact zeroRunX tf bs pre
  case divide w => exact divRunX w tf bs

theorem emitA_sound (op : Op) : ACorrect op (emitA op) := by
  intro s bs pre
  cases op with
  | header w => exact headerStepA w bs
  | field w => exact fastStepA false w bs
  | array w => exact fastStepA true w bs
  | pair w => exact fieldsRun w bs
  | select c => exact selectRunA c bs
  | branch c => exact branchRunA c bs
  | tagBranch => exact tagRunA bs
  | zeroBranch => exact zeroRunA bs
  | divide w => exact divRunA w pre bs


def bytesX (xs : Bytes) := xs.map UInt8.ofBitVec
def bytesA (xs : Words) := xs.flatMap (fun x => (Encoding.word x).view)

def Correct (a : Arch) (op : Op) (bytes : List UInt8) : Prop :=
  match a with
  | .x64 => ∃ xs, bytes = bytesX xs ∧ XCorrect op xs
  | .arm64 => ∃ xs, bytes = bytesA xs ∧ ACorrect op xs

def Denotes (a : Arch) (d : ExprDAG) (bs : List UInt8) :=
  ∃ op : Op, op.dag = d ∧ Correct a op bs ∧
    ∀ m s, s.trap = none → result m d s = op.value s

def FormSpec (a : Arch) (f : Form) (bs : List UInt8) :=
  f = form a f.operation ∧ Correct a f.operation bs

def matchRule (a : Arch) : IsleRule (Denotes a) (Correct a) where
  apply? := recognize
  sound := by
    intro d op h bs ok
    have eq : op.dag = d := operandRule.sound h _ rfl
    exact ⟨op,eq,ok,by rw [← eq]; exact fun m s h => regionValue m s h op⟩

def addressRule (a : Arch) : IsleRule (Correct a) (FormSpec a) where
  apply? := fun op => some (form a op)
  sound := by
    rintro op f h bs ok
    cases h
    exact form_operation a op ▸ ok.2

theorem machine_eq (a : Arch) (op : Op) : machine a op = (
  match a with
  | .x64 => (emitX op).map bytesX
  | .arm64 => some (bytesA (emitA op))) := by
  cases a <;> cases op <;> first | rfl | rename_i x; cases x <;> rfl

theorem machine_sound {a : Arch} {op : Op} {bs : List UInt8}
    (h : machine a op = some bs) : Correct a op bs := by
  rw [machine_eq] at h
  cases a with
  | x64 =>
    dsimp only at h
    obtain ⟨xs,hx,rfl⟩ := Option.map_eq_some_iff.mp h
    exact ⟨xs,rfl,emitX_sound hx⟩
  | arm64 => cases h; exact ⟨_,rfl,emitA_sound op⟩

def emitRule (a : Arch) : IsleRule (FormSpec a) (fun b o : List UInt8 => b = o) where
  apply? f := if f = form a f.operation then machine a f.operation else none
  sound := by
    intro f bs ok o h
    subst o
    split at ok
    · exact ⟨by assumption,machine_sound ok⟩
    · contradiction

#sinter_isle selectX64 := (matchRule .x64) then (chainRules (addressRule .x64) (emitRule .x64))
#sinter_isle selectArm64 := (matchRule .arm64) then (chainRules (addressRule .arm64) (emitRule .arm64))

def selector (a : Arch) : IsleRule (Denotes a) (fun b o : List UInt8 => b = o) :=
  match a with
  | .x64 => selectX64
  | .arm64 => selectArm64

theorem compile_sound {a : Arch} {d : ExprDAG} {bs : List UInt8}
    (h : compile a d = some bs) : Denotes a d bs :=
  by
    rw [compile_formula] at h
    refine (selector a).sound ?_ bs rfl
    cases a <;> exact h

theorem liftX64_sound {bs : List UInt8} {d : ExprDAG} (ok : liftBytesX64 bs = some d) :
    Denotes .x64 d bs := compile_sound (inverse_compile ok)

theorem liftArm64_sound {bs : List UInt8} {d : ExprDAG} (ok : liftBytesArm64 bs = some d) :
    Denotes .arm64 d bs := compile_sound (inverse_compile ok)

def observationX (s t : State) : Op → Option Word
  | .header _ | .field _ | .pair _ => none
  | .array _ => some (Mode.array.addr s - 24)
  | .select _ => some t.cpu.gpr.rbx
  | .branch _ | .zeroBranch => some (indicator (t.cpu.rip != s.cpu.rip.add 5))
  | .tagBranch => some (indicator (t.cpu.rip != s.cpu.rip.add 4))
  | .divide w => some (if w then t.cpu.gpr.rcx else t.cpu.gpr.rdx)

def observationA (s t : ArmState) : Op → Option Word
  | .header _ | .field _ | .pair _ => none
  | .array _ => some (eaA s true - 24)
  | .select _ => some (gpr t 4#5)
  | .branch _ | .tagBranch => some (indicator (read_pc t != read_pc s + 8))
  | .zeroBranch => some (indicator (read_pc t != read_pc s + 4))
  | .divide _ => some (gpr t 2#5)

def inputX (s : State) : Op → IsleState
  | .array _ => arrayLensX s
  | _ => lensX s

theorem exit (p : Word) (take : Bool) :
    ((if take then p + 4 else p) != p) = take := by
  cases take <;> simp

theorem observeX {op : Op} {s t : State} (post : xPost s t op) :
    observationX s t op = op.value (inputX s op) := by
  cases op with
  | header | field | pair => rfl
  | array w =>
    rw [observationX,arrayAddressX]
    simp [Op.value,inputX,BitVec.add_sub_cancel]
  | select c => exact congrArg some post.1
  | divide w => exact congrArg some post.2.2
  | branch c | zeroBranch | tagBranch =>
    unfold xPost jumpSpecX at post
    rw [observationX,post.1,exit]; rfl

theorem observeA {op : Op} {s t : ArmState} (post : aPost s t op) :
    observationA s t op = op.value (lensA s) := by
  cases op with
  | header | field | pair => rfl
  | array w => simp [observationA,eaA,Op.value,lensA,aRegs,BitVec.add_sub_cancel]
  | select c => exact congrArg some post.2.2.2
  | divide w => exact congrArg some post.2.2.2
  | branch c | zeroBranch | tagBranch =>
    unfold aPost jumpSpecA at post
    rw [observationA,post.2.1,exit]; rfl

/-- For every oracle and stream index the steps exist. Determinism of
    runX64Steps identifies every successful execution with this result. -/
theorem liftX64_steps {bs : List UInt8} {d : ExprDAG} (ok : liftBytesX64 bs = some d) :
    ∃ (op : Op) (xs : Bytes), d = op.dag ∧ bs = bytesX xs ∧
      ∀ (s : State), AtX s xs → s.cpu.rflags.tf = false → s.cpu.rflags.ac = false → xPre s op →
        XRun s (xSteps op) (fun t => xPost s t op ∧
          ∀ m, result m d (inputX s op) = observationX s t op) := by
  obtain ⟨op,rfl,⟨xs,h,run⟩,value⟩ := liftX64_sound ok
  refine ⟨op,xs,rfl,h,?_⟩
  intro s bs tf ac pre o i
  obtain ⟨t,k,ht,post⟩ := run s bs tf ac pre o i
  exact ⟨t,k,ht,post,fun m => (value m _ (by cases op <;> rfl)).trans (observeX post).symm⟩

theorem liftX64_process {bs : List UInt8} {d : ExprDAG} (ok : liftBytesX64 bs = some d) :
    ∃ (op : Op) (xs : Bytes), d = op.dag ∧ bs = bytesX xs ∧
      ∀ (s : State), AtX s xs → s.cpu.rflags.tf = false → s.cpu.rflags.ac = false → xPre s op →
        ∀ (o : Oracle), Quiet o → ∀ i, ∃ t j,
          ZellicX86.run X.prof o (xSteps op) s i = (.running t,[],j) ∧ xPost s t op ∧
            ∀ m, result m d (inputX s op) = observationX s t op := by
  obtain ⟨op,xs,eq,bytes,h⟩ := liftX64_steps ok
  exact ⟨op,xs,eq,bytes,fun s fetch tf ac pre => (h s fetch tf ac pre).process⟩

theorem liftArm64_steps {bs : List UInt8} {d : ExprDAG} (ok : liftBytesArm64 bs = some d) :
    ∃ (op : Op) (xs : Words), d = op.dag ∧ bs = bytesA xs ∧
      ∀ s : ArmState, AtA s xs → aPre s op →
        aPost s (runA s xs) op ∧ ∀ m, result m d (lensA s) = observationA s (runA s xs) op := by
  obtain ⟨op,rfl,⟨xs,h,run⟩,value⟩ := liftArm64_sound ok
  refine ⟨op,xs,rfl,h,?_⟩
  intro s bs pre
  have post := run s bs pre
  have live : (lensA s).trap = none := by simp [lensA,bs.1]
  exact ⟨post,fun m => (value m _ live).trans (observeA post).symm⟩

theorem recognize_dag (op : Op) : recognize op.dag = some op := by
  cases op <;> first | decide +kernel | rename_i x; cases x <;> decide +kernel

theorem catalogued (op : Op) : op ∈ catalogue := by
  cases op <;> first | decide +kernel | rename_i x; cases x <;> decide +kernel

theorem compile_dag (a : Arch) (op : Op) : compile a op.dag = machine a op := by
  rw [compile_formula,recognize_dag]
  simp only [Option.bind_some,form_operation,↓reduceIte]

/-- No opcode or displacement collisions, including across data types. -/
theorem unique {a : Arch} {p q : Op} {bs : List UInt8}
    (hp : machine a p = some bs) (hq : machine a q = some bs) : p = q := by
  have all : ∀ x ∈ catalogue, ∀ y ∈ catalogue, ∀ arch ∈ [Arch.x64,.arm64],
      (machine arch x).isSome → machine arch x = machine arch y → x = y := by decide +kernel
  exact all _ (catalogued p) _ (catalogued q) _ (by cases a <;> simp) (by rw [hp]; rfl) (hp.trans hq.symm)

theorem inverse_machine {a : Arch} {op : Op} {bs : List UInt8} (h : machine a op = some bs)
    {xs : List Op} (mem : op ∈ xs) : inverse a bs xs = some op.dag := by
  induction xs with
  | nil => contradiction
  | cons p ps ih =>
    rw [inverse,compile_dag]
    split
    · rename_i hit
      rw [unique hit h]
    · rename_i miss
      rcases List.mem_cons.mp mem with rfl | inRest
      · contradiction
      · exact ih inRest

theorem roundtrip {a : Arch} {d : ExprDAG} {bs : List UInt8} (h : compile a d = some bs) :
    inverse a bs catalogue = some d := by
  obtain ⟨op,rfl,_⟩ := compile_sound h
  rw [compile_dag] at h
  exact inverse_machine h (catalogued op)

open Sinter.Ir.Slab

def wordEnv (v : ArenaView) (i : UInt64) (data : Word) : ExecState :=
  {funcId := 0,blkId := 0,pc := 0,regs := #[i,.ofBitVec data,0,0],frames := [],arenas := #[v],snaps := []}

def readEffect (w : Bool) (off : Nat) : Sinter.Core.Result → Option Word
  | some (_, .next t) =>
    if w then (t.arenas[0]?).map (fun a => (baReadU64LE a.bytes off).toBitVec)
    else some (rdReg t.regs 1).toBitVec
  | _ => none

def wordResult (m : SinterModule) (v : ArenaView) (i : UInt64) (data : Word) (w : Bool)
    (d : UInt32) : Option Word :=
  readEffect w (v.maskedOff i d) (evalRegion m emptyCache (access w d) 1 (wordEnv v i data))

structure Context (m : SinterModule) : Prop where
  fn : 0 < m.funcs.size
  body : 0 < (m.funcs[0]'fn).blocks.size

set_option maxHeartbeats 120000

theorem word_eval {m : SinterModule} (hm : Context m) {v : ArenaView} {d : UInt32}
    (p : HeapWord v d) (w : Bool) (x : Word) :
    wordResult m v p.ptr.offset x w d = some (if w then
      (baReadU64LE (v.writeMasked .w64 p.ptr.offset d (.ofBitVec x)).bytes p.off).toBitVec
      else (v.readMasked .w64 true p.ptr.offset d).toBitVec) := by
  cases w <;> simp only [wordResult,access,evalRegion,effectRun,suppliedStep,stepWith,wordEnv,
    show (0 : UInt16).toNat = 0 from rfl,hm.fn,hm.body,↓reduceDIte,↓reduceIte,
    Bool.false_eq_true, (p.bytes 0).1] <;> rfl

theorem word_effectX {s t : State} {v : ArenaView} {d : UInt32} (p : HeapWord v d) (w : Bool)
    (h : fieldX s w p.addr t)
    (input : X.word s.proc.mm.mem p.addr = (baReadU64LE v.bytes p.off).toBitVec)
    (priv : X.Private s.proc.mm.mem) (ok : X.Access8 s p.addr (accessKind w))
    {m : SinterModule} (hm : Context m) :
    wordResult m v p.ptr.offset s.cpu.gpr.r12 w d =
      some (if w then X.word t.proc.mm.mem p.addr else t.cpu.gpr.r12) := by
  rw [word_eval hm p]
  have val := arenaX p w h input priv ok
  cases w <;> exact congrArg some (Eq.symm val)

theorem word_effectA {s t : ArmState} {v : ArenaView} {d : UInt32} (p : HeapWord v d) (w : Bool)
    (h : resultA s w p.addr t)
    (input : s.mem.read_bytes 8 p.addr = (baReadU64LE v.bytes p.off).toBitVec)
    {m : SinterModule} (hm : Context m) :
    wordResult m v p.ptr.offset (gpr s 2#5) w d =
      some (if w then t.mem.read_bytes 8 p.addr else gpr t 2#5) := by
  rw [word_eval hm p]
  have val := arenaA p w h input
  cases w <;> exact congrArg some (Eq.symm val)

/-- A pair operation denotes two consecutive little-endian words. This
    lemma relates the Arm model's 16-byte read to two scalar reads. -/
theorem pairRead (m : _root_.Memory) (a : Word) :
    m.read_bytes 16 a = m.read_bytes 8 (a + 8) ++ m.read_bytes 8 a := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_append]
  split
  · rw [Memory.getLsbD_read_bytes (by decide),Memory.getLsbD_read_bytes (by decide)]
    simp only [decide_eq_true hi,decide_eq_true (by omega : i < 8 * 8)]
  · rw [Memory.getLsbD_read_bytes (by decide),Memory.getLsbD_read_bytes (by decide)]
    have div : i / 8 = 8 + (i - 64)/8 := by omega
    have md : i % 8 = (i - 64)%8 := by omega
    simp only [decide_eq_true hi,decide_eq_true (by omega : i - 8 * 8 < 8 * 8),Bool.true_and,
      show 8 * 8 = 64 from rfl]
    rw [div,md,BitVec.ofNat_add,BitVec.add_assoc]
    rfl

theorem pieces (a b : Word) :
    (a ++ b).extractLsb' 0 64 = b ∧ (a ++ b).extractLsb' 64 64 = a := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    rw [BitVec.getLsbD_extractLsb',BitVec.getLsbD_append] <;> simp [hi]

theorem pairStores {s t : ArmState} (h : pairSpec s true t)
    (bound : (gpr s 1#5 + 8).toNat + 16 ≤ 2^64) :
    t.mem.read_bytes 8 (gpr s 1#5 + 8) = gpr s 2#5 ∧
    t.mem.read_bytes 8 (gpr s 1#5 + 16) = gpr s 3#5 := by
  have wr : t.mem = s.mem.write_bytes 16 (gpr s 1#5 + 8) (gpr s 3#5 ++ gpr s 2#5) := h.2.2
  have pair : t.mem.read_bytes 16 (gpr s 1#5 + 8) = gpr s 3#5 ++ gpr s 2#5 := by
    rw [wr]; exact readAfterStoreA _ _ _ bound
  rw [pairRead,BitVec.add_assoc,show (8 : Word) + 8 = 16 from rfl] at pair
  have lo := congrArg (BitVec.extractLsb' 0 64) pair
  have hi := congrArg (BitVec.extractLsb' 64 64) pair
  rw [(pieces _ _).1,(pieces _ _).1] at lo
  rw [(pieces _ _).2,(pieces _ _).2] at hi
  exact ⟨lo,hi⟩

theorem pairLoads {s t : ArmState} (h : pairSpec s false t) :
    gpr t 2#5 = s.mem.read_bytes 8 (gpr s 1#5 + 8) ∧
    gpr t 3#5 = s.mem.read_bytes 8 (gpr s 1#5 + 16) := by
  have pair := h.2.2
  simp only [Bool.false_eq_true,↓reduceIte,pairRead] at pair
  rw [pair.1,pair.2.1]
  simp only [BitVec.add_assoc,show (8 : Word) + 8 = 16 from rfl]
  exact pieces _ _

end Isle
export Isle (liftBytesX64 liftBytesArm64)
end Sinter.Core
