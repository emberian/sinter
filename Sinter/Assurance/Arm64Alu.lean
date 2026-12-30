/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64Control
import Sinter.Cert.CfgArm

/-! The generic two-input scalar templates. Only the register semantics
    of Cfg.A.Data is reused. No CFG, certificate, or instruction trace
    is constructed. Both loads read from the pre-write allocation. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1400000

namespace Sinter.Assurance.Alu
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional
open Sinter.Cert.IsaSimulation Sinter.Cert.Cfg.A

def word : Bin → UInt32
  | .add => Arm64.encAddReg true 0 13 14
  | .sub => Arm64.encSubReg true 0 13 14
  | .and => Arm64.encAndReg true 0 13 14
  | .or => Arm64.encOrrReg true 0 13 14
  | .xor => Arm64.encEorReg true 0 13 14
  | .mul => Arm64.encMulReg true 0 13 14
  | .shl => Arm64.encShiftVar true 0x2000 0 13 14
  | .lshr => Arm64.encShiftVar true 0x2400 0 13 14
  | .ashr => Arm64.encShiftVar true 0x2800 0 13 14
  | .add32 => Arm64.encAddReg false 0 13 14
  | .sub32 => Arm64.encSubReg false 0 13 14
  | .and32 => Arm64.encAndReg false 0 13 14
  | .or32 => Arm64.encOrrReg false 0 13 14
  | .xor32 => Arm64.encEorReg false 0 13 14
  | .mul32 => Arm64.encMulReg false 0 13 14
  | .shl32 => Arm64.encShiftVar false 0x2000 0 13 14
  | .lshr32 => Arm64.encShiftVar false 0x2400 0 13 14
  | .ashr32 => Arm64.encShiftVar false 0x2800 0 13 14

theorem decode (op : Bin) :
    decode_raw_inst (word op).toBitVec = some ((Data.bin op 13 14).inst 0) := by
  cases op <;> decide +kernel

def value (op : Bin) (x y : UInt64) := (evalAlu op.op x y).getD 0

theorem result (op : Bin) (x y : UInt64) : evalAlu op.op x y = some (value op x y) := by
  cases op <;> rfl

theorem compute (op : Bin) (s : ArmState) :
    (Data.bin op 13 14).value s = (value op (file s 13) (file s 14)).toBitVec := by
  let bank : Cfg.Bank := fun i => some (.lit (file s i))
  have holds : Cfg.Holds (fun _ => 0) bank (file s) := by
    intro i e h
    cases h
    rfl
  exact congrArg UInt64.toBitVec (Data.sound (i := .bin op 13 14)
    (e := .bin op.op (.lit (file s 13)) (.lit (file s 14))) holds rfl)

inductive Right where
  | reg (b : VReg)
  | imm (n : UInt32)

def Right.val (rs : Array UInt64) : Right → UInt64
  | .reg b => rdReg rs b
  | .imm n => Cfg.sext n

def Right.load (p : AllocPlan) : Right → Encoding
  | .reg b => Arm64.loadVRegInto p b 14
  | .imm n => Arm64.encMovImm64 14 (Cfg.sext n)

def Right.uses : Right → List VReg
  | .reg b => [b]
  | .imm _ => []

def slot (op : Bin) (dst a : VReg) : Right → SinterSlot
  | .reg b => .alu op.op dst a b
  | .imm n => .aluImm op.op dst a n

def template (p : AllocPlan) (op : Bin) (dst a : VReg) (b : Right) :=
  Arm64.loadVRegInto p a 13 ++ b.load p ++ Encoding.word (word op) ++
    Arm64.storeFromIntoVReg p 0 dst

theorem emit (fn : SinterFunc) (p : AllocPlan) (fo : Array Nat) (pc : Nat)
    (op : Bin) (dst a : VReg) (b : Right) :
    Arm64.emitBodySlot? fn p fo pc (slot op dst a b) = some (template p op dst a b) := by
  cases b <;> cases op <;> rfl

variable {p : AllocPlan} {rs : Array UInt64} {s t init : ArmState} {pc fb : Nat}

private theorem spill (bound : ScalarLocs p fb) (small : fb ≤ 4080) (a : VReg) :
    match p.locOf a with | .spill sl => Arm64.spillByteOff sl / 8 < 4096 | _ => True := by
  have h := bound a
  cases e : p.locOf a <;> try trivial
  rw [e] at h
  unfold Arm64.spillByteOff
  omega

private theorem rightAligned (bound : ScalarLocs p fb) (b : Right) :
    (b.load p).view.length % 4 = 0 := by
  cases b with
  | reg a => exact arm_loadVRegInto_len4 _ _ _ (scalarLoc bound a)
  | imm n => exact arm_encMovImm64_len4 _ _

private theorem right (bound : ScalarLocs p fb) (small : fb ≤ 4080)
    (b : Right) (read : ArmLive p s rs b.uses)
    (ok : read_err s = .None) (pos : read_pc s = BitVec.ofNat 64 pc)
    (bytes : ArmBytesAt s pc (b.load p).view) :
    Arm64Reach s fun u =>
      read_err u = .None ∧ read_pc u = BitVec.ofNat 64 (pc + (b.load p).view.length) ∧
      u.program = s.program ∧ u.mem = s.mem ∧
      ∀ j, r (.GPR j) u = if j = 14 then (b.val rs).toBitVec else r (.GPR j) s := by
  cases b with
  | reg a =>
    exact step_arm_loadVRegInto p s pc a 14 _ (by decide)
      (read a (by simp [Right.uses])) (spill bound small a) ok pos bytes
  | imm n => exact step_arm_encMovImm64 s pc 14 (Cfg.sext n) (by decide) ok pos bytes

private theorem scratch {q : Nat} {d : UInt8}
    (h : ArmMoves.Frame p fb init pc s) (hd : d = 0 ∨ d = 13 ∨ d = 14)
    (err : read_err t = .None) (pos : read_pc t = BitVec.ofNat 64 q)
    (pr : t.program = s.program) (mem : t.mem = s.mem)
    (regs : ∀ j, j ≠ BitVec.ofNat 5 d.toNat → r (.GPR j) t = r (.GPR j) s) :
    ArmMoves.Frame p fb init q t ∧ ∀ v, locValArm64 p t v = locValArm64 p s v := by
  refine ⟨⟨err,pos,pr.trans h.prog,?_,?_,?_,?_⟩,fun v =>
    locValArm64_pres_of_scratch mem (by rcases hd with rfl|rfl|rfl <;> simp) regs⟩
  · exact (regs _ (by rcases hd with rfl|rfl|rfl <;> decide)).trans h.sp
  · exact fun k => (regs _ (by rcases hd with rfl|rfl|rfl <;> decide)).trans (h.fp k)
  · exact (regs _ (by rcases hd with rfl|rfl|rfl <;> decide)).trans h.lr
  · intro j hj
    exact (regs _ (by rcases hd with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;> decide)).trans
      (h.reserved j hj)

theorem writeback {dst : VReg} {live : List VReg} {x : UInt64}
    (bound : ScalarLocs p fb) (small : fb ≤ 4080)
    (frame : ArmMoves.Frame p fb init pc s)
    (out : r (.GPR 0) s = x.toBitVec)
    (lt : dst.toNat < rs.size) (used : dst ∈ live → p.locOf dst ≠ .erased)
    (rest : ∀ v ∈ live, v ≠ dst → p.locOf v ≠ p.locOf dst ∧
      locValArm64 p s v = some (rdReg rs v).toBitVec)
    (bytes : ArmBytesAt s pc (Arm64.storeFromIntoVReg p 0 dst).view) :
    Arm64Reach s fun u =>
      ArmMoves.Frame p fb init (pc + (Arm64.storeFromIntoVReg p 0 dst).view.length) u ∧
      ArmLive p u (wrReg rs dst x) live := by
  apply (step_arm_storeFromIntoVReg p fb s pc 0 dst (by decide) small (bound dst)
    frame.ok frame.pos frame.sp frame.fp bytes).mono
  rintro t ⟨ok,pos,pr,sp,fp,lr,regs,written,kept⟩
  refine ⟨⟨ok,pos,pr.trans frame.prog,sp.trans frame.sp,fun h => fp.trans (frame.fp h),
    lr.trans frame.lr,?_⟩,?_⟩
  · intro j hj
    rw [regs]
    cases p.locOf dst <;> try exact frame.reserved j hj
    rename_i i
    exact (ite_eq_right (ArmMoves.reserved_ne i hj)).trans (frame.reserved j hj)
  · intro v hv
    by_cases eq : v = dst
    · subst v
      rw [written (used hv),show rdReg (wrReg rs dst x) dst = x from rdRegAt_wrRegAt_self _ _ _ lt]
      exact congrArg some out
    · obtain ⟨ne,old⟩ := rest _ hv eq
      rw [kept v ne,show rdReg (wrReg rs dst x) v = rdReg rs v from rdRegAt_wrRegAt_ne _ (Ne.symm eq) _]
      · exact old
      · have h := bound v
        cases e : p.locOf v <;> rw [e] at h <;> first | assumption | trivial

/-- Scalar register or sign-extended immediate, all 18 binary operators.
    The link may be an internal return address. Both operands and the
    result can be spilled or coalesced with a dying input. -/
theorem simulates_body_slot_arm64 {fn : SinterFunc} {fo : Array Nat} {op : Bin}
    {dst a : VReg} {b : Right} {live : List VReg} {enc : Encoding}
    (emitted : Arm64.emitBodySlot? fn p fo pc (slot op dst a b) = some enc)
    (bound : ScalarLocs p fb) (small : fb ≤ 4080)
    (frame : ArmMoves.Frame p fb init pc s)
    (lt : dst.toNat < rs.size) (used : dst ∈ live → p.locOf dst ≠ .erased)
    (apart : ∀ v ∈ live, v ≠ dst → p.locOf v ≠ p.locOf dst)
    (before : ArmLive p s rs (a :: (b.uses ++ live.filter (· != dst))))
    (bytes : ArmBytesAt s pc enc.view) :
    Arm64Reach s fun u =>
      ArmMoves.Frame p fb init (pc + enc.length) u ∧
      ArmLive p u (wrReg rs dst (value op (rdReg rs a) (b.val rs))) live := by
  rw [emit] at emitted
  cases emitted
  rw [← Encoding.view_length]
  simp only [template,Encoding.view_append,List.append_assoc] at bytes ⊢
  have aa := arm_loadVRegInto_len4 p a 13 (scalarLoc bound a)
  apply (step_arm_loadVRegInto p s pc a 13 _ (by decide) (before _ (by simp)) (spill bound small a)
    frame.ok frame.pos (bytes.append_left aa)).trans
  rintro t ⟨ok,pos,pr,mem,regs⟩
  obtain ⟨ft,keep⟩ := scratch (d := 13) frame (.inr (.inl rfl)) ok pos pr mem
    (fun j h => (regs j).trans (ite_eq_right h))
  have tail := (bytes.append_right aa).of_program_eq pr
  have ab := rightAligned bound b
  have rb : ArmLive p t rs b.uses := fun v hv => (keep v).trans (before v (by simp [hv]))
  apply (right bound small b rb ok pos (tail.append_left ab)).trans
  rintro u ⟨ok',pos',pr',mem',regs'⟩
  obtain ⟨fu,keep'⟩ := scratch (d := 14) ft (Or.inr (Or.inr rfl)) ok' pos' pr' mem'
    (fun j h => (regs' j).trans (ite_eq_right h))
  have last := (tail.append_right ab).of_program_eq pr'
  have len : (Encoding.word (word op)).view.length = 4 := rfl
  have aw : (Encoding.word (word op)).view.length % 4 = 0 := by rw [len]
  have inst := stepi_eq_of_fetch_inst_of_decode_raw_inst u _ _ _ ok' pos'
    (last.append_left aw).single_wBytes (decode op)
  obtain ⟨err,pc',prog,mem'',regs''⟩ := Data.run u 0 (.bin op 13 14)
  rw [← inst] at err pc' prog mem'' regs''
  rw [ok'] at err
  rw [pos',show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add] at pc'
  obtain ⟨fv,keep''⟩ := scratch (d := 0) fu (.inl rfl) err pc' prog mem''
    (fun j h => (regs'' j).trans (ite_eq_right h))
  have stored := (last.append_right aw).of_program_eq prog
  rw [len] at stored
  have val : r (.GPR 0) (stepi u) = (value op (rdReg rs a) (b.val rs)).toBitVec := by
    rw [regs'',ite_eq_left (show (0 : BitVec 5) = name 0 from rfl),compute]
    have x : file u 13 = rdReg rs a := congrArg UInt64.ofBitVec
      ((regs' 13).trans ((ite_eq_right (by decide : 13#5 ≠ 14)).trans
        ((regs 13).trans (ite_eq_left rfl))))
    have y : file u 14 = b.val rs := congrArg UInt64.ofBitVec ((regs' 14).trans (ite_eq_left rfl))
    rw [x,y]
  have rest : ∀ v ∈ live, v ≠ dst → p.locOf v ≠ p.locOf dst ∧
      locValArm64 p (stepi u) v = some (rdReg rs v).toBitVec := by
    intro v hv ne
    rw [keep'',keep',keep]
    exact ⟨apart _ hv ne,before _ (by simp [hv,ne])⟩
  simp only [List.length_append,len,← Nat.add_assoc]
  exact (Arm64Reach.one (s := u) (P := (· = stepi u)) rfl).trans
    (by rintro _ rfl; exact writeback bound small fv val lt used rest stored)

end Sinter.Assurance.Alu
