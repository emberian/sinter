/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgCore
import Trjitt.Emit.X64Step

/-! # Instruction effects for Sinter's oracle-indexed execution

The decoder and symbolic instruction tactics come from Trjitt. We prove
postconditions for the instruction stream itself. There is no environment
step before a fetch and no restriction on oracle answers.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Sinter.Cert.Cfg.X
open ZellicX86 ZellicX86.Decode Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

abbrev prof := Scalar.baseProfile

def OneAt (p : Profile) (s : State) (P : State → Prop) :=
  ∀ o t, ∃ u k, runX64Steps p o 1 s t = some (u,k) ∧ P u

abbrev One := OneAt prof

theorem decodeStep {p : Profile} {s : State} {P : State → Prop} {i : Inst} {bs : List Byte}
    (tf : s.cpu.rflags.tf = false) (bytes : BytesAt p.feat s s.cpu.rip bs)
    (dec : ∀ fetch, FetchMatches fetch bs → Decode.decode p.feat fetch = .ok i)
    (effect : ReqAll (fun r => ∃ u, r = .ok .next u ∧ P u)
      ((exec p i).run p.feat p.linux.splitLock
        (s.modCpu fun c => { c with rip := c.rip.add i.len, rflags := { c.rflags with rf := false } }))) :
    OneAt p s P := by
  have all : ReqAll (fun r => ∃ u, r = .running u none ∧ P u) (instruction p s) := by
    unfold instruction
    simp only [tf, Bool.false_eq_true, ↓reduceIte, dec _ bytes.toFetchMatches]
    change ReqAll _ (Req.bind _ _)
    apply effect.bind
    rintro _ ⟨u,rfl,hu⟩
    exact .pure ⟨u,rfl,hu⟩
  intro o t
  obtain ⟨u,hu,h⟩ := all.runStream o t
  refine ⟨u,((instruction p s).runStream o t).2,?_,h⟩
  change (match (instruction p s).runStream o t with
    | (.running u none,k) => some (u,k)
    | _ => none) = _
  cases eq : (instruction p s).runStream o t with
  | mk r k =>
    rw [eq] at hu
    dsimp only at hu
    subst r
    rfl

def UpdateAt (p : Profile) (s : State) (bs : List Byte) (d : Reg) (v : BitVec 64) :=
  OneAt p s fun t => StateAt s t (s.cpu.rip.add bs.length) (s.cpu.gpr.set d v)

abbrev Update := UpdateAt prof

variable {p : Profile} {s : State} (tf : s.cpu.rflags.tf = false)
include tf

theorem move (d r : Reg) (h : BytesAt p.feat s s.cpu.rip (mov64rr d r)) :
    UpdateAt p s (mov64rr d r) d (s.cpu.gpr.get r) := by
  refine decodeStep tf h (fun f => decode_mov64rr _ f d r) ?_
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simp [setWidth_64_self]

theorem literal (d : Reg) (x : UInt64) (h : BytesAt p.feat s s.cpu.rip (mov64ri d x)) :
    UpdateAt p s (mov64ri d x) d x.toBitVec := by
  refine decodeStep tf h (fun f => decode_mov64ri _ f d x) ?_
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simp [setWidth_64_self, show BitVec.ofNat 64 x.toNat = x.toBitVec by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt x.toBitVec.isLt]]

theorem small (d : Reg) (x : UInt32) (h : BytesAt p.feat s s.cpu.rip (mov32ri d x)) :
    UpdateAt p s (mov32ri d x) d x.toUInt64.toBitVec := by
  refine decodeStep tf h (fun f => decode_mov32ri _ f d x) ?_
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simp [show BitVec.ofNat 32 x.toNat = x.toBitVec by apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt x.toBitVec.isLt]]

theorem clear (d : Reg) (h : BytesAt p.feat s s.cpu.rip (alu32rr .xor d d)) :
    UpdateAt p s (alu32rr .xor d d) d 0 := by
  refine decodeStep tf h (fun f => decode_alu32rr _ f .xor d d) ?_
  simp only [X64AluOp.toMn]
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl⟩ <;> simp [Rflags.arith,tf]

theorem lea (d r : Reg) (k : Int32) (h : BytesAt p.feat s s.cpu.rip (lea64Disp d r k)) :
    UpdateAt p s (lea64Disp d r k) d (s.cpu.gpr.get r + k.toBitVec.signExtend 64) := by
  refine decodeStep tf h (fun f => decode_lea64Disp _ f d r k) ?_
  dsimp only [exec, Sem.lea, effOffset]
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simp [decode_sext32_64_toNat, setWidth_64_self, show k.toUInt32.toBitVec = k.toBitVec from rfl]

theorem binary (op : X64AluOp) (ne : op ≠ .cmp) (d r : Reg)
    (h : BytesAt p.feat s s.cpu.rip (alu64rr op d r)) :
    UpdateAt p s (alu64rr op d r) d (evalX64Alu op (s.cpu.gpr.get d) (s.cpu.gpr.get r)) := by
  refine decodeStep tf h (fun f => decode_alu64rr _ f op d r) ?_
  cases op <;> try contradiction
  all_goals
    simp only [X64AluOp.toMn,evalX64Alu]
    trjitt_x86_req
    refine ⟨_,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl⟩ <;>
      simp [Rflags.arith,tf,setWidth_64_self,bitvec_add_zero_bool,bitvec_sub_zero_bool]

theorem immediate (op : X64AluOp) (ne : op ≠ .cmp) (d : Reg) (k : Int32)
    (h : BytesAt p.feat s s.cpu.rip (alu64ri32 op d k)) :
    UpdateAt p s (alu64ri32 op d k) d (evalX64Alu op (s.cpu.gpr.get d) (k.toBitVec.signExtend 64)) := by
  refine decodeStep tf h (fun f => decode_alu64ri32 _ f op d k) ?_
  cases op <;> try contradiction
  all_goals
    simp only [X64AluOp.toMn,evalX64Alu]
    trjitt_x86_req
    refine ⟨_,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl⟩ <;>
      simp [Rflags.arith,tf,setWidth_64_self,bitvec_add_zero_bool,bitvec_sub_zero_bool,
        decode_sext32_64_toNat,show k.toUInt32.toBitVec = k.toBitVec from rfl]

theorem multiply (d r : Reg) (h : BytesAt p.feat s s.cpu.rip (imul64rr d r)) :
    UpdateAt p s (imul64rr d r) d (s.cpu.gpr.get d * s.cpu.gpr.get r) := by
  refine decodeStep tf h (fun f => decode_imul64rr _ f d r) ?_
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simpa [setWidth_64_self] using
    congrArg (s.cpu.gpr.set d) (bitvec_signExtend_mul_setWidth (w := 64) (s.cpu.gpr.get d) (s.cpu.gpr.get r))

theorem multiply32 (d r : Reg) (h : BytesAt p.feat s s.cpu.rip (imul32rr d r)) :
    UpdateAt p s (imul32rr d r) d
      (((s.cpu.gpr.get d).setWidth 32 * (s.cpu.gpr.get r).setWidth 32).setWidth 64) := by
  refine decodeStep tf h (fun f => decode_imul32rr _ f d r) ?_
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simpa using congrArg (fun v => s.cpu.gpr.set d (v.setWidth 64))
    (bitvec_signExtend_mul_setWidth (w := 32) ((s.cpu.gpr.get d).setWidth 32) ((s.cpu.gpr.get r).setWidth 32))

theorem binary32 (op : X64AluOp) (ne : op ≠ .cmp) (d r : Reg)
    (h : BytesAt p.feat s s.cpu.rip (alu32rr op d r)) :
    UpdateAt p s (alu32rr op d r) d
      ((evalX64Alu op ((s.cpu.gpr.get d).setWidth 32) ((s.cpu.gpr.get r).setWidth 32)).setWidth 64) := by
  refine decodeStep tf h (fun f => decode_alu32rr _ f op d r) ?_
  cases op <;> try contradiction
  all_goals
    simp only [X64AluOp.toMn,evalX64Alu]
    trjitt_x86_req
    refine ⟨_,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl⟩ <;>
      simp [Rflags.arith,tf,bitvec_add_zero_bool,bitvec_sub_zero_bool]

theorem immediate32 (op : X64AluOp) (ne : op ≠ .cmp) (d : Reg) (k : Int32)
    (h : BytesAt p.feat s s.cpu.rip (alu32ri32 op d k)) :
    UpdateAt p s (alu32ri32 op d k) d
      ((evalX64Alu op ((s.cpu.gpr.get d).setWidth 32) k.toBitVec).setWidth 64) := by
  refine decodeStep tf h (fun f => decode_alu32ri32 _ f op d k) ?_
  cases op <;> try contradiction
  all_goals
    simp only [X64AluOp.toMn,evalX64Alu]
    trjitt_x86_req
    refine ⟨_,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl⟩ <;>
      simp [Rflags.arith,tf,bitvec_add_zero_bool,bitvec_sub_zero_bool,
        show BitVec.ofNat 32 k.toUInt32.toNat = k.toBitVec by
          apply BitVec.eq_of_toNat_eq
          exact Nat.mod_eq_of_lt k.toBitVec.isLt]

theorem byCL32 (op : X64ShiftOp) (d : Reg)
    (h : BytesAt p.feat s s.cpu.rip (shift32cl op d)) :
    UpdateAt p s (shift32cl op d) d
      ((evalX64Shift op ((s.cpu.gpr.get d).setWidth 32) (((s.cpu.gpr.get rcx).setWidth 8).toNat % 32)).setWidth 64) := by
  refine decodeStep tf h (fun f => decode_shift32cl _ f op d) ?_
  have norm : (⟨1, by omega⟩ : Reg) = rcx := rfl
  have lt : ((s.cpu.gpr.get rcx).setWidth 8).toNat % 32 < 32 := Nat.mod_lt _ (by omega)
  cases op <;> simp only [X64ShiftOp.toMn,evalX64Shift] <;> trjitt_x86_req
  all_goals
    by_cases z : ((s.cpu.gpr.get rcx).setWidth 8).toNat % 32 = 0 <;>
      by_cases u : ((s.cpu.gpr.get rcx).setWidth 8).toNat % 32 = 1
    all_goals
      simp only [norm,z,u,lt,↓reduceIte,setWidth_64_self]
      trjitt_x86_req
      refine ⟨_,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl⟩ <;>
        simp only [norm,setWidth_64_self,z,u,Rflags.arith,tf] <;> simp

theorem byImm32 (op : X64ShiftOp) (d : Reg) (k : UInt8)
    (h : BytesAt p.feat s s.cpu.rip (shift32imm op d k)) :
    UpdateAt p s (shift32imm op d k) d
      ((evalX64Shift op ((s.cpu.gpr.get d).setWidth 32) (k.toNat % 32)).setWidth 64) := by
  refine decodeStep tf h (fun f => decode_shift32imm _ f op d k) ?_
  have norm : (BitVec.ofNat 8 k.toNat).toNat = k.toNat := by
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt k.toBitVec.isLt]
  have lt : k.toNat % 32 < 32 := Nat.mod_lt _ (by omega)
  cases op <;> simp only [X64ShiftOp.toMn,evalX64Shift] <;> trjitt_x86_req
  all_goals
    by_cases z : k.toNat % 32 = 0 <;>
      by_cases u : k.toNat % 32 = 1
    all_goals
      simp only [norm,z,u,lt,↓reduceIte,setWidth_64_self]
      trjitt_x86_req
      refine ⟨_,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl⟩ <;>
        simp only [norm,setWidth_64_self,z,u,Rflags.arith,tf] <;> simp

theorem byCL (op : X64ShiftOp) (d : Reg)
    (h : BytesAt p.feat s s.cpu.rip (shift64cl op d)) :
    UpdateAt p s (shift64cl op d) d
      (evalX64Shift op (s.cpu.gpr.get d) (((s.cpu.gpr.get rcx).setWidth 8).toNat % 64)) := by
  refine decodeStep tf h (fun f => decode_shift64cl _ f op d) ?_
  have norm : (⟨1, by omega⟩ : Reg) = rcx := rfl
  have lt : ((s.cpu.gpr.get rcx).setWidth 8).toNat % 64 < 64 := Nat.mod_lt _ (by omega)
  cases op <;> simp only [X64ShiftOp.toMn,evalX64Shift] <;> trjitt_x86_req
  all_goals
    by_cases z : ((s.cpu.gpr.get rcx).setWidth 8).toNat % 64 = 0 <;>
      by_cases u : ((s.cpu.gpr.get rcx).setWidth 8).toNat % 64 = 1
    all_goals
      simp only [norm,z,u,lt,↓reduceIte,setWidth_64_self]
      trjitt_x86_req
      refine ⟨_,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl⟩ <;>
        simp only [norm,setWidth_64_self,z,u,Rflags.arith,tf] <;> simp

theorem byImm (op : X64ShiftOp) (d : Reg) (k : UInt8)
    (h : BytesAt p.feat s s.cpu.rip (shift64imm op d k)) :
    UpdateAt p s (shift64imm op d k) d
      (evalX64Shift op (s.cpu.gpr.get d) (k.toNat % 64)) := by
  refine decodeStep tf h (fun f => decode_shift64imm _ f op d k) ?_
  have norm : (BitVec.ofNat 8 k.toNat).toNat = k.toNat := by
    simp [BitVec.toNat_ofNat,Nat.mod_eq_of_lt k.toBitVec.isLt]
  have lt : k.toNat % 64 < 64 := Nat.mod_lt _ (by omega)
  cases op <;> simp only [X64ShiftOp.toMn,evalX64Shift] <;> trjitt_x86_req
  all_goals
    by_cases z : k.toNat % 64 = 0 <;>
      by_cases u : k.toNat % 64 = 1
    all_goals
      simp only [norm,z,u,lt,↓reduceIte,setWidth_64_self]
      trjitt_x86_req
      refine ⟨_,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl⟩ <;>
        simp only [norm,setWidth_64_self,z,u,Rflags.arith,tf] <;> simp

theorem testReg (r : Reg) (h : BytesAt p.feat s s.cpu.rip (test64rr r r)) :
    OneAt p s fun t => StateAt s t (s.cpu.rip.add 3) s.cpu.gpr ∧
      t.cpu.rflags.zf = (s.cpu.gpr.get r == 0) := by
  refine decodeStep tf h (fun f => decode_test64rr _ f r r) ?_
  trjitt_x86_req
  refine ⟨_, rfl, ⟨rfl,rfl,rfl,tf,rfl,rfl,rfl,rfl⟩,?_⟩
  simp [Rflags.arith,setWidth_64_self]

abbrev Rel := Int8 ⊕ Int32

def delta : Rel → Addr
  | .inl v => v.toBitVec.signExtend 64
  | .inr v => v.toBitVec.signExtend 64

def jmp : Rel → List Byte
  | .inl v => jmpRel8 v
  | .inr v => jmpRel32 v

def jcc (cc : X64Cond) : Rel → List Byte
  | .inl v => jccRel8 cc v
  | .inr v => jccRel32 cc v

theorem branch (d : Rel) (h : BytesAt p.feat s s.cpu.rip (jmp d))
    (can : ((s.cpu.rip.add (jmp d).length) + delta d).canonical p.feat.la57 = true) :
    OneAt p s fun t => StateAt s t (s.cpu.rip.add (jmp d).length + delta d) s.cpu.gpr := by
  cases d with
  | inl v =>
    refine decodeStep tf h (fun f => decode_jmpRel8 _ f v) ?_
    have eq : BitVec.ofNat 64 (Decode.sext 8 64 v.toUInt8.toNat) = delta (.inl v) :=
      decode_sext8_64_toNat v.toBitVec
    change (s.cpu.rip.add 2 + delta (.inl v)).canonical _ = true at can
    trjitt_x86_req
    simp only [eq,can,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    trjitt_x86_req
    exact ⟨_,rfl,rfl,rfl,by rw [eq]; rfl,tf,rfl,rfl,rfl,rfl⟩
  | inr v =>
    refine decodeStep tf h (fun f => decode_jmpRel32 _ f v) ?_
    have eq : BitVec.ofNat 64 (Decode.sext 32 64 v.toUInt32.toNat) = delta (.inr v) :=
      decode_sext32_64_toNat v.toUInt32
    change (s.cpu.rip.add 5 + delta (.inr v)).canonical _ = true at can
    trjitt_x86_req
    simp only [eq,can,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    trjitt_x86_req
    exact ⟨_,rfl,rfl,rfl,by rw [eq]; rfl,tf,rfl,rfl,rfl,rfl⟩

theorem conditional (cc : X64Cond) (d : Rel)
    (h : BytesAt p.feat s s.cpu.rip (jcc cc d))
    (can : ((s.cpu.rip.add (jcc cc d).length) + delta d).canonical p.feat.la57 = true) :
    OneAt p s fun t => StateAt s t
      (if {s.cpu.rflags with rf := false}.cond cc.code then
        s.cpu.rip.add (jcc cc d).length + delta d else s.cpu.rip.add (jcc cc d).length)
      s.cpu.gpr := by
  cases d with
  | inl v =>
    refine decodeStep tf h (fun f => decode_jccRel8 _ f cc v) ?_
    have eq : BitVec.ofNat 64 (Decode.sext 8 64 v.toUInt8.toNat) = delta (.inl v) :=
      decode_sext8_64_toNat v.toBitVec
    change (s.cpu.rip.add 2 + delta (.inl v)).canonical _ = true at can
    cases flag : {s.cpu.rflags with rf := false}.cond cc.code <;>
      trjitt_x86_req <;> simp only [flag,eq,can,Bool.not_true,Bool.false_eq_true,↓reduceIte] <;>
      trjitt_x86_req <;> exact ⟨_,rfl,rfl,rfl,by first | rfl | rw [eq]; rfl,tf,rfl,rfl,rfl,rfl⟩
  | inr v =>
    refine decodeStep tf h (fun f => decode_jccRel32 _ f cc v) ?_
    have eq : BitVec.ofNat 64 (Decode.sext 32 64 v.toUInt32.toNat) = delta (.inr v) :=
      decode_sext32_64_toNat v.toUInt32
    change (s.cpu.rip.add 6 + delta (.inr v)).canonical _ = true at can
    cases flag : {s.cpu.rflags with rf := false}.cond cc.code <;>
      trjitt_x86_req <;> simp only [flag,eq,can,Bool.not_true,Bool.false_eq_true,↓reduceIte] <;>
      trjitt_x86_req <;> exact ⟨_,rfl,rfl,rfl,by first | rfl | rw [eq]; rfl,tf,rfl,rfl,rfl,rfl⟩

theorem returnToCaller (code : ByteArray) (h : BytesAt prof.feat s s.cpu.rip ret)
    (mem : s.proc.mm.mem = (Compositional.x64CallEntry code []).proc.mm.mem)
    (stack : s.cpu.gpr.rsp = 0x11ff8) (pk : s.cpu.pkru = 0)
    (ac : s.cpu.rflags.ac = false) (sh : s.thread.shstk = none) :
    One s fun t => t.cpu.rip = 0x100 ∧ t.cpu.gpr.rsp = 0x12000 ∧ t.cpu.gpr.rax = s.cpu.gpr.rax := by
  refine decodeStep tf h (fun f => decode_ret _ f) ?_
  dsimp only [exec, Sem.ret]
  simp only [Bool.false_eq_true, ↓reduceIte, Prog.readThread, Prog.readReg, Prog.read,
    Prog.writeReg, Prog.writeRip, done, Prog.bind, Bind.bind, Pure.pure, Prog.run,
    State.modCpu, sh, show s.cpu.gpr.get 4 = 0x11ff8 from stack,
    show (64 / 8 : Nat) = 8 from rfl, checkAccess,checkBytes,ac,pk,mem]
  have fault : faultingPages prof.feat 0 (Compositional.x64CallEntry code []).proc.mm.mem
      .read (byteAddrs 0x11ff8 8) = [] := by rfl
  have saved : ofBytesLE 64 (readBytes (Compositional.x64CallEntry code []).proc.mm.mem
      0x11ff8 8) = 0x100 := by
    have rd : readBytes (Compositional.x64CallEntry code []).proc.mm.mem 0x11ff8 8 =
        [0,1,0,0,0,0,0,0] := by rfl
    rw [rd]
    decide +kernel
  have safe : ((byteAddrs 73720 8).any fun a => !Addr.canonical prof.feat.la57 a) = false := by rfl
  simp only [safe, fault,saved, Bool.false_eq_true,↓reduceIte,Req.bind,Prog.run,
    show s.cpu.gpr.get 4 = 0x11ff8 from stack, mem,show (64 / 8 : Nat) = 8 from rfl,
    show Addr.canonical prof.feat.la57 0x100 = true from rfl,Bool.not_true,State.modCpu]
  exact ReqAll.pure ⟨_,rfl,rfl,rfl,rfl⟩
end Sinter.Cert.Cfg.X
