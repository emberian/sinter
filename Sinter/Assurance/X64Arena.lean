/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgX86Memory

/-! Word operations for ordinary and private-heap code. Both paths end in
    the same SIB memory instruction. The base and offset proofs differ. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

namespace Arena
open ZellicX86.Decode

def storeBytes (r base idx : Reg) (d : Int32) : List Byte :=
  [rexByte true (r.val ≥ 8) (idx.val ≥ 8) (base.val ≥ 8),0x89] ++ encodeSibRM r.val base idx 0 d

theorem decodeStore (feat : Features) (fetch : Nat → Option Byte) (r base idx : Reg)
    (d : Int32) (ne : idx ≠ rsp) (hf : FetchMatches fetch (storeBytes r base idx d)) :
    Decode.decode feat fetch = .ok ⟨.mov,64,
      [.mem ⟨none,some base.val,some idx.val,1,Decode.sext 32 64 d.toUInt32.toNat,false,false,64⟩,
       .reg ⟨64,r.val,false⟩],(storeBytes r base idx d).length,none,false,none,false,0⟩ := by
  have hlen := encodeSibRM_len_le r.val base idx 0 d
  have len : (storeBytes r base idx d).length = 2 + (encodeSibRM r.val base idx 0 d).length :=
    List.length_append
  have hb0 := hf 0 (by omega)
  have hb1 := hf 1 (by omega)
  simp only [storeBytes,List.cons_append,List.nil_append,List.getElem_cons_zero,
    List.getElem_cons_succ] at hb0 hb1
  have tail : ∀ i (hi : i < (encodeSibRM r.val base idx 0 d).length),
      fetch (2+i) = some (encodeSibRM r.val base idx 0 d)[i] := by
    intro i hi
    simpa [storeBytes,Nat.add_comm] using hf (i+2) (by omega)
  have hb2 := tail 0 (by omega)
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  obtain ⟨hrm,hreg⟩ := decodeRM_encodeSibRM fetch
    { rex := (rexByte true (r.val ≥ 8) (idx.val ≥ 8) (base.val ≥ 8)).toNat }
    2 r.val base idx 0 d ne rfl rfl (by simp [pfx_x_rexByte])
    (by simp [pfx_b_rexByte]) (by omega) tail
  trjitt_x86_decode
  simp [hreg,len,reg_recombine_prop,D_pure]

def ea (s : State) (b i : Reg) (d : Int32) : Addr :=
  s.cpu.gpr.get b + s.cpu.gpr.get i + d.toBitVec.signExtend 64

variable {s : State}

theorem readIndex (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (r b i : Reg) (d : Int32) (ne : i ≠ rsp) (perm : Access8 s (ea s b i d) .read)
    (h : BytesAt prof.feat s s.cpu.rip (mov64rmSib r b i 0 d)) :
    Update s (mov64rmSib r b i 0 d) r (word s.proc.mm.mem (ea s b i d)) := by
  refine decodeStep tf h (fun f => decode_mov64rmSib _ f r b i 0 d ne) ?_
  dsimp only [exec,Sem.mov,readOp,memRef,effOffset,Prog.read]
  trjitt_x86_req
  have eq : s.cpu.gpr.get b + s.cpu.gpr.get i * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 d.toUInt32.toNat) = ea s b i d := by
    simp [decode_sext32_64_toNat,ea]
    <;> rfl
  simp only [Fin.val_zero,Nat.pow_zero]
  rw [eq,show (64 / 8 : Nat) = 8 from rfl]
  rw [access _ _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simp [setWidth_64_self,word]

structure Stored (s t : State) (a : Addr) (v : BitVec 64) (len : Nat) : Prop where
  pc : t.cpu.rip = s.cpu.rip.add len
  regs : t.cpu.gpr = s.cpu.gpr
  tf : t.cpu.rflags.tf = false
  ac : t.cpu.rflags.ac = false
  pk : t.cpu.pkru = s.cpu.pkru
  thread : t.thread = s.thread
  mem : t.proc.mm.mem = writeBytes s.proc.mm.mem a (toBytesLE v 8)

theorem writeIndex (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (r b i : Reg) (d : Int32) (ne : i ≠ rsp) (perm : Access8 s (ea s b i d) .write)
    (h : BytesAt prof.feat s s.cpu.rip (storeBytes r b i d)) :
    One s fun t => Stored s t (ea s b i d) (s.cpu.gpr.get r) (storeBytes r b i d).length := by
  refine decodeStep tf h (fun f => decodeStore _ f r b i d ne) ?_
  dsimp only [exec,Sem.mov,readOp,writeOp,memRef,effOffset,Prog.write]
  trjitt_x86_req
  have eq : s.cpu.gpr.get b + s.cpu.gpr.get i * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 d.toUInt32.toNat) = ea s b i d := by
    simp [decode_sext32_64_toNat,ea]
    <;> rfl
  rw [eq,show (64 / 8 : Nat) = 8 from rfl]
  rw [access _ _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,tf,ac,rfl,rfl,?_⟩
  simp [State.withMem,setWidth_64_self]

/-- Direct addressing is valid only when the particular unmasked offset
    fits in the logical extent and the displacement has the right sign. -/
theorem directAddress (v : ArenaView) (x : UInt64) (d : UInt32) (i : Reg)
    (base : s.cpu.gpr.r11 = v.basePtr.toBitVec) (idx : s.cpu.gpr.get i = x.toBitVec)
    (wf : v.wf = true) {k : Nat} (mask : v.maskPow2Minus1.toNat = 2^k - 1)
    (fits : x.toNat + d.toNat + 8 ≤ v.byteLen.toNat) (small : d.toNat < 2^31) :
    ea s r11 i (Int32.ofBitVec d.toBitVec) = maskedAddress v x d := by
  simp only [ArenaView.wf,Bool.and_eq_true,decide_eq_true_eq] at wf
  have cap := wf.2
  have bound := v.byteLen.toNat_lt
  have off : v.maskedOff x d = x.toNat + d.toNat := by
    rw [ArenaView.maskedOff,UInt64.toNat_and,UInt64.toNat_add,UInt32.toNat_toUInt64,
      Nat.mod_eq_of_lt (by omega),mask,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]
  have disp : d.toBitVec.signExtend 64 = BitVec.ofNat 64 d.toNat := by
    change BitVec.ofInt 64 d.toBitVec.toInt = _
    have h : 2 * d.toBitVec.toNat < 2 ^ 32 := by change 2 * d.toNat < _; omega
    rw [BitVec.toInt_eq_toNat_cond,ite_eq_left h]
    exact BitVec.ofInt_natCast 64 d.toNat
  change s.cpu.gpr.r11 + s.cpu.gpr.get i + d.toBitVec.signExtend 64 = _
  rw [base,idx,disp,maskedAddress,Addr.add,off,BitVec.ofNat_add,BitVec.add_assoc]
  have ex : BitVec.ofNat 64 x.toNat = x.toBitVec := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt x.toNat_lt]; rfl
  rw [ex]

def maskBytes : List Byte := [0x49,0x23,0x47,0x08]

theorem maskStep (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (perm : Access8 s (s.cpu.gpr.r15 + 8) .read)
    (h : BytesAt prof.feat s s.cpu.rip maskBytes) :
    Update s maskBytes rax (s.cpu.gpr.rax &&& word s.proc.mm.mem (s.cpu.gpr.r15 + 8)) := by
  refine decodeStep (i := ⟨.and,64,[.reg ⟨64,0,false⟩,
      .mem ⟨none,some 15,none,1,8,false,false,64⟩],4,none,false,none,false,0⟩) tf h ?_ ?_
  · intro f hf
    have hb0 := hf 0 (by decide)
    have hb1 := hf 1 (by decide)
    have hb2 := hf 2 (by decide)
    have hb3 := hf 3 (by decide)
    simp only [maskBytes,List.getElem_cons_zero,List.getElem_cons_succ] at hb0 hb1 hb2 hb3
    have hp := prefixes_rex_opc f _ _ hb0 hb1 (by decide) (by decide)
    trjitt_x86_decode
  · dsimp only [exec,Sem.and,alu,readOp,memRef,effOffset,Prog.read]
    trjitt_x86_req
    have eq : s.cpu.gpr.get (regOf 15) + 0 * 1#64 + 8#64 = s.cpu.gpr.r15 + 8 := by
      simp; rfl
    rw [eq,show (64 / 8 : Nat) = 8 from rfl]
    rw [access _ _ _ _ (by exact ac) (by exact perm)]
    trjitt_x86_req
    refine ⟨_,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl⟩
    · simp [Rflags.arith,tf]
    · simp [setWidth_64_self,word]
      <;> rfl

theorem baseStep (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (perm : Access8 s s.cpu.gpr.r15 .read)
    (h : BytesAt prof.feat s s.cpu.rip (mov64rm rdx r15 0)) :
    Update s (mov64rm rdx r15 0) rdx (word s.proc.mm.mem s.cpu.gpr.r15) := by
  refine decodeStep tf h (fun f => decode_mov64rm _ f rdx r15 0) ?_
  dsimp only [exec,Sem.mov,readOp,memRef,effOffset,Prog.read]
  trjitt_x86_req
  have eq : s.cpu.gpr.get r15 + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 (0 : Int32).toUInt32.toNat) = s.cpu.gpr.r15 := by
    change s.cpu.gpr.r15 + 0 * 1#64 + 0#64 = _
    simp
  rw [eq,show (64 / 8 : Nat) = 8 from rfl]
  rw [access _ _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simp [setWidth_64_self,word]

structure Table (s : State) (v : ArenaView) : Prop where
  readBase : Access8 s s.cpu.gpr.r15 .read
  readMask : Access8 s (s.cpu.gpr.r15 + 8) .read
  base : word s.proc.mm.mem s.cpu.gpr.r15 = v.basePtr.toBitVec
  mask : word s.proc.mm.mem (s.cpu.gpr.r15 + 8) = v.maskPow2Minus1.toBitVec

def addressBytes := maskBytes ++ mov64rm rdx r15 0

/-- Execute the mask and base reads at view zero. A large unsigned
    displacement may already have been added in RAX. -/
theorem masked (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (v : ArenaView) (x : UInt64) (d : UInt32) (table : Table s v)
    (sum : s.cpu.gpr.rax = (x + d.toUInt64).toBitVec)
    (h : BytesAt prof.feat s s.cpu.rip addressBytes) (o : Oracle) (k : Nat) :
    ∃ t, Reach o (s,k) t ∧ StateAt s t.1 (s.cpu.rip.add addressBytes.length)
        ((s.cpu.gpr.set rax (BitVec.ofNat 64 (v.maskedOff x d))).set rdx v.basePtr.toBitVec) ∧
      ea t.1 rdx rax 0 = maskedAddress v x d := by
  unfold addressBytes at *
  obtain ⟨p,rp,g⟩ := one (maskStep tf ac table.readMask h.append_left) o k
  have last := g.bytesAt h.append_right
  rw [← g.rip_eq] at last
  have keep : p.1.cpu.gpr.r15 = s.cpu.gpr.r15 := by rw [g.gprs_eq]; rfl
  have perm : Access8 p.1 p.1.cpu.gpr.r15 .read := by
    unfold Access8
    rw [g.proc_eq,g.pkru_eq,keep]
    exact table.readBase
  obtain ⟨q,rq,b⟩ := one (baseStep g.tf_false (g.ac_eq.trans ac) perm last) o p.2
  have mask : s.cpu.gpr.rax &&& word s.proc.mm.mem (s.cpu.gpr.r15+8) =
      BitVec.ofNat 64 (v.maskedOff x d) := by
    rw [sum,table.mask]
    apply BitVec.eq_of_toNat_eq
    rw [ArenaView.maskedOff,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ((x+d.toUInt64) &&& v.maskPow2Minus1).toNat_lt]
    rfl
  rw [g.rip_eq,g.proc_eq,keep,table.base,g.gprs_eq,mask,addr_add_add] at b
  rw [List.length_append]
  refine ⟨q,trans rp rq,g.trans b,?_⟩
  rw [ea,b.gprs_eq]
  change maskedAddress v x d + 0#64 = _
  simp

end Arena
end Sinter.Assurance
