/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64Contents

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

namespace Arena

/-- Register-resident word accesses in view zero. -/
structure Mode where
  direct : Bool
  index : Reg
  disp : UInt32

namespace Mode
variable (a : Mode)

def initial : Data := if a.disp = 0 then .mov a.index else
  .addOffset a.index (Int32.ofBitVec a.disp.toBitVec)
def setup := if a.direct then [] else a.initial.bytes rax ++ addressBytes
def base := if a.direct then r11 else rdx
def offset := if a.direct then a.index else rax
def immediate : Int32 := if a.direct then Int32.ofBitVec a.disp.toBitVec else 0
def get (r : Reg) := a.setup ++ mov64rmSib r a.base a.offset 0 a.immediate
def put (r : Reg) := a.setup ++ storeBytes r a.base a.offset a.immediate

def ready (g : Gprs) (v : ArenaView) (x : UInt64) : Gprs :=
  if a.direct then g else
    (g.set rax (BitVec.ofNat 64 (v.maskedOff x a.disp))).set rdx v.basePtr.toBitVec

structure Input (s : State) (v : ArenaView) (x : UInt64) : Prop where
  tf : s.cpu.rflags.tf = false
  ac : s.cpu.rflags.ac = false
  contents : Contents s.proc.mm.mem v
  indexOk : a.index ≠ rsp
  idx : s.cpu.gpr.get a.index = x.toBitVec
  small : a.disp.toNat < 2^31
  pin : a.direct = true → s.cpu.gpr.r11 = v.basePtr.toBitVec ∧
    (∃ k, v.maskPow2Minus1.toNat = 2^k-1) ∧ x.toNat + a.disp.toNat + 8 ≤ v.byteLen.toNat
  table : a.direct = false → Table s v

variable {a} {s : State} {v : ArenaView} {x : UInt64}

theorem Input.sum (h : a.Input s v x) :
    a.initial.value s.cpu.gpr rax = (x + a.disp.toUInt64).toBitVec := by
  unfold initial
  split
  · rename_i zero
    rw [zero]
    change s.cpu.gpr.get a.index = _
    simpa using h.idx
  · have small := h.small
    have disp : a.disp.toBitVec.signExtend 64 = a.disp.toUInt64.toBitVec := by
      change BitVec.ofInt 64 a.disp.toBitVec.toInt = _
      have lt : 2 * a.disp.toBitVec.toNat < 2^32 := by change 2 * a.disp.toNat < _; omega
      rw [BitVec.toInt_eq_toNat_cond,ite_eq_left lt,BitVec.ofInt_natCast]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat,UInt64.toNat_toBitVec,UInt32.toNat_toUInt64,Nat.mod_eq_of_lt (by omega)]
      rfl
    change s.cpu.gpr.get a.index + a.disp.toBitVec.signExtend 64 = _
    rw [h.idx,disp]; rfl

theorem Input.notSp (h : a.Input s v x) : a.offset ≠ rsp := by
  unfold offset
  split
  · exact h.indexOk
  · decide

theorem prepare (h : a.Input s v x) (bs : BytesAt prof.feat s s.cpu.rip a.setup)
    (o : Oracle) (k : Nat) :
    ∃ t, Reach o (s,k) t ∧ StateAt s t.1 (s.cpu.rip.add a.setup.length) (a.ready s.cpu.gpr v x) ∧
      ea t.1 a.base a.offset a.immediate = maskedAddress v x a.disp := by
  cases mode : a.direct with
  | true =>
    obtain ⟨pin,⟨j,m⟩,bound⟩ := h.pin mode
    simp only [setup,ready,base,offset,immediate,mode,↓reduceIte,List.length_nil]
    exact ⟨(s,k),⟨0,rfl⟩,⟨rfl,rfl,by simp [Addr.add],h.tf,rfl,rfl,rfl,rfl⟩,
      directAddress v x a.disp a.index pin h.idx h.contents.wf m bound h.small⟩
  | false =>
    simp only [setup,ready,base,offset,immediate,mode,Bool.false_eq_true,↓reduceIte] at bs ⊢
    have ok : a.initial.valid = true := by unfold initial; split <;> rfl
    obtain ⟨p,r,u⟩ := one (a.initial.run rax h.tf ok bs.append_left) o k
    have last := u.bytesAt bs.append_right
    rw [← u.rip_eq] at last
    have keep : p.1.cpu.gpr.r15 = s.cpu.gpr.r15 := by rw [u.gprs_eq]; rfl
    have table : Table p.1 v := by
      have b := h.table mode
      constructor
      · unfold Access8; rw [keep,u.proc_eq,u.pkru_eq]; exact b.readBase
      · unfold Access8; rw [keep,u.proc_eq,u.pkru_eq]; exact b.readMask
      · rw [keep,u.proc_eq,b.base]
      · rw [keep,u.proc_eq,b.mask]
    obtain ⟨q,r',post,addr⟩ := masked u.tf_false (u.ac_eq.trans h.ac) v x a.disp table
      (by rw [u.gprs_eq]; exact h.sum) last o p.2
    rw [u.rip_eq,addr_add_add,u.gprs_eq] at post
    rw [List.length_append]
    have twice (g : Gprs) (y z : Addr) : (g.set rax y).set rax z = g.set rax z := rfl
    rw [twice] at post
    exact ⟨q,X.trans r r',u.trans post,addr⟩

theorem loadWord (h : a.Input s v x) (dst : Reg) (z : Bool)
    (perm : Access8 s (maskedAddress v x a.disp) .read)
    (bs : BytesAt prof.feat s s.cpu.rip (a.get dst)) (o : Oracle) (k : Nat) :
    ∃ t, Reach o (s,k) t ∧ StateAt s t.1 (s.cpu.rip.add (a.get dst).length)
      ((a.ready s.cpu.gpr v x).set dst (v.readMasked .w64 z x a.disp).toBitVec) := by
  obtain ⟨p,r,u,addr⟩ := prepare h bs.append_left o k
  have last := u.bytesAt bs.append_right
  rw [← u.rip_eq] at last
  obtain ⟨q,r',post⟩ := one (readIndex u.tf_false (u.ac_eq.trans h.ac) dst a.base a.offset a.immediate
    h.notSp (by unfold Access8; rw [addr,u.proc_eq,u.pkru_eq]; exact perm) last) o p.2
  rw [u.rip_eq,addr_add_add,u.gprs_eq,addr,u.proc_eq,h.contents.read x a.disp z] at post
  rw [get,List.length_append]
  exact ⟨q,X.trans r r',u.trans post⟩

theorem storeWord (h : a.Input s v x) (src : Reg) (y : UInt64)
    (val : (a.ready s.cpu.gpr v x).get src = y.toBitVec)
    (priv : Private s.proc.mm.mem) (perm : Access8 s (maskedAddress v x a.disp) .write)
    (bs : BytesAt prof.feat s s.cpu.rip (a.put src)) (o : Oracle) (k : Nat) :
    ∃ t, Reach o (s,k) t ∧ t.1.cpu.rip = s.cpu.rip.add (a.put src).length ∧
      t.1.cpu.gpr = a.ready s.cpu.gpr v x ∧ t.1.cpu.rflags.tf = false ∧
      t.1.cpu.rflags.ac = false ∧ t.1.cpu.pkru = s.cpu.pkru ∧ t.1.thread = s.thread ∧
      t.1.proc.mm.mem = writeBytes s.proc.mm.mem (maskedAddress v x a.disp) (toBytesLE y.toBitVec 8) ∧
      Contents t.1.proc.mm.mem (v.writeMasked .w64 x a.disp y) ∧
      ∀ b, Apart (maskedAddress v x a.disp) b → word t.1.proc.mm.mem b = word s.proc.mm.mem b := by
  obtain ⟨p,r,u,addr⟩ := prepare h bs.append_left o k
  have last := u.bytesAt bs.append_right
  rw [← u.rip_eq] at last
  obtain ⟨q,r',post⟩ := one (writeIndex u.tf_false (u.ac_eq.trans h.ac) src a.base a.offset a.immediate
    h.notSp (by unfold Access8; rw [addr,u.proc_eq,u.pkru_eq]; exact perm) last) o p.2
  have mem := post.mem
  rw [addr,u.proc_eq,u.gprs_eq,val] at mem
  exact ⟨q,X.trans r r',by rw [post.pc,u.rip_eq,addr_add_add,put,List.length_append],
    post.regs.trans u.gprs_eq,post.tf,post.ac,post.pk.trans u.pkru_eq,post.thread.trans u.thread_eq,
    mem,by rw [mem]; exact h.contents.write x a.disp y priv perm,
    fun b sep => by rw [mem,readOther priv sep]⟩

end Mode
end Arena
end Sinter.Assurance
