/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgX86

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace Sinter.Cert.Cfg.X
open Sinter.Ir Sinter.Backend Compositional ZellicX86
open Trjitt.Tactics.ZellicX86Sim Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

def condition : CmpCond → X64Cond
  | .eq => .e | .ne => .ne | .ult => .b | .ule => .be | .ugt => .a | .uge => .ae
  | .slt => .l | .sle => .le | .sgt => .g | .sge => .ge

def cmpBytes (narrow : Bool) (a b : Reg) :=
  if narrow then alu32rr .cmp a b else alu64rr .cmp a b

def bit (b : Bool) : BitVec 64 := if b then 1 else 0

private theorem cmpValue (f : Rflags) (c : CmpCond) (narrow : Bool) (a b : UInt64) :
    let x := a.toBitVec.setWidth 32
    let y := b.toBitVec.setWidth 32
    let p := a.toBitVec
    let q := b.toBitVec
    let flags := if narrow then
        f.arith (x-y) (borrowSub x y false) (overflowSub x y (x-y)) (auxSub x y false)
      else f.arith (p-q) (borrowSub p q false) (overflowSub p q (p-q)) (auxSub p q false)
    bit (flags.cond (condition c).code) = (evalCmp c narrow a b).toBitVec := by
  cases narrow <;> cases c <;>
    simp only [condition,X64Cond.code,Bool.false_eq_true,↓reduceIte,rflags_cond_e_sub,
      rflags_cond_ne_sub,rflags_cond_b_sub,rflags_cond_ae_sub,rflags_cond_be_sub,rflags_cond_a_sub,
      rflags_cond_l_sub (by decide : 0 < 64), rflags_cond_ge_sub (by decide : 0 < 64),
      rflags_cond_le_sub (by decide : 0 < 64), rflags_cond_g_sub (by decide : 0 < 64),
      rflags_cond_l_sub (by decide : 0 < 32), rflags_cond_ge_sub (by decide : 0 < 32),
      rflags_cond_le_sub (by decide : 0 < 32), rflags_cond_g_sub (by decide : 0 < 32),
      bit,evalCmp,apply_ite UInt64.toBitVec] <;> rfl

variable {s : State}

theorem compareRegs (tf : s.cpu.rflags.tf = false) (cc : CmpCond) (w : Bool) (a b : Reg)
    (h : BytesAt prof.feat s s.cpu.rip (cmpBytes w a b)) :
    One s fun t => StateAt s t (s.cpu.rip.add (cmpBytes w a b).length) s.cpu.gpr ∧
      bit (t.cpu.rflags.cond (condition cc).code) = (evalCmp cc w (file s a) (file s b)).toBitVec := by
  have v := cmpValue {s.cpu.rflags with rf := false} cc w (file s a) (file s b)
  cases w
  · refine decodeStep tf h (fun f => decode_alu64rr _ f .cmp a b) ?_
    simp only [X64AluOp.toMn]
    trjitt_x86_req
    refine ⟨_,rfl,⟨rfl,rfl,rfl,by simp [tf,Rflags.arith],rfl,rfl,rfl,rfl⟩,?_⟩
    simp only [setWidth_64_self,bitvec_sub_zero_bool]
    exact v
  · refine decodeStep tf h (fun f => decode_alu32rr _ f .cmp a b) ?_
    simp only [X64AluOp.toMn]
    trjitt_x86_req
    refine ⟨_,rfl,⟨rfl,rfl,rfl,by simp [tf,Rflags.arith],rfl,rfl,rfl,rfl⟩,?_⟩
    simp only [bitvec_sub_zero_bool]
    exact v

theorem setAL (tf : s.cpu.rflags.tf = false) (cc : X64Cond)
    (h : BytesAt prof.feat s s.cpu.rip (setcc8r cc rax)) :
    One s fun t => ∃ lo, StateAt s t (s.cpu.rip.add (setcc8r cc rax).length)
      (s.cpu.gpr.set rax lo) ∧ (lo.setWidth 8).setWidth 64 = bit (s.cpu.rflags.cond cc.code) := by
  refine decodeStep tf h (fun f => decode_setcc8r _ f cc rax) ?_
  dsimp only [exec,Sem.setcc]
  trjitt_x86_req
  have eq : {s.cpu.rflags with rf := false}.cond cc.code = s.cpu.rflags.cond cc.code := by
    cases cc <;> rfl
  refine ⟨_,rfl,_,⟨rfl,rfl,rfl,tf,rfl,rfl,rfl,rfl⟩,?_⟩
  rw [eq]
  cases s.cpu.rflags.cond cc.code <;> simp [bit,BitVec.setWidth_and,BitVec.setWidth_or]

theorem extendAL (tf : s.cpu.rflags.tf = false) (d : Reg)
    (h : BytesAt prof.feat s s.cpu.rip (movzx8_64Rex d rax)) :
    Update s (movzx8_64Rex d rax) d (((s.cpu.gpr.get rax).setWidth 8).setWidth 64) := by
  refine decodeStep tf h (fun f => decode_movzx8_64Rex _ f d rax) ?_
  dsimp only [exec,Sem.movzx]
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simp [setWidth_64_self]

def cmpSeq (c : CmpCond) (w : Bool) (d a b : Reg) :=
  cmpBytes w a b ++ (setcc8r (condition c) rax ++ movzx8_64Rex d rax)

theorem cmpRun (o : Oracle) (k : Nat) (tf : s.cpu.rflags.tf = false)
    (c : CmpCond) (w : Bool) (d a b : Reg)
    (h : BytesAt prof.feat s s.cpu.rip (cmpSeq c w d a b)) :
    ∃ t lo, Reach o (s,k) t ∧ StateAt s t.1 (s.cpu.rip.add (cmpSeq c w d a b).length)
      ((s.cpu.gpr.set rax lo).set d (evalCmp c w (file s a) (file s b)).toBitVec) := by
  unfold cmpSeq at *
  obtain ⟨p,rp,hp,hc⟩ := one (compareRegs tf c w a b h.append_left) o k
  have rest := hp.bytesAt h.append_right
  rw [← hp.rip_eq] at rest
  obtain ⟨q,rq,lo,hq,hl⟩ := one (setAL hp.tf_false _ rest.append_left) o p.2
  have last := hq.bytesAt rest.append_right
  rw [← hq.rip_eq] at last
  obtain ⟨t,rt,ht⟩ := one (extendAL hq.tf_false d last) o q.2
  rw [hq.rip_eq,hp.rip_eq,addr_add_add,addr_add_add,hq.gprs_eq,hp.gprs_eq,
    gprs_get_set_self,hl,hc] at ht
  simp only [List.length_append]
  exact ⟨t,lo,trans rp (trans rq rt),hp.trans (hq.trans ht)⟩

#trjitt_verify_axioms cmpRun
end Sinter.Cert.Cfg.X
