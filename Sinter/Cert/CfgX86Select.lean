/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgX86

/-! Scalar TEST / optional MOV / CMOV. TEST has to happen before a dying
condition can be reused. The destination may also be either input. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Sinter.Cert.Cfg.X
open ZellicX86 ZellicX86.Decode Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

def cmov (nz : Bool) (d r : Reg) : List Byte :=
  [rexByte true (d.val ≥ 8) false (r.val ≥ 8),0x0f,if nz then 0x45 else 0x44,modrmByte 3 d.val r.val]

theorem decodeCmov (feat : Features) (fetch : Nat → Option Byte) (nz : Bool) (d r : Reg)
    (hf : FetchMatches fetch (cmov nz d r)) :
    Decode.decode feat fetch = .ok ⟨.cmovcc (ccOf nz).code,64,
      [.reg ⟨64,d.val,false⟩,.reg ⟨64,r.val,false⟩],4,none,false,none,false,0⟩ := by
  have hb0 := hf 0 (by simp [cmov])
  have hb1 := hf 1 (by simp [cmov])
  have hb2 := hf 2 (by simp [cmov])
  have hb3 := hf 3 (by simp [cmov])
  simp only [cmov,List.getElem_cons_zero,List.getElem_cons_succ] at hb0 hb1 hb2 hb3
  have hp := prefixes_rex_opc fetch _ _ hb0 hb1 (rexByte_bounds _ _ _ _) (by decide)
  cases nz <;> simp only [ccOf,X64Cond.code,Bool.false_eq_true,↓reduceIte] at hb2 ⊢ <;>
    trjitt_x86_decode

theorem set_get (g : Gprs) (d : Reg) : g.set d (g.get d) = g := by
  apply gprs_ext
  intro r
  by_cases eq : d = r
  · subst d; exact gprs_get_set_self ..
  · exact gprs_get_set_ne _ eq _

variable {s : State}

theorem cmovStep (tf : s.cpu.rflags.tf = false) (nz : Bool) (d r : Reg)
    (h : BytesAt prof.feat s s.cpu.rip (cmov nz d r)) :
    Update s (cmov nz d r) d
      (if s.cpu.rflags.zf = nz then s.cpu.gpr.get d else s.cpu.gpr.get r) := by
  refine decodeStep tf h (fun f => decodeCmov _ f nz d r) ?_
  cases nz <;> cases eq : s.cpu.rflags.zf <;>
    dsimp only [exec,Sem.cmovcc,ccOf,X64Cond.code] <;> trjitt_x86_req
  all_goals
    simp only [Rflags.cond,eq,Bool.not_false,Bool.not_true,Bool.true_eq_false,
      Bool.false_eq_true,↓reduceIte]
    trjitt_x86_req
    refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
    simp [set_get,setWidth_64_self]

def copyUnlessSame (d r : Reg) := if d = r then [] else mov64rr d r

theorem copyFlags (tf : s.cpu.rflags.tf = false) (d r : Reg)
    (h : BytesAt prof.feat s s.cpu.rip (copyUnlessSame d r)) (o : Oracle) (k : Nat) :
    ∃ t, Reach o (s,k) t ∧ StateAt s t.1 (s.cpu.rip.add (copyUnlessSame d r).length)
      (s.cpu.gpr.set d (s.cpu.gpr.get r)) ∧ t.1.cpu.rflags.zf = s.cpu.rflags.zf := by
  unfold copyUnlessSame at *
  split at h
  · rename_i eq
    subst d
    rw [ite_eq_left rfl,List.length_nil,addr_add_zero,set_get]
    exact ⟨(s,k),⟨0,rfl⟩,⟨rfl,rfl,rfl,tf,rfl,rfl,rfl,rfl⟩,rfl⟩
  · rename_i ne
    rw [ite_eq_right ne]
    refine one (P := fun t => StateAt s t (s.cpu.rip.add (mov64rr d r).length)
      (s.cpu.gpr.set d (s.cpu.gpr.get r)) ∧ t.cpu.rflags.zf = s.cpu.rflags.zf) ?_ o k
    refine decodeStep tf h (fun f => decode_mov64rr _ f d r) ?_
    trjitt_x86_req
    refine ⟨_,rfl,⟨rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩,rfl⟩
    simp [setWidth_64_self]

def selectSeq (d c y n : Reg) :=
  test64rr c c ++ (if d = y then cmov false d n else copyUnlessSame d n ++ cmov true d y)

theorem selectRun (o : Oracle) (k : Nat) (tf : s.cpu.rflags.tf = false) (d c y n : Reg)
    (h : BytesAt prof.feat s s.cpu.rip (selectSeq d c y n)) :
    ∃ t, Reach o (s,k) t ∧ StateAt s t.1 (s.cpu.rip.add (selectSeq d c y n).length)
      (s.cpu.gpr.set d (if file s c != 0 then s.cpu.gpr.get y else s.cpu.gpr.get n)) := by
  unfold selectSeq at *
  obtain ⟨p,rp,hp,flag⟩ := one (testReg tf c h.append_left) o k
  have rest := hp.bytesAt h.append_right
  rw [show (test64rr c c).length = 3 from rfl,← hp.rip_eq] at rest
  rw [List.length_append,show (test64rr c c).length = 3 from rfl,← addr_add_add,← hp.rip_eq]
  change p.1.cpu.rflags.zf = (file s c == 0) at flag
  by_cases same : d = y
  · subst y
    rw [ite_eq_left rfl] at rest ⊢
    obtain ⟨t,rt,ht⟩ := one (cmovStep hp.tf_false false d n rest) o p.2
    rw [hp.gprs_eq,flag] at ht
    refine ⟨t,trans rp rt,hp.trans ?_⟩
    simpa [bne] using ht
  · rw [ite_eq_right same] at rest ⊢
    obtain ⟨q,rq,hq,fq⟩ := copyFlags hp.tf_false d n rest.append_left o p.2
    have last := hq.bytesAt rest.append_right
    rw [← hq.rip_eq] at last
    obtain ⟨t,rt,ht⟩ := one (cmovStep hq.tf_false true d y last) o q.2
    rw [fq,flag,hq.gprs_eq,hp.gprs_eq,gprs_get_set_self,gprs_get_set_ne _ same,
      gprs_set_set_self] at ht
    rw [List.length_append,← addr_add_add,← hq.rip_eq]
    refine ⟨t,trans rp (trans rq rt),hp.trans (hq.trans ?_)⟩
    by_cases z : file s c = 0 <;> simpa [z] using ht

end Sinter.Cert.Cfg.X
