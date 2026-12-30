/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgX86Memory

/-! PUSH, POP, near CALL and RET instruction effects. -/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

namespace X64Stack
variable {s t : State}

structure Pushed (s t : State) (pc v : Addr) : Prop where
  rip : t.cpu.rip = pc
  regs : t.cpu.gpr = s.cpu.gpr.set rsp (s.cpu.gpr.rsp - 8)
  tf : t.cpu.rflags.tf = false
  ac : t.cpu.rflags.ac = false
  pk : t.cpu.pkru = s.cpu.pkru
  thread : t.thread = s.thread
  mem : t.proc.mm.mem = writeBytes s.proc.mm.mem (s.cpu.gpr.rsp - 8) (toBytesLE v 8)

theorem push (r : Reg) (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (perm : Access8 s (s.cpu.gpr.rsp - 8) .write)
    (bs : BytesAt prof.feat s s.cpu.rip (Trjitt.Emit.X64Encoder.push64 r)) :
    One s fun t => Pushed s t (s.cpu.rip.add (Trjitt.Emit.X64Encoder.push64 r).length)
      (s.cpu.gpr.get r) := by
  refine decodeStep tf bs (fun f => decode_push64 _ f r) ?_
  dsimp only [exec,Sem.push,ZellicX86.push64,Prog.write]
  trjitt_x86_req
  rw [show (64 / 8 : Nat) = 8 from rfl,access _ _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,tf,ac,rfl,rfl,?_⟩
  simp [State.withMem,setWidth_64_self]
  rfl

theorem call (d : Int32) (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (sh : s.thread.shstk = none) (perm : Access8 s (s.cpu.gpr.rsp - 8) .write)
    (can : (s.cpu.rip.add 5 + delta (.inr d)).canonical prof.feat.la57 = true)
    (bs : BytesAt prof.feat s s.cpu.rip (callRel32 d)) :
    One s fun t => Pushed s t (s.cpu.rip.add 5 + delta (.inr d)) (s.cpu.rip.add 5) := by
  refine decodeStep tf bs (fun f => decode_callRel32 _ f d) ?_
  have eq : BitVec.ofNat 64 (Decode.sext 32 64 d.toUInt32.toNat) = delta (.inr d) :=
    decode_sext32_64_toNat d.toUInt32
  dsimp only [exec,Sem.call,Prog.readThread,ZellicX86.push64,Prog.write]
  trjitt_x86_req
  simp only [sh,↓reduceIte]
  trjitt_x86_req
  simp only [eq,can,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  trjitt_x86_req
  rw [show (64 / 8 : Nat) = 8 from rfl,access _ _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  exact ⟨_,rfl,by rw [eq],rfl,tf,ac,rfl,rfl,rfl⟩

theorem pop (r : Reg) (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (perm : Access8 s s.cpu.gpr.rsp .read)
    (bs : BytesAt prof.feat s s.cpu.rip (Trjitt.Emit.X64Encoder.pop64 r)) :
    One s fun t => StateAt s t (s.cpu.rip.add (Trjitt.Emit.X64Encoder.pop64 r).length)
      ((s.cpu.gpr.set rsp (s.cpu.gpr.rsp + 8)).set r (word s.proc.mm.mem s.cpu.gpr.rsp)) := by
  refine decodeStep tf bs (fun f => decode_pop64 _ f r) ?_
  dsimp only [exec,Sem.pop,ZellicX86.pop64,Prog.read]
  trjitt_x86_req
  rw [show (64 / 8 : Nat) = 8 from rfl,access _ _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simp [word,setWidth_64_self]
  rfl

theorem returnNear (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (sh : s.thread.shstk = none) (perm : Access8 s s.cpu.gpr.rsp .read)
    (can : Addr.canonical prof.feat.la57 (word s.proc.mm.mem s.cpu.gpr.rsp) = true)
    (bs : BytesAt prof.feat s s.cpu.rip ret) :
    One s fun t => StateAt s t (word s.proc.mm.mem s.cpu.gpr.rsp)
      (s.cpu.gpr.set rsp (s.cpu.gpr.rsp + 8)) := by
  refine decodeStep tf bs (fun f => decode_ret _ f) ?_
  dsimp only [exec,Sem.ret,Prog.readThread,Prog.read]
  trjitt_x86_req
  simp only [sh,↓reduceIte]
  trjitt_x86_req
  rw [show (64 / 8 : Nat) = 8 from rfl,access _ _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  change Addr.canonical prof.feat.la57 (ofBytesLE 64 (readBytes s.proc.mm.mem (s.cpu.gpr.get 4) 8)) = true at can
  simp only [can,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  trjitt_x86_req
  exact ⟨_,rfl,rfl,rfl,rfl,tf,rfl,rfl,rfl,rfl⟩

end X64Stack
end Sinter.Assurance
