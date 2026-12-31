/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Load

/-! Process-level stack and control instructions in the public profile.
Every edge accounts for the oracle cursor and the actual changed bytes. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 900000

namespace Sinter.Assurance.Native.X
open ZellicX86 Sinter.Cert Sinter.Cert.Cfg.X Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step
variable {s t : State} {o : Oracle} {vs : Arenas} {top : Addr}

theorem save (quiet : IsaSimulation.X86.Quiet profile o) (cursor : Nat)
    (r : Reg) (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (priv : Private s.proc.mm.mem) (room : 8 ≤ s.cpu.gpr.rsp.toNat) (below : s.cpu.gpr.rsp ≤ top)
    (perm : Accessible s (s.cpu.gpr.rsp - 8) .write)
    (bs : BytesAt profile.feat s s.cpu.rip (Trjitt.Emit.X64Encoder.push64 r)) :
    ∃ t j, Path (x86 o) vs top (s,cursor) (t,j) ∧
      X64Stack.Pushed s t (s.cpu.rip.add (Trjitt.Emit.X64Encoder.push64 r).length)
        (s.cpu.gpr.get r) := by
  suffices h : ∃ t j, (x86 o).step (s,cursor) (t,j) ∧
      X64Stack.Pushed s t (s.cpu.rip.add (Trjitt.Emit.X64Encoder.push64 r).length)
        (s.cpu.gpr.get r) by
    obtain ⟨t,j,next,post⟩ := h
    exact ⟨t,j,.one trivial next (pushed priv post room below) trivial,post⟩
  refine process quiet cursor tf bs (fun f => decode_push64 _ f r) ?_
  dsimp only [exec,Sem.push,ZellicX86.push64,Prog.write]
  trjitt_x86_req
  rw [show (64 / 8 : Nat) = 8 from rfl,access_ok _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,tf,ac,rfl,rfl,?_⟩
  simp [State.withMem]
  rfl

private theorem pure_path {pc : Addr} {g : Gprs} {k j : Nat}
    (step : (x86 o).step (s,k) (t,j)) (post : StateAt s t pc g) :
    Path (x86 o) vs top (s,k) (t,j) := by
  have eq : XRead t = XRead s := by unfold XRead; rw [post.proc_eq]
  exact .one trivial step (.pure eq) trivial

theorem restore (quiet : IsaSimulation.X86.Quiet profile o) (cursor : Nat)
    (r : Reg) (tf : s.cpu.rflags.tf = false) (ac : s.cpu.rflags.ac = false)
    (perm : Accessible s s.cpu.gpr.rsp .read)
    (bs : BytesAt profile.feat s s.cpu.rip (Trjitt.Emit.X64Encoder.pop64 r)) :
    ∃ t j, Path (x86 o) vs top (s,cursor) (t,j) ∧
      StateAt s t (s.cpu.rip.add (Trjitt.Emit.X64Encoder.pop64 r).length)
        ((s.cpu.gpr.set rsp (s.cpu.gpr.rsp + 8)).set r (word s.proc.mm.mem s.cpu.gpr.rsp)) := by
  suffices h : ∃ t j, (x86 o).step (s,cursor) (t,j) ∧
      StateAt s t (s.cpu.rip.add (Trjitt.Emit.X64Encoder.pop64 r).length)
        ((s.cpu.gpr.set rsp (s.cpu.gpr.rsp + 8)).set r (word s.proc.mm.mem s.cpu.gpr.rsp)) by
    obtain ⟨t,j,next,post⟩ := h
    exact ⟨t,j,pure_path next post,post⟩
  refine process quiet cursor tf bs (fun f => decode_pop64 _ f r) ?_
  dsimp only [exec,Sem.pop,ZellicX86.pop64,Prog.read]
  trjitt_x86_req
  rw [show (64 / 8 : Nat) = 8 from rfl,access_ok _ _ _ (by exact ac) (by exact perm)]
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,tf,?_,rfl,rfl,rfl⟩
  simp [word]
  rfl

theorem test (quiet : IsaSimulation.X86.Quiet profile o) (cursor : Nat)
    (r : Reg) (tf : s.cpu.rflags.tf = false)
    (bs : BytesAt profile.feat s s.cpu.rip (test64rr r r)) :
    ∃ t j, Path (x86 o) vs top (s,cursor) (t,j) ∧
      StateAt s t (s.cpu.rip.add 3) s.cpu.gpr ∧ t.cpu.rflags.zf = (s.cpu.gpr.get r == 0) := by
  suffices h : ∃ t j, (x86 o).step (s,cursor) (t,j) ∧
      StateAt s t (s.cpu.rip.add 3) s.cpu.gpr ∧ t.cpu.rflags.zf = (s.cpu.gpr.get r == 0) by
    obtain ⟨t,j,next,post,zero⟩ := h
    exact ⟨t,j,pure_path next post,post,zero⟩
  refine process quiet cursor tf bs (fun f => decode_test64rr _ f r r) ?_
  trjitt_x86_req
  refine ⟨_,rfl,⟨rfl,rfl,rfl,tf,rfl,rfl,rfl,rfl⟩,?_⟩
  simp [Rflags.arith]

theorem jumpIf (quiet : IsaSimulation.X86.Quiet profile o) (cursor : Nat)
    (cc : X64Cond) (d : Rel) (tf : s.cpu.rflags.tf = false)
    (can : (s.cpu.rip.add (jcc cc d).length + delta d).canonical profile.feat.la57 = true)
    (bs : BytesAt profile.feat s s.cpu.rip (jcc cc d)) :
    ∃ t j, Path (x86 o) vs top (s,cursor) (t,j) ∧
      StateAt s t (if {s.cpu.rflags with rf := false}.cond cc.code then
        s.cpu.rip.add (jcc cc d).length + delta d else s.cpu.rip.add (jcc cc d).length) s.cpu.gpr := by
  suffices h : ∃ t j, (x86 o).step (s,cursor) (t,j) ∧
      StateAt s t (if {s.cpu.rflags with rf := false}.cond cc.code then
        s.cpu.rip.add (jcc cc d).length + delta d else s.cpu.rip.add (jcc cc d).length) s.cpu.gpr by
    obtain ⟨t,j,next,post⟩ := h
    exact ⟨t,j,pure_path next post,post⟩
  cases d with
  | inl v =>
    refine process quiet cursor tf bs (fun f => decode_jccRel8 _ f cc v) ?_
    have eq : BitVec.ofNat 64 (Decode.sext 8 64 v.toUInt8.toNat) = delta (.inl v) :=
      decode_sext8_64_toNat v.toBitVec
    change (s.cpu.rip.add 2 + delta (.inl v)).canonical _ = true at can
    cases flag : {s.cpu.rflags with rf := false}.cond cc.code <;>
      trjitt_x86_req <;> simp only [flag,eq,can,Bool.false_eq_true,↓reduceIte] <;>
      trjitt_x86_req <;> exact ⟨_,rfl,rfl,rfl,by first | rfl | rw [eq]; rfl,tf,rfl,rfl,rfl,rfl⟩
  | inr v =>
    refine process quiet cursor tf bs (fun f => decode_jccRel32 _ f cc v) ?_
    have eq : BitVec.ofNat 64 (Decode.sext 32 64 v.toUInt32.toNat) = delta (.inr v) :=
      decode_sext32_64_toNat v.toUInt32
    change (s.cpu.rip.add 6 + delta (.inr v)).canonical _ = true at can
    cases flag : {s.cpu.rflags with rf := false}.cond cc.code <;>
      trjitt_x86_req <;> simp only [flag,eq,can,Bool.false_eq_true,↓reduceIte] <;>
      trjitt_x86_req <;> exact ⟨_,rfl,rfl,rfl,by first | rfl | rw [eq]; rfl,tf,rfl,rfl,rfl,rfl⟩

end Sinter.Assurance.Native.X
