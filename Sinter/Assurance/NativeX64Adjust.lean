/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Blocks

/-! Register arithmetic and the actual stack-pointer adjustments of
a frame. Allocation exposes the pre-existing contents of its slots.
Deallocation forgets them and retains all suspended callers. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16384
namespace Sinter.Assurance.Native
open Sinter.Ir Sinter.Cert ZellicX86 Cfg.X Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

namespace X
variable {s : State} {vs : Arenas} {root : Addr} {o : Oracle}

/-- The compact signed byte and full immediate have the same effect.
The path includes the between-instruction request at the public profile. -/
theorem immediate (quiet : IsaSimulation.X86.Quiet profile o) (cursor : Nat)
    (op : X64AluOp) (ne : op ≠ .cmp) (d : Reg) (k : Int32)
    (tf : s.cpu.rflags.tf = false) (bs : BytesAt profile.feat s s.cpu.rip (alu64ri32 op d k)) :
    ∃ t j, Path (x86 o) vs root (s,cursor) (t,j) ∧
      StateAt s t (s.cpu.rip.add (alu64ri32 op d k).length)
        (s.cpu.gpr.set d (evalX64Alu op (s.cpu.gpr.get d) (k.toBitVec.signExtend 64))) := by
  suffices h : ∃ t j, (x86 o).step (s,cursor) (t,j) ∧
      StateAt s t (s.cpu.rip.add (alu64ri32 op d k).length)
        (s.cpu.gpr.set d (evalX64Alu op (s.cpu.gpr.get d) (k.toBitVec.signExtend 64))) by
    obtain ⟨t,j,next,post⟩ := h
    have eq : XRead t = XRead s := by unfold XRead; rw [post.proc_eq]
    exact ⟨t,j,.one trivial next (.pure eq) trivial,post⟩
  refine process quiet cursor tf bs (fun f => decode_alu64ri32 _ f op d k) ?_
  cases op <;> try contradiction
  all_goals
    simp only [X64AluOp.toMn,evalX64Alu]
    trjitt_x86_req
    refine ⟨_,rfl,rfl,rfl,rfl,?_,?_,rfl,rfl,rfl⟩ <;>
      simp [Rflags.arith,tf,decode_sext32_64_toNat]

end X

namespace Loader
variable {L : Layout} {s : State} {pc : Addr} {g : Gprs} {xs pad : List Addr}

theorem Block.immediate (op : X64AluOp) (ne : op ≠ .cmp) (d : Reg) (k : Int32) (dst : d ≠ rsp)
    (bs : bytes L.code pc (alu64ri32 op d k) = true) :
    Block L pc g xs (pc.add (alu64ri32 op d k).length)
      (g.set d (evalX64Alu op (g.get d) (k.toBitVec.signExtend 64))) xs := by
  intro s h o quiet cursor
  obtain ⟨t,j,p,post⟩ := X.immediate (vs := L.vs) (root := L.sp) quiet cursor op ne d k
    h.world.tf (h.world.fetch h.rip bs)
  rw [h.rip,h.regs] at post
  exact ⟨t,j,p,h.next post (gprs_get_set_ne _ dst _)⟩

theorem top_add (L : Layout) (n i : Nat) :
    top L (n+i) = top L i - BitVec.ofNat 64 (8*n) := by
  rw [Nat.add_comm n,top,top,Nat.mul_add,BitVec.ofNat_add,BitVec.sub_sub]

/-- At a nonempty stack the monitor compares the budget to the exact
cumulative depth below the incoming return word. -/
theorem limit_iff (h : Live L s pc g xs) (live : 0 < xs.length) (budget : Nat) :
    StackLimit L.sp s.cpu.gpr.rsp budget ↔ budget+8 < 8*xs.length := by
  have eq := top_nat h.world.placed live h.bound
  rw [StackLimit,h.regs,h.sp]
  omega

theorem Slots.extend {mem : ZellicX86.Memory} (h : Slots L mem xs) (n : Nat) :
    ∃ pad : List Addr, pad.length = n ∧ Slots L mem (pad ++ xs) := by
  induction n with
  | zero => exact ⟨[],rfl,h⟩
  | succ n ih =>
    obtain ⟨ys,len,slots⟩ := ih
    exact ⟨word mem (top L ((ys ++ xs).length+1)) :: ys,by simp [len],rfl,slots⟩

theorem Slots.suffix {mem : ZellicX86.Memory} (h : Slots L mem (pad ++ xs)) : Slots L mem xs := by
  induction pad with
  | nil => exact h
  | cons _ _ ih => exact ih h.2

/-- SUB RSP is a single monitored transition, including when the new
frame spans multiple words. No memory is written by the subtraction. -/
theorem Finish.allocate {out : StepOutcome} (k : Int32) (n : Nat)
    (imm : k.toBitVec.signExtend 64 = BitVec.ofNat 64 (8*n))
    (space : 8*(n+xs.length) ≤ L.reserve+8)
    (bs : bytes L.code pc (alu64ri32 .sub rsp k) = true)
    (body : ∀ pad : List Addr, pad.length = n →
      Finish L (pc.add (alu64ri32 .sub rsp k).length)
        (g.set rsp (g.rsp - BitVec.ofNat 64 (8*n))) (pad++xs) out) :
    Finish L pc g xs out := by
  intro s h o quiet cursor
  obtain ⟨t,j,p,post⟩ := X.immediate (vs := L.vs) (root := L.sp) quiet cursor .sub
    (by decide) rsp k h.world.tf (h.world.fetch h.rip bs)
  rw [h.rip,h.regs,imm] at post
  obtain ⟨ys,len,slots⟩ := h.stack.extend n
  have live : Live L t (pc.add (alu64ri32 .sub rsp k).length)
      (g.set rsp (g.rsp - BitVec.ofNat 64 (8*n))) (ys++xs) := by
    refine ⟨h.world.next post,post.rip_eq,post.gprs_eq,?_,?_,?_⟩
    · change g.rsp - _ = _
      rw [h.sp,List.length_append,len,top_add]
    · rw [List.length_append,len]; exact space
    · rw [post.proc_eq]; exact slots
  obtain ⟨u,path,exit⟩ := body ys len _ live o quiet j
  exact ⟨u,p.trans path,exit⟩

theorem Block.release (pad : List Addr) (k : Int32)
    (imm : k.toBitVec.signExtend 64 = BitVec.ofNat 64 (8*pad.length))
    (bs : bytes L.code pc (alu64ri32 .add rsp k) = true) :
    Block L pc g (pad++xs) (pc.add (alu64ri32 .add rsp k).length)
      (g.set rsp (g.rsp + BitVec.ofNat 64 (8*pad.length))) xs := by
  intro s h o quiet cursor
  obtain ⟨t,j,p,post⟩ := X.immediate (vs := L.vs) (root := L.sp) quiet cursor .add
    (by decide) rsp k h.world.tf (h.world.fetch h.rip bs)
  rw [h.rip,h.regs,imm] at post
  refine ⟨t,j,p,h.world.next post,post.rip_eq,post.gprs_eq,?_,?_,?_⟩
  · change g.rsp + _ = _
    rw [h.sp,List.length_append,top_add,BitVec.sub_add_cancel]
  · have fit := h.bound
    rw [List.length_append] at fit
    omega
  · rw [post.proc_eq]; exact h.stack.suffix

end Loader
end Sinter.Assurance.Native
