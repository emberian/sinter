/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.X64Examples
import Sinter.Cert.CfgX86Memory

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

namespace Example
namespace Sixth
open ZellicX86.Decode

def image : ByteArray := ⟨#[
  73,137,243,73,137,210,76,137,207,73,137,201,72,139,116,36,8,
  72,133,246,15,132,2,0,0,0,235,254,190,42,0,0,0,72,137,240,195,
  190,42,0,0,0,72,137,240,195]⟩

def args : List UInt64 := [0,0,0,0,0,0]

private def Avoids (s : State) (o : Oracle) (k : Nat) :=
  ∀ n t j, runX64Steps prof o n s k = some (t,j) → t.cpu.rip ≠ 0x100

private def Miss (pc : Addr) := ∀ s, Ready image s pc → ∀ o k, Avoids s o k

variable {s t : State} {o : Oracle} {k j : Nat} {pc : Addr}

private theorem before (ne : s.cpu.rip ≠ 0x100) (run : runX64Steps prof o 1 s k = some (t,j))
    (tail : Avoids t o j) : Avoids s o k := by
  rintro (_|n) u l h
  · cases h; exact ne
  · rw [Nat.add_comm,runX64Steps_add,run] at h
    exact tail n u l h

private theorem loop : Miss 0x2001a := by
  intro s h o k n
  induction n generalizing s k with
  | zero =>
    intro t j run; cases run; rw [h.rip]; decide
  | succ n ih =>
    have back : s.cpu.rip.add (jmp (.inl (-2))).length + delta (.inl (-2)) = 0x2001a := by
      rw [h.rip]; decide +kernel
    obtain ⟨t,j,r,g⟩ := branch h.tf (.inl (-2)) (h.bytes (by decide +kernel)) (by rw [back]; rfl) o k
    rw [back] at g
    intro u l run
    rw [Nat.add_comm,runX64Steps_add,r] at run
    exact ih t (h.next g rfl rfl) j u l run

private theorem move (d r : Reg) (sp : d ≠ rsp) (bp : d ≠ rbp)
    (ne : pc ≠ 0x100) (bytes : loaded image pc (mov64rr d r) = true)
    (tail : Miss (pc.add (mov64rr d r).length)) : Miss pc := by
  intro s h o k
  obtain ⟨t,j,r,g⟩ := Data.run d (.mov r) h.tf rfl (h.bytes bytes) o k
  rw [h.rip] at g
  exact before (by rw [h.rip]; exact ne) r (tail t
    (h.next g (gprs_get_set_ne _ sp _) (gprs_get_set_ne _ bp _)) o j)

/-- The first incoming stack word aliases the hard-coded view pointer. -/
private theorem fromStack (h : Ready image s 0x2000c) :
    Update s (mov64rm rsi rsp 8) rsi 0x12020 := by
  have bytes := h.bytes (bs := mov64rm rsi rsp 8) (by decide +kernel)
  have perm : Access8 s 0x12000 .read := by
    intro i lt
    rw [h.mem,h.pk]
    have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have value : word s.proc.mm.mem 0x12000 = 0x12020 := by rw [h.mem]; decide +kernel
  rw [← value]
  refine decodeStep h.tf bytes (fun f => decode_mov64rm _ f rsi rsp 8) ?_
  dsimp only [exec,Sem.mov,readOp,memRef,effOffset,Prog.read]
  trjitt_x86_req
  have addr : s.cpu.gpr.get rsp + 0 * BitVec.ofNat 64 1 +
      BitVec.ofNat 64 (Decode.sext 32 64 (8 : Int32).toUInt32.toNat) = 0x12000 := by
    change s.cpu.gpr.rsp + 0 * 1#64 + 8#64 = _
    rw [h.sp]; decide +kernel
  rw [addr,show (64 / 8 : Nat) = 8 from rfl,access _ _ _ _ (by exact h.ac) (by exact perm)]
  trjitt_x86_req
  refine ⟨_,rfl,rfl,rfl,rfl,h.tf,?_,rfl,rfl,rfl⟩
  simp [setWidth_64_self,word]

private theorem dispatch : Miss 0x2000c := by
  intro s h o k
  obtain ⟨t,j,r,p⟩ := fromStack h o k
  refine before (by rw [h.rip]; decide) r ?_
  rw [h.rip] at p
  have ht : Ready image t 0x20011 := h.next p rfl rfl
  obtain ⟨u,l,r',b,z⟩ := testReg ht.tf rsi (ht.bytes (by decide +kernel)) o j
  refine before (by rw [ht.rip]; decide) r' ?_
  rw [ht.rip] at b
  have hu : Ready image u 0x20014 := ht.next b rfl rfl
  obtain ⟨v,q,r'',c⟩ := conditional hu.tf (ccOf false) (.inr 2) (hu.bytes (by decide +kernel))
    (by rw [hu.rip]; decide +kernel) o l
  refine before (by rw [hu.rip]; decide) r'' ?_
  rw [p.gprs_eq,gprs_get_set_self] at z
  have zf : u.cpu.rflags.zf = false := z
  simp [hu.rip,ccOf,X64Cond.code,Rflags.cond,zf] at c
  exact loop v (hu.next c rfl rfl) o q

private theorem entry : Miss 0x20000 := by
  apply move r11 rsi (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply move r10 rdx (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply move rdi r9 (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  apply move r9 rcx (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  exact dispatch

/-- Fixing the entry index alone does not fix the calling convention.
    An all-zero input returns 42 in the source and loops in machine code. -/
theorem counterexample (o : Oracle) :
    ∃ w, sixM.entryFunc = 0 ∧ checkModuleWf sixM = true ∧ X64.emitModuleX64 sixM = some (image,w) ∧
      checkNativeModuleX64 sixM image w = true ∧
      evalModule 3 sixM args #[] = some (.returned 42 #[] []) ∧
      ¬ ∃ n s k, runX64Steps prof o n (x64CallEntry image args) 0 = some (s,k) ∧ s.cpu.rip = 0x100 := by
  have h : (X64.emitModuleX64 sixM).any (fun p => decide (p.1.data.toList = image.data.toList)) = true :=
    by decide +kernel
  obtain ⟨⟨⟨⟨bytes⟩⟩,w⟩,ok⟩ := Option.isSome_iff_exists.mp
    (show (X64.emitModuleX64 sixM).isSome = true by decide +kernel)
  rw [ok] at h
  have eq : bytes = image.data.toList := of_decide_eq_true h
  rw [eq] at ok
  refine ⟨w,rfl,by decide +kernel,ok,X64.emitModuleX64_sound ok,by rfl,?_⟩
  rintro ⟨n,s,k,r,pc⟩
  exact entry _ ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩ o 0 n s k r pc

end Sixth
end Example
end Sinter.Assurance
