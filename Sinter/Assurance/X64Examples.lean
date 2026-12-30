/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CfgX86
import Sinter.Cert.EmitCorrect

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Sinter.Assurance
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional Sinter.Cert.Cfg
open Sinter.Cert.Cfg.X ZellicX86 Trjitt.Tactics.ZellicX86Sim
open Trjitt.Emit.X64Encoder Trjitt.Emit.X64Step

namespace Example

def spin := SinterFunc.ofSlots "spin" 0 .i64 #[.tok] #[⟨0,2,0,0,0⟩]
  #[.observePt 0 0, .br 0 0 0 0] #[]

def answer := SinterFunc.ofSlots "answer" 0 .i64 #[.tok,.i64] #[⟨0,2,0,0,0⟩]
  #[.const64 .i64 1 42, .ret .i64 1 0] #[]

def wrongEntry : SinterModule := {funcs := #[spin,answer],entryFunc := 1}

def start := SinterFunc.ofSlots "start" 1 .i64 #[.i64,.tok] #[⟨0,1,0,1,1⟩]
  #[.tailCall 1 0 1 1] #[0]

def triple := SinterFunc.ofSlots "triple" 1 .i64
  #[.i64,.tok,.tok,.i64,.i64,.tok,.i64,.tok]
  #[⟨0,1,0,1,1⟩,⟨1,5,0,0,2⟩,⟨5,6,0,0,7⟩]
  #[.brCond 0 1 0 0 2 0 0 1,
    .aluImm .add64 3 0 0xffffffff, .call .i64 4 5 1 1 1 2, .aluImm .add64 6 4 3,
    .ret .i64 6 5, .ret .i64 0 7] #[0,3]

def recursive : SinterModule := {funcs := #[start,triple],entryFunc := 0}

theorem wrongEntry_ok : checkModuleWf wrongEntry = true ∧
    (X64.emitModuleX64 wrongEntry).isSome = true := by decide +kernel

theorem wrongEntry_eval : evalModule 2 wrongEntry [] #[] = some (.returned 42 #[] []) := by rfl

/-- An executable short backedge at offset zero, for arbitrary input registers. -/
theorem spin_forever {code : ByteArray} (loop : loaded code 0x20000 (jmp (.inl (-2))) = true)
    (o : Oracle) (args : List UInt64) (n : Nat) :
    ∃ s k, runX64Steps prof o n (x64CallEntry code args) 0 = some (s,k) ∧ Ready code s 0x20000 := by
  induction n with
  | zero => exact ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  | succ n ih =>
    obtain ⟨s,k,run,h⟩ := ih
    have back : s.cpu.rip.add (jmp (.inl (-2))).length + delta (.inl (-2)) = 0x20000 := by
      rw [h.rip]; decide +kernel
    obtain ⟨t,j,step,post⟩ := branch h.tf _ (h.bytes loop) (by rw [back]; rfl) o k
    rw [back] at post
    exact ⟨t,j,by rw [runX64Steps_add,run]; exact step,h.next post rfl rfl⟩

/-- #tooth The certified bytes have an infinite orbit at the public machine entry.
The source entry takes two steps, with no stack growth or arena access. -/
theorem no_return {code : ByteArray} {wit : X64.X64ModWitness}
    (emit : X64.emitModuleX64 wrongEntry = some (code,wit)) (o : Oracle) (n : Nat)
    {s : State} {k : Nat} (run : runX64Steps prof o n (x64CallEntry code []) 0 = some (s,k)) :
    s.cpu.rip ≠ 0x100 := by
  have loop : (X64.emitModuleX64 wrongEntry).any
      (fun p => loaded p.1 0x20000 (jmp (.inl (-2)))) = true := by decide +kernel
  rw [emit] at loop
  obtain ⟨t,j,ht,h⟩ := spin_forever (code := code) loop o [] n
  rw [run] at ht
  cases ht
  rw [h.rip]
  decide

/-- Even the RIP-only consequence of a universal simulation fails.
    The actual declared entry is a two-slot scalar leaf. -/
theorem universal_counterexample (o : Oracle) :
    ∃ code w, checkModuleWf wrongEntry = true ∧
      X64.emitModuleX64 wrongEntry = some (code,w) ∧
      checkNativeModuleX64 wrongEntry code w = true ∧
      evalModule 2 wrongEntry [] #[] = some (.returned 42 #[] []) ∧
      ¬ ∃ n s k, runX64Steps prof o n (x64CallEntry code []) 0 = some (s,k) ∧
        s.cpu.rip = 0x100 := by
  obtain ⟨⟨code,w⟩,emit⟩ := Option.isSome_iff_exists.mp wrongEntry_ok.2
  refine ⟨code,w,wrongEntry_ok.1,emit,X64.emitModuleX64_sound emit,wrongEntry_eval,?_⟩
  rintro ⟨n,s,k,h,pc⟩
  exact no_return emit o n h pc

def sixth := SinterFunc.ofSlots "sixth" 6 .i64
  #[.i64,.i64,.i64,.i64,.i64,.i64,.tok,.tok,.tok,.i64]
  #[⟨0,1,0,6,6⟩,⟨1,3,0,0,7⟩,⟨3,5,0,0,8⟩]
  #[.brCond 5 1 0 0 2 0 0 6, .observePt 0 7, .br 1 0 0 7, .const64 .i64 9 42, .ret .i64 9 8] #[0,1,2,3,4,5]
def sixM : SinterModule := {funcs := #[sixth,answer],entryFunc := 0}

/-- #tooth Redirect the first incoming stack argument to the second slot. -/
theorem stack_mutation :
    (X64.emitModuleX64 sixM).any (fun (c,w) =>
      checkNativeModuleX64 sixM c w &&
      (c.data.toList.drop 12).take 5 == [0x48,0x8b,0x74,0x24,8] &&
      !checkNativeModuleX64 sixM (c.set! 16 16) w) = true := by decide +kernel

end Example
end Sinter.Assurance
