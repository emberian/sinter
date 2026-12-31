/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.IsaSimulation

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace Sinter.Assurance.Examples
open Sinter.Ir Sinter.Cert Sinter.Backend

def relay : SinterFunc :=
  SinterFunc.ofSlots "relay" 1 .i64 #[.i64,.tok] #[⟨0,1,0,1,1⟩]
    #[.tailCall 1 0 1 1] #[0]

def count : SinterModule :=
  { funcs := #[relay, SinterFunc.ofSlots "count" 1 .i64
      #[.i64,.tok,.tok,.i64,.i64,.tok,.i64,.tok]
      #[⟨0,1,0,1,1⟩,⟨1,5,0,0,2⟩,⟨5,6,0,0,7⟩]
      #[.brCond 0 1 0 0 2 0 0 1,
        .aluImm .sub64 3 0 1, .call .i64 4 5 1 1 1 2, .aluImm .add64 6 4 1, .ret .i64 6 5,
        .ret .i64 0 7] #[0,3]], entryFunc := 0 }

def readByte : SinterModule :=
  { funcs := #[relay, SinterFunc.ofSlots "read_byte" 1 .i64
      #[.i64,.tok,.tok,.i64] #[⟨0,1,0,1,1⟩,⟨1,3,0,0,2⟩]
      #[.br 1 0 0 1, .sliceLoad .w8 true 3 0 0 2 0, .ret .i64 3 2] #[0]], entryFunc := 0 }

def loop : SinterModule :=
  { funcs := #[relay, SinterFunc.ofSlots "loop" 1 .i64
      #[.i64,.tok,.i64,.tok,.tok,.i64,.tok]
      #[⟨0,1,0,1,1⟩,⟨1,3,1,1,3⟩,⟨3,5,0,0,4⟩,⟨5,6,0,0,6⟩]
      #[.br 1 0 1 1, .observePt 1 3, .brCond 2 2 0 0 3 0 0 3,
        .aluImm .sub64 5 2 1, .br 1 2 1 4, .ret .i64 2 6] #[0,2,5]], entryFunc := 0 }

def code (m : SinterModule) : ByteArray :=
  ((Arm64.emitModuleArm64 m).map Prod.fst).getD ByteArray.empty

def Emitted (m : SinterModule) : Prop :=
  ∃ w, Arm64.emitModuleArm64 m = some (code m,w) ∧ w.funcs[0]!.entryOff = 0 ∧
    (∀ f ∈ w.funcs.toList, Arm64.frameBytes f.alloc.numSpills f.alloc.numSpill128 ≤ 4080) ∧
    checkNativeModuleArm64 m (code m) w = true

private theorem certify (m : SinterModule)
    (h : ((Arm64.emitModuleArm64 m).any fun (_,w) => w.funcs[0]!.entryOff == 0 &&
      w.funcs.toList.all fun f => decide (Arm64.frameBytes f.alloc.numSpills f.alloc.numSpill128 ≤ 4080)) = true) :
    Emitted m := by
  cases e : Arm64.emitModuleArm64 m with
  | none => simp [e] at h
  | some pair =>
    obtain ⟨b,w⟩ := pair
    simp only [e,Option.any_some,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at h
    unfold Emitted code
    rw [e]
    exact ⟨w,rfl,h.1,h.2,Arm64.emitModuleArm64_sound e⟩

theorem count_emitted : Emitted count := certify _ (by decide +kernel)
theorem loop_emitted : Emitted loop := certify _ (by decide +kernel)
theorem byte_emitted : Emitted readByte := certify _ (by decide +kernel)

def arena : ArenaView := ⟨0x8000,15,16,⟨(42 :: List.replicate 31 0).toArray⟩⟩

theorem byte_source : arena.wf = true ∧ checkModuleWf readByte = true ∧
    evalModule 4 readByte [0] #[arena] = some (.returned 42 #[arena] []) :=
  ⟨rfl,rfl,rfl⟩

def compareSelf : SinterModule :=
  { funcs := #[relay, SinterFunc.ofSlots "equal" 1 .i64
      #[.i64,.tok,.tok,.i64] #[⟨0,1,0,1,1⟩,⟨1,3,0,0,2⟩]
      #[.br 1 0 0 1, .cmp .eq false 3 0 0, .ret .i64 3 2] #[0]], entryFunc := 0 }

theorem compare_emitted : Emitted compareSelf := certify _ (by decide +kernel)

theorem compare_source : checkModuleWf compareSelf = true ∧
    evalModule 4 compareSelf [9] #[] = some (.returned 1 #[] []) := ⟨rfl,rfl⟩

def readWord : SinterModule :=
  { funcs := #[relay, SinterFunc.ofSlots "read_word" 1 .i64
      #[.i64,.tok,.tok,.i64] #[⟨0,1,0,1,1⟩,⟨1,3,0,0,2⟩]
      #[.br 1 0 0 1, .sliceLoad .w64 true 3 0 0 2 0, .ret .i64 3 2] #[0]], entryFunc := 0 }

theorem word_emitted : Emitted readWord := certify _ (by decide +kernel)

end Sinter.Assurance.Examples
