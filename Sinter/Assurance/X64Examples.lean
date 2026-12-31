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

/-- Reduce the byte image and selected entry together. The inductive
    segment proofs start at the first procedure of these two images. -/
theorem emittedAtZero (m : SinterModule) (image : ByteArray)
    (h : (X64.emitModuleX64 m).any (fun (c,w) =>
      decide (c.data.toList = image.data.toList) && w.funcs[m.entryFunc.toNat]!.entryOff == 0) = true) :
    ∃ w, X64.emitModuleX64 m = some (image,w) ∧ w.funcs[m.entryFunc.toNat]!.entryOff = 0 := by
  cases e : X64.emitModuleX64 m with
  | none => simp [e] at h
  | some pair =>
    obtain ⟨⟨⟨bytes⟩⟩,w⟩ := pair
    simp only [e,Option.any_some,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    have eq : bytes = image.data.toList := h.1
    exact ⟨w,by rw [eq],h.2⟩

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

def sixth := SinterFunc.ofSlots "sixth" 6 .i64
  #[.i64,.i64,.i64,.i64,.i64,.i64,.tok,.tok,.tok,.i64]
  #[⟨0,1,0,6,6⟩,⟨1,3,0,0,7⟩,⟨3,5,0,0,8⟩]
  #[.brCond 5 1 0 0 2 0 0 6, .observePt 0 7, .br 1 0 0 7, .const64 .i64 9 42, .ret .i64 9 8] #[0,1,2,3,4,5]
def sixM : SinterModule := {funcs := #[sixth,answer],entryFunc := 0}

/-- A nonzero entry and three distinct words past the SysV register
    arguments. The last input also crosses the AAPCS64 register boundary. -/
def eightM : SinterModule :=
  { funcs := #[spin, SinterFunc.ofSlots "sum678" 8 .i64
      #[.i64,.i64,.i64,.i64,.i64,.i64,.i64,.i64,.tok,.i64,.i64]
      #[⟨0,3,0,8,8⟩]
      #[.alu .add64 9 5 6,.alu .add64 10 9 7,.ret .i64 10 8] #[0,1,2,3,4,5,6,7]],
    entryFunc := 1 }

def eightArgs : List UInt64 := [1,2,3,4,5,6,12,24]

/-- The last stack argument supplies the index into view one. The load
    crosses a page boundary, so mapping only the base page cannot work. -/
def readSecond (arity : UInt8) : SinterModule :=
  let tok := arity.toUInt16
  let dst := tok + 1
  let args := (List.range arity.toNat).map Nat.toUInt16
  { funcs := #[spin, SinterFunc.ofSlots "second" arity .i64
      (Array.replicate arity.toNat .i64 ++ #[.tok,.i64])
      #[⟨0,2,0,arity,tok⟩]
      #[.sliceLoad .w64 true dst 1 (tok-1) tok 0,.ret .i64 dst tok] args.toArray],
    entryFunc := 1 }

def secondView : ArenaView :=
  ⟨0x8ff5,15,16,⟨(List.replicate 8 (0 : UInt8) ++ [1,2,3,4,5,6,7,8] ++ List.replicate 16 0).toArray⟩⟩

/-- #tooth Redirect the first incoming stack argument to the second slot. -/
theorem stack_mutation :
    (X64.emitModuleX64 sixM).any (fun (c,w) =>
      checkNativeModuleX64 sixM c w &&
      (c.data.toList.drop 12).take 5 == [0x48,0x8b,0x74,0x24,8] &&
      !checkNativeModuleX64 sixM (c.set! 16 16) w) = true := by decide +kernel

end Example
end Sinter.Assurance
