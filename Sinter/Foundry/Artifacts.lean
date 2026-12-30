/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Foundry.Wasm
import Sinter.Cert.EmitCorrect

/-! The ordinary emitters certify byte partitions and allocation for
the very same function used in the interpreter simulation. This result
does not assume an ISA execution theorem for SIMD. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 2400000
namespace Sinter.Foundry
open Ir Cert Backend

theorem Crc.wf : checkModuleWf (single Crc.fn) = true := by decide +kernel
theorem Tensor.wf : checkModuleWf (single Tensor.fn) = true := by decide +kernel

/-- Successful lowering of the concrete vector kernel on both targets.
Reconstruct both byte streams from the emitted allocation witnesses. -/
theorem Tensor.certified :
    (let m := single Tensor.fn
     match X64.emitModuleX64 m, Arm64.emitModuleArm64 m with
     | some (x,wx), some (a,wa) =>
       checkNativeModuleX64 m x wx && checkNativeModuleArm64 m a wa
     | _, _ => false) = true := by
  -- Reduce only emission. Use the emitter proofs for the two replays.
  have hx : (X64.emitModuleX64 (single Tensor.fn)).isSome = true := by decide +kernel
  have ha : (Arm64.emitModuleArm64 (single Tensor.fn)).isSome = true := by decide +kernel
  obtain ⟨⟨x,wx⟩,ex⟩ := Option.isSome_iff_exists.mp hx
  obtain ⟨⟨a,wa⟩,ea⟩ := Option.isSome_iff_exists.mp ha
  simp only [ex,ea,X64.emitModuleX64_sound ex,Arm64.emitModuleArm64_sound ea,Bool.and_true]

theorem Crc.arm_certified :
    (let m := single Crc.fn
     (Arm64.emitModuleArm64 m).any fun p => checkNativeModuleArm64 m p.1 p.2) = true := by
  have h : (Arm64.emitModuleArm64 (single Crc.fn)).isSome = true := by decide +kernel
  obtain ⟨⟨a,wa⟩,ea⟩ := Option.isSome_iff_exists.mp h
  simp only [ea]
  exact Arm64.emitModuleArm64_sound ea

theorem LayoutProof.native {f : SinterFunc} {sem : Input → Core.Result}
    (h : LayoutProof f sem) {x a : ByteArray}
    {wx : X64.X64ModWitness} {wa : Arm64.Arm64ModWitness}
    (ex : X64.emitModuleX64 (single f) = some (x,wx))
    (ea : Arm64.emitModuleArm64 (single f) = some (a,wa)) :
    NativePartition (layoutX64 (single f) wx) x wx.observeTable ∧
    NativePartition (layoutArm64 (single f) wa) a wa.observeTable ∧
    ∀ n args arenas, evalModule n (single f) args arenas = invoke f sem n args arenas := by
  obtain ⟨_,_,_,_,_,_,part,_⟩ :=
    checkNativeModuleArm64_sound _ _ _ (Arm64.emitModuleArm64_sound ea)
  exact ⟨checkNativeModuleX64_partition (X64.emitModuleX64_sound ex),part,h.sound⟩

open Frontend.Wasm

/-- Count lexical loops, refusing memory, tables and any calls. -/
def loops : Nat → List WasmInstr → Option Nat
  | _, [] => some 0
  | 0, _::_ => none
  | k+1, i::is => do
    let n ← loops k is
    match i with
    | .block _ b => return n + (← loops k b)
    | .loop _ b => return n + 1 + (← loops k b)
    | .ifElse _ y z => return n + (← loops k y) + (← loops k z)
    | .unreachable | .nop | .br .. | .brIf .. | .ret | .drop | .select
    | .localGet .. | .localSet .. | .localTee .. | .i32Const .. | .i64Const ..
    | .intEqz .. | .intCmp .. | .intUn .. | .intBin .. | .i32WrapI64 | .i64ExtendI32 ..
    | .fpSimdUn .. | .fpSimdBin .. | .fpSimdTern .. | .v128Const .. => return n
    | _ => none

def direct (f : SinterFunc) (count : Nat) : Bool :=
  (wasm f).any fun w =>
    validateWasmModule w && w.numImports == 0 && w.memories.isEmpty &&
    match w.funcs with
    | [g] => g.locals.length == f.numRegs.toNat && loops 256 g.body == some count
    | _ => false

theorem Crc.wasm_direct : direct Crc.fn 1 = true := by decide +kernel
theorem Tensor.wasm_direct : direct Tensor.fn 0 = true := by decide +kernel

end Sinter.Foundry
