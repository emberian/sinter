-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Backend.DeclCache
import Sinter.Cert.CheckNative

/-! A sparse alternative allocation can reach a large displacement even
    for an identity function. Replay must reject the exact bytes produced
    by the unchecked low-level encoders at the first wrapped slot. -/
set_option autoImplicit false
namespace Sinter.Arm64FrameBounds
open Sinter.Ir Sinter.Backend Sinter.Cert

private def word (s : UInt16) : AllocPlan :=
  { numPhysUsed := 0, numSpills := s + 1, locs := #[.spill s,.erased], liveAtObs := [] }

private def vector (s : UInt16) (words : UInt16 := 0) : AllocPlan :=
  { numPhysUsed := 0, numSpills := words, numSpill128 := s + 1,
    locs := #[.spill128 s,.erased], liveAtObs := [] }

private def boundary (ty : ValTy) (p : AllocPlan) (fits : Bool) : Bool := Id.run do
  let fn := SinterFunc.ofSlots "identity" 1 ty #[ty,.tok]
    #[⟨0,1,0,1,1⟩] #[.ret ty 0 1] #[0]
  let m : SinterModule := {funcs := #[fn], entryFunc := 0}
  if !checkModuleWf m || !checkAllocNonAliasing fn p 16 16 then return false
  let some d := decodeNative fn | return false
  let pro := Arm64.emitPrologue fn p
  let offsets := #[pro.length]
  let some ret := Arm64.emitTermSlot? fn p #[0] offsets pro.length (.ret ty 0 1)
    | return false
  let buf := (pro ++ ret).write (CodeBuf.empty 0)
  let fw : Arm64.Arm64FuncWitness := ⟨p,0,offsets⟩
  let image : NativeImage Arm64.Arm64FuncWitness := ⟨buf,#[fw],#[0],#[offsets]⟩
  let some cached := image.template | return false
  return (Arm64.plannedTemplate false m fn d p).isSome == fits &&
    (Arm64.plannedTemplate true m fn d p).isSome == fits &&
    (Arm64.prepareSpliced (.inl m) #[] {} image).isSome == fits &&
    (DeclCache.linkPlannedArm64 m {} #[cached] false).isSome == fits &&
    checkNativeModuleArm64 m buf.bytes ⟨#[fw],#[]⟩ == fits

#guard boundary .i64 (word 4087) true
#guard boundary .i64 (word 4088) false
#guard boundary .i64 (word 4089) false
-- Unused padding can exceed the displacement range. A slot assigned
-- outside the declared frame must still fail the entry check.
#guard boundary .i64 {word 0 with numSpills := 4089} true
#guard !Arm64.frameEncodable {word 0 with numSpills := 0}

-- A word load of the low half reaches its limit before a Q-register access.
#guard boundary .f64 (vector 2043) true
#guard boundary .f64 (vector 2044) false
#guard boundary .f64 (vector 2045) false
#guard boundary .f64 (vector 4091) false
#guard boundary .f64 (vector 4092) false
#guard boundary .f64 (vector 4093) false
-- An odd word count rounds the vector base up by another word.
#guard boundary .f64 (vector 0 4086) true
#guard boundary .f64 (vector 0 4087) false
#guard boundary .f64 (vector 0 4088) false
end Sinter.Arm64FrameBounds
