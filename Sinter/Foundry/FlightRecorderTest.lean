-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Foundry.FlightRecorder
import Sinter.Runtime.Allocator
import Sinter.Ir.EvalFast
import Sinter.Object.Elf64Exe

set_option autoImplicit false
namespace Sinter.Foundry.FlightRecorderTest
open Sinter.Ir Sinter.Ir.Slab Sinter.Runtime Sinter.Runtime.Flight
open Sinter.Perceus Sinter.Foundry.FlightRecorder

theorem reserved :
    base = 256 ∧ Event.allocatorCount.offset = base + 160 ∧
    Event.reuseImmutable.offset + 8 ≤ rows ∧ row 11 ≤ 16384 ∧ frameSize < 4096 ∧
    allocIdx = runtimeProcessIdx + 1 := by decide +kernel

open AllocBuildM in
/-- An aliased set copies one slot. A unique push at capacity copies
one more, without a second COW miss. All three buffers coexist. Then
keep just one constructor alive across the last drain. -/
private def driver := buildProc "exercise_profile" 0 do
  let entry ← reserveBlock
  enterBlock entry
  let z ← constI64 0
  let one ← constI64 1
  let a ← callI64 ArrayLayout.alloc [one]
  let x ← callI64 ArrayLayout.push [a,one]
  let _ ← callI64 procDupIdx [x]
  let y ← callI64 ArrayLayout.set [x,z,← constI64 3]
  let q ← callI64 ArrayLayout.swap [y,z,z]
  let r ← callI64 ArrayLayout.push [q,one]
  let _ ← callI64 procDropLazyIdx [r]
  let _ ← callI64 procDropLazyIdx [x]
  let budget ← constI64 100
  let _ ← callI64 procDrainDropsIdx [budget]
  let p ← callI64 procAllocIdx [z,one]
  store64 0 p one 8
  let token ← callI64 procResetIdx [p]
  let t ← callI64 procReuseAllocIdx [token,z,one]
  let _ ← callI64 procDupIdx [t]
  let miss ← callI64 procResetIdx [t]
  let retained ← callI64 procReuseAllocIdx [miss,z,one]
  store64 0 retained one 8
  let _ ← callI64 procDropLazyIdx [t]
  let _ ← callI64 procDrainDropsIdx [budget]
  endRet retained

open AllocBuildM in
private def mixed := buildProc "exercise_buffers" 0 do
  let entry ← reserveBlock
  enterBlock entry
  let z ← constI64 0
  let one ← constI64 1
  let two ← constI64 2
  let big ← callI64 ArrayLayout.alloc [← constI64 509]
  let packed ← callI64 ByteOp.reserve.idx [← constI64 9]
  let limbs ← callI64 NumLayout.alloc [two]
  let raw ← callI64 ArrayLayout.alloc [← constI64 6]
  store64 0 raw (← constI64 (rawArrayHeader 3))
  store64 0 raw two ArrayLayout.sizeOff
  store64 0 raw two ArrayLayout.capOff
  let _ ← callI64 procDupIdx [raw]
  let clone ← callI64 ArrayLayout.prepare [raw,z]
  let pap ← callI64 procAllocIdx [← constI64 closureObjTag.toUInt64,one]
  store64 0 pap one 8
  for p in [big,packed,limbs,raw,clone,pap] do
    let _ ← callI64 procDropLazyIdx [p]
  endRet (← callI64 procDrainDropsIdx [← constI64 100])

private def execute (rt : Array SinterFunc) (fn := driver) : Option ByteArray := do
  let m : SinterModule := {funcs := rt.push fn, entryFunc := rt.size.toUInt16}
  guard (checkModuleWfFast m)
  let some (.returned _ arenas _) := evalIndexed 20000 m [] (mkFreshHeapArenas 262144) | none
  return arenas[0]!.bytes

private def exercise : Bool := Id.run do
  let some plain := execute runtimeFuncs | return false
  let some bytes := execute (flightRuntime false) | return false
  let start := base.toNat
  let stop := start + frameSize
  unless plain.extract start stop == ByteArray.mk (Array.replicate frameSize 0) do return false
  unless baReadU64LE plain 24 == baReadU64LE bytes 24 do return false
  let frame := baWriteU64LE (baWriteU64LE (bytes.extract start stop) 0 magic) 160 (baReadU64LE bytes 24)
  let .ok s := decode frame | return false
  return s.heap == ⟨16,1,120,3,152,5,4,136⟩ &&
    s.classes[9]! == ⟨0,0,120,3,120,3,3,120⟩ &&
    s.classes[0]!.liveCells == 1 && s.event .queuePeak == 2 &&
    s.event .reuseHits == 1 && s.event .reuseMisses == 1 &&
    s.event .cowInPlace == 2 && s.event .cowClones == 1 && s.event .cowWords == 1 &&
    s.event .growths == 1 && s.event .growthWords == 1 &&
    (decode (baWriteU64LE frame 160 0)).toOption.isNone && (decode (frame.extract 0 (frameSize-1))).toOption.isNone

private def mixedSizes : Bool := Id.run do
  let some bytes := execute (flightRuntime false) mixed | return false
  let frame := bytes.extract base.toNat (base.toNat + frameSize)
  let .ok s := decode (baWriteU64LE (baWriteU64LE frame 0 magic) 160 (baReadU64LE bytes 24))
    | return false
  -- 4096 bytes in a dedicated extent, 40 each for packed bytes and
  -- limbs, two 72-byte raw buffers, then a single 16-byte closure.
  return s.heap == ⟨0,0,4336,6,4336,6,6,4336⟩ && s.classes[9]!.peakBytes == 4320 &&
    s.event .cowWords == 6 && s.event .cowClones == 1 && s.event .queuePeak == 6 && s.event .pap == 1

#guard exercise
#guard mixedSizes
#guard checkModuleWfFast {funcs := flightRuntime true, entryFunc := procAllocIdx}

open Sinter.Object.Elf64Exe in
/-- A recording stub must fail ordinary launch replay and vice versa. -/
private def wrongStub : Bool := Id.run do
  let cfg := {sampleLaunch with profileHeap := true}
  let code := ByteArray.mk (Array.replicate 8 0xc3)
  let some plain := writeStandaloneElf64Exe sampleLaunch code | return false
  let some profiled := writeStandaloneElf64Exe cfg code | return false
  return checkLaunch cfg code profiled && checkLaunch sampleLaunch code plain &&
    !checkLaunch sampleLaunch code profiled && !checkLaunch cfg code plain

#guard wrongStub
end Sinter.Foundry.FlightRecorderTest
