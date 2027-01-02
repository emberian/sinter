-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Backend.X64

/-! Exercise both compiled scheduling paths and the save lists emitted for
    one call. A missing row and an explicitly empty row differ. -/
set_option autoImplicit false
namespace Sinter.Tests.X64CallPreparation
open Sinter.Ir Sinter.Backend Sinter.Backend.X64

private def mixed : AllocPlan :=
  { numPhysUsed := 10, numSimdUsed := 12, numSpills := 1, numSpill128 := 1
    locs := #[.physGpr 9,.physSimd 11,.physGpr 4,.physSimd 0,.spill 0,.spill128 0,
      .erased,.physGpr 8,.physGpr 2], liveAtObs := [] }

private def rows : TreeScan.RegRows := #[#[1,7,3,0,5,4,6,8,2,0,1],#[]]

-- Preserve bank order and the odd GPR alignment pad, ignoring repeated
-- live values, spilled registers and a callee-saved register.
#guard callerSaveLists rows mixed 0 == ([rsi,r10,r11,rcx], [0,11])
#guard callerSaveLists rows mixed 1 == ([],[])
#guard callerSaveLists rows mixed 2 == ([rsi,rdi,r8,r9,r10,r11], [0,11])

-- High unvalidated colors must never wrap to a volatile register.
#guard callerSaveLists #[#[0,1,2,3,65535]]
  {mixed with locs := #[.physGpr 36,.physSimd 32,.physGpr 255,.physSimd 255]} 0 == ([],[])

private def cycle (n : Nat) : Bool :=
  let xs := (List.range n).map Nat.toUInt16
  let ys := xs.drop 1 ++ xs.take 1
  let p := {mixed with locs := (xs.map fun x => RegLoc.physGpr x.toUInt8).toArray}
  let moves := scheduleParallelMoves p p xs ys false
  moves.length == n+1 && decide (moves = scheduleParallelMovesSpec p p xs ys false) &&
    decide (moves = MoveQueue.schedule p p xs ys false)

#guard [5,6,7,8,9].all cycle

-- Dropping empty wrappers preserves the complete writer, including
-- relocations, even when the destination buffer is already populated.
example (body : Encoding) : Encoding.nil ++ body ++ Encoding.nil = body := by
  cases body
  simp [HAppend.hAppend, Append.append, Encoding.append, Encoding.nil]

example (before body : Encoding) :
    before ++ ([] : List PReg).encode encPush ++ body ++ ([] : List PReg).encode encPop =
    before ++ body := by rfl

-- A resolved call depends on its own PC after all preceding saves.
-- Test both sides of the split independently, with and without the
-- delayed prologue. Use the unfused body emitter as a byte oracle.
private def checkCall (delayed : Bool) (cut : CallCuts) : Bool := Id.run do
  let fn := sampleCallAndMovFunc
  let p := linearScanAlloc fn 10
  let live := callLiveTable fn
  let sl := SinterSlot.call .i64 5 6 0 2 1 2
  let info : BranchInfo :=
    {delayed := if delayed then some 5 else none, cuts := (Array.replicate 6 {}).push cut}
  let pro := encPush rbp
  let (pushes,pops) := callCuts info 6
  let before := (if delayed then pro else Encoding.nil) ++ pushes.encode encPush
  let some raw := heapBodySlotWith? live fn p #[321] (17 + before.length) sl | return false
  let some got := bodyWithFrame true none live fn p #[321] info pro 17 sl | return false
  return got.view == (before ++ raw ++ pops.encode encPop).view

#guard [false,true].all fun delayed =>
  ([{},{save := [4]},{reload := [8]},{save := [5,7],reload := [8,9]}] : List CallCuts).all
    (checkCall delayed)
end Sinter.Tests.X64CallPreparation
