-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Backend.RegAlloc

/-! Check overlapping selection and split call saves on both target plans. -/
set_option autoImplicit false
namespace Sinter.Tests.NativeWindowScan
open Sinter.Ir Sinter.Backend Sinter.Isa.FloatSimd

private def bank : AllocPlan :=
  { numPhysUsed := 10, numSimdUsed := 1, numSpills := 1, liveAtObs := []
    locs := #[.physGpr 9,.physGpr 4,.physGpr 255,.physGpr 0,.spill 0,.physSimd 0,.erased] }

-- The intervening write and read kill two distinct colors. Preserve
-- bank order even with a high, unvalidated color and repeated uses.
private def cuts : Bool := Id.run do
  let a := SinterSlot.call .i64 6 4 0 0 0 2
  let b := SinterSlot.call .i64 6 5 0 0 0 4
  let row := #[0,1,2,3,4,5,6,0]
  let live := indexCallLive 6 [(4,row),(5,row)]
  let run := fun slots => CallCuts.plan sampleCallAndMovFunc slots bank [255,4,0,9] live
  let (c,rs) := run #[[a,.mov .i64 0 1,b]]
  let some first := c[4]? | return false
  let some second := c[5]? | return false
  return first.save == [255,0] && second.reload == first.save &&
    rs[4]? == some #[0,1,4,5,6,0] && rs[5]? == rs[4]? &&
    (run #[[a],[b]]).1.isEmpty &&
    (run #[[a,.observePt 3 4,b]]).1.isEmpty &&
    (run #[[a,b,b]]).1.isEmpty

#guard cuts

private def selected (arm : Bool) (ty : ValTy) (n : UInt8) (body : List SinterSlot) : Windows :=
  let fn := SinterFunc.ofSlots "window" n ty
    ((Array.replicate 9 ty).push .tok)
    #[⟨0,body.length.toUInt32,0,n,9⟩] body.toArray ((List.range n.toNat).map Nat.toUInt16).toArray
  let info := branchInfoWith fn false #[body] (some (arm,linearScanAlloc fn 9 12))
  if arm then info.aWindows else info.xWindows

-- Each FP add uses the same operand twice, saving a gather on SSE.
-- Both adjacent pairs are profitable. The rightmost pair must win.
private def packed (arm : Bool) : Bool := Id.run do
  let add := fun d x y => SinterSlot.fpSimd FpSimdOp.f64Add.code d x y noReg 0
  let w := selected arm .f64 6 [add 6 0 0,add 7 2 2,add 8 4 4,.ret .f64 8 9]
  let some WindowOp.keep := w[6]? | return false
  let some (WindowOp.packed p) := w[7]? | return false
  let some WindowOp.skip := w[8]? | return false
  return p.lo.dst == 7 && p.hi.dst == 8

#guard packed false && packed true

-- With different operands in each lane, SSE's extra gather makes
-- the pack tie the scalar cost. ARM still has a strict saving.
private def twoGathers (arm : Bool) : Bool :=
  let add := fun d x y => SinterSlot.fpSimd FpSimdOp.f64Add.code d x y noReg 0
  let w := selected arm .f64 4 [add 6 0 1,add 7 2 3,.ret .f64 7 9]
  match w[6]? with
  | some (WindowOp.packed _) => true
  | _ => false

#guard !twoGathers false && twoGathers true

-- The three-slot scaled form takes priority over the shorter pair.
#guard match (selected false .i64 2 [.aluImm .shl64 2 1 3,.alu .add64 3 0 2,
    .aluImm .add64 4 3 24,.ret .i64 4 9])[4]? with
  | some (WindowOp.emit (.shift .add 0 1 2 3 3 (some (4,24)))) => true
  | _ => false

#guard match (selected true .i64 3 [.alu .mul64 3 1 2,.alu .sub64 4 0 3,.ret .i64 4 9])[4]? with
  | some (WindowOp.emit (.mac .sub 0 1 2 3 4)) => true
  | _ => false
end Sinter.Tests.NativeWindowScan
