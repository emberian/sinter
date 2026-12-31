/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.IsleTile

/-! Closed kernel checks for the selection surface and code layout. -/
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

namespace Sinter.Core.IsleTest
open Sinter.Ir Sinter.Backend Sinter.Core.Isle Sinter.Core.Native

local macro "#tooth " name:ident " : " prop:term : command =>
  `(theorem $name : $prop := by decide +kernel)

#tooth outside : (typedPtr? 4096 32 16 24).isNone = true
#tooth unaligned : (typedPtr? 4096 32 8 9).isNone = true
#tooth wrap : (typedPtr? 0xfffffffffffffff8 16 8 0).isNone = true
#tooth lastWord : (typedPtr? 4096 32 8 24).isSome = true
#tooth pairMisaligned : (pairMode 1 12).isNone = true
#tooth pairRange : (pairMode 1 512).isNone = true ∧ (pairMode 1 (-512)).isSome = true
#tooth wrongStride : Sinter.Core.Isle.compile .arm64 (.adjacent false 8 24) = none
#tooth badScale : Sinter.Core.Isle.compile .x64 (.indexed true (.imm .shl64 1 2) (.bin .add64 0 4) 24) = none
#tooth wrongMux : Sinter.Core.Isle.compile .x64 (.select (cmpExpr .eq) (.mux .i64 0 2 3)) = none
#tooth narrowCmp : Sinter.Core.Isle.compile .arm64 (.branch (.cmp .ult true 0 1)) = none
#tooth signedOverflow :
  evalAlu .sdiv32 0x80000000 0xffffffff = none ∧
  evalAlu .sdiv64 0x8000000000000000 0xffffffffffffffff = none ∧
  Sinter.Core.Isle.compile .x64 (.compute (.imm .sdiv64 0 0xffffffff)) = none ∧
  Sinter.Core.Isle.compile .arm64 (.compute (.imm .sdiv32 0 0xffffffff)) = none
#tooth highDividend : magic 0xffffffffffffffff#64 ≠ divValue false 0xffffffffffffffff#64
#tooth fullDividend : magic64 0xffffffffffffffff#64 = 0x5555555555555555#64 ∧
  magic64 0x8000000000000000#64 = 0x2aaaaaaaaaaaaaaa#64
#tooth boundaryDividend : magic 0xffffffff#64 = 1431655765#64
#tooth clobberedFlags : liftBytesX64 [0x48,0x39,0xc8,0x31,0xc0,0x72,4] = none
#tooth clobberedNZCV :
  liftBytesArm64 (bytesA [Arm64.encCmpReg true 1 3,Arm64.encCmpReg true 1 1,0x54000043]) = none
#tooth incomplete : liftBytesX64 [0x4c,0x8b,0x64,0xf3] = none
#tooth trailing : liftBytesArm64 (bytesA [Arm64.encCbz64 1 8,Arm64.encRet]) = none

/- Decoder gaps are checked against the imported semantics. The first
    instruction is TBNZ W1,#0,+8. The other two use register offsets. -/
#tooth decoderBoundary :
  decode_raw_inst 0x37000041#32 = none ∧
  decode_raw_inst 0xf8637822#32 = none ∧ decode_raw_inst 0xf8237822#32 = none ∧
  liftBytesArm64 (bytesA [0x37000041]) = none

def plan : AllocPlan := ⟨2,0,0,0,#[.physGpr 0,.physGpr 1,.erased,.erased],[]⟩
def slot (w : Bool) : SinterSlot :=
  if w then .sliceStore .w64 3 0 0 1 2 8 else .sliceLoad .w64 true 1 0 0 2 8

def heap (arm w : Bool) : Option (List UInt8) :=
  (if arm then Arm64.heapBodySlot? sampleValidFunc plan #[] 0 (slot w)
   else X64.heapBodySlot? sampleValidFunc plan #[] 0 (slot w)).map Encoding.view

def guest (arm w : Bool) : Option (List UInt8) :=
  (if arm then Arm64.emitBodySlot? sampleValidFunc plan #[] 0 (slot w)
   else X64.emitBodySlot? sampleValidFunc plan #[] 0 (slot w)).map Encoding.view

#tooth emitterMatches : ∀ w : Bool,
  heap false w = some (bytesX (sibBytes .field w)) ∧ heap true w = some (bytesA (fastA false w)) ∧
  Sinter.Core.Isle.compile .x64 (Op.field w).dag = heap false w ∧ Sinter.Core.Isle.compile .arm64 (Op.field w).dag = heap true w

#tooth guestEmitterMatches : ∀ w : Bool,
  guest false w = some (bytesX (guestX w)) ∧ guest true w = some (bytesA (guestA w))

#tooth heapSavings : ∀ w : Bool,
  (guest false w).map List.length = some 15 ∧ (heap false w).map List.length = some 5 ∧
  (guest true w).map List.length = some 24 ∧ (heap true w).map List.length = some 8 ∧
  (slowX w).length = 18 ∧ (bytesA (slowA w)).length = 20

#tooth concreteX :
  Sinter.Core.Isle.compile .x64 (Op.array false).dag = some [0x4c,0x8b,0x64,0xf3,24] ∧
  Sinter.Core.Isle.compile .x64 (Op.array true).dag = some [0x4c,0x89,0x64,0xf3,24] ∧
  Sinter.Core.Isle.compile .x64 (Op.select .ult).dag = some [0x48,0x39,0xc8,0x48,0x0f,0x42,0xda] ∧
  Sinter.Core.Isle.compile .x64 Op.tagBranch.dag = some [0xa8,1,0x75,4]

#tooth concreteA :
  Sinter.Core.Isle.compile .arm64 (Op.array false).dag = some (bytesA [0x8b030c2d,0xf9400da2]) ∧
  Sinter.Core.Isle.compile .arm64 (Op.pair false).dag = some (bytesA [0xa9408c22]) ∧
  Sinter.Core.Isle.compile .arm64 (Op.pair true).dag = some (bytesA [0xa9008c22]) ∧
  Sinter.Core.Isle.compile .arm64 (Op.branch .ult).dag = some (bytesA [0xeb03003f,0x54000043])

#tooth bidirectionalX :
  (Sinter.Core.Isle.compile .x64 (Op.array false).dag).bind liftBytesX64 = some (Op.array false).dag ∧
  (Sinter.Core.Isle.compile .x64 (Op.branch .ne).dag).bind liftBytesX64 = some (Op.branch .ne).dag ∧
  (Sinter.Core.Isle.compile .x64 (Op.divide true).dag).bind liftBytesX64 = some (Op.divide true).dag

#tooth bidirectionalA :
  (Sinter.Core.Isle.compile .arm64 (Op.pair true).dag).bind liftBytesArm64 = some (Op.pair true).dag ∧
  (Sinter.Core.Isle.compile .arm64 (Op.select .eq).dag).bind liftBytesArm64 = some (Op.select .eq).dag ∧
  (Sinter.Core.Isle.compile .arm64 (Op.divide false).dag).bind liftBytesArm64 = some (Op.divide false).dag

def worker (target : Nat) : CodeBuf :=
  (Encoding.one 0xe8 ++ Encoding.fix (.func target) .rel32 ++ X64.encRet).write (CodeBuf.empty 0)
def leaf : CodeBuf := (Encoding.three 0x31 0xc0 0xc3).write (CodeBuf.empty 0)
def group : Array (CodeBuf × List Nat) := #[(worker 1,[]),(leaf,[]),(leaf,[]),(worker 2,[]),(worker 1,[])]

#tooth folded :
  (foldIdenticalProcs group).map (fun f =>
    (f.addresses,f.code.bytes.data.toList,f.saved)) =
    some (#[0,6,6,9,0],[0xe8,1,0,0,0,0xc3,0x31,0xc0,0xc3,0xe8,0xf8,0xff,0xff,0xff,0xc3],9)

#tooth unresolved : (foldIdenticalProcs #[(worker 1,[])]).isNone = true

def localLoop (i : Nat) :=
  (Encoding.one 0xe9 ++ Encoding.fix (.block i 0) .rel32).write (CodeBuf.empty 0)

#tooth normalized :
  (foldIdenticalProcs #[(localLoop 0,[0]),(localLoop 1,[0])]).map
    (fun f => (f.addresses,f.code.bytes.data.toList)) = some (#[0,0],[0xe9,0xfb,0xff,0xff,0xff])
#tooth crossOwner : (foldIdenticalProcs #[(localLoop 1,[0])]).isNone = true

def guardsX : List (List UInt8) := List.replicate 3 [0x48,0x39,0xc8]
def guardsA := List.replicate 3 (bytesA [Arm64.encCmpReg true 1 3])

#tooth sharedX : (shareTrap11 false guardsX).map (fun b => b.bytes.data.toList) =
  some [0x48,0x39,0xc8,0x72,11,0x48,0x39,0xc8,0x72,6,0x48,0x39,0xc8,0x72,1,0xc3,0x0f,0x0b]
#tooth sharedA : (shareTrap11 true guardsA).map (fun b => b.bytes.data.toList) =
  some (bytesA [0xeb03003f,0x540000c3,0xeb03003f,0x54000083,0xeb03003f,0x54000043,
    0xd65f03c0,Arm64.encBrk])
#tooth badChunk : (shareTrap11 true [[0]]).isNone = true

/- Measurement baselines are complete encodings with the same live
   outputs. The unfused x86 address uses RAX as scratch. -/
def unfusedIndex :=
  X64.encMov64rr X64.rax X64.rsi ++ X64.encShiftImm true 4 X64.rax 3 ++
  X64.encBinRr true 0x01 X64.rax X64.rbx ++ X64.encLoad64Disp X64.r12 X64.rax 24

def unfusedTag :=
  bytesA [0x9240002d,0xf10001bf] ++ (Arm64.encCset64 13 .ne).view ++ bytesA [0xb500004d]

#tooth indexSavings :
  unfusedIndex.view.length = 14 ∧ (sibBytes .array false).length = 5 ∧
  (bytesA [Arm64.encLdr64UOff 2 1 8,Arm64.encLdr64UOff 3 1 16]).length = 8 ∧
  (bytesA (fieldsA false)).length = 4

#tooth tagSizes :
  unfusedTag.length = 20 ∧ (bytesA tagA).length = 8 ∧
  (bytesA [0x37000041]).length = 4 ∧ tagX.length = 4

def inlineBoundsX :=
  (guardsX.flatMap (· ++ (X64.encJcc 3 true 2 ++ X64.encUd2).view)) ++ X64.encRet.view
def inlineBoundsA :=
  (guardsA.flatMap (· ++ bytesA [0x54000042,Arm64.encBrk])) ++ bytesA [Arm64.encRet]

#tooth padSavings :
  inlineBoundsX.length = 22 ∧ (shareTrap11 false guardsX).map CodeBuf.size = some 18 ∧
  inlineBoundsA.length = 40 ∧ (shareTrap11 true guardsA).map CodeBuf.size = some 32

def buffer (xs : List UInt8) : CodeBuf := {bytes := ⟨xs.toArray⟩}

#tooth postEmission :
  (outlineTrap11 false (buffer inlineBoundsX) guardsX).map CodeBuf.size = some 18 ∧
  (outlineTrap11 true (buffer inlineBoundsA) guardsA).map CodeBuf.size = some 32 ∧
  (outlineTrap11 false (buffer (0x90 :: inlineBoundsX)) guardsX).isNone = true ∧
  (outlineTrap11 false (buffer (Layout.inline11 false [[]])) [[]]).isNone = true

#tooth branchBoundary :
  (Layout.branch11 false 127).map Encoding.view = some [0x72,127] ∧
  (Layout.branch11 false 128).map Encoding.view = some [0x0f,0x82,128,0,0,0] ∧
  (Layout.branch11 false 2147483648).isNone = true ∧
  (Layout.branch11 true 1048572).isNone = true

def armCall := (Encoding.fix (.func 2) (.imm26 0x94000000) ++
  Encoding.word Arm64.encRet).write (CodeBuf.empty 0)
def armLeaf := (Encoding.word Arm64.encRet).write (CodeBuf.empty 0)

#tooth armAliases :
  (foldIdenticalProcs #[(armCall,[]),(armLeaf,[]),(armLeaf,[])]).map
    (fun f => (f.addresses,f.code.bytes.data.toList,f.saved)) =
      some (#[0,8,8],bytesA [0x94000002,Arm64.encRet,Arm64.encRet],4)

#tooth patchBounds :
  (foldIdenticalProcs #[({leaf with fixups := #[⟨1,.func 0,.rel32⟩]},[])]).isNone = true

#tooth patchOverlap :
  (foldIdenticalProcs #[({armCall with fixups := #[⟨0,.func 0,.rel32⟩,⟨2,.func 0,.rel32⟩]},[])]).isNone = true

def view : ArenaView := ⟨0x1000,63,64,⟨Array.replicate 80 0⟩⟩
def g : GuestSfiSlice 0 := ⟨#[view],view,rfl,by decide +kernel⟩
def ptr : TypedHeapPtr view.basePtr view.byteLen 16 := ⟨48,by decide,by decide,by decide,by decide⟩
def cap := MemCap.heap (v := view) ptr (by decide +kernel) ⟨6,rfl⟩
def st := wordEnv view 48 0

def issue (a w : Bool) (d : UInt32) :=
  cap.emitWord a w sampleValidFunc plan 1 0 2 3 d (st := st) ⟨rfl,by decide,rfl⟩
def sandbox (a w : Bool) :=
  (MemCap.guest g).emitWord a w sampleValidFunc plan 1 0 2 3 8 (st := st) rfl

#tooth header :
  ∀ w : Bool, (issue false w 0).map Encoding.view = some (bytesX (sibBytes .header w)) ∧
    (issue true w 0).map Encoding.view = some (bytesA (headerA w)) ∧
    (issue false w 0).map Encoding.length = some 4 ∧
    (Sinter.Core.Isle.compile .arm64 (Op.header w).dag).bind liftBytesArm64 = some (Op.header w).dag

#tooth collidingPin :
  (cap.emitWord false false sampleValidFunc {plan with locs := #[.physGpr 9,.physGpr 1]}
    1 0 2 3 8 (st := st) ⟨rfl,by decide,rfl⟩).isNone = true

#tooth typedOrGuest : ∀ a w : Bool,
  (issue a w 8).map Encoding.view = heap a w ∧ (issue a w 16).isNone = true ∧
  (sandbox a w).map Encoding.view = guest a w ∧ guest a w ≠ heap a w

/-- An out-of-object displacement remains a masked operation in guest
    mode. It wraps to byte zero here, inside the allocated guard. -/
theorem guestWrap : view.maskedOff 48 16 = 0 ∧
    view.maskedOff 48 16 + 8 ≤ view.bytes.size :=
  ⟨rfl,g.confined 48 16 .w64⟩

theorem umulh_unimplemented (s : ArmState) (bs : AtA s [0x9bc27c22]) :
    read_err (stepi s) ≠ .None := by
  have h : stepi s = _ := lastA (i := .DPR (.Data_processing_three_source
    {sf := 1,op54 := 0,op31 := 6,Rm := 2,o0 := 0,Ra := 31,Rn := 1,Rd := 2})) bs rfl
  rw [h]
  simp [exec_inst,DPR.exec_data_processing_three_source,state_simp_rules]

-- Production rebinding. Only the index and base survive until the SIB.
private def regs : AllocPlan :=
  ⟨5,0,0,0,#[.physGpr 0,.physGpr 4,.physGpr 2,.physGpr 3,.physGpr 1,.erased,.erased],[]⟩

private def words (viewId : UInt16) : List SinterSlot :=
  [.aluImm .shl64 2 1 3,.alu .add64 3 0 2,.sliceLoad .w64 true 4 viewId 3 5 24]

private def selected (arm : Bool) (slots : List SinterSlot) :=
  branchInfoWith {sampleValidFunc with numRegs := 7} false #[slots] (some (arm,regs))

private def emitted (arm : Bool) (slots : List SinterSlot) : Option (List UInt8) := do
  let info := selected arm slots
  let emit := if arm then Arm64.bodyWithFrame else X64.bodyWithFrame
  let body := emit true none #[] sampleValidFunc regs #[] info Encoding.nil
  return (← slots.mapM fun s => (body 0 s).map Encoding.view).flatten

#tooth scaledArithmetic :
  emitted false [.aluImm .shl64 2 1 3,.alu .add64 3 0 2,.aluImm .add64 4 3 24] =
    some [0x4c,0x8d,0x64,0xf3,24] ∧
  emitted true [.aluImm .shl64 2 1 3,.alu .sub64 3 0 2] = some (bytesA [0xcb050c24]) ∧
  emitted true [.alu .mul64 3 1 2,.alu .add64 4 3 0] = some (bytesA [0x9b0304a2]) ∧
  emitted true [.alu .mul64 3 1 2,.alu .sub64 4 0 3] = some (bytesA [0x9b0384a2])

private def masked : List SinterSlot :=
  [.aluImm .and64 2 0 255,.const64 .i64 3 0,.cmp .ne false 4 2 3]

#tooth maskedValue :
  emitted true masked = some (bytesA [0xf2401c3f] ++ (Arm64.encCset64 2 .ne).view) ∧
  emitted true [.aluImm .lshr64 2 1 3,.aluImm .and64 3 2 255] = some (bytesA [0xd34328a4]) ∧
  emitted false [.const64 .i64 2 0xffffffffffffffff,.cmp .slt false 3 0 2] =
    some ([0x48,0x83,0xfb,0xff] ++ (X64.encSetccInto 14 12).view)

#tooth maskedBranch :
  let info := selected true (masked ++ [.brCond 4 1 0 0 2 0 0 5])
  info.atReg 4 = .flags .ne (some 0) ∧
  (Arm64.bodyWithFrame true none #[] sampleValidFunc regs #[] info Encoding.nil 0
    (.cmp .ne false 4 2 3)).map Encoding.view = some (bytesA [0xf2401c3f])

#tooth refuseFusion :
  let shift := SinterSlot.aluImm .shl64 2 1 3
  let add := SinterSlot.alu .add64 3 0 2
  let keep := fun ss => match windowOp (selected false ss).xWindows shift with
    | .keep => true | _ => false
  keep [shift,add,.ret .i64 2 5] = true ∧
  keep [shift,.observePt 0 5,add] = true ∧
  cmpImm .x64 false 0x80000000 = false ∧ cmpImm .arm64 false 4096 = false

#tooth productionSib :
  emitted false (words 0) = some [0x49,0x8d,0x04,0x1b,0x4c,0x8b,0x64,0xf0,24] ∧
  (selected false (words 1)).atReg 3 = .ordinary ∧
  (selected false (words 0 ++ [.ret .i64 2 5])).atReg 3 = .ordinary

#tooth productionPairs :
  emitted true [.sliceLoad .w64 true 2 0 0 5 8,.sliceLoad .w64 true 3 0 0 5 16] =
    some (bytesA [Arm64.encAddReg true 13 16 1,Arm64.encLdp64 2 3 4 13 8]) ∧
  emitted true [.sliceStore .w64 5 0 0 2 4 8,.sliceStore .w64 6 0 0 3 5 16] =
    some (bytesA [Arm64.encAddReg true 13 16 1,Arm64.encStp64 2 3 4 13 8]) ∧
  (selected true [.sliceLoad .w64 true 2 0 0 5 8,.sliceLoad .w64 true 3 0 2 5 16]).atReg 2 =
    .ordinary

#tooth productionSelect :
  (selected false [.cmp .ult false 2 0 1,.select .i64 4 2 0 1]).atReg 2 = .flags .ult none ∧
  (selected false [.cmp .ult false 2 0 1,.select .i64 4 2 0 1,.ret .i64 2 5]).atReg 2 =
    .ordinary

#tooth productionPad :
  outlineTrap11Blocks {sampleValidFunc with blocks := Array.replicate 4 ⟨0,1,0,0,0⟩}
    #[[.brCond 0 1 0 0 2 0 0 1],[.trap 11],[.trap 12],[.trap 11]] =
    #[none,some 3,none,none]

private def observedFold (change : Bool) (policy : FoldPolicy) :
    Option (Array Nat) := do
  let row : ObserveEntry := ⟨100,0,0,0,#[(1,.constVal 7)]⟩
  let row' := {row with nativeOff := 3, liveMap := if change then #[] else row.liveMap}
  let image : NativeImage Nat :=
    ⟨⟨leaf.bytes ++ leaf.bytes,#[],#[row,row']⟩,#[0,3],#[0,3],#[#[0],#[3]]⟩
  let m : SinterModule := { funcs := #[sampleValidFunc,sampleValidFunc], entryFunc := 0 }
  let out ← image.foldIdenticalProcs m policy id (fun _ pc _ => pc)
  return #[out.buf.size] ++ out.funcs ++ out.targets ++ out.blocks.flatten ++
    out.buf.obs.map (·.nativeOff.toNat)

-- Two callers precede their callees. Keeping the second leaf public
-- must split both the leaf class and the corresponding caller class.
private def forwardFold (policy : FoldPolicy) : Option (Array Nat × List UInt8) := do
  let b : CodeBuf := ⟨(worker 2).bytes ++ (worker 3).bytes ++ leaf.bytes ++ leaf.bytes,
    #[⟨1,.func 2,.rel32⟩,⟨7,.func 3,.rel32⟩],#[]⟩
  let pcs := #[0,6,12,15]
  let image : NativeImage Nat := ⟨b,pcs,pcs,pcs.map (fun i => #[i])⟩
  let m : SinterModule := {funcs := Array.replicate 4 sampleValidFunc, entryFunc := 0}
  let out ← image.foldIdenticalProcs m policy id (fun _ pc _ => pc)
  let linked ← out.buf.resolve out.targets out.blocks
  return (out.funcs,linked.bytes.data.toList)

#guard
  forwardFold {} == some (#[0,0,6,6],[0xe8,1,0,0,0,0xc3,0x31,0xc0,0xc3]) &&
    (forwardFold {exports := [3]}).map Prod.fst == some #[0,6,12,15] &&
    Layout.refineCalls #[0,0,2,2] #[[2],[3],[0],[1]] == #[0,0,2,2] &&
    Layout.refineCalls #[0,0,2,2,4,5] #[[2],[3],[4],[5],[],[]] == #[0,1,2,3,4,5]

-- Exercise the production implementation with the runtime hash table.
#guard
  observedFold false {} = some #[3,0,0,0,0,0,0,0,0] ∧
  observedFold true {} = some #[6,0,3,0,3,0,3,0,3] ∧
  observedFold false {exports := [1]} = observedFold true {} ∧
  observedFold false {fixed := 1} = observedFold true {}

end Sinter.Core.IsleTest
