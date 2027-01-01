/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.EvalFast
import Sinter.Runtime.AllocatorProofs

set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Runtime
open Sinter.Ir Sinter.Ir.Slab

/-- The collector, arbitrary-precision helpers and process port occupy
    distinct call indices. Neither kind of magnitude is a scanned cell. -/
theorem extended_runtime_layout :
    procReturnPoolIdx + 1 = procIncinTickIdx ∧
    procIncinTickIdx + 1 = procStickyDupIdx ∧
    procStickyDupIdx + 1 = procDiscoverIdx ∧ procDiscoverIdx + 1 = procTrialIdx ∧
    procTrialIdx + 1 = procRefTickIdx ∧ procRefTickIdx + 1 = Perceus.NumLayout.len ∧
    (runtimeFuncs[procStickyDupIdx.toNat]?).map (·.name) = some "mach_dup_val" ∧
    (runtimeFuncs[procIncinTickIdx.toNat]?).map (·.name) = some "mach_incin_tick" ∧
    Perceus.ByteOp.first.toNat = Perceus.NumLayout.count ∧
    runtimeFuncs.size = Perceus.runtimeProcessIdx.toNat ∧
    (runtimeFuncs[Perceus.ByteOp.first.toNat]?).map (·.name) = some "mach_bytes_alloc" ∧
    (runtimeFuncs[Perceus.NumLayout.len.toNat]?).map (·.name) = some "nat_len" ∧
    (processRuntime[Perceus.runtimeProcessIdx.toNat]?).map (·.name) = some "mach_process" ∧
    Perceus.refObjTag ≠ Perceus.bigNatObjTag ∧
    Perceus.refObjTag ≠ Perceus.bigNegObjTag ∧
    Perceus.bigNatObjTag ≠ Perceus.bigNegObjTag := by decide +kernel

private def wordBytes (w : UInt64) : List UInt8 :=
  (List.range 8).map fun i => (w >>> (8*i).toUInt64).toUInt8

namespace RcGuard

/-- Check a path in the decoded SSA, recording every heap address read.
    Only parameter-free internal edges are admitted. Stores, calls and
    unknown instructions have no success case. -/
def readOnly (blocks : List (List SinterSlot)) (mem : UInt64 → UInt64) :
    Nat → List SinterSlot → (VReg → UInt64) → List UInt64 → Option (UInt64 × List UInt64)
  | 0, _, _, _ | _, [], _, _ => none
  | k+1, op :: ops, regs, reads =>
    let put := fun d x r => if r == d then x else regs r
    match op with
    | .const64 .i64 d x => readOnly blocks mem k ops (put d x) reads
    | .aluImm .and64 d src 1 => readOnly blocks mem k ops (put d (regs src &&& 1)) reads
    | .alu .or64 d a b => readOnly blocks mem k ops (put d (regs a ||| regs b)) reads
    | .cmp cc small d a b =>
      readOnly blocks mem k ops (put d (evalCmp cc small (regs a) (regs b))) reads
    | .sliceLoad .w64 true d 0 i _ 0 =>
      readOnly blocks mem k ops (put d (mem (regs i))) (regs i :: reads)
    | .brCond cond t _ 0 f _ 0 _ =>
      let next := if regs cond != 0 then t else f
      readOnly blocks mem k (blocks[next.toNat]?.getD []) regs reads
    | .ret .i64 r _ => some (regs r, reads.reverse)
    | _ => none

/-- Include block and entry metadata in the decoding check. An edge
    escaping this three-block prefix cannot make the proof succeed. -/
def window (dup : Bool) : List (List SinterSlot) :=
  let fn := runtimeFuncs[(if dup then procStickyDupIdx else procDropLazyIdx).toNat]!
  let b := fn.blocks[0]!
  if fn.getArgs b.paramsOff b.paramsCnt == some [0] &&
      fn.blocks[1]!.paramsCnt == 0 && fn.blocks[2]!.paramsCnt == 0 then
    (fn.blockSlices.getD #[]).toList.take 3
  else []

private def expected (dup : Bool) : List (List SinterSlot) :=
  [[.const64 .i64 5 0, .aluImm .and64 6 0 1, .const64 .i64 7 128,
    .cmp .ult false 8 0 7, .alu .or64 9 6 8, .brCond 9 2 1 0 1 1 0 1],
   [.sliceLoad .w64 true 10 0 0 2 0, .cmp .eq true 11 10 5, .brCond 11 2 1 0 3 1 0 2],
   [.ret .i64 (if dup then 0 else 5) 3]]

set_option maxRecDepth 65536 in
private theorem packed (dup : Bool) : window dup = expected dup := by
  cases dup <;> decide +kernel

/-- Both linked procedures have a terminating store-free path with
    exactly the header read, for every payload and every zero RC. -/
theorem shared_no_write (dup : Bool) (p : UInt64) (mem : UInt64 → UInt64)
    (box : isBoxedPtr p = true) (shared : (mem p).toUInt32 = 0) :
    readOnly (window dup) mem 10 ((window dup).headD []) (fun r => if r == 0 then p else 0) [] =
      some (if dup then p else 0, [p]) := by
  have skip : (p &&& 1) ||| evalCmp .ult false p 128 = 0 := by
    simp [isBoxedPtr, heapDataStart] at box
    simp [evalCmp, box.1]
    exact of_decide_eq_true box.2
  have zero : evalCmp .eq true (mem p) 0 = 1 := by simp [evalCmp, shared]
  rw [packed]
  cases dup <;> simp [expected, readOnly, skip, zero]

/-- #tooth A store that merely rewrites the same value is still a write. -/
theorem tooth_idempotent_write :
    readOnly [] (fun _ => 0) 2 [.sliceStore .w64 2 0 0 1 1 0, .ret .i64 0 2]
      (fun _ => 0) [] = none := rfl

end RcGuard

/-- A ready lease for the last two slots of a compact heap. Use a warm
    word so the byte-array and list interpreters compare the pop directly. -/
private def leasedFixture : Array ArenaView :=
  let h := (mkFreshHeapArenas 2048 64)[0]!
  let ones := IncineratorGc.allOnes
  let ws : List UInt64 := [1408,1408] ++ List.replicate 6 0 ++ [256] ++ List.replicate 23 0 ++
    List.replicate 64 ones ++ List.replicate 32 0 ++ [fullSummary,0,6,0,2,1024,3,0,1152] ++
    List.replicate 121 0
  #[{ h with bytes := ByteArray.mk ⟨ws.flatMap wordBytes⟩ }, (mkFreshHeapArenas 64 64)[1]!]

set_option maxRecDepth 65536 in
/-- The direct class calculation agrees with the generic allocator's
    split layout for every capacity accepted by the small array branch.
    The ordinary two-field cons occupies a 32-byte slot. -/
theorem lease_class_inputs :
    (∀ cap : Fin 509, let n := cap.val.toUInt64 + 2
                       let lo := if n < 255 then n else 255
                       let layout := lo ||| ((n - lo) <<< 8)
                       (layout &&& (255 : UInt64)) + (layout >>> 8) = n) ∧
    (do let bits ← evalAlu .clz64 3 3
        evalAlu .sub64 67 bits) = some 5 := by
  constructor <;> decide +kernel

-- Make the generic allocator fail. A non-final lease must still produce
-- the right object. A final pop must delegate retirement to the allocator.
private def leaseTrial (op : UInt16) (payload size lease : UInt64)
    (profile := false) : Option (List UInt64) := do
  let a := leasedFixture
  let src : UInt64 := 1536
  let h := a[0]!.writeMasked .w64 src 0 (packHdr 1 Perceus.byteArrayTag 0)
  let h := (h.writeMasked .w64 src 8 size).writeMasked .w64 src 16 8
  let h := (h.writeMasked .w64 src 24 payload).writeMasked .w64 256 offLease lease
  let trap := AllocBuildM.buildProc "generic_alloc" 2 do
    let entry ← AllocBuildM.reserveBlock [.i64,.i64]
    AllocBuildM.enterBlock entry
    AllocBuildM.endTrap 45
  let rt := if profile then flightRuntime false else runtimeFuncs
  let m := { allocatorModule with funcs := rt.set! procAllocIdx.toNat trap, entryFunc := op }
  let arg := if op == Perceus.ArrayLayout.alloc then size else src
  match evalIndexed 320 m [arg] #[h,a[1]!] with
  | some (.trapped reason _ _) => return [reason.toUInt64]
  | some (.returned p out _) =>
    if op == Perceus.ByteOp.valid.idx then return [p]
    let read := out[0]!.readMasked .w64 true
    return [p, read p 0, read p 8, read p 16, read 256 offLease, read 0 offAllocCount, read 0 64]
  | _ => none

#guard leaseTrial Perceus.ByteOp.toList.idx 65 1 3 == some [1280,packHdr 1 1 2,131,1,2,1,256]
#guard leaseTrial Perceus.ByteOp.toList.idx 0xbbce 2 3 == some [1280,packHdr 1 1 2,1911,1,2,1,256]
#guard leaseTrial Perceus.ArrayLayout.alloc 0 5 3 == some [1280,packHdr 1 Perceus.arrayObjTag 0,0,5,2,1,256]
#guard leaseTrial Perceus.ByteOp.toList.idx 65 1 2 == some [45]
#guard leaseTrial Perceus.ArrayLayout.alloc 0 5 1 == some [45]
#guard leaseTrial Perceus.ByteOp.toList.idx 65 1 3 true == some [45]
#guard leaseTrial Perceus.ArrayLayout.alloc 0 5 3 true == some [45]

-- A pending continuation cannot be discharged by ASCII. Check an
-- overlong, a surrogate and both sides of the Unicode upper bound too.
#guard leaseTrial Perceus.ByteOp.toList.idx 0x8041 2 3 == some [11]
#guard leaseTrial Perceus.ByteOp.valid.idx 0x8041 2 3 == some [0]
#guard leaseTrial Perceus.ByteOp.valid.idx 0x80c0 2 3 == some [0]
#guard leaseTrial Perceus.ByteOp.valid.idx 0x80a0ed 3 3 == some [0]
#guard leaseTrial Perceus.ByteOp.valid.idx 0xbfbf8ff441 5 3 == some [1]
#guard leaseTrial Perceus.ByteOp.valid.idx 0x808090f4 4 3 == some [0]

set_option maxHeartbeats 6400000 in
set_option maxRecDepth 65536 in
/-- Inhabited concrete equivalence witness confirming `evalModulePredecoded` and `Sinter.Ir.evalModule`
    agree on the popped slot and every byte of the resulting heap. -/
theorem evalModulePredecoded_agrees_with_evalModule_on_alloc :
    (let m : SinterModule := { funcs := runtimeFuncs, entryFunc := procAllocIdx }
     let ars := leasedFixture
     match evalModule 96 m [10, 2] ars, evalModulePredecoded 96 m [10, 2] ars with
     | some (.returned rv1 ars1 _), some (rv2, bs2 :: _) =>
       rv1 == 1280 && rv1 == rv2 && ars1[0]!.bytes.data.toList == bs2
     | _, _ => false) = true := by
  rw [evalModule_eq_indexed]
  decide +kernel

private def schedulerTrial : Option (List UInt64) := do
  let h := (mkFreshHeapArenas 256 64)[0]!
  let sched := (h.writeMasked .w64 0 0 11).writeMasked .w64 0 8 12
  let sched := (sched.writeMasked .w64 0 16 13).writeMasked .w64 0 40 42
  let heap := (h.writeMasked .w64 0 0 152).writeMasked .w64 128 0 (packSplitHdr 1 1 1 0)
  let call := fun id args views => do
    let (r,[b,_,s]) ← evalModulePredecoded 80 { allocatorModule with entryFunc := id } args views | none
    return (r, #[{h with bytes := ByteArray.mk ⟨b⟩}, h, {h with bytes := ByteArray.mk ⟨s⟩}])
  let effect := call procPerformIdx
  let chan := call procTransferIdx
  let (a,va) ← effect [11,12,14,9] #[heap,h,sched]
  let (b,vb) ← effect [11,12,13,7] va
  let (c,vc) ← effect [11,12,13,8] vb
  let (d,vd) ← chan [0,0,1,128] vc
  let (e,ve) ← chan [0,0,2,128] vd
  let (f,vf) ← chan [1,0,1,0] ve
  let dest := vf.set! 2 (vf[2]!.writeMasked .w64 0 48 1)
  let (g,vg) ← chan [1,0,1,0] dest
  let (i,vi) ← chan [1,0,1,0] vg
  return [a,b,c,vc[2]!.readMasked .w64 true 0 32,d,e,f,g,i,
      vd[0]!.readMasked .w32 true 128 0, vi[0]!.readMasked .w32 true 128 0]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 8000000 in
/-- #tooth Wrong generation and replay neither publish nor consume.
    Duplicate send, wrong owner and duplicate receipt all fail. -/
theorem tooth_scheduler_replay :
    schedulerTrial = some [0,42,0,7,1,128,1,128,1,0,1] := by decide +kernel

/-- Use an actual prompt and handler from DomainEffects. The packed
    procedure publishes its argument at 42 and the resumed fiber
    receives the reply returned by the linked slot. -/
private def linkedTicket : Option (UInt64 × UInt64 × List UInt32) := do
  let f := sampleFiber 12 sampleUser
  let (store,d) ← (performEffect #[] f sampleUser 40).toOption
  let answer ← d.clause.run d.argument 8
  let h := (mkFreshHeapArenas 64 64)[1]!
  let args := [d.key.contId.toUInt64, f.id.toUInt64, d.key.gen]
  let b := (args ++ [0,0,answer,0,0,0,0]).flatMap wordBytes
  let sched := { h with bytes := ByteArray.mk ⟨b⟩ }
  let m := { allocatorModule with entryFunc := procPerformIdx }
  let some (.returned r v snaps) := evalModule 24 m (args ++ [d.argument]) #[h,h,sched] | none
  let (_,resumed) ← (resumeOneShot store d.key r).toOption
  return (← resumed.reply.toOption, v[2]!.readMasked .w64 true 0 32, snaps.map ObserveSnap.obsId)

set_option maxRecDepth 65536 in
theorem effect_observed : linkedTicket = some (42,40,[42]) := by decide +kernel

/-! The packed loop bodies and lease operation are part of the gate.
    Check the actual register and edge bindings as well as the arithmetic. -/

open IncineratorFastInline in
theorem lease_pop_eval (m : UInt64) (nz : m ≠ 0) :
    (do
      let bit ← evalAlu .ctz64 m m
      let rest ← evalAlu .blsr64 m m
      return (bit,rest)) = some ((popFreeBitBlsr m).1.toUInt64, (popFreeBitBlsr m).2) ∧
    testBit m (ctz64 m) = true ∧ testBit (popFreeBitBlsr m).2 (ctz64 m) = false := by
  obtain ⟨hit, clear, _⟩ := blsr_clears_ctz_and_preserves_others m nz
  refine ⟨?_,hit,clear⟩
  rw [IncineratorGc.evalAlu_ctz64]
  rfl

private def blockOps (fn : SinterFunc) (i : Nat) : List SinterSlot :=
  ((fn.blockSlices.getD #[])[i]?).getD []

set_option maxRecDepth 65536 in
theorem packed_lease_pop :
    let fn := runtimeFuncs[procAllocIdx.toNat]!
    let inputs := fun (i : Nat) => fn.getArgs fn.blocks[i]!.paramsOff fn.blocks[i]!.paramsCnt
    (match inputs 17, (blockOps fn 17).take 4 with
     | some [m,base,seg], [.alu .ctz64 bit x y, .alu .blsr64 rest w u,
          .sliceStore .w64 _ v ptr val t off, .alu .or64 _ k b] =>
       x == m && y == m && w == m && u == m &&
       v == heapViewId && ptr == seg && val == rest && t == fn.blocks[17]!.tokParam &&
       off == offLease && k == base && b == bit
     | _,_ => false) = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
/-- Both an absent head and an empty lease enter the same guarded slice.
    The warm path transfers the original segment directly to the pop.
    After local and remote releases, reload the head before claiming. -/
theorem packed_refill_budget :
    let f := runtimeFuncs[procAllocIdx.toNat]!
    (blockOps f 1).getLast? = some (.brCond 57 2 11 1 3 12 0 3) ∧
    f.getArgs 11 7 = some [57,58,59,4,61,52,66] ∧
    f.getArgs f.blocks[2]!.paramsOff f.blocks[2]!.paramsCnt = some [4] ∧
    blockOps f 2 = [.sliceLoad .w64 true 58 0 4 5 offLease,
      .sliceLoad .w64 true 59 0 4 5 offCursor, .brCond 58 17 12 3 3 15 0 5] ∧
    blockOps f 3 = [.sliceLoad .w64 true 60 0 53 6 offWorkHead, .brCond 60 4 15 0 5 15 0 6] ∧
    blockOps f 4 = [.const64 .i64 61 128, .call .i64 62 63 procDrainDropsIdx 15 1 7,
      .br 5 16 0 63] ∧
    blockOps f 5 = [.call .i64 64 65 procDrainRemoteIdx 16 1 8,
      .sliceLoad .w64 true 66 0 56 65 0, .brCond 66 15 17 1 6 18 0 65] ∧
    (blockOps f 16).getLast? = some (.br 17 28 3 163) ∧
    f.getArgs 28 3 = some [147,162,21] := by decide +kernel

/-- For each of the allocation, ownership and mark words, flushing
    after an inline return clears exactly the old reservations and the
    released bit. A subsequent claim can still use the other slots. -/
theorem drain_lease_flush (bitmap lease bit : UInt64) :
    (do
      let released ← evalAlu .or64 lease bit
      let keep ← evalAlu .xor64 released IncineratorGc.allOnes
      evalAlu .and64 bitmap keep) = some ((bitmap &&& ~~~lease) &&& ~~~bit) := by
  change some (bitmap &&& ((lease ||| bit) ^^^ (-1 : UInt64))) = _
  rw [UInt64.xor_neg_one]
  apply congrArg some
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [UInt64.toBitVec_and,UInt64.toBitVec_not,UInt64.toBitVec_or,
    BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_or,hi,decide_true,Bool.true_and]
  cases lease.toBitVec.getLsbD i <;> cases bit.toBitVec.getLsbD i <;> simp

set_option maxRecDepth 65536 in
/-- Only an owned, unmarked slot may return by a single lease store. -/
theorem packed_lease_return :
    let d := runtimeFuncs[procDrainDropsIdx.toNat]!
    blockOps d 19 = [.aluImm .lshr64 98 88 3, .alu .add64 99 83 98, .const64 .i64 100 1,
      .alu .shl64 101 100 93, .sliceLoad .w64 true 102 0 99 23 offOwned,
      .atomicLoad64 103 104 .acquire 0 99 23 offMarks, .const64 .i64 105 IncineratorGc.allOnes,
      .alu .xor64 106 103 105, .alu .and64 107 102 106, .alu .and64 108 107 101,
      .brCond 108 20 23 0 21 23 0 104] ∧
    blockOps d 20 = [.alu .or64 109 87 101, .sliceStore .w64 110 0 83 109 24 offLease,
      .br 23 23 0 110] := by decide +kernel

set_option maxRecDepth 65536 in
/-- A shared reset drains up to 64 items on a nonempty worklist.
    Both paths reload the header before testing the reference count.
    Reset uses a fixed field count. Drain chooses the fixed count or the
    initialized length of a scanned array, and advances by one word per
    iteration. All its continuations carry the same decremented count.
    Tagged children bypass logging and release in the drain. -/
theorem packed_scan_loops :
    let r := runtimeFuncs[procResetIdx.toNat]!
    let d := runtimeFuncs[procDrainDropsIdx.toNat]!
    blockOps r 1 = [.sliceLoad .w64 true 25 0 0 2 0, .cmp .ugt true 26 25 19,
      .sliceLoad .w64 true 27 1 18 2 0, .aluImm .and64 28 27 63,
      .aluImm .shl64 29 28 8, .sliceLoad .w64 true 30 0 29 2 offWorkHead, .cmp .ne false 31 30 18,
      .alu .and64 32 26 31, .brCond 32 2 7 0 3 7 0 2] ∧
    blockOps r 2 = [.const64 .i64 33 64, .call .i64 34 35 procDrainDropsIdx 7 1 3,
      .br 3 8 0 35] ∧
    blockOps r 3 = [.sliceLoad .w64 true 36 0 0 4 0, .const64 .i64 37 0xffffffff,
      .alu .and64 38 36 37, .cmp .ugt false 39 38 19, .brCond 39 4 8 1 5 9 2 4] ∧
    r.getArgs 7 5 = some [33,36,36,38,7] ∧
    (blockOps r 6).take 2 = [.aluImm .lshr64 43 10 48, .aluImm .and64 44 43 255] ∧
    (blockOps r 6).getLast? = some (.br 7 12 2 47) ∧
    r.getArgs 12 6 = some [18,44,51,51,56,13] ∧
    r.getArgs r.blocks[7]!.paramsOff r.blocks[7]!.paramsCnt = some [12,13] ∧
    blockOps r 7 = [.observePt 30 14, .cmp .ult false 48 12 13, .brCond 48 8 14 0 9 14 0 14] ∧
    blockOps r 8 = [.aluImm .shl64 49 12 3,.alu .add64 50 0 49,
      .sliceLoad .w64 true 51 0 50 15 8,.call .i64 52 53 procSatbLogIdx 14 1 15,
      .call .i64 54 55 procDropLazyIdx 15 1 53,
      .aluImm .add64 56 12 1,.br 7 16 2 55] ∧
    (blockOps d 2).drop 3 = [.sliceLoad .w64 true 40 1 39 38 Perceus.ReturnABI.dropBase,
      .sliceLoad .w64 true 41 0 40 38 0, .aluImm .lshr64 42 41 48,
      .aluImm .and64 43 42 255, .brCond 43 5 5 2 3 7 0 38] ∧
    blockOps d 3 = [.aluImm .lshr64 44 41 32, .const64 .i64 45 65533,
      .cmp .eq false 46 44 45, .brCond 46 4 7 0 17 7 0 5] ∧
    blockOps d 4 = [.sliceLoad .w64 true 47 0 40 6 8, .aluImm .add64 48 40 16, .br 5 7 2 6] ∧
    d.getArgs 5 18 = some [43,40,47,48,50,51,49,50,51,50,51,50,51,50,51,49,50,51] ∧
    d.getArgs d.blocks[5]!.paramsOff d.blocks[5]!.paramsCnt = some [7,8] ∧
    blockOps d 5 = [.observePt 61 9,.brCond 7 6 9 0 17 9 0 9] ∧
    blockOps d 6 = [.sliceLoad .w64 true 49 0 8 10 8, .aluImm .sub64 50 7 1,
      .aluImm .add64 51 8 8, .aluImm .and64 52 49 1, .brCond 52 5 9 2 7 11 0 10] ∧
    blockOps d 7 = [.atomicLoad64 53 54 .acquire 0 29 11 offGcPhase,
      .brCond 53 8 11 0 9 11 0 54] ∧
    blockOps d 8 = [.call .i64 55 56 procSatbLogIdx 11 1 12, .br 16 12 0 56] ∧
    blockOps d 16 = [.call .i64 78 79 procDropLazyIdx 20 1 20, .br 5 21 2 79] := by decide +kernel

set_option maxRecDepth 65536 in
/-- The common child path guards small words and zero low counts.
    Handle finalization and worklist overflow both reach the original
    lazy drop before any store to the last child's header. -/
theorem packed_child_release :
    let d := runtimeFuncs[procDrainDropsIdx.toNat]!
    blockOps d 9 = [.const64 .i64 57 heapDataStart,.cmp .ult false 58 49 57,
      .brCond 58 5 12 2 10 14 0 13] ∧
    blockOps d 10 = [.sliceLoad .w64 true 59 0 49 14 0,.cmp .eq true 60 59 29,
      .brCond 60 5 14 2 11 16 0 14] ∧
    blockOps d 11 = [.const64 .i64 61 1,.cmp .eq true 62 59 61,.brCond 62 13 16 0 12 16 0 15] ∧
    blockOps d 12 = [.aluImm .sub64 63 59 1,.sliceStore .w64 64 0 49 63 16 0,.br 5 16 2 64] ∧
    blockOps d 13 = [.const64 .i64 65 (packSplitHdr 1 Perceus.handleObjTag 1 2),
      .cmp .eq false 66 59 65,.brCond 66 16 18 0 14 18 0 17] ∧
    blockOps d 14 = [.sliceLoad .w64 true 67 0 32 18 offWorkHead,.viewLen 68 1 18,
      .aluImm .lshr64 69 68 3,.aluImm .add64 70 67 (Perceus.ReturnABI.dropBase / 8),
      .cmp .ult false 71 70 69,.brCond 71 15 18 0 16 18 0 18] ∧
    blockOps d 15 = [.aluImm .sub64 72 59 1,.sliceStore .w64 73 0 49 72 19 0,
      .aluImm .shl64 74 67 3,.sliceStore .w64 75 1 74 49 73 Perceus.ReturnABI.dropBase,
      .aluImm .add64 76 67 1,.sliceStore .w64 77 0 32 76 75 offWorkHead,
      .br 5 18 2 77] := by decide +kernel

set_option maxRecDepth 65536 in
theorem packed_element_retain :
    let d := runtimeFuncs[Perceus.ArrayLayout.prepare.toNat]!
    blockOps d 7 = [.const64 .i64 70 heapDataStart,.cmp .ult false 71 67 70,
      .brCond 71 11 6 0 8 6 0 10] ∧
    blockOps d 8 = [.sliceLoad .w64 true 72 0 67 11 0,.aluImm .sub64 73 72 1,
      .const64 .i64 74 (Perceus.stickyRc - 2),.cmp .ult true 75 73 74,
      .brCond 75 9 6 0 10 6 0 11] ∧
    blockOps d 9 = [.aluImm .add64 76 72 1,.sliceStore .w64 77 0 67 76 12 0,.br 11 6 0 77] ∧
    blockOps d 10 = [.call .i64 78 79 procStickyDupIdx 6 1 13,.br 11 7 0 79] ∧
    d.getArgs 6 1 = some [67] := by decide +kernel

/-- Exactly the private, non-promoting counts take the inline increment,
    even when the constructor tag and layout occupy upper bits. -/
theorem local_element_interval (x : UInt64) :
    (evalCmp .ult true (x - 1) (Perceus.stickyRc - 2) != 0) = true ↔
      0 < x.toUInt32 ∧ x.toUInt32 < 63 := by
  have test : (evalCmp .ult true (x - 1) (Perceus.stickyRc - 2) != 0) = true ↔
      (x - 1).toUInt32 < 62 := by
    change ((if decide ((x - 1).toUInt32 < 62) then (1 : UInt64) else 0) != 0) = true ↔ _
    split <;> simp_all
  rw [test, UInt64.toUInt32_sub]
  change x.toUInt32 - 1 < 62 ↔ _
  generalize x.toUInt32 = c
  by_cases h : c = 0
  · subst c; decide
  have pos : 0 < c.toNat := Nat.pos_of_ne_zero (fun hz => h (UInt32.toNat_inj.mp hz))
  have one : 1 ≤ c := UInt32.le_iff_toNat_le.mpr pos
  simp only [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ one]
  change c.toNat - 1 < 62 ↔ 0 < c.toNat ∧ c.toNat < 63
  omega

/-- #tooth A blocked third allocation can only succeed if a pending last
    drop is available. Neither the two-slot capacity nor the worklist
    can wrap around the masked view. -/
private def pressureTrial (release : Bool) : Option (UInt64 × UInt64) := do
  let run := fun idx (args : List UInt64) (vs : Array ArenaView) => do
    let (r,[h,w]) ← evalModulePredecoded 1500 {allocatorModule with entryFunc := idx} args vs | none
    return (r, #[{vs[0]! with bytes := ByteArray.mk ⟨h⟩}, {vs[1]! with bytes := ByteArray.mk ⟨w⟩}])
  let vs := mkFreshHeapArenas 2048 64
  let (p,v) ← run procAllocIdx [1,0] (vs.set! 0 (vs[0]!.writeMasked .w64 0 8 1408))
  let (_,v) ← run procAllocIdx [1,0] v
  let (_,v) ← run procDropLazyIdx [if release then p else 1] v
  let (q,v) ← run procAllocIdx [2,0] v
  return (q,v[0]!.readMasked .w64 true 0 offDropSteps)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 9000000 in
theorem tooth_pressure :
    pressureTrial true = some (1280,1) ∧ pressureTrial false = none := by
  constructor <;> decide +kernel

-- Slot zero is queued. Slot one is already available, so a pressure-only
-- collector would claim it and leave the pending node untouched.
private def refillTrial : Option (UInt64 × UInt64 × UInt64 × UInt64) := do
  let a := leasedFixture
  let h := a[0]!
  let bits := IncineratorGc.allOnes - 2
  let h := (h.writeMasked .w64 256 0 bits).writeMasked .w64 256 offOwned bits
  let h := (h.writeMasked .w64 256 offSummary (fullSummary - 1)).writeMasked .w64 256 offNonFullSummary 1
  let h := (h.writeMasked .w64 256 offLease 0).writeMasked .w64 0 offWorkHead 1
  let w := a[1]!.writeMasked .w64 0 Perceus.ReturnABI.dropBase 1280
  let (r,b :: _) ← evalModulePredecoded 600 {allocatorModule with entryFunc := procAllocIdx}
    [2,0] #[h,w] | none
  let after := { h with bytes := ByteArray.mk ⟨b⟩ }
  return (r,after.readMasked .w64 true 0 offWorkHead,after.readMasked .w64 true 0 offDropSteps,
    after.readMasked .w64 true 256 offLease)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 6400000 in
theorem refill_reuses_before_pressure : refillTrial = some (1280,0,1,2) := by decide +kernel

/-- Compare the reference interpreter on the two linked entrypoints,
    including the untouched worklist and scheduler bytes. -/
private def sharedSample (idx : UInt16) : Option (UInt64 × Bool) := do
  let x := packSplitHdr 0 41 1 1
  let bs := (List.replicate 16 0 ++ [x,128,128] ++ List.replicate 15 0).flatMap wordBytes
  let heap := { (mkFreshHeapArenas 256 64)[0]! with bytes := ByteArray.mk ⟨bs⟩ }
  let views := #[heap,heap,heap]
  let some (.returned r v []) := evalIndexed 10 {allocatorModule with entryFunc := idx} [128] views
    | none
  return (r,v.toList.map (fun a => a.bytes.data.toList) == [bs,bs,bs])

set_option maxRecDepth 65536 in
theorem shared_interpreter :
    sharedSample procDupIdx = some (128,true) ∧
    sharedSample procStickyDupIdx = some (128,true) ∧
    sharedSample procDropLazyIdx = some (0,true) := by decide +kernel

/-- #tooth. Promoting an object whose scanned child still has a local RC (`rc > 0`)
    must be refused (leaving parent owned with `rc = 1`). Once the child is promoted
    to `rc = 0`, promoting the parent succeeds. -/
private def promoteGuardTrial : Option (UInt64 × UInt64 × UInt64) := do
  let run := fun idx args (vs : Array ArenaView) => do
    let (r,[h,w]) ← evalModulePredecoded 1500 {allocatorModule with entryFunc := idx} args vs | none
    return (r, #[{vs[0]! with bytes := ByteArray.mk ⟨h⟩}, {vs[1]! with bytes := ByteArray.mk ⟨w⟩}])
  let (child, v) ← run procAllocIdx [10, 0] (mkFreshHeapArenas 2048 64)
  let (parent, v) ← run procAllocIdx [20, 1] v
  let v := v.set! 0 (v[0]!.writeMasked .w64 parent 8 child)
  -- Attempt to promote `parent` while `child` still has local `rc = 1` -> must be refused!
  let (_, v) ← run procPromoteSharedIdx [parent] v
  let rcRefused := v[0]!.readMasked .w32 true parent 0
  -- Promote `child` first (`rc := 0`), then promote `parent` -> must succeed!
  let (_, v) ← run procPromoteSharedIdx [child] v
  let childRc := v[0]!.readMasked .w32 true child 0
  let (_, v) ← run procPromoteSharedIdx [parent] v
  let parentRc := v[0]!.readMasked .w32 true parent 0
  return (rcRefused, childRc, parentRc)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 6400000 in
theorem tooth_promote_refuses_local_child :
    promoteGuardTrial = some (1, 0, 0) := by decide +kernel

/-- Compact segment with 64-byte slots. Build the words once so kernel
    evaluation need not replay a series of byte-array updates. -/
private def graphFixture (mask : UInt64) (payload : List UInt64) : ArenaView :=
  let v := (mkFreshHeapArenas 2048 128)[0]!
  let pad := fun n => List.replicate n (0 : UInt64)
  let words := [2048,2048] ++ pad 30 ++ [mask] ++ pad 31 ++ [mask] ++ pad 65 ++
    [6,0,12,1024] ++ pad 26 ++ payload ++ pad (98 - payload.length)
  { v with bytes := ByteArray.mk ⟨words.flatMap wordBytes⟩ }

/-- The transition is on the low word only. The second field is a raw
    address and must remain invisible to transitive publication. -/
private def stickyTrial (count : UInt32) : Option (UInt64 × UInt64 × UInt64 × UInt64) := do
  let v := mkFreshHeapArenas 2048 128
  let h := graphFixture 7 ([packSplitHdr count 9 1 1,1344,1408] ++ List.replicate 5 0 ++
    [packHdr 1 7 0] ++ List.replicate 7 0 ++ [packHdr 1 8 0])
  let (_,heap :: _) ← evalModulePredecoded 1500 {allocatorModule with entryFunc := procStickyDupIdx}
    [1280] #[h,v[1]!] | none
  let after := { h with bytes := ByteArray.mk ⟨heap⟩ }
  let read := fun p => after.readMasked .w64 true p 0
  return (read 1280, read 1344, read 1408, read 512)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 6400000 in
theorem sticky_threshold :
    stickyTrial 62 = some (packSplitHdr 63 9 1 1, packHdr 1 7 0, packHdr 1 8 0, 7) ∧
    stickyTrial 63 = some (packSplitHdr 0 9 1 1, packHdr 0 7 0, packHdr 1 8 0, 4) :=
  by constructor <;> as_aux_lemma => decide +kernel

/-- Replay the actual trial on a cell and its closure. A single extra
    owner of the cell must keep both counts and ownership bits intact.
    Without that owner both slots must be available to the SIMD sweep. -/
private def refTrial (count : UInt32) : Option (UInt64 × UInt64 × UInt64 × UInt64) := do
  let v := mkFreshHeapArenas 2048 128
  let h := graphFixture 3 ([packHdr count Perceus.refObjTag 1,1344] ++ List.replicate 6 0 ++
    [packHdr 1 Perceus.closureObjTag 2,3,1280])
  let w := (v[1]!.writeMasked .w64 48 0 1280).writeMasked .w64 64 0 1344
  let (dead,heap :: _) ← evalModulePredecoded 1500 {allocatorModule with entryFunc := procTrialIdx}
    [48,80] #[h,w] | none
  let after := { h with bytes := ByteArray.mk ⟨heap⟩ }
  return (dead, after.readMasked .w32 true 1280 0, after.readMasked .w32 true 1344 0,
    after.readMasked .w64 true 512 0)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 6400000 in
theorem ref_cycle_roots :
    refTrial 2 = some (0,2,1,3) ∧ refTrial 1 = some (2,0,0,0) := by
  constructor <;> as_aux_lemma => decide +kernel

/-- #tooth. Huge overflowing capacities passed to `mach_array_alloc` must trap cleanly
    (code 10) without wrapping `bytes` or `stop` and without mutating `offBumpPtr`. -/
private def overflowArrayTrap (cap : UInt64) : Bool :=
  let vs := mkFreshHeapArenas 2048 64
  match evalIndexed 160 { allocatorModule with entryFunc := Perceus.ArrayLayout.alloc } [cap] vs with
  | some (.trapped 10 vs' _) => vs'[0]!.readMasked .w64 true 0 offBumpPtr == heapDataStart
  | _ => false

set_option maxRecDepth 65536 in
theorem tooth_array_alloc_overflow_traps :
    overflowArrayTrap 0x2000000000000001 = true ∧
    overflowArrayTrap 0xffffffffffffffff = true := by decide +kernel

set_option maxRecDepth 65536 in
/-- Inspect the linked procedure, including both argument bindings.
    There is only one phase load on the inactive path. -/
theorem packed_barrier :
    let f := runtimeFuncs[procBarrierIdx.toNat]!
    blockOps f 0 = [.const64 .i64 5 0, .atomicLoad64 6 7 .acquire 0 5 2 offGcPhase,
      .aluImm .sub64 8 6 1, .const64 .i64 9 3, .cmp .ult false 10 8 9,
      .brCond 10 1 2 0 2 2 0 7] ∧
    blockOps f 1 = [.atomicLoad64 11 12 .acquire 0 0 3 0,
      .call .i64 13 14 procSatbLogIdx 2 1 12, .call .i64 15 16 procSatbLogIdx 3 1 14,
      .br 2 4 0 16] ∧ f.getArgs 2 2 = some [11,1] ∧
    blockOps f 2 = [.atomicStore64 17 .release 0 0 1 4 0, .ret .i64 1 17] := by decide +kernel

/-- The native partition checker consumes the operation slab in block
    order. SSA dominance alone also admits scrambled block descriptors. -/
private def coversSlab (f : SinterFunc) : Bool :=
  let (stop,ok) := f.blocks.toList.foldl (fun (start,ok) b =>
    (b.endOp, ok && b.startOp == start && b.startOp < b.endOp)) (0,true)
  ok && stop == f.numOps

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem native_block_order : runtimeFuncs.toList.all coversSlab = true := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 3000000 in
/-- Process and profiled drains must also satisfy the native observation
    checker. Even acyclic edges to earlier-numbered blocks count. -/
theorem drain_observation_bound :
    checkObserveBounded processRuntime[procDrainDropsIdx.toNat]! = true ∧
    checkObserveBounded (flightRuntime true)[procDrainDropsIdx.toNat]! = true := by
  constructor <;> decide +kernel

private theorem one_at_word (w i : Nat) (hw : w < 32) (hi : i < 64) :
    (((1 : UInt64) <<< w.toUInt64).toBitVec.getLsbD i) = decide (i = w) := by
  have hs : (w.toUInt64.toBitVec % 64).toNat = w := by
    change w.toUInt64.toNat % 64 = w
    rw [show w.toUInt64.toNat = w from UInt64.toNat_ofNat_of_lt'
      (by unfold UInt64.size; omega),Nat.mod_eq_of_lt (by omega)]
  rw [UInt64.toBitVec_shiftLeft,BitVec.shiftLeft_eq',hs,BitVec.getLsbD_shiftLeft]
  change (decide (i < 64) && !decide (i < w) && (1#64).getLsbD (i - w)) = _
  rcases Nat.lt_trichotomy i w with h | h | h
  · simp [hi,h,Nat.ne_of_lt h]
  · subst i; simp [hi]
  · simp [hi, Nat.not_lt.mpr (Nat.le_of_lt h), Nat.ne_of_gt h, Nat.ne_of_gt (Nat.sub_pos_of_lt h)]

/-- A hit in the cached inverse summary makes the regular summary
    update an identity. A retired segment cannot satisfy this guard. -/
theorem open_word_summary (s : UInt64) (w : Nat) (hw : w < 32)
    (openWord : ((s ^^^ fullSummary) &&& (1 <<< w.toUInt64)) ≠ 0) :
    s &&& ~~~(1 <<< w.toUInt64) = s ∧ s ≠ fullSummary := by
  have inv : s ≠ fullSummary := by
    intro h
    exact openWord (by rw [h,UInt64.xor_self, UInt64.zero_and])
  suffices clear : s.toBitVec.getLsbD w = false by
    refine ⟨?_,inv⟩
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [UInt64.toBitVec_and,BitVec.getLsbD_and,UInt64.toBitVec_not,BitVec.getLsbD_not,
        one_at_word w i hw hi]
    by_cases h : i = w
    · subst i; simp [clear]
    simp [h,hi]
  have full : fullSummary.toBitVec.getLsbD w = true := by
    change (4294967295#64).getLsbD w = true
    have h : w ∈ List.range 32 := List.mem_range.mpr hw
    exact (show ∀ j ∈ List.range 32, (4294967295#64).getLsbD j = true by decide +kernel) w h
  cases h : s.toBitVec.getLsbD w with
  | false => rfl
  | true =>
    apply False.elim
    apply openWord
    apply UInt64.toBitVec_inj.mp
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [UInt64.toBitVec_and,BitVec.getLsbD_and,UInt64.toBitVec_xor,BitVec.getLsbD_xor,
        one_at_word w i hw hi]
    by_cases he : i = w
    · subst i; simp [h,full]
    simp [he]

/-- In an already open word, draining one queued shell clears exactly
    the owned and allocation bits. Replace the slow release by a trap,
    so the witness also checks which path was taken. A marked slot, a
    slot without ownership, or a closed word still needs the slow path. -/
private def openWordTrial (marked owned available : Bool) : Option Bool := do
  let a := leasedFixture
  let bits := if available then IncineratorGc.allOnes - 2 else IncineratorGc.allOnes
  let h := (a[0]!.writeMasked .w64 256 0 bits).writeMasked .w64 256 offOwned
    (if owned then bits else bits-1)
  let h := h.writeMasked .w64 256 offMarks (if marked then 1 else 0)
  let h := h.writeMasked .w64 256 offSummary (if available then fullSummary - 1 else fullSummary)
  let h := h.writeMasked .w64 256 offNonFullSummary (if available then 1 else 0)
  let h := (h.writeMasked .w64 256 offLease 0).writeMasked .w64 0 offWorkHead 1
  let w := a[1]!.writeMasked .w64 0 Perceus.ReturnABI.dropBase 1280
  let trap := AllocBuildM.buildProc "no_slow_release" 1 do
    let entry ← AllocBuildM.reserveBlock [.i64]
    AllocBuildM.enterBlock entry
    AllocBuildM.endTrap 45
  let funcs := (Array.replicate (procLocalFreeIdx.toNat + 1) trap).set! procDrainDropsIdx.toNat
    runtimeFuncs[procDrainDropsIdx.toNat]!
  let (r,b :: _) ← evalModulePredecoded 256 {allocatorModule with funcs} [1] #[h,w] | none
  let after := { h with bytes := ByteArray.mk ⟨b⟩ }
  return r == 1 && after.readMasked .w64 true 256 0 == bits-1 &&
    after.readMasked .w64 true 256 offOwned == bits-1 &&
    after.readMasked .w64 true 0 offWorkHead == 0 && after.readMasked .w64 true 0 offDropSteps == 1 &&
    after.readMasked .w64 true 256 offSummary == fullSummary-1 &&
    after.readMasked .w64 true 256 offNonFullSummary == 1

set_option maxRecDepth 131072 in
set_option maxHeartbeats 12000000 in
theorem tooth_open_word :
    openWordTrial false true true = some true ∧
    openWordTrial true true true = none ∧ openWordTrial false false true = none ∧
    openWordTrial false true false = none := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel


/-- Trap if the fast case unexpectedly takes the generic path. Conversely
    a last-reference handle and an active SATB phase must still reach it. -/
private def stopEdge (id : UInt16) : SinterModule :=
  let trap := AllocBuildM.buildProc "no_fallback" 1 do
    let entry ← AllocBuildM.reserveBlock [.i64]
    AllocBuildM.enterBlock entry
    AllocBuildM.endTrap 45
  {allocatorModule with funcs := runtimeFuncs.set! id.toNat trap}

/-- Leases start at a multiple of 64 slots. The unsigned range test in
    tryLease is precisely the word comparison in the general releaser,
    including a slot below the cursor where subtraction wraps around. -/
theorem lease_word_guard (slot cursor : UInt64) (aligned : cursor.toNat % 64 = 0) :
    evalCmp .ult false (slot - cursor) 64 = 1 ↔ slot >>> 6 = cursor >>> 6 := by
  have cmp : evalCmp .ult false (slot - cursor) 64 = 1 ↔ slot - cursor < 64 := by simp [evalCmp]
  rw [cmp, UInt64.lt_iff_toNat_lt, UInt64.toNat_sub, ← UInt64.toNat_inj (a := slot >>> 6),
    UInt64.toNat_shiftRight, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow]
  change ((2^64 - cursor.toNat + slot.toNat) % 2^64 < 64) ↔ slot.toNat / 64 = cursor.toNat / 64
  have hc : cursor.toNat < 2^64 := cursor.toNat_lt
  have hs : slot.toNat < 2^64 := slot.toNat_lt
  by_cases h : slot.toNat < cursor.toNat
  · rw [Nat.mod_eq_of_lt (show 2^64 - cursor.toNat + slot.toNat < 2^64 by omega)]
    omega
  · rw [show 2^64 - cursor.toNat + slot.toNat = (slot.toNat - cursor.toNat) + 2^64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega

/-- A private single-byte append does not wrap its length, and storing
    the low byte preserves the entire scalar. -/
theorem private_ascii_fits (n cap c : UInt64)
    (room : evalCmp .ult false n cap = 1) (ascii : evalCmp .ult false c 128 = 1) :
    (n + 1).toNat = n.toNat + 1 ∧ n + 1 ≤ cap ∧ c.toUInt8.toUInt64 = c := by
  simp [evalCmp] at room ascii
  have hc : cap.toNat < 2^64 := cap.toNat_lt
  rw [UInt64.lt_iff_toNat_lt] at room ascii
  change c.toNat < 128 at ascii
  rw [UInt64.le_iff_toNat_le, UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt (by omega),
      ← UInt64.toNat_inj, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8]
  omega

set_option maxRecDepth 65536 in
/-- Pin both guards in the emitted implementation. Only the successful
    edge may write the scalar directly and advance the initialized size. -/
theorem packed_private_ascii :
    let f := runtimeFuncs[Perceus.ByteOp.ofList.idx.toNat]!
    blockOps f 2 = [.sliceLoad .w64 true 16 0 2 5 8, .aluImm .lshr64 17 16 1,
      .sliceLoad .w64 true 18 0 3 5 8, .sliceLoad .w64 true 19 0 3 5 16, .cmp .ult false 20 18 19,
      .const64 .i64 21 128, .cmp .ult false 22 17 21, .alu .and64 23 20 22,
      .brCond 23 3 6 0 4 6 0 5] ∧
    blockOps f 3 = [.alu .add64 24 3 18, .sliceStore .w8 25 0 24 17 6 24,
      .aluImm .add64 26 18 1, .sliceStore .w64 27 0 3 26 25 8,
      .sliceLoad .w64 true 28 0 2 27 16, .br 1 6 2 27] ∧
    blockOps f 4 = [.call .i64 29 30 Perceus.ByteOp.pushChar.idx 8 2 7,
      .sliceLoad .w64 true 31 0 2 30 16, .br 1 10 2 30] ∧
    f.getArgs 6 6 = some [28,3,3,17,31,29] := by decide +kernel

-- Replay resident local slots against the complete generic release.
-- Replacing the cold entry with a trap also distinguishes a real hit
-- from silently delegating every release to the old implementation.
private def shellTrial (lease : UInt64) (available marked owned : Bool)
    (remote := false) : Option Bool := do
  let a := leasedFixture
  let bits := if available then IncineratorGc.allOnes - 2 else IncineratorGc.allOnes
  let h := (a[0]!.writeMasked .w64 256 0 bits).writeMasked .w64 256 offOwned
    (if owned then bits else bits-1)
  let h := h.writeMasked .w64 256 offMarks (if marked then 1 else 0)
  let h := h.writeMasked .w64 256 offSummary (if available then fullSummary-1 else fullSummary)
  let h := h.writeMasked .w64 256 offNonFullSummary (if available then 1 else 0)
  let h := h.writeMasked .w64 256 offLease lease
  let w := a[1]!.writeMasked .w64 0 0 (if remote then 1 else 0)
  let m := { stopEdge procLocalFreeIdx with entryFunc := procFreeShellIdx }
  match evalIndexed 200 m [1280] #[h,w] with
  | some (.trapped 45 _ _) => return false
  | some (.returned 0 out _) =>
    if remote then
      let read := out[0]!.readMasked .w64 true
      return read 0 offRemote == 256 && read 256 offXthreadFree == 1280 &&
        read 256 offLease == lease && read 256 offOwned == bits
    let generic := { allocatorModule with entryFunc := procLocalFreeIdx }
    let some (.returned 0 ref _) := evalIndexed 200 generic [1280] #[h,w] | none
    return ref[0]!.bytes == out[0]!.bytes
  | _ => none

#guard shellTrial 2 false false true == some true
#guard shellTrial 0 true false true == some true
#guard shellTrial 0 false false true == some false
#guard shellTrial 2 false true true == some false
#guard shellTrial 0 true true true == some false
#guard shellTrial 2 false false false == some false
#guard shellTrial 2 false false true true == some true

-- Lay a borrowed spine outside the first compact slots. A sentinel on
-- the push procedure rejects fallback on an all-ASCII string that fits.
private def stringTrial (s : String) (cap allocations : UInt64) (stopPush := false) : Bool := Id.run do
  let a := mkFreshHeapArenas 4096 64
  let mut h := a[0]!
  let mut p : UInt64 := 1
  let mut next : UInt64 := 3072
  for c in s.toList.reverse do
    h := h.writeMasked .w64 next 0 (packHdr 1 1 2)
    h := h.writeMasked .w64 next 8 (2*c.toNat.toUInt64 + 1)
    h := h.writeMasked .w64 next 16 p
    p := next
    next := next+24
  let trap := AllocBuildM.buildProc "no_push" 2 do
    let entry ← AllocBuildM.reserveBlock [.i64,.i64]
    AllocBuildM.enterBlock entry
    AllocBuildM.endTrap 45
  let m := if stopPush then {allocatorModule with funcs := runtimeFuncs.set! Perceus.ByteOp.pushChar.idx.toNat trap}
    else allocatorModule
  let some (.returned dst out _) := evalIndexed 6000 {m with entryFunc := Perceus.ByteOp.ofList.idx}
    [p] #[h,a[1]!] | return false
  let read := out[0]!.readMasked .w64 true
  let start := dst.toNat + 24
  return read dst 0 == packHdr 1 Perceus.byteArrayTag 0 && read 0 offAllocCount == allocations &&
    read dst 8 == s.toUTF8.size.toUInt64 && read dst 16 == cap &&
    out[0]!.bytes.extract start (start+s.toUTF8.size) == s.toUTF8 &&
    out[0]!.bytes.extract 3072 next.toNat == h.bytes.extract 3072 next.toNat

#guard stringTrial "" 0 1 true
#guard stringTrial "a" 8 1 true
#guard stringTrial "abcdefgh" 8 1 true
#guard stringTrial "abcdefghi" 16 2
#guard stringTrial "λab水x" 8 1
#guard stringTrial "abcdefg🌲z" 16 2
#guard stringTrial "abcλ" 8 1
#guard !stringTrial "abcλ" 8 1 true
#guard !stringTrial "abcdefghi" 16 2 true

-- A bounded drain releases two references to one child, alongside
-- both a small unboxed value and a tagged scalar. Fixed and dynamic
-- scanning must both stop before the next queued node.
private def childTrial (dynamic : Bool) (child : UInt64) (logging := false) :
    Option (UInt64 × UInt64 × UInt64 × UInt64) := do
  let parent := if dynamic then [packHdr 0 Perceus.arrayObjTag 0,4,4] else [packHdr 0 8 4]
  let body := parent ++ [3,0,1344,1344]
  let h := graphFixture 7 (body ++ List.replicate (8-body.length) 0 ++ [child])
  let h := (h.writeMasked .w64 256 offLease 4).writeMasked .w64 0 offWorkHead 1
  let h := h.writeMasked .w64 0 offGcPhase (if logging then 1 else 0)
  let work := (mkFreshHeapArenas 2048 128)[1]!
  let w := work.writeMasked .w64 0 Perceus.ReturnABI.dropBase 1280
  let m := stopEdge (if logging then procSatbLogIdx else procDropLazyIdx)
  let some (.returned steps a _) := evalIndexed 400 m [1] #[h,w] | none
  return (steps, a[0]!.readMasked .w64 true 1344 0,
    a[0]!.readMasked .w64 true 0 offWorkHead, a[1]!.readMasked .w64 true 0 Perceus.ReturnABI.dropBase)

-- A shared two-element source. Two ordinary retains must fit even
-- when they alias. A raw payload must never be interpreted as pointers.
private def cloneTrial (raw : Bool) (count : UInt32) :
    Option (UInt64 × UInt64 × UInt64 × UInt64) := do
  let tag := if raw then packSplitHdr 2 Perceus.rawArrayObjTag 0 1 else packHdr 2 Perceus.arrayObjTag 0
  let h := graphFixture 7 ([tag,2,2,1344,1344] ++ List.replicate 3 0 ++ [packHdr count 7 0])
  let h := (h.writeMasked .w64 256 offLease 4).writeMasked .w64 0 64 256
  let m := {stopEdge procStickyDupIdx with entryFunc := Perceus.ArrayLayout.prepare}
  let some (.returned p a _) := evalIndexed 600 m [1280,0] #[h,(mkFreshHeapArenas 2048 128)[1]!] | none
  return (a[0]!.readMasked .w32 true 1280 0, a[0]!.readMasked .w64 true 1344 0,
    a[0]!.readMasked .w64 true p 24, a[0]!.readMasked .w64 true p 32)

-- Three last references compete for two slots. The third must still
-- be live when lazy drop reports overflow. The first two remain queued
-- in field order.
private def childOverflow : Bool := Id.run do
  let leaf := packHdr 1 7 0
  let cells := [packHdr 0 8 3,1344,1408,1472] ++ List.replicate 4 0 ++
    [leaf] ++ List.replicate 7 0 ++ [leaf] ++ List.replicate 7 0 ++ [leaf]
  let h := (graphFixture 31 cells).writeMasked .w64 0 offWorkHead 1
  let w := (mkFreshHeapArenas 2048 64)[1]!.writeMasked .w64 0 Perceus.ReturnABI.dropBase 1280
  let some (.trapped 12 a _) := evalIndexed 400 allocatorModule [1] #[h,w] | return false
  return a[0]!.readMasked .w64 true 0 offWorkHead == 2 &&
    a[0]!.readMasked .w64 true 1344 0 == packHdr 0 7 0 &&
    a[0]!.readMasked .w64 true 1408 0 == packHdr 0 7 0 &&
    a[0]!.readMasked .w64 true 1472 0 == leaf &&
    a[1]!.readMasked .w64 true 0 Perceus.ReturnABI.dropBase == 1344 &&
    a[1]!.readMasked .w64 true 0 (Perceus.ReturnABI.dropBase + 8) == 1408

#guard childOverflow

#guard childTrial false (packHdr 2 7 0) == some (1,packHdr 0 7 0,1,1344)
#guard childTrial true (packHdr 2 7 0) == some (1,packHdr 0 7 0,1,1344)
#guard childTrial true (packHdr 0 7 0) == some (1,packHdr 0 7 0,0,1280)
#guard childTrial true (packHdr 3 7 0) == some (1,packHdr 1 7 0,0,1280)
#guard (childTrial false (packSplitHdr 2 Perceus.handleObjTag 1 2)).isNone
#guard (childTrial false (packHdr 2 7 0) true).isNone
#guard cloneTrial false 61 == some (1,packHdr 63 7 0,1344,1344)
#guard (cloneTrial false 62).isNone
#guard cloneTrial true 61 == some (1,packHdr 61 7 0,1344,1344)
#guard (cloneTrial false 0).isNone
#guard (cloneTrial false 0xffffffff).isNone

end Sinter.Runtime
