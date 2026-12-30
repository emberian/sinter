/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Allocator

set_option autoImplicit false
namespace Sinter.Runtime
open Sinter.Ir Trjitt.FastByteSlab

/-- The collector, arbitrary-precision helpers and process port occupy
    distinct call indices. Neither kind of magnitude is a scanned cell. -/
theorem extended_runtime_layout :
    procReturnPoolIdx + 1 = Perceus.NumLayout.len ∧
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
  let fn := runtimeFuncs[(if dup then procDupIdx else procDropLazyIdx).toNat]!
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

#trjitt_verify_axioms packed
#trjitt_verify_axioms shared_no_write

/-- #tooth A store that merely rewrites the same value is still a write. -/
theorem tooth_idempotent_write :
    readOnly [] (fun _ => 0) 2 [.sliceStore .w64 2 0 0 1 1 0, .ret .i64 0 2]
      (fun _ => 0) [] = none := rfl

#trjitt_verify_axioms tooth_idempotent_write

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
     | _, _ => false) = true := by decide +kernel

#trjitt_verify_axioms evalModulePredecoded_agrees_with_evalModule_on_alloc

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

#trjitt_verify_axioms tooth_scheduler_replay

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

#trjitt_verify_axioms effect_observed

/-! The packed loop bodies and lease operation are part of the gate.
    Check the actual register and edge bindings as well as the arithmetic. -/

open IncineratorFastInline in
theorem lease_pop_eval (m : UInt64) (nz : m ≠ 0) :
    (do
      let bit ← evalAlu .ctz64 m m
      let prev ← evalAlu .sub64 m 1
      let rest ← evalAlu .and64 m prev
      return (bit,rest)) = some ((popFreeBitBlsr m).1.toUInt64, (popFreeBitBlsr m).2) ∧
    testBit m (ctz64 m) = true ∧ testBit (popFreeBitBlsr m).2 (ctz64 m) = false := by
  obtain ⟨hit, clear, _⟩ := blsr_clears_ctz_and_preserves_others m nz
  refine ⟨?_,hit,clear⟩
  rw [IncineratorGc.evalAlu_ctz64]
  rfl

#trjitt_verify_axioms lease_pop_eval

private def blockOps (fn : SinterFunc) (i : Nat) : List SinterSlot :=
  ((fn.blockSlices.getD #[])[i]?).getD []

set_option maxRecDepth 65536 in
theorem packed_lease_pop :
    let fn := runtimeFuncs[procAllocIdx.toNat]!
    let inputs := fun (i : Nat) => fn.getArgs fn.blocks[i]!.paramsOff fn.blocks[i]!.paramsCnt
    (match inputs 12, inputs 15, (blockOps fn 15).take 5 with
     | some [seg], some [m,base], [.alu .ctz64 bit x y, .aluImm .sub64 prev z 1,
          .alu .and64 rest w u, .sliceStore .w64 _ v ptr val t off, .alu .or64 _ k b] =>
       x == m && y == m && z == m && w == m && u == prev &&
       v == heapViewId && ptr == seg && val == rest && t == fn.blocks[15]!.tokParam &&
       off == offLease && k == base && b == bit
     | _,_,_ => false) = true :=
  by decide +kernel

set_option maxRecDepth 65536 in
/-- A shared reset drains up to 64 items on a nonempty worklist.
    Both paths reload the header before testing the reference count.
    In both scans, the low count byte bounds the branch to the only
    child load. The argument slab passes the loaded word to lazy drop.
    Only the reserved zero-layout array tag selects the dynamic count.
    Both back edges carry the count unchanged. -/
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
    (blockOps d 2).drop 4 = [.sliceLoad .w64 true 25 0 24 22 0,
      .aluImm .lshr64 26 25 48,.aluImm .and64 27 26 255,
      .aluImm .lshr64 28 25 32,.const64 .i64 29 65533,.cmp .eq false 30 28 29,
      .brCond 30 3 6 0 4 6 3 22] ∧
    blockOps d 3 = [.sliceLoad .w64 true 31 0 24 5 8, .aluImm .add64 32 24 16, .br 4 9 3 5] ∧
    d.getArgs 6 11 = some [13,27,24,13,31,32,36,36,41,7,8] ∧
    d.getArgs d.blocks[4]!.paramsOff d.blocks[4]!.paramsCnt = some [6,7,8] ∧
    blockOps d 4 = [.observePt 61 9,.cmp .ult false 33 6 7,.brCond 33 5 12 0 6 12 0 9] ∧
    blockOps d 5 = [.aluImm .shl64 34 6 3,.alu .add64 35 8 34,
      .sliceLoad .w64 true 36 0 35 10 8,.call .i64 37 38 procSatbLogIdx 12 1 10,
      .call .i64 39 40 procDropLazyIdx 13 1 38,
      .aluImm .add64 41 6 1,.br 4 14 3 40] := by decide +kernel

#trjitt_verify_axioms packed_lease_pop
#trjitt_verify_axioms packed_scan_loops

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
    pressureTrial true = some (1280,1) ∧ pressureTrial false = none := by decide +kernel

#trjitt_verify_axioms tooth_pressure

/-- Compare the reference interpreter on the two linked entrypoints,
    including the untouched worklist and scheduler bytes. -/
private def sharedSample (idx : UInt16) : Option (UInt64 × Bool) := do
  let x := packSplitHdr 0 41 1 1
  let bs := (List.replicate 16 0 ++ [x,128,128] ++ List.replicate 15 0).flatMap wordBytes
  let heap := { (mkFreshHeapArenas 256 64)[0]! with bytes := ByteArray.mk ⟨bs⟩ }
  let views := #[heap,heap,heap]
  let some (.returned r v []) := evalModule 10 {allocatorModule with entryFunc := idx} [128] views
    | none
  return (r,v.toList.map (fun a => a.bytes.data.toList) == [bs,bs,bs])

set_option maxRecDepth 65536 in
theorem shared_interpreter :
    sharedSample procDupIdx = some (128,true) ∧
    sharedSample procDropLazyIdx = some (0,true) := by decide +kernel

#trjitt_verify_axioms shared_interpreter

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

/-- #tooth. Huge overflowing capacities passed to `mach_array_alloc` must trap cleanly
    (code 10) without wrapping `bytes` or `stop` and without mutating `offBumpPtr`. -/
private def overflowArrayTrap (cap : UInt64) : Bool :=
  let vs := mkFreshHeapArenas 2048 64
  match evalModule 160 { allocatorModule with entryFunc := Perceus.ArrayLayout.alloc } [cap] vs with
  | some (.trapped 10 vs' _) => vs'[0]!.readMasked .w64 true 0 offBumpPtr == heapDataStart
  | _ => false

set_option maxRecDepth 65536 in
theorem tooth_array_alloc_overflow_traps :
    overflowArrayTrap 0x2000000000000001 = true ∧
    overflowArrayTrap 0xffffffffffffffff = true := by decide +kernel

#trjitt_verify_axioms tooth_promote_refuses_local_child
#trjitt_verify_axioms tooth_array_alloc_overflow_traps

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

#trjitt_verify_axioms packed_barrier

/-- The native partition checker consumes the operation slab in block
    order. SSA dominance alone also admits scrambled block descriptors. -/
private def coversSlab (f : SinterFunc) : Bool :=
  let (stop,ok) := f.blocks.toList.foldl (fun (start,ok) b =>
    (b.endOp, ok && b.startOp == start && b.startOp < b.endOp)) (0,true)
  ok && stop == f.numOps

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem native_block_order : runtimeFuncs.toList.all coversSlab = true := by decide +kernel

#trjitt_verify_axioms native_block_order

end Sinter.Runtime
