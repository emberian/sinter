-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.ProcBuilder
import Sinter.Runtime.FlightLayout
import Sinter.Perceus.Anf

/-! SSA probes for the single-domain executable ABI. The fast and
out-of-line allocator paths call the same accounting procedures. -/
set_option autoImplicit false
namespace Sinter.Runtime.Flight
open Sinter.Ir Sinter.Perceus AllocBuildM

private def change (p : VReg) (off : UInt32) (delta : VReg) (subtract := false) :
    AllocBuildM VReg := do
  let value ← alu (if subtract then .sub64 else .add64) (← load64 0 p off) delta
  store64 0 p value off
  return value

private def peak (p : VReg) (off : UInt32) (value : VReg) : AllocBuildM Unit := do
  let old ← load64 0 p off
  store64 0 p (← sel (← cmp .ugt value old) value old) off

def count (e : Event) (amount : VReg) : AllocBuildM Unit := do
  let _ ← change (← constI64 0) e.offset amount
  pure ()

def tick (e : Event) : AllocBuildM Unit := do count e (← constI64 1)

private def charge (p bytes one : VReg) (allocating : Bool) : AllocBuildM Unit := do
  let b ← change p Field.liveBytes.offset bytes (!allocating)
  let c ← change p Field.liveCells.offset one (!allocating)
  if allocating then
    peak p Field.peakBytes.offset b
    peak p Field.peakCells.offset c
  let _ ← change p (if allocating then Field.allocatedBytes else Field.freedBytes).offset bytes
  let _ ← change p (if allocating then Field.allocatedCells else Field.freedCells).offset one
  pure ()

/-- Fixed cells cost their slab stride, including internal padding. Buffers
cost their header, size, capacity and reserved physical words, even when
backed by a small slab. A buffer belongs to exactly one row. -/
private def account (shift buffer words : VReg) (allocating : Bool) : AllocBuildM Unit := do
  let one ← constI64 1
  let fixed ← aluI .sub64 shift 4
  let classId ← sel buffer (← constI64 9) fixed
  let bytes ← sel buffer (← aluI .shl64 words 3) (← alu .shl64 one shift)
  let p ← aluI .add64 (← aluI .shl64 classId 6) rows
  charge p bytes one allocating
  -- Class peaks need not occur at the same instant.
  charge (← constI64 total.toUInt64) bytes one allocating
  endRet one

def recordAlloc := buildProc "profile_alloc" 3 do
  let b ← reserveBlock [.i64,.i64,.i64]
  enterBlock b
  let tag := b.params[1]!
  count .pap (← cmp .eq tag (← constI64 closureObjTag.toUInt64))
  let buffer ← cmp .eq tag (← constI64 arrayObjTag.toUInt64)
  account b.params[0]! buffer (← aluI .add64 b.params[2]! 1) true

def recordFree := buildProc "profile_free" 2 do
  let b ← reserveBlock [.i64,.i64]
  let dynamic ← reserveBlock
  let finish ← reserveBlock [.i64]
  enterBlock b
  let p := b.params[1]!
  let hdr ← load64 0 p
  let tag ← aluI .and64 (← aluI .lshr64 hdr 32) 65535
  let isTag := fun (t : UInt16) => do cmp .eq tag (← constI64 t.toUInt64)
  let packed ← isTag byteArrayTag
  let arrays ← alu .or64 packed (← isTag arrayObjTag)
  let big ← alu .or64 (← isTag bigNatObjTag) (← isTag bigNegObjTag)
  let raw ← isTag rawArrayObjTag
  let zero ← constI64 0
  -- A file handle shares the raw-array tag but has one scanned field.
  let scan ← aluI .and64 (← aluI .lshr64 hdr 48) 255
  let buffer ← alu .and64 (← cmp .eq scan zero) (← alu .or64 raw (← alu .or64 arrays big))
  endBrCond buffer dynamic [] finish [zero]
  enterBlock dynamic
  let cap ← load64 0 p ArrayLayout.capOff
  let packedWords ← aluI .lshr64 (← aluI .add64 cap 7) 3
  let rawWords ← alu .mul64 cap (← aluI .lshr64 hdr 56)
  let words ← sel packed packedWords (← sel raw rawWords cap)
  endBr finish [← aluI .add64 words 3]
  enterBlock finish
  account b.params[0]! buffer finish.params[0]! false

def recordQueue := buildProc "profile_queue" 1 do
  let b ← reserveBlock [.i64]
  enterBlock b
  peak (← constI64 0) Event.queuePeak.offset b.params[0]!
  endRet b.params[0]!

/-- Count every entry, including runtime-to-runtime calls and launch
decimal parsing. Keep the original indices as the public ABI. -/
def withProbes (rt : Array SinterFunc) : Array SinterFunc := Id.run do
  let mut fs := rt ++ #[recordAlloc,recordFree,recordQueue]
  for (op,e) in ([(.add,.add),(.mul,.mul),(.div,.div),(.mod,.mod)] : List (NumOp × Event)) do
    let i := (NumLayout.index op).toNat
    let fn := fs[i]!
    let impl := fs.size.toUInt16
    let wrapper := buildProc fn.name 2 do
      let b ← reserveBlock [.i64,.i64]
      enterBlock b
      tick e
      endTailCall impl b.params
    fs := (fs.set! i wrapper).push {fn with name := fn.name ++ "_body"}
  return fs

end Sinter.Runtime.Flight
