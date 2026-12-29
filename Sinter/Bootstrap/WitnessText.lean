/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CheckNative

/-! Lean source literals for offline checking of concrete native images.
Only the emitter needs these printers. The checker imports the IR and witnesses. -/

set_option autoImplicit false

namespace Sinter.Bootstrap.WitnessText

open Sinter.Ir Sinter.Backend

private partial def chunkBytes (bs : List UInt8) : List (List UInt8) :=
  if bs.isEmpty then []
  else (bs.take 64) :: chunkBytes (bs.drop 64)

private def fmtByteList (bs : List UInt8) : String :=
  match chunkBytes bs with
  | [] => "[]"
  | chunks =>
    let strs := chunks.map fun c =>
      "([" ++ String.intercalate ", " (c.map fun b => toString b.toNat) ++ "] : List UInt8)"
    "(" ++ String.intercalate " ++ " strs ++ ")"

def fmtByteArray (ba : ByteArray) : String :=
  "ByteArray.mk { toList := " ++ fmtByteList ba.data.toList ++ " }"

private def fmtRegLoc (rl : RegLoc) : String :=
  match rl with
  | .physGpr p  => "RegLoc.physGpr " ++ toString p.toNat
  | .physSimd p => "RegLoc.physSimd " ++ toString p.toNat
  | .spill s    => "RegLoc.spill " ++ toString s.toNat
  | .spill128 s => "RegLoc.spill128 " ++ toString s.toNat
  | .erased     => "RegLoc.erased"

private def fmtPhysLoc (pl : PhysLoc) : String :=
  match pl with
  | .gpr r       => "PhysLoc.gpr " ++ toString r.toNat
  | .simd r      => "PhysLoc.simd " ++ toString r.toNat
  | .stackSlot d => "PhysLoc.stackSlot (" ++ toString d ++ ")"
  | .constVal v  => "PhysLoc.constVal " ++ toString v.toNat

private def fmtAllocPlan (ap : AllocPlan) : String :=
  let locsStr := "([" ++ String.intercalate ", " (ap.locs.toList.map fmtRegLoc) ++ "] : List RegLoc).toArray"
  let obsStr := "[" ++ String.intercalate ", " (ap.liveAtObs.map fun (oid, bid, pc, lr) =>
    let lrStr := "[" ++ String.intercalate ", " (lr.map fun (vr, rl) =>
      "(" ++ toString vr.toNat ++ ", " ++ fmtRegLoc rl ++ ")") ++ "]"
    "(" ++ toString oid.toNat ++ ", " ++ toString bid.toNat ++ ", " ++ toString pc.toNat ++ ", " ++ lrStr ++ ")") ++ "]"
  "{ numPhysUsed := " ++ toString ap.numPhysUsed.toNat ++
  ", numSimdUsed := " ++ toString ap.numSimdUsed.toNat ++
  ", numSpills := " ++ toString ap.numSpills.toNat ++
  ", numSpill128 := " ++ toString ap.numSpill128.toNat ++
  ", locs := " ++ locsStr ++
  ", liveAtObs := " ++ obsStr ++ " }"

private def fmtObsEntry (oe : ObserveEntry) : String :=
  let lmStr := "([" ++ String.intercalate ", " (oe.liveMap.toList.map fun (vr, pl) =>
    "(" ++ toString vr.toNat ++ ", " ++ fmtPhysLoc pl ++ ")") ++ "] : List (VReg × PhysLoc)).toArray"
  "{ obsId := " ++ toString oe.obsId.toNat ++
  ", blockId := " ++ toString oe.blockId.toNat ++
  ", opIdx := " ++ toString oe.opIdx.toNat ++
  ", nativeOff := " ++ toString oe.nativeOff.toNat ++
  ", liveMap := " ++ lmStr ++ " }"

def fmtX64Witness (w : X64.X64ModWitness) : String :=
  let fsStr := "([" ++ String.intercalate ", " (w.funcs.toList.map fun fw =>
    let boStr := "([" ++ String.intercalate ", " (fw.blkOffs.toList.map toString) ++ "] : List Nat).toArray"
    let sfStr := "([" ++ String.intercalate ", " (fw.shortFlags.toList.map fun (a, b) =>
      "(" ++ toString a ++ ", " ++ toString b ++ ")") ++ "] : List (Bool × Bool)).toArray"
    "{ alloc := " ++ fmtAllocPlan fw.alloc ++
    ", entryOff := " ++ toString fw.entryOff ++
    ", blkOffs := " ++ boStr ++
    ", shortFlags := " ++ sfStr ++ " }") ++ "] : List X64.X64FuncWitness).toArray"
  let obStr := "([" ++ String.intercalate ", " (w.observeTable.toList.map fmtObsEntry) ++ "] : List ObserveEntry).toArray"
  "{ funcs := " ++ fsStr ++ ", observeTable := " ++ obStr ++ " }"

def fmtArm64Witness (w : Arm64.Arm64ModWitness) : String :=
  let fsStr := "([" ++ String.intercalate ", " (w.funcs.toList.map fun fw =>
    let boStr := "([" ++ String.intercalate ", " (fw.blkOffs.toList.map toString) ++ "] : List Nat).toArray"
    "{ alloc := " ++ fmtAllocPlan fw.alloc ++
    ", entryOff := " ++ toString fw.entryOff ++
    ", blkOffs := " ++ boStr ++ " }") ++ "] : List Arm64.Arm64FuncWitness).toArray"
  let obStr := "([" ++ String.intercalate ", " (w.observeTable.toList.map fmtObsEntry) ++ "] : List ObserveEntry).toArray"
  "{ funcs := " ++ fsStr ++ ", observeTable := " ++ obStr ++ " }"

end Sinter.Bootstrap.WitnessText
