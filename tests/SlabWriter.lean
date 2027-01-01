/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.SsaCore

/-! Run with `lake env lean --run tests/SlabWriter.lean`. Check the published
    bytes independently of the decode witness held by the builder. -/
set_option autoImplicit false
open Sinter.Ir

private def checkSlab (n : Nat) : IO Unit := do
  let xs := (Array.range n).map fun i =>
    if i % 7 == 6 then SinterSlot.atomicCas64 i.toUInt16 1 .seqCst 4 5 6 7 0xffed 0xabcdef12
    else SinterSlot.const64 .i64 i.toUInt16 (UInt64.ofNat i * 0x1122334455667789)
  let args := (Array.range n).map fun i => (i * 31407).toUInt16
  let f := SinterFunc.ofSlots "slab" 0 .i64 #[] #[] xs args
  let bytes : ByteArray := ⟨⟨args.toList.flatMap fun (r : VReg) =>
    [r.toUInt8, (r >>> 8).toUInt8]⟩⟩
  unless f.opsSlab == SinterFunc.encodeOps xs.toList && f.argsSlab == bytes &&
      f.decodeAllSlots == some xs.toList && f.opExt == SinterSlot.extensions xs do
    throw (IO.userError s!"serialization mismatch at {n}")
  if n ≤ 513 then
    let raw := {f with decoded := .raw}
    unless raw.decodeAllSlots == some xs.toList do
      throw (IO.userError s!"raw decode mismatch at {n}")
  if n > 0 then
    let last := (n - 1).toUInt16
    unless f.getArgs last 1 == some [args[n - 1]!] && (f.getArgs last 2).isNone do
      throw (IO.userError s!"incorrect last argument at {n}")

def main : IO Unit := do
  [0,1,2,7,47,255,256,513,8191,65536].forM checkSlab
  IO.println "PASS operation and argument slabs, extension fields, cached and raw decode"
