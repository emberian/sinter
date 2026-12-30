/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.Elf64Host
import Sinter.Perceus.Anf
import Sinter.Frontend.OleanGraph

open Sinter.Frontend.OleanPlugin Sinter.Object.Elf64Host

/-- Exercise a real compiler component through the same two-buffer ABI.
    The first buffer supplies the entry offset via its size. -/
def compilerHeader (input _ : ByteArray) : ByteArray :=
  let img := writeHostElf64So [] input
  let b := (Sinter.Backend.CodeBuf.empty 64).put (img.extract 0 64)
  (b.patchU32LE 24 input.size.toUInt32).bytes

def roundTripHeader (input fallback : ByteArray) : ByteArray :=
  match parseOleanV4Header input with
  | none => fallback
  | some h => encodeOleanV4Header h

def countConstants (input fallback : ByteArray) : ByteArray :=
  match decodeOleanModuleData input with
  | .error _ => fallback
  | .ok m => (toString m.constCount).toUTF8

def checkImage (input _ : ByteArray) : ByteArray :=
  ByteArray.empty.push (if checkStandaloneHostElf64 input then 1 else 0)

/-- The native host checks pointer identity for the unique case and the
    original payload for the shared case, through actual CodeBuf methods. -/
def editBuffer (input suffix : ByteArray) : ByteArray :=
  let b : Sinter.Backend.CodeBuf := { bytes := input }
  let b := b.pushU32LE 0
  let b := b.patchU32LE (b.size - 4) 0xdeadbeef
  (b.put suffix).bytes

/-- Exercise the actual compiler's multiplier construction at native width. -/
def multiplier (input fallback : ByteArray) : ByteArray :=
  let d := input.size
  match Sinter.Perceus.LowerM.wordReciprocal d.toUInt64 d.log2 with
  | some m => ((Sinter.Backend.CodeBuf.empty 8).pushU64LE m).bytes
  | none => fallback
