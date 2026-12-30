/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.RegAlloc
import Sinter.Opt.PruneRuntime

set_option autoImplicit false
namespace Sinter.Backend
open Sinter.Ir

/-- The same partial image feeds ordinary emission and suffix emission.
    Targets include any public-to-internal heap entry adjustment. -/
structure NativeImage (W : Type) where
  buf : CodeBuf := CodeBuf.empty 0
  funcs : Array W := #[]
  targets : Array Nat := #[]
  blocks : Array (Array Nat) := #[]

/-- Local branches are final. Function fixups still name the unpruned
    runtime. The opcode lives in the bytes (x86) or imm26 kind (ARM). -/
structure RuntimeTemplate (W : Type) where
  buf : CodeBuf
  witness : W
  target : Nat
  blocks : Array Nat

def NativeImage.template {W} (img : NativeImage W) : Option (RuntimeTemplate W) := do
  guard (img.funcs.size == 1)
  let (calls, localFixes) := img.buf.fixups.partition fun f =>
    match f.target with | .func _ => true | _ => false
  let buf ← CodeBuf.resolve { img.buf with fixups := localFixes } #[] img.blocks
  return ⟨{ buf with fixups := calls }, ← img.funcs[0]?, ← img.targets[0]?, ← img.blocks[0]?⟩

def spliceRuntime {W} (p : Opt.RuntimeSlice) (fetch : Nat → Option (RuntimeTemplate W))
    (rebase : W → Nat → Array Nat → W) : Option (NativeImage W) := do
  let mut bytes := ByteArray.emptyWithCapacity 16384
  let mut calls := #[]
  let mut obs := #[]
  let mut targets := #[]
  let mut funcs := #[]
  let mut blocks := #[]
  for i in [:p.rtCount] do
    let orig := (← p.oldIds[i]?).toNat
    let t ← fetch orig
    let off := bytes.size
    bytes := bytes ++ t.buf.bytes
    let offsets := t.blocks.map (· + off)
    blocks := blocks.push offsets
    funcs := funcs.push (rebase t.witness off offsets)
    targets := targets.push (off + t.target)
    for fix in t.buf.fixups do
      let .func old := fix.target | none
      let dest ← p.relocate? old
      guard (dest < p.rtCount)
      calls := calls.push { fix with offset := off + fix.offset, target := .func dest }
    for row in t.buf.obs do
      let pc := off + row.nativeOff.toNat
      guard (pc < 4294967296)
      obs := obs.push { row with nativeOff := pc.toUInt32 }
  let buf ← CodeBuf.resolve ⟨bytes,calls,obs⟩ targets blocks
  return ⟨buf,funcs,targets,blocks⟩

end Sinter.Backend
