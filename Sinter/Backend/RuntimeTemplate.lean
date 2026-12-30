/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.RegAlloc
import Sinter.Backend.Fold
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

/-- Keep public symbols and the already-linked runtime at distinct addresses.
    Internal entries are addressed solely by direct relocations. -/
structure FoldPolicy where
  fixed : Nat := 0
  exports : List Nat := []

/-- Streaming version of Layout.foldIdenticalProcs for a pinned image.
    Resolve local jumps before comparing procedures. Their displacements
    are invariant under translation. Global targets remain symbolic until
    after packing. Require identical relative observation PCs, identifiers
    and complete live maps. Keep a row for every original observation. -/
def NativeImage.foldIdenticalProcs {W : Type} (img : NativeImage W) (m : SinterModule)
    (policy : FoldPolicy) (entry : W → Nat) (rebase : W → Nat → Array Nat → W) :
    Option (NativeImage W) := do
  let (calls,locals) := img.buf.fixups.partition fun f =>
    match f.target with | .func _ => true | _ => false
  let src ← CodeBuf.resolve { img.buf with fixups := locals } #[] img.blocks
  let mut out := CodeBuf.empty src.size
  let mut funcs := #[]
  let mut targets := #[]
  let mut blocks := #[]
  let mut seen : Std.HashMap (UInt8 × Nat × Core.Layout.Key) (Nat × Array ObserveEntry) := {}
  let mut ci := 0
  let mut oi := 0
  for i in [:img.funcs.size] do
    let fw ← img.funcs[i]?
    let fn ← m.funcs[i]?
    let start := entry fw
    let stop := (img.funcs[i+1]?.map entry).getD src.size
    guard (start < stop && stop ≤ src.size)
    let delta := (← img.targets[i]?) - start
    let labels := (← img.blocks[i]?).map (· - start)
    let mut fixes := #[]
    for j in [ci:calls.size] do
      let f := calls[j]!
      if f.offset ≥ stop then break
      guard (start ≤ f.offset && f.offset + 4 ≤ stop)
      fixes := fixes.push { f with offset := f.offset - start }
      ci := ci + 1
    let mut obs : Array ObserveEntry := #[]
    for j in [oi:src.obs.size] do
      let row := src.obs[j]!
      if row.nativeOff.toNat ≥ stop then break
      guard (row.nativeOff.toNat ≥ start)
      obs := obs.push { row with nativeOff := (row.nativeOff.toNat - start).toUInt32 }
      oi := oi + 1
    let piece : CodeBuf := ⟨src.bytes.extract start stop,fixes,#[]⟩
    let mut pc := out.size
    if i ≥ policy.fixed && !policy.exports.contains i then
      if let some k := Core.Layout.normalize i piece labels.toList then
        let key := (fn.arity,delta,k)
        if let some (earlier,points) := seen[key]? then
          if points == obs then pc := earlier
        else seen := seen.insert key (pc,obs)
    for row in obs do
      let pos := pc + row.nativeOff.toNat
      guard (pos < 4294967296)
      out := { out with obs := out.obs.push {row with nativeOff := pos.toUInt32} }
    if pc == out.size then
      out := { out with bytes := out.bytes ++ piece.bytes }
      for f in fixes do
        out := { out with fixups := out.fixups.push { f with offset := pc + f.offset } }
    let offsets := labels.map (pc + ·)
    funcs := funcs.push (rebase fw pc offsets)
    targets := targets.push (pc + delta)
    blocks := blocks.push offsets
  guard (ci == calls.size && oi == src.obs.size)
  return ⟨out,funcs,targets,blocks⟩

end Sinter.Backend
