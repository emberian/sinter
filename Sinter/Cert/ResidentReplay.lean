/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CheckNative

/-! An incremental job may keep the certificate for one immutable IR.
    Reuse requires equality of the entire newly emitted machine text.
    Return the checked witness itself, never a replacement witness. -/
set_option autoImplicit false
namespace Sinter.Cert

structure Accepted {W : Type} (check : ByteArray → W → Bool) where
  code : ByteArray
  witness : W
  accepted : check code witness = true

abbrev ReplayCheck {W : Type} (check : ByteArray → W → Bool) :=
  (code : ByteArray) → (w : W) → IO {v : Bool // v = check code w}

def replayOnceUsing {W : Type} (check : ByteArray → W → Bool) (run : ReplayCheck check) :
    IO ((code : ByteArray) → W → IO (Option { w // check code w = true })) := do
  let previous ← IO.mkRef (none : Option (Accepted check))
  return fun code w => do
    if let some old ← previous.get then
      if eq : code == old.code then
        return some ⟨old.witness, by rw [beq_iff_eq.mp eq]; exact old.accepted⟩
    let result ← run code w
    if hit : result.val then
      have ok := result.property.symm.trans hit
      previous.set (some ⟨code,w,ok⟩)
      return some ⟨w,ok⟩
    return none

def replayOnce {W : Type} (check : ByteArray → W → Bool) :=
  replayOnceUsing check fun code w => pure ⟨check code w,rfl⟩

open Sinter.Ir Sinter.Backend

/-- A process port replaces a trap stub. Replay all other functions at
    their actual offsets and require the exact port bytes at its entry.
    This checks placement, not the semantics of Linux system calls. -/
def checkNativeModuleProcessX64 (m : SinterModule) (_wf : checkModuleWf m = true)
    (port : Nat) (text : List UInt8) (code : ByteArray) (w : X64.X64ModWitness) : Bool :=
  let offsets := offsetsX64 false m w
  w.funcs.size == m.funcs.size && port < m.funcs.size && !text.isEmpty &&
  w.observeTable.all (fun oe => oe.nativeOff.toNat ≤ code.size) &&
  checkLayout ((List.range m.funcs.size).foldlM (init := {}) fun l i => do
    let fn ← m.funcs[i]?
    let fw ← w.funcs[i]?
    if i == port then
      guard (fn.name == "mach_process" && fn.arity == 3 && fw.entryOff == l.cursor)
      return { l with cursor := l.cursor + text.length, text := l.text ++ ⟨text.toArray⟩ }
    guard (checkAllocNonAliasing fn fw.alloc 10 12)
    stepX64Cached offsets (fun _ => replayData) false m w l i) code w.observeTable

/-- Replay each ARM procedure at its linked offset, including the precise
extent of the aligned Darwin port. -/
def checkNativeModuleProcessArm64 (m : SinterModule) (_wf : checkModuleWf m = true)
    (port : Nat) (text : List UInt8) (code : ByteArray) (w : Arm64.Arm64ModWitness) : Bool :=
  let offsets := offsetsArm64 false m w
  w.funcs.size == m.funcs.size && port < m.funcs.size && !text.isEmpty && text.length % 4 == 0 &&
  w.observeTable.all (fun oe => oe.nativeOff.toNat ≤ code.size) &&
  checkLayout ((List.range m.funcs.size).foldlM (init := {}) fun l i => do
    let fn ← m.funcs[i]?
    let fw ← w.funcs[i]?
    if i == port then
      guard (fn.name == "mach_process" && fn.arity == 3 && fw.entryOff == l.cursor)
      return {l with cursor := l.cursor + text.length, text := l.text ++ ⟨text.toArray⟩}
    guard (checkAllocNonAliasing fn fw.alloc 16 16)
    stepArm64Cached offsets (fun _ => replayData) false m w l i) code w.observeTable

/-- The port has a fixed ABI bridge followed by the original port bytes.
    Its code is excluded from the set of shareable procedures. -/
def checkHeapProcessX64 (p : Perceus.HeapProgram) (_wf : checkModuleWf p.ir = true)
    (port : Nat) (text : List UInt8) (code : ByteArray) (w : X64.X64ModWitness) : Bool :=
  let m := p.ir
  -- Compute the module call map once, before entering the row fold.
  let offsets := offsetsX64 true m w
  w.funcs.size == m.funcs.size && port < m.funcs.size && !text.isEmpty &&
  code.size < 2147483648 && w.observeTable.all (fun oe => oe.nativeOff.toNat ≤ code.size) &&
  checkLayout ((List.range m.funcs.size).foldlM (init := {}) fun l i => do
    let fn ← m.funcs[i]?
    let fw ← w.funcs[i]?
    guard (Core.preservesPin false fw.alloc)
    if i == port then
      guard (fn.name == "mach_process" && fn.arity == 3 && fw.entryOff == l.cursor &&
        fw.blkOffs.isEmpty && fw.shortFlags.isEmpty)
      let bytes := X64.processBridge.view ++ text
      return { l with cursor := l.cursor + bytes.length, text := l.text ++ ⟨bytes.toArray⟩ }
    guard (checkAllocNonAliasing fn fw.alloc 9 12)
    stepX64Cached offsets (fun _ => replayData) true m w l i) code w.observeTable

end Sinter.Cert
