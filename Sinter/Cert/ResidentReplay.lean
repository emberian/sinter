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

def replayOnce {W : Type} (check : ByteArray → W → Bool) :
    IO ((code : ByteArray) → W → IO (Option { w // check code w = true })) := do
  let previous ← IO.mkRef (none : Option (Accepted check))
  return fun code w => do
    if let some old ← previous.get then
      if eq : code == old.code then
        return some ⟨old.witness, by rw [beq_iff_eq.mp eq]; exact old.accepted⟩
    if ok : check code w then
      previous.set (some ⟨code,w,ok⟩)
      return some ⟨w,ok⟩
    return none

open Sinter.Ir Sinter.Backend

/-- A process port replaces a trap stub. Replay all other functions at
    their actual offsets and require the exact port bytes at its entry.
    This checks placement, not the semantics of Linux system calls. -/
def checkNativeModuleProcessX64 (m : SinterModule) (_wf : checkModuleWf m = true)
    (port : Nat) (text : List UInt8) (code : ByteArray) (w : X64.X64ModWitness) : Bool :=
  w.funcs.size == m.funcs.size && port < m.funcs.size && !text.isEmpty &&
  w.observeTable.all (fun oe => oe.nativeOff.toNat ≤ code.size) &&
  checkLayout ((List.range m.funcs.size).foldlM (init := {}) fun l i => do
    let fn ← m.funcs[i]?
    let fw ← w.funcs[i]?
    if i == port then
      guard (fn.name == "mach_process" && fn.arity == 3 && fw.entryOff == l.cursor)
      return { l with cursor := l.cursor + text.length, revChunks := text :: l.revChunks }
    guard (checkAllocNonAliasing fn fw.alloc 10 12)
    layoutX64Step m w l i) code w.observeTable

end Sinter.Cert
