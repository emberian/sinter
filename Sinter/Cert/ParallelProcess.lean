/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.ResidentReplay
import Sinter.Core.ParallelScc

/-! Independent verification at the final linked addresses. Publication
still checks the complete text, observation order and all folded bodies. -/
set_option autoImplicit false
namespace Sinter.Cert.ParallelProcess
open Sinter.Ir Sinter.Backend Sinter.Core.ParallelScc

def wellFormed (jobs : Nat) (m : SinterModule) : Bool :=
  m.entryFunc.toNat < m.funcs.size &&
    (stripedMap jobs (WfFast.checkArray m.funcs) m.funcs.toList).all id

theorem wellFormed_eq (jobs : Nat) (m : SinterModule) :
    wellFormed jobs m = checkModuleWf m := by
  rw [wellFormed,stripedMap_eq,List.all_map,checkModuleWf_eq_fast]
  rfl

def decode (jobs : Nat) (m : SinterModule) : Option (Array DecodedFunc) :=
  (stripedMap jobs decodeNative m.funcs.toList).toArray.mapM id

theorem decode_eq (jobs : Nat) (m : SinterModule) :
    decode jobs m = m.funcs.mapM decodeNative := by
  rw [decode,stripedMap_eq,← Array.toList_map,Array.toArray_toList,Array.mapM_map]
  rfl

private abbrev Publish := NativeLayout → Option NativeLayout

/-- Only the first copy consumes space. An alias must match a whole
earlier body, including all block boundaries and its live maps. -/
private def place (fn : SinterFunc) (entry : Nat) (offsets : Array Nat)
    (part start : NativeLayout) : Option NativeLayout := do
  if entry == start.cursor then
    let bodies := ReplayedBody.mk entry fn.arity offsets part.obsRev part.text :: start.bodies
    return { cursor := part.cursor, text := start.text ++ part.text,
             obsRev := part.obsRev ++ start.obsRev, bodies }
  guard (decide (entry < start.cursor))
  let ⟨_,arity,labels,points,text⟩ ← start.bodies.find? (·.entry == entry)
  guard (arity == fn.arity && labels == offsets && points == part.obsRev && text == part.text)
  return {start with obsRev := part.obsRev ++ start.obsRev}

private theorem private_eq (fn : SinterFunc) (t : Templates) (l : NativeLayout)
    (windows : Option (Array (List SinterSlot))) :
    (layoutPrivate fn t {cursor := t.entry} windows).bind
      (fun part => place fn t.entry t.offsets part l) = layoutPrivate fn t l windows := by
  unfold layoutPrivate
  cases layoutFunc fn t {cursor := t.entry} windows with
  | none => rfl
  | some part =>
    have empty : ByteArray.empty ++ part.text = part.text := by
      apply ByteArray.ext
      simp
    simp only [Option.bind_eq_bind,Option.bind_some,beq_self_eq_true,ite_true,
      empty,List.append_nil]
    rfl

private theorem step_eq (os : Array Nat) (m : SinterModule) (w : X64.X64ModWitness)
    (l : NativeLayout) (i : Nat) (fn : SinterFunc) (fw : X64.X64FuncWitness)
    (hf : m.funcs[i]? = some fn) (hw : w.funcs[i]? = some fw) :
    (stepX64Cached os (fun _ _ => replayData fn) true m w {cursor := fw.entryOff} i).bind
      (fun part => place fn fw.entryOff fw.blkOffs part l) =
      stepX64Cached os (fun _ => replayData) true m w l i := by
  simp only [stepX64Cached,withReplay,hf,hw,Option.bind_eq_bind,Option.bind_some,ite_true]
  cases (guard (fw.shortFlags.size == fn.blocks.size) : Option Unit) with
  | none => rfl
  | some u => exact private_eq ..

/-- The worker shares one independently decoded row between the allocation
check and instruction replay. A rejected row cannot publish any bytes. -/
private def prepare (os : Array Nat) (m : SinterModule) (w : X64.X64ModWitness)
    (port : Nat) (text : List UInt8) (i : Nat) : Option Publish := do
  let fn ← m.funcs[i]?
  let fw ← w.funcs[i]?
  guard (Core.preservesPin false fw.alloc)
  if i == port then
    return fun l => do
      guard (fn.name == "mach_process" && fn.arity == 3 && fw.entryOff == l.cursor &&
        fw.blkOffs.isEmpty && fw.shortFlags.isEmpty)
      let bytes := X64.processBridge.view ++ text
      return { l with cursor := l.cursor + bytes.length, text := l.text ++ ⟨bytes.toArray⟩ }
  let data := replayData fn
  guard (checkStorage fn fw.alloc 9 12 data)
  let part ← stepX64Cached os (fun _ _ => data) true m w {cursor := fw.entryOff} i
  return place fn fw.entryOff fw.blkOffs part

private def publish (l : NativeLayout) (job : Option Publish) := job.bind (· l)

private theorem publish_eq (os : Array Nat) (m : SinterModule) (w : X64.X64ModWitness)
    (port : Nat) (text : List UInt8) (l : NativeLayout) (i : Nat) :
    publish l (prepare os m w port text i) = (do
      let fn ← m.funcs[i]?
      let fw ← w.funcs[i]?
      guard (Core.preservesPin false fw.alloc)
      if i == port then
        guard (fn.name == "mach_process" && fn.arity == 3 && fw.entryOff == l.cursor &&
          fw.blkOffs.isEmpty && fw.shortFlags.isEmpty)
        let bytes := X64.processBridge.view ++ text
        return { l with cursor := l.cursor + bytes.length, text := l.text ++ ⟨bytes.toArray⟩ }
      guard (checkAllocNonAliasing fn fw.alloc 9 12)
      stepX64Cached os (fun _ => replayData) true m w l i) := by
  unfold publish prepare
  cases hf : m.funcs[i]? with
  | none => rfl
  | some fn =>
    cases hw : w.funcs[i]? with
    | none => rfl
    | some fw =>
      simp only [Option.bind_eq_bind,Option.bind_some,checkAllocNonAliasing]
      cases (guard (Core.preservesPin false fw.alloc) : Option Unit) with
      | none => rfl
      | some u =>
        simp only [Option.bind_some]
        split
        · rfl
        · rw [← step_eq os m w l i fn fw hf hw]
          simp only [Option.bind_assoc]
          rfl

def checkHeap (jobs : Nat) (p : Perceus.HeapProgram) (_wf : checkModuleWf p.ir = true) (port : Nat)
    (text : List UInt8) (code : ByteArray) (w : X64.X64ModWitness) : Bool :=
  let m := p.ir
  let os := offsetsX64 true m w
  w.funcs.size == m.funcs.size && port < m.funcs.size && !text.isEmpty &&
  code.size < 2147483648 && w.observeTable.all (fun oe => oe.nativeOff.toNat ≤ code.size) &&
  checkLayout ((stripedMap jobs (prepare os m w port text) (List.range m.funcs.size)).foldlM
    publish {}) code w.observeTable

theorem checkHeap_eq (jobs : Nat) (p : Perceus.HeapProgram) (wf : checkModuleWf p.ir = true)
    (port : Nat) (text : List UInt8) (code : ByteArray) (w : X64.X64ModWitness) :
    checkHeap jobs p wf port text code w = checkHeapProcessX64 p wf port text code w := by
  simp only [checkHeap,stripedMap_eq,List.foldlM_map,publish_eq]
  rfl

/- Plain layouts thread the cursor through the instruction walk. Compute
the live sets and validate every allocation in parallel, then reuse each
checked row in the original ordered walk. -/
private abbrev Step := (Nat → SinterFunc → ReplayData) → NativeLayout → Nat → Option NativeLayout

private def plain {α : Type} (m : SinterModule) (rows : Array α)
    (entry : α → Nat) (plan : α → AllocPlan) (ng nv : Nat) (step : Step)
    (port : Nat) (text : List UInt8) (i : Nat) : Option Publish := do
  let fn ← m.funcs[i]?
  let fw ← rows[i]?
  if i == port then
    return fun l => do
      guard (fn.name == "mach_process" && fn.arity == 3 && entry fw == l.cursor)
      return {l with cursor := l.cursor + text.length, text := l.text ++ ⟨text.toArray⟩}
  let data := replayData fn
  guard (checkStorage fn (plan fw) ng nv data)
  return fun l => step (fun _ _ => data) l i

private theorem plain_eq {α : Type} (m : SinterModule) (rows : Array α)
    (entry : α → Nat) (plan : α → AllocPlan) (ng nv : Nat) (step : Step)
    (port : Nat) (text : List UInt8) (l : NativeLayout) (i : Nat)
    (same : ∀ fn, m.funcs[i]? = some fn →
      step (fun _ _ => replayData fn) l i = step (fun _ => replayData) l i) :
    publish l (plain m rows entry plan ng nv step port text i) = (do
      let fn ← m.funcs[i]?
      let fw ← rows[i]?
      if i == port then
        guard (fn.name == "mach_process" && fn.arity == 3 && entry fw == l.cursor)
        return {l with cursor := l.cursor + text.length, text := l.text ++ ⟨text.toArray⟩}
      guard (checkAllocNonAliasing fn (plan fw) ng nv)
      step (fun _ => replayData) l i) := by
  unfold publish plain
  cases hf : m.funcs[i]? with
  | none => rfl
  | some fn =>
    cases rows[i]? with
    | none => rfl
    | some fw =>
      simp only [Option.bind_eq_bind,Option.bind_some]
      split
      · rfl
      · rw [← same fn hf]
        simp only [Option.bind_assoc]
        rfl

def checkX64 (jobs : Nat) (m : SinterModule) (_wf : checkModuleWf m = true)
    (port : Nat) (text : List UInt8)
    (code : ByteArray) (w : X64.X64ModWitness) : Bool :=
  let os := offsetsX64 false m w
  let job := plain m w.funcs (·.entryOff) (·.alloc) 10 12
    (fun fetch => stepX64Cached os fetch false m w) port text
  w.funcs.size == m.funcs.size && port < m.funcs.size && !text.isEmpty &&
  w.observeTable.all (fun oe => oe.nativeOff.toNat ≤ code.size) &&
  checkLayout ((stripedMap jobs job (List.range m.funcs.size)).foldlM publish {}) code w.observeTable

theorem checkX64_eq (jobs : Nat) (m : SinterModule) (wf : checkModuleWf m = true)
    (port : Nat) (text : List UInt8) (code : ByteArray) (w : X64.X64ModWitness) :
    checkX64 jobs m wf port text code w = checkNativeModuleProcessX64 m wf port text code w := by
  have eq := fun (l : NativeLayout) (i : Nat) =>
    plain_eq m w.funcs (·.entryOff) (·.alloc) 10 12
      (fun fetch => stepX64Cached (offsetsX64 false m w) fetch false m w) port text l i
      (by intro fn hf; simp only [stepX64Cached,withReplay,hf,Option.bind_eq_bind,Option.bind_some])
  simp only [checkX64,stripedMap_eq,List.foldlM_map,eq]
  rfl

def checkArm64 (jobs : Nat) (m : SinterModule) (_wf : checkModuleWf m = true)
    (port : Nat) (text : List UInt8)
    (code : ByteArray) (w : Arm64.Arm64ModWitness) : Bool :=
  let os := offsetsArm64 false m w
  let job := plain m w.funcs (·.entryOff) (·.alloc) 16 16
    (fun fetch => stepArm64Cached os fetch false m w) port text
  w.funcs.size == m.funcs.size && port < m.funcs.size && !text.isEmpty && text.length % 4 == 0 &&
  w.observeTable.all (fun oe => oe.nativeOff.toNat ≤ code.size) &&
  checkLayout ((stripedMap jobs job (List.range m.funcs.size)).foldlM publish {}) code w.observeTable

theorem checkArm64_eq (jobs : Nat) (m : SinterModule) (wf : checkModuleWf m = true)
    (port : Nat) (text : List UInt8) (code : ByteArray) (w : Arm64.Arm64ModWitness) :
    checkArm64 jobs m wf port text code w = checkNativeModuleProcessArm64 m wf port text code w := by
  have eq := fun (l : NativeLayout) (i : Nat) =>
    plain_eq m w.funcs (·.entryOff) (·.alloc) 16 16
      (fun fetch => stepArm64Cached (offsetsArm64 false m w) fetch false m w) port text l i
      (by intro fn hf; simp only [stepArm64Cached,withReplay,hf,Option.bind_eq_bind,Option.bind_some])
  simp only [checkArm64,stripedMap_eq,List.foldlM_map,eq]
  rfl

end Sinter.Cert.ParallelProcess
