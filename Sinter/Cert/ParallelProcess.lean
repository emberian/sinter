/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.ResidentReplay
import Sinter.Cert.RuntimeReplay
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

/-- One compilation owns the checked rows. Both the decomposition and
    its acceptance bit are tied to this exact module by erased proofs. -/
structure Inspection (m : SinterModule) where
  replay : ModuleReplay m
  ok : Bool
  exactCheck : ok = checkModuleWf m

private def inspectRow (mods : Array SinterFunc) (fn : SinterFunc) :=
  let d := replayData fn
  ((fn,d),ModuleReplay.verifyRow mods fn d)

private theorem rowCheck (mods : Array SinterFunc) (fn : SinterFunc) :
    (inspectRow mods fn).2 = checkFuncWf mods fn := by
  simp only [inspectRow,ModuleReplay.verifyRow_eq,← WfFast.checkFuncSlices_eq_replay]
  rfl

/-- The independent live-set solver and the allocator's point analysis
    stay distinct. Each result is available to later consumers. -/
def inspect (jobs : Nat) (m : SinterModule) : Inspection m :=
  let work := stripedMap jobs (inspectRow m.funcs) m.funcs.toList
  let rows := (work.map Prod.fst).toArray
  let ok := m.entryFunc.toNat < m.funcs.size && work.all Prod.snd
  ⟨⟨rows, by
      simp only [rows,work,stripedMap_eq,List.map_map,← Array.toList_map,Array.toArray_toList,Array.map_map]
      rfl, 0, by simp⟩,
    ok,by simp only [ok,work,stripedMap_eq,List.all_map,Function.comp_def,rowCheck,checkModuleWf]⟩

/-- Optional evidence is usable only at the same module and ordinal. -/
def rowAt (m : SinterModule) (rows : Option (ModuleReplay m)) (i : Nat) :
    Option ((f : SinterFunc) × {d : ReplayData // d = replayData f}) :=
  match h : m.funcs[i]? with
  | none => none
  | some f =>
    match rows with
    | none => some ⟨f,replayData f,rfl⟩
    | some r => some ⟨f,r.fetch i f,r.fetch_eq h⟩

theorem rowAt_eq (m : SinterModule) (rows : Option (ModuleReplay m)) (i : Nat) :
    rowAt m rows i = m.funcs[i]?.map (fun f => ⟨f,replayData f,rfl⟩) := by
  unfold rowAt
  split
  · next h => rw [h]; rfl
  · next f h =>
    conv => rhs; rw [h]
    cases rows with
    | none => rfl
    | some r => simp [r.fetch_eq h]

def decode (jobs : Nat) (m : SinterModule) : Option (Array DecodedFunc) :=
  (stripedMap jobs decodeNative m.funcs.toList).toArray.mapM id

theorem decode_eq (jobs : Nat) (m : SinterModule) :
    decode jobs m = m.funcs.mapM decodeNative := by
  rw [decode,stripedMap_eq,← Array.toList_map,Array.toArray_toList,Array.mapM_map]
  rfl

private abbrev Publish := NativeLayout → Option NativeLayout

private theorem step_eq (heap : Bool) (os : Array Nat) (m : SinterModule) (w : X64.X64ModWitness)
    (l : NativeLayout) (i : Nat) (fn : SinterFunc) (fw : X64.X64FuncWitness)
    (hf : m.funcs[i]? = some fn) (hw : w.funcs[i]? = some fw) :
    (stepX64Cached os (fun _ _ => replayData fn) heap m w {cursor := fw.entryOff} i).bind
      (fun part => Replay.place heap l ⟨fw.entryOff,fn.arity,fw.blkOffs,part⟩) =
      stepX64Cached os (fun _ => replayData) heap m w l i := by
  simp only [stepX64Cached,withReplay,hf,hw,Option.bind_eq_bind,Option.bind_some,ite_true]
  cases (guard (fw.shortFlags.size == fn.blocks.size) : Option Unit) with
  | none => rfl
  | some u => exact Replay.place_eq heap fn _ l _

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
  return fun l => Replay.place true l ⟨fw.entryOff,fn.arity,fw.blkOffs,part⟩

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
        · rw [← step_eq true os m w l i fn fw hf hw]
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

/- Replay at the claimed absolute entry on the worker that already has
the live sets. Publication checks that the preceding text ends exactly
at that entry, then appends the bytes and observations in order. -/
private abbrev Step := (Nat → SinterFunc → ReplayData) → NativeLayout → Nat → Option NativeLayout

private def plain {α : Type} (m : SinterModule) (rows : Array α)
    (entry : α → Nat) (offsets : α → Array Nat) (plan : α → AllocPlan) (ng nv : Nat) (step : Step)
    (port : Nat) (text : List UInt8) (fetch : Nat → SinterFunc → ReplayData)
    (i : Nat) : Option Publish := do
  let fn ← m.funcs[i]?
  let fw ← rows[i]?
  if i == port then
    return fun l => do
      guard (fn.name == "mach_process" && fn.arity == 3 && entry fw == l.cursor)
      return {l with cursor := l.cursor + text.length, text := l.text ++ ⟨text.toArray⟩}
  let data := fetch i fn
  guard (checkStorage fn (plan fw) ng nv data)
  let part ← step (fun _ _ => data) {cursor := entry fw} i
  return fun l => Replay.place false l ⟨entry fw,fn.arity,offsets fw,part⟩

private theorem plain_eq {α : Type} (m : SinterModule) (rows : Array α)
    (entry : α → Nat) (offsets : α → Array Nat) (plan : α → AllocPlan) (ng nv : Nat) (step : Step)
    (port : Nat) (text : List UInt8) (l : NativeLayout) (i : Nat)
    (fetch : Nat → SinterFunc → ReplayData)
    (valid : ∀ f, m.funcs[i]? = some f → fetch i f = replayData f)
    (same : ∀ fn fw, m.funcs[i]? = some fn → rows[i]? = some fw →
      (step (fun _ _ => replayData fn) {cursor := entry fw} i).bind
        (fun part => Replay.place false l ⟨entry fw,fn.arity,offsets fw,part⟩) =
        step (fun _ => replayData) l i) :
    publish l (plain m rows entry offsets plan ng nv step port text fetch i) = (do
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
    cases hw : rows[i]? with
    | none => rfl
    | some fw =>
      simp only [Option.bind_eq_bind,Option.bind_some,valid fn hf]
      split
      · rfl
      · rw [← same fn fw hf hw]
        simp only [Option.bind_assoc]
        rfl

private def access {m : SinterModule} : Option (ModuleReplay m) → Nat → SinterFunc → ReplayData
  | none => fun _ => replayData
  | some r => r.fetch

private theorem access_eq {m : SinterModule} (cache : Option (ModuleReplay m)) (i : Nat)
    (f : SinterFunc) (h : m.funcs[i]? = some f) : access cache i f = replayData f := by
  cases cache with
  | none => rfl
  | some c => exact c.fetch_eq h

private def x64JobWith (m : SinterModule) (w : X64.X64ModWitness)
    (os : Array Nat) (port : Nat) (text : List UInt8) (fetch : Nat → SinterFunc → ReplayData) :=
  plain m w.funcs (·.entryOff) (·.blkOffs) (·.alloc) 10 12
    (fun get => stepX64Cached os get false m w) port text fetch

private def x64Job (m : SinterModule) (w : X64.X64ModWitness)
    (os : Array Nat) (port : Nat) (text : List UInt8) :=
  x64JobWith m w os port text (fun _ => replayData)

private def checkRowsX64 (m : SinterModule) (port : Nat) (text : List UInt8)
    (code : ByteArray) (w : X64.X64ModWitness) (rows : Unit → List (Option Publish)) : Bool :=
  w.funcs.size == m.funcs.size && port < m.funcs.size && !text.isEmpty &&
  w.observeTable.all (fun oe => oe.nativeOff.toNat ≤ code.size) &&
  checkLayout ((rows ()).foldlM publish {}) code w.observeTable

def checkX64 (jobs : Nat) (m : SinterModule) (_wf : checkModuleWf m = true)
    (port : Nat) (text : List UInt8)
    (code : ByteArray) (w : X64.X64ModWitness) (cache : Option (ModuleReplay m) := none) : Bool :=
  checkRowsX64 m port text code w fun _ =>
    stripedMap jobs (x64JobWith m w (offsetsX64 false m w) port text (access cache)) (List.range m.funcs.size)

theorem checkX64_eq (jobs : Nat) (m : SinterModule) (wf : checkModuleWf m = true)
    (port : Nat) (text : List UInt8) (code : ByteArray) (w : X64.X64ModWitness)
    (cache : Option (ModuleReplay m) := none) :
    checkX64 jobs m wf port text code w cache = checkNativeModuleProcessX64 m wf port text code w := by
  have eq := fun (l : NativeLayout) (i : Nat) =>
    plain_eq m w.funcs (·.entryOff) (·.blkOffs) (·.alloc) 10 12
      (fun fetch => stepX64Cached (offsetsX64 false m w) fetch false m w) port text l i (access cache) (access_eq cache i)
      (step_eq false _ m w l i)
  simp only [checkX64,checkRowsX64,x64JobWith,stripedMap_eq,List.foldlM_map,eq]
  rfl

def checkArm64 (jobs : Nat) (m : SinterModule) (_wf : checkModuleWf m = true)
    (port : Nat) (text : List UInt8)
    (code : ByteArray) (w : Arm64.Arm64ModWitness) (cache : Option (ModuleReplay m) := none) : Bool :=
  let os := offsetsArm64 false m w
  let job := plain m w.funcs (·.entryOff) (·.blkOffs) (·.alloc) 16 16
    (fun fetch => stepArm64Cached os fetch false m w) port text (access cache)
  w.funcs.size == m.funcs.size && port < m.funcs.size && !text.isEmpty && text.length % 4 == 0 &&
  w.observeTable.all (fun oe => oe.nativeOff.toNat ≤ code.size) &&
  checkLayout ((stripedMap jobs job (List.range m.funcs.size)).foldlM publish {}) code w.observeTable

theorem checkArm64_eq (jobs : Nat) (m : SinterModule) (wf : checkModuleWf m = true)
    (port : Nat) (text : List UInt8) (code : ByteArray) (w : Arm64.Arm64ModWitness)
    (cache : Option (ModuleReplay m) := none) :
    checkArm64 jobs m wf port text code w cache = checkNativeModuleProcessArm64 m wf port text code w := by
  have eq := fun (l : NativeLayout) (i : Nat) =>
    plain_eq m w.funcs (·.entryOff) (·.blkOffs) (·.alloc) 16 16
      (fun fetch => stepArm64Cached (offsetsArm64 false m w) fetch false m w) port text l i (access cache) (access_eq cache i)
      (by
        intro fn fw hf hw
        simp only [stepArm64Cached,withReplay,hf,hw,Option.bind_eq_bind,Option.bind_some]
        cases (guard (Arm64.entryValid fw.alloc (entryFormals fn)) : Option Unit) with
        | none => rfl
        | some u => exact Replay.place_eq false fn _ l _)
  simp only [checkArm64,stripedMap_eq,List.foldlM_map,eq]
  rfl

/- Resident process jobs can reuse an unchanged function's validation.
SSA typing consults the other procedures only for call signatures. Native
replay also sees their slow-helper names and the final address table. -/
namespace Resident
open WfFast

private def signature (f : SinterFunc) := (f.name,f.arity,f.retTy)

private abbrev Same (a b : Nat → Option SinterFunc) :=
  ∀ i, (a i).map signature = (b i).map signature

open Opt.CodeLayout (callee deps)

private def Calls (a b : Nat → Option SinterFunc) (xs : List SinterSlot) : Prop :=
  ∀ x ∈ xs, ∀ i, callee x = some i →
    (a i.toNat).map signature = (b i.toNat).map signature

private theorem ops_same {a b : Nat → Option SinterFunc}
    (t : Tables) (xs : List SinterSlot) (r : VReg) {w : Nat} (s : RegMask w) (g : List GuardFact)
    (h : Calls a b xs) :
    ops a t xs r s g = ops b t xs r s g := by
  induction xs generalizing r s g with
  | nil => rfl
  | cons x xs ih =>
    have tl : Calls a b xs := fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hd := h x List.mem_cons_self
    have step := fun r s g => ih r s g tl
    cases x <;> simp only [ops,step] <;> try rfl
    case call _ _ _ i _ _ _ =>
      have eq := hd i rfl
      cases ha : a i.toNat <;> cases hb : b i.toNat <;>
        simp only [ha,hb,Option.map_some,Option.map_none,Option.some.injEq,
          signature,Prod.mk.injEq,reduceCtorEq] at eq <;> try contradiction <;> try rfl
      all_goals simp only [ha,hb,eq]

private theorem block_same {a b : Nat → Option SinterFunc}
    (fn : SinterFunc) (t : Tables) (i : Nat) (blk : SinterBlock)
    (ss : List SinterSlot) {w : Nat} (s : RegMask w) (h : Calls a b ss) :
    block a fn t i blk ss s = block b fn t i blk ss s := by
  have body : Calls a b (ss.take (ss.length - 1)) := fun x hx => h x (List.mem_of_mem_take hx)
  have step := fun r (d : RegMask w) g => ops_same t _ r d g body
  simp only [block,← List.take_eq_takeTR,step]
  cases ht : ss.getLast? with
  | none => rfl
  | some term =>
    have last := h term (List.mem_of_getLast? ht)
    cases term <;> try rfl
    case tailCall j _ _ _ =>
      have eq := last j rfl
      cases ha : a j.toNat <;> cases hb : b j.toNat <;>
        simp only [ha,hb,Option.map_some,Option.map_none,Option.some.injEq,
          signature,Prod.mk.injEq,reduceCtorEq] at eq <;> try contradiction <;> try rfl
      all_goals simp only [ha,hb,eq]

private theorem same {a b : SinterModule}
    (h : a.funcs.map signature = b.funcs.map signature) :
    Same (fun i => a.funcs[i]?) (fun i => b.funcs[i]?) := by
  intro i
  simpa only [Array.getElem?_map] using congrArg (fun xs => xs[i]?) h

private theorem wf_same {a b : SinterModule} (fn : SinterFunc)
    (h : ∀ j ∈ deps fn.blockSlices,
      a.funcs[j.toNat]?.map signature = b.funcs[j.toNat]?.map signature) :
    checkFuncWf a.funcs fn = checkFuncWf b.funcs fn := by
  rw [← checkArray_eq,← checkArray_eq]
  have eq : slices fn fn.decodeAllSlots = fn.blockSlices := slices_eq ..
  simp only [checkArray,checkSlicesAt,checkSlicesUsing,eq]
  cases hs : fn.blockSlices with
  | none => rfl
  | some ss =>
    have calls (i : Nat) : Calls (fun k => a.funcs[k]?) (fun k => b.funcs[k]?) ss[i]! := by
      intro x hx j hj
      apply h
      rw [hs]
      have mem : ss[i]! ∈ ss := by
        by_cases hi : i < ss.size
        · rw [getElem!_pos ss i hi]
          exact Array.getElem_mem hi
        · simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,
            Array.getElem?_eq_none (Nat.le_of_not_gt hi)] at hx
          exact (List.not_mem_nil hx).elim
      exact List.mem_flatMap.mpr ⟨_,by simpa using mem,List.mem_filterMap.mpr ⟨x,hx,hj⟩⟩
    have eq := fun t i blk {w : Nat} (s : RegMask w) => block_same fn t i blk _ s (calls i)
    simp only [eq]

private theorem slow_same {a b : SinterModule}
    (h : a.funcs.map signature = b.funcs.map signature) (ids : List UInt16) :
    Opt.CodeLayout.slowCalls a ids = Opt.CodeLayout.slowCalls b ids := by
  unfold Opt.CodeLayout.slowCalls
  congr 1
  funext i
  have eq := same h i.toNat
  cases ha : a.funcs[i.toNat]? <;> cases hb : b.funcs[i.toNat]? <;>
    simp only [ha,hb,Option.map_some,Option.map_none,Option.some.injEq,
      signature,Prod.mk.injEq,reduceCtorEq] at eq <;> try contradiction <;> try rfl
  all_goals simp only [ha,hb,Option.any_some,eq]

private theorem job_same {a b : SinterModule} {v w : X64.X64ModWitness}
    {i : Nat} (os : Array Nat) (port : Nat) (text : List UInt8)
    (h : a.funcs.map signature = b.funcs.map signature)
    (hf : a.funcs[i]? = b.funcs[i]?) (hw : v.funcs[i]? = w.funcs[i]?) :
    x64Job a v os port text i = x64Job b w os port text i := by
  simp only [x64Job,x64JobWith,plain,stepX64Cached,withReplay,hf,hw,slow_same h]
  rfl

/-- Only one snapshot survives. Its jobs have already rendered their
bytes, so they retain neither live-set analysis nor the previous image. -/
structure Cache where
  private mk ::
  private m : SinterModule
  private wf : checkModuleWf m = true
  private w : X64.X64ModWitness
  private port : Nat
  private text : List UInt8
  private rows : Array (Option Publish)
  private valid : rows = ((List.range m.funcs.size).map
    (x64Job m w (offsetsX64 false m w) port text)).toArray

private def reuseWf (m : SinterModule) (c : Cache)
    (all : {v // v = decide (m.funcs.map signature = c.m.funcs.map signature)})
    (x : SinterFunc × Nat) : {v : Bool // v = checkArray m.funcs x.1} :=
  let miss := fun _ : Unit => (⟨_,rfl⟩ : {v : Bool // v = checkArray m.funcs x.1})
  match he : c.m.funcs[x.2]? with
  | none => miss ()
  | some fn =>
    if hf : Opt.Dce.exactFuncEq x.1 fn then
      if ok : all.val || (deps fn.blockSlices).all (fun j =>
          decide (m.funcs[j.toNat]?.map signature = c.m.funcs[j.toNat]?.map signature)) then
        ⟨true,by
          rw [checkArray_eq,Opt.Dce.exactFuncEq_eq hf,wf_same (a := m) (b := c.m) fn]
          · exact (List.all_eq_true.mp (Bool.and_eq_true_iff.mp c.wf).2 fn
              (by simpa using Array.mem_of_getElem? he)).symm
          · simp only [all.property,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
            exact ok.elim (fun h j _ => same h j.toNat) id⟩
      else miss ()
    else miss ()

private def checkedWf (jobs : Nat) (m : SinterModule) (old : Option Cache) :
    {v : Bool // v = checkModuleWf m} :=
  let miss := fun _ : Unit =>
    (⟨wellFormed jobs m,wellFormed_eq jobs m⟩ : {v : Bool // v = checkModuleWf m})
  match old with
  | none => miss ()
  | some c =>
    let full : {v // v = decide (m.funcs.map signature = c.m.funcs.map signature)} := ⟨_,rfl⟩
    let work := fun x => (reuseWf m c full x).val
    ⟨m.entryFunc.toNat < m.funcs.size &&
      (stripedMap jobs work m.funcs.toList.zipIdx).all id, by
        have e : work = checkArray m.funcs ∘ Prod.fst := funext fun x => (reuseWf m c full x).property
        rw [stripedMap_eq,e,← List.map_map,List.zipIdx_map_fst,checkArray_eq,List.all_map]
        rfl⟩

private def reuse (m : SinterModule) (w : X64.X64ModWitness) (os : Array Nat)
    (port : Nat) (text : List UInt8) (c : Cache)
    (h : m.funcs.map signature = c.m.funcs.map signature)
    (ho : os = offsetsX64 false c.m c.w) (hp : port = c.port) (ht : text = c.text)
    (i : Nat) : {r // r = x64Job m w os port text i} :=
  let miss := fun _ : Unit => (⟨_,rfl⟩ : {r // r = x64Job m w os port text i})
  match ha : m.funcs[i]?, hb : c.m.funcs[i]?, hv : w.funcs[i]?, hw : c.w.funcs[i]? with
  | some f, some g, some v, some u =>
    if hf : Opt.Dce.exactFuncEq f g then
      if he : withPtrEq v u (fun _ => decide (v = u)) (by intro e; exact decide_eq_true e) then
        ⟨c.rows[i]?.join,by
          have eq : v = u := by simpa [withPtrEq] using he
          have lt := (Array.getElem_of_getElem? hb).choose
          rw [job_same (v := w) (w := c.w) os port text h
              (ha.trans ((congrArg some (Opt.Dce.exactFuncEq_eq hf)).trans hb.symm))
              (hv.trans ((congrArg some eq).trans hw.symm)),ho,hp,ht,c.valid]
          simp [List.getElem?_range lt]⟩
      else miss ()
    else miss ()
  | _,_,_,_ => miss ()

/-- A saved non-port job can only have produced a publisher after its
storage check passed. Storage does not depend on native addresses. -/
private theorem storage (c : Cache) {i : Nat} {f : SinterFunc} {v : X64.X64FuncWitness}
    (hf : c.m.funcs[i]? = some f) (hv : c.w.funcs[i]? = some v)
    (hp : i ≠ c.port) (ok : c.rows[i]?.join.isSome = true) :
    checkAllocNonAliasing f v.alloc 10 12 = true := by
  have lt := (Array.getElem_of_getElem? hf).choose
  rw [c.valid] at ok
  simp only [List.getElem?_toArray,List.getElem?_map,List.getElem?_range lt,Option.map_some,
    x64Job,x64JobWith,plain,hf,hv,Option.bind_eq_bind,Option.bind_some,beq_iff_eq,hp,↓reduceIte] at ok
  unfold checkAllocNonAliasing
  cases h : checkStorage f v.alloc 10 12 (replayData f)
  · simp [h,guard] at ok; exact ok
  · rfl

/-- Rerender every instruction at the new offsets while retaining the
allocation certificate for exactly the same function and allocation. -/
private def moved (m : SinterModule) (w : X64.X64ModWitness) (os : Array Nat)
    (port : Nat) (text : List UInt8) (i : Nat) (fn : SinterFunc) (fw : X64.X64FuncWitness)
    (hf : m.funcs[i]? = some fn) (hw : w.funcs[i]? = some fw)
    (hp : i ≠ port) (ok : checkAllocNonAliasing fn fw.alloc 10 12 = true) :
    {r // r = x64Job m w os port text i} :=
  ⟨(do
    let data := replayData fn
    let part ← stepX64Cached os (fun _ _ => data) false m w {cursor := fw.entryOff} i
    return fun l => Replay.place false l ⟨fw.entryOff,fn.arity,fw.blkOffs,part⟩),
    by
      unfold checkAllocNonAliasing at ok
      simp only [x64Job,x64JobWith,plain,hf,hw,Option.bind_eq_bind,Option.bind_some,beq_iff_eq,
        hp,↓reduceIte,ok,guard,Option.pure_def]⟩

/-- Non-port publication is exactly the ordinary replay row followed
by placement. The cache and its decoded table occur only in the proof. -/
private theorem job_render (m : SinterModule) (w : X64.X64ModWitness)
    (port : Nat) (text : List UInt8) (i : Nat) (fn : SinterFunc) (fw : X64.X64FuncWitness)
    (hf : m.funcs[i]? = some fn) (hw : w.funcs[i]? = some fw) (hp : i ≠ port) :
    x64Job m w (offsetsX64 false m w) port text i =
      (Replay.rowsX64 m (prepareReplay m) false w i).map
        (fun row l => Replay.place false l row) := by
  obtain ⟨hi,ei⟩ := Array.getElem_of_getElem? hf
  obtain ⟨hj,ej⟩ := Array.getElem_of_getElem? hw
  let os := offsetsX64 false m w
  have eq : stepX64Cached os (prepareReplay m).fetch false m w {cursor := fw.entryOff} i =
      stepX64Cached os (fun _ _ => replayData fn) false m w {cursor := fw.entryOff} i := by
    simp only [stepX64Cached,withReplay,hf,Option.bind_eq_bind,Option.bind_some,
      (prepareReplay m).fetch_eq hf]
  simp only [x64Job,x64JobWith,plain,hf,hw,beq_iff_eq,hp,↓reduceIte,Option.bind_eq_bind,Option.bind_some,
    Replay.rowsX64,Replay.guarded,Bool.false_eq_true,getElem!_pos m.funcs i hi,getElem!_pos w.funcs i hj,
    ei,ej,(prepareReplay m).fetch_eq hf,Replay.renderX64]
  rw [eq]
  cases checkStorage fn fw.alloc 10 12 (replayData fn)
  · rfl
  · cases stepX64Cached os (fun _ _ => replayData fn) false m w {cursor := fw.entryOff} i <;> rfl

private def view (m : SinterModule) (os : Array Nat) (ids : List UInt16) :=
  (ids.map fun i => (os[i.toNat]?,isRetain m i),Opt.CodeLayout.slowCalls m ids)

private theorem transfer (m : SinterModule) (w : X64.X64ModWitness) (os : Array Nat)
    (port : Nat) (text : List UInt8) (c : Cache) (i : Nat) (f : SinterFunc) (v : X64.X64FuncWitness)
    (ho : os = offsetsX64 false m w)
    (ha : m.funcs[i]? = some f) (hb : c.m.funcs[i]? = some f)
    (hv : w.funcs[i]? = some v) (hw : c.w.funcs[i]? = some v)
    (hp : i ≠ port) (hp' : i ≠ c.port)
    (targets : view m os (deps f.blockSlices) =
      view c.m (offsetsX64 false c.m c.w) (deps f.blockSlices)) :
    c.rows[i]?.join = x64Job m w os port text i := by
  subst os
  have lt := (Array.getElem_of_getElem? hb).choose
  have linked : Replay.rowsX64 m (prepareReplay m) false w i =
      Replay.rowsX64 c.m (prepareReplay c.m) false c.w i :=
    Replay.targetX64.transfer m c.m (prepareReplay m) (prepareReplay c.m) false w c.w
      i i f v ha hb hv hw targets
  rw [c.valid]
  simp only [List.getElem?_toArray,List.getElem?_map,List.getElem?_range lt,Option.map_some]
  rw [job_render _ _ _ _ _ _ _ hb hw hp',job_render _ _ _ _ _ _ _ ha hv hp,linked]
  rfl

private def relocate (m : SinterModule) (w : X64.X64ModWitness) (os oldOs : Array Nat)
    (ho : os = offsetsX64 false m w)
    (port : Nat) (text : List UInt8) (c : Cache)
    (oldEq : oldOs = offsetsX64 false c.m c.w) (i : Nat) :
    {r // r = x64Job m w os port text i} :=
  let miss := fun _ : Unit => (⟨_,rfl⟩ : {r // r = x64Job m w os port text i})
  match ha : m.funcs[i]?, hb : c.m.funcs[i]?, hv : w.funcs[i]?, hw : c.w.funcs[i]? with
  | some f, some g, some v, some u =>
    if hp : i ≠ port ∧ i ≠ c.port ∧ c.rows[i]?.join.isSome then
      if hf : Opt.Dce.exactFuncEq f g then
        if eq : withPtrEq v u (fun _ => decide (v = u)) (by intro e; exact decide_eq_true e) &&
            (let ids := deps f.blockSlices; decide (view m os ids = view c.m oldOs ids)) then
          ⟨c.rows[i]?.join,by
            simp only [Bool.and_eq_true,withPtrEq,decide_eq_true_eq,oldEq] at eq
            exact transfer m w os port text c i f v ho ha
              (hb.trans (congrArg some (Opt.Dce.exactFuncEq_eq hf).symm)) hv
              (hw.trans (congrArg some eq.1.symm)) hp.1 hp.2.1 eq.2⟩
        else if he : withPtrEq v.alloc u.alloc (fun _ => decide (v.alloc = u.alloc))
            (by intro e; exact decide_eq_true e) then
          moved m w os port text i f v ha hv hp.1 (by
            have eq : v.alloc = u.alloc := by simpa [withPtrEq] using he
            rw [eq,Opt.Dce.exactFuncEq_eq hf]
            exact storage c hb hw hp.2.1 hp.2.2)
        else miss ()
      else miss ()
    else miss ()
  | _,_,_,_ => miss ()

private def run (old : Option Cache) (m : SinterModule) (w : X64.X64ModWitness)
    (os : Array Nat) (ho : os = offsetsX64 false m w) (port : Nat) (text : List UInt8) :
    {f // f = x64Job m w os port text} :=
  let miss := fun _ : Unit => (⟨_,rfl⟩ : {f // f = x64Job m w os port text})
  match old with
  | none => miss ()
  | some c =>
    if h : m.funcs.map signature = c.m.funcs.map signature ∧
        os = offsetsX64 false c.m c.w ∧ port = c.port ∧ text = c.text then
      let worker := reuse m w os port text c h.1 h.2.1 h.2.2.1 h.2.2.2
      ⟨fun i => (worker i).val,funext fun i => (worker i).property⟩
    else
      let worker := relocate m w os (offsetsX64 false c.m c.w) ho port text c rfl
      ⟨fun i => (worker i).val,funext fun i => (worker i).property⟩

def check (old : Option Cache) (jobs : Nat) (m : SinterModule)
    (port : Nat) (text : List UInt8) (code : ByteArray) (w : X64.X64ModWitness) :
    {v : Bool // v = (if wf : checkModuleWf m then checkX64 jobs m wf port text code w else false)} ×
    Option Cache :=
  let ok := checkedWf jobs m old
  if h : ok.val then
    let wf := ok.property.symm.trans h
    let work := run old m w (offsetsX64 false m w) rfl port text
    let rows := stripedMap jobs work.val (List.range m.funcs.size)
    let valid := checkRowsX64 m port text code w fun _ => rows
    (⟨valid,by rw [dite_eq_left wf]; simp only [valid,rows,work.property]; rfl⟩,
      some ⟨m,wf,w,port,text,rows.toArray,by rw [show rows = _ from stripedMap_eq ..,work.property]⟩)
  else (⟨false,by rw [dite_eq_right (fun e => h (ok.property.trans e))]⟩,none)

end Resident

end Sinter.Cert.ParallelProcess
