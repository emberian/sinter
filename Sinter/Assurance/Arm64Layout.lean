/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.EmitCorrect
import Sinter.Cert.NativeIsaSim

/-! Invert the three nested layout folds. Carry cursor agreement forward
    and split the loaded byte image backwards. This handles shared PCs
    for empty templates and does not require acyclic control flow. -/
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1400000
namespace Sinter.Assurance.Layout
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Cert.Compositional

inductive Chain {α : Type} (link : Nat → α → Nat → Prop) : Nat → List α → Nat → Prop
  | nil (pc) : Chain link pc [] pc
  | cons {p q r x xs} : link p x q → Chain link q xs r → Chain link p (x::xs) r

theorem Chain.atMember {α : Type} {link : Nat → α → Nat → Prop} {p q : Nat}
    {xs : List α} (h : Chain link p xs q) {x : α} (mem : x ∈ xs) :
    ∃ a b, link a x b := by
  induction h with
  | nil => contradiction
  | cons step _ ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,_,step⟩
    · exact ih m

private def Valid (l : NativeLayout) := l.cursor = l.bytes.length ∧ l.cursor % 4 = 0
private def Loaded (s : ArmState) (l : NativeLayout) := ArmBytesAt s 0 l.bytes

private theorem fold {α β : Type} {f : β → α → Option β} {xs : List α} {a b : β}
    (s : ArmState) (cur : β → NativeLayout) (link : Nat → α → Nat → Prop)
    (run : xs.foldlM f a = some b) (init : Valid (cur a))
    (step : ∀ u x v, Valid (cur u) → f u x = some v →
      Valid (cur v) ∧ (Loaded s (cur v) → Loaded s (cur u) ∧ link (cur u).cursor x (cur v).cursor)) :
    Valid (cur b) ∧ (Loaded s (cur b) → Loaded s (cur a) ∧
      Chain link (cur a).cursor xs (cur b).cursor) := by
  induction xs generalizing a with
  | nil => cases run; exact ⟨init,fun h => ⟨h,.nil _⟩⟩
  | cons x xs ih =>
    obtain ⟨v,first,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨ok,back⟩ := step _ _ _ init first
    obtain ⟨last,rest⟩ := ih more ok
    refine ⟨last,fun img => ?_⟩
    obtain ⟨mid,chain⟩ := rest img
    obtain ⟨start,one⟩ := back mid
    exact ⟨start,.cons one chain⟩

private theorem push (s : ArmState) {l : NativeLayout} (ok : Valid l) (e : Encoding)
    (al : e.length % 4 = 0) :
    Valid (l.push e) ∧ (Loaded s (l.push e) → Loaded s l ∧ ArmBytesAt s l.cursor e.view) := by
  have eq : (l.push e).bytes = l.bytes ++ e.view := by
    exact e.writes {bytes := l.text}
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [eq,List.length_append,Encoding.view_length,← ok.1]; rfl
  · change (l.cursor + e.length) % 4 = 0
    rw [Nat.add_mod,ok.2,al]
  · unfold Loaded
    rw [eq]
    intro h
    have a : l.bytes.length % 4 = 0 := ok.1 ▸ ok.2
    exact ⟨h.append_left a,by simpa only [Nat.zero_add,← ok.1] using h.append_right a⟩

private theorem guarded {p : Bool} {u : Unit}
    (ok : (guard (p = true) : Option Unit) = some u) : p = true := by
  cases p <;> simp_all [guard]

def Body (s : ArmState) (t : Templates) (pc : Nat) (sl : SinterSlot) (next : Nat) :=
  ∃ e, t.body pc sl = some e ∧ ArmBytesAt s pc e.view ∧ next = pc + e.length

def Block (s : ArmState) (t : Templates) (slices : Array (List SinterSlot))
    (pc bi next : Nat) :=
  t.offsets[bi]? = some pc ∧
  ∃ slots term pos e, slices[bi]? = some slots ∧ slots.getLast? = some term ∧
    Chain (Body s t) pc (slots.take (slots.length-1)) pos ∧ t.term bi pos term = some e ∧
    ArmBytesAt s pos e.view ∧ next = pos + e.length

def Function (s : ArmState) (fn : SinterFunc) (t : Templates) (windows : Option (Array (List SinterSlot)))
    (pc stop : Nat) :=
  pc = t.entry ∧ ArmBytesAt s pc t.prologue.view ∧
    ∃ slices, windows = some slices ∧ Chain (Block s t slices)
      (pc+t.prologue.length) (t.order.visit fn.blocks.size) stop

private theorem function (s : ArmState) {fn : SinterFunc} {t : Templates} {l out : NativeLayout}
    {windows : Option (Array (List SinterSlot))}
    (aligned : t.alignment = 4) (h : Valid l) (ok : layoutFunc fn t l windows = some out) :
    Valid out ∧ (Loaded s out → Loaded s l ∧ Function s fn t windows l.cursor out.cursor) := by
  unfold layoutFunc at ok
  rw [aligned] at ok
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ok
  obtain ⟨_,guardedStart,slices,hs,⟨mid,stop⟩,blocks,_,_,rfl⟩ := ok
  have h0 := guarded guardedStart
  simp only [Bool.and_eq_true,beq_iff_eq] at h0
  obtain ⟨v0,pro⟩ := push s h t.prologue h0.1.2
  suffices Valid mid ∧ (Loaded s mid → Loaded s (l.push t.prologue) ∧
      Chain (Block s t slices) (l.push t.prologue).cursor (t.order.visit fn.blocks.size) mid.cursor) by
    refine ⟨this.1,fun img => ?_⟩
    obtain ⟨body,chain⟩ := this.2 img
    obtain ⟨earlier,bs⟩ := pro body
    exact ⟨earlier,h0.1.1.1,bs,slices,hs,chain⟩
  refine fold s Prod.fst (Block s t slices) blocks v0 ?_
  rintro ⟨cur,first⟩ bi ⟨last,stop'⟩ hc step
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at step
  obtain ⟨_,_,offset,off,_,g,slots,sl,term,ht,⟨body,pc⟩,run,_,_,e,em,_,al,rfl,_⟩ := step
  have eq := beq_iff_eq.mp (Bool.and_eq_true_iff.mp (guarded g)).1
  have bodyOk : Valid body ∧ (Loaded s body → Loaded s cur ∧
      Chain (Body s t) cur.cursor (slots.take (slots.length-1)) body.cursor) := by
    refine fold s Prod.fst (Body s t) run hc ?_
    rintro ⟨prev,pos⟩ op ⟨after,pc'⟩ before one
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at one
    obtain ⟨_,_,b,emit,_,a,finish⟩ := one
    obtain ⟨valid,back⟩ := push s before b (beq_iff_eq.mp (guarded a))
    have lastStep : ∀ row, Valid {prev.push b with obsRev := row} ∧
        (Loaded s {prev.push b with obsRev := row} →
          Loaded s prev ∧ Body s t prev.cursor op (prev.push b).cursor) := by
      intro row
      refine ⟨valid,fun img => ?_⟩
      obtain ⟨prior,chunk⟩ := back img
      exact ⟨prior,b,emit,chunk,rfl⟩
    cases op with
    | observePt id tok =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
        Prod.mk.injEq] at finish
      obtain ⟨_,_,_,_,rfl,_⟩ := finish
      exact lastStep _
    | _ =>
      simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq] at finish
      rcases finish with ⟨rfl,_⟩
      exact lastStep prev.obsRev
  obtain ⟨valid,back⟩ := push s bodyOk.1 e (beq_iff_eq.mp (guarded al))
  refine ⟨valid,fun img => ?_⟩
  obtain ⟨pre,termBytes⟩ := back img
  obtain ⟨earlier,chain⟩ := bodyOk.2 pre
  exact ⟨earlier,off.trans (congrArg some eq),slots,term,_,e,sl,ht,chain,em,termBytes,rfl⟩

def info (m : SinterModule) (fn : SinterFunc) :=
  let data := replayData fn
  let order := Opt.CodeLayout.placement fn data.flow data.points
    (Opt.CodeLayout.slowCalls m (Opt.CodeLayout.deps data.slices))
  placedInfo fn order (if fn.blocks.size == 1 then ({} : BranchInfo)
    else branchInfoWith fn false (data.slices.getD #[]))

def Image (s : ArmState) (m : SinterModule) (w : Arm64.Arm64ModWitness) (pc fi stop : Nat) :=
  ∃ fn fw t, m.funcs[fi]? = some fn ∧ w.funcs[fi]? = some fw ∧
    Function s fn t (replayData fn).slices pc stop ∧
    t.entry = fw.entryOff ∧ t.offsets = fw.blkOffs ∧ t.plan = fw.alloc ∧
    let data := replayData fn
    let setup := Arm64.frameSetup fn fw.alloc false data.table data.calls
    let live := indexCallLive fn.numRegs.toNat data.points.calls
    t.prologue = setup ++ Arm64.incoming fn fw.alloc false data.table data.calls ∧
    t.body = Arm64.bodyWithFrame false (some m) live fn fw.alloc (offsetsArm64 false m w) (info m fn) setup ∧
    t.term = fun bi pos sl => Arm64.emitTermSlot? fn fw.alloc (offsetsArm64 false m w) fw.blkOffs
      pos sl bi (info m fn) false (Arm64.emitFrameTeardown fn fw.alloc false data.table data.calls)
      none data.table data.calls

/-- Extract the actual prologues and every optimized slot and terminator
    at its absolute machine PC from successful ordinary emission. -/
theorem of_emission {m : SinterModule} {w : Arm64.Arm64ModWitness} {code : ByteArray}
    (em : Arm64.emitModuleArm64 m = some (code,w)) (size : code.size < 2^64)
    (s : ArmState) (program : s.program = Scalar.armImage code) :
    Chain (Image s m w) 0 (List.range m.funcs.size) code.size := by
  obtain ⟨_,_,al,_,_,_,⟨l,layout,bytes,_,_⟩,_⟩ :=
    checkNativeModuleArm64_sound _ _ _ (Arm64.emitModuleArm64_sound em)
  have loaded : Loaded s l := by
    have h := (ArmBytesAt.of_armImage s code al size).of_program_eq (s2 := s) program
    rw [bytes] at h
    exact h
  have last : l.cursor = code.size := by
    rw [(NativeLayout.arm64 layout).size,← bytes,Array.length_toList]
    rfl
  rw [← last]
  suffices Valid l ∧ (Loaded s l → Loaded s {} ∧
      Chain (Image s m w) 0 (List.range m.funcs.size) l.cursor) from (this.2 loaded).2
  refine fold s id (Image s m w) layout ⟨rfl,rfl⟩ ?_
  intro u fi v good step
  unfold layoutArm64Step stepArm64With stepArm64Cached withReplay at step
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Bool.false_eq_true,↓reduceIte] at step
  obtain ⟨fn,hf,fw,hw,_,_,run⟩ := step
  obtain ⟨valid,back⟩ := function s rfl good run
  refine ⟨valid,fun img => ?_⟩
  obtain ⟨prev,f⟩ := back img
  exact ⟨prev,fn,fw,_,hf,hw,f,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Project an individual source terminator from a loaded ordinary
    module, at any function and block index. -/
theorem term {m : SinterModule} {code : ByteArray} {w : Arm64.Arm64ModWitness}
    {fi bi : Nat} {fn : SinterFunc} {fw : Arm64.Arm64FuncWitness}
    {slices : Array (List SinterSlot)} {slots : List SinterSlot} {sl : SinterSlot}
    {s : ArmState}
    (em : Arm64.emitModuleArm64 m = some (code,w)) (size : code.size < 2^64)
    (program : s.program = Scalar.armImage code)
    (fnAt : m.funcs[fi]? = some fn) (fwAt : w.funcs[fi]? = some fw)
    (blocks : fn.blockSlices = some slices) (lt : bi < fn.blocks.size)
    (slotList : slices[bi]? = some slots) (last : slots.getLast? = some sl) :
    ∃ start pc e, fw.blkOffs[bi]? = some start ∧
      (let data := replayData fn
       Arm64.emitTermSlot? fn fw.alloc (offsetsArm64 false m w) fw.blkOffs pc sl bi
         (info m fn) false (Arm64.emitFrameTeardown fn fw.alloc false data.table data.calls)
         none data.table data.calls = some e) ∧ ArmBytesAt s pc e.view := by
  obtain ⟨_,_,f,a,t,hf,ha,⟨_,_,ss,hss,chain⟩,_,labels,_,_,_,endCode⟩ :=
    (of_emission em size s program).atMember
      (List.mem_range.mpr (Array.getElem?_eq_some_iff.mp fnAt).choose)
  have := Option.some.inj (hf.symm.trans fnAt)
  subst f
  have := Option.some.inj (ha.symm.trans fwAt)
  subst a
  change fn.blockSlices = some ss at hss
  have := Option.some.inj (hss.symm.trans blocks)
  subst ss
  obtain ⟨start,_,pos,xs,op,pc,e,hxs,hop,_,emit,bs,_⟩ := chain.atMember (t.order.visits lt)
  have := Option.some.inj (hxs.symm.trans slotList)
  subst xs
  have := Option.some.inj (hop.symm.trans last)
  subst op
  rw [endCode] at emit
  rw [labels] at pos
  exact ⟨start,pc,e,pos,emit,bs⟩

end Sinter.Assurance.Layout
