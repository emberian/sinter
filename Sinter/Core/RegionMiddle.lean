/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionLowerWf

/-! Pointwise module simulation. Calls can cross the preserved prefix
in either direction. A changed procedure has no suspended continuations.
At every matching PC both register banks and the whole stack are equal. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Sinter.Core
namespace RegionLower
open Sinter.Ir Sinter.Opt

variable {f t : SinterFunc} {m n : SinterModule} {s u : ExecState}

structure Header (f t : SinterFunc) : Prop where
  blocks : f.blocks = t.blocks
  args : f.getArgs = t.getArgs
  regs : f.numRegs = t.numRegs
  arity : f.arity = t.arity
  ret : f.retTy = t.retTy
  types : f.regTypes = t.regTypes

theorem header (e : f = t ∨ Modified f t) : Header f t := by
  rcases e with rfl|m
  · exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  cases m with
  | loop a =>
    obtain ⟨_,rfl⟩ := a.packed
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  | line m => obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := m.info; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

structure Link (m n : SinterModule) : Prop where
  size : m.funcs.size = n.funcs.size
  entry : m.entryFunc = n.entryFunc
  proc : ∀ i (a : i < m.funcs.size) (b : i < n.funcs.size),
    m.funcs[i] = n.funcs[i] ∨ Modified m.funcs[i] n.funcs[i]

def lowerFrom (start : Nat) (m : SinterModule) := mapFrom start lower m

theorem link (start : Nat) (m : SinterModule) : Link m (lowerFrom start m) := by
  refine ⟨(mapFrom_size ..).symm,rfl,fun i a b => ?_⟩
  unfold lowerFrom at *
  rw [mapFrom_get _ _ _ i a b]
  split
  · exact .inl rfl
  · exact (cases_lower _).imp Eq.symm id

theorem Link.wf (l : Link m n) (ok : checkModuleWf m = true) :
    checkModuleWf n = true := by
  have sig (i : Nat) (a : i < m.funcs.size) (b : i < n.funcs.size) :=
    And.intro (header (l.proc _ a b)).arity (header (l.proc _ a b)).ret
  simp only [checkModuleWf,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok ⊢
  refine ⟨by rw [← l.size,← l.entry]; exact ok.1,fun f hf => ?_⟩
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hf
  rw [Array.getElem_toList] at he
  subst f
  have hn : i < n.funcs.size := by simpa using hi
  have hm : i < m.funcs.size := l.size.symm ▸ hn
  have pass := ok.2 m.funcs[i] (by simp)
  rw [← Dce.wf_signatures l.size sig]
  rcases l.proc _ hm hn with same|mod
  · rwa [← same]
  · exact mod.wf pass

structure Window (f : SinterFunc) (p : UInt32) (xs : Slots) : Prop where
  fits : p.toNat + xs.length < 2^32
  get : ∀ j (hj : j < xs.length), f.getSlot? (p.toNat+j) = some xs[j]

theorem window {xs : Slots} (dec : f.decodeAllSlots = some xs) : Window f 0 xs :=
  ⟨by simp [SinterFunc.length_of_decode dec]; exact f.numOps.toNat_lt, by
    intro j hj; simpa using SinterFunc.getSlot?_of_decode dec j hj⟩

theorem Window.tail {p : UInt32} {x : SinterSlot} {xs : Slots}
    (h : Window f p (x::xs)) : Window f (p+1) xs := by
  have bound := h.fits
  simp only [List.length_cons] at bound
  have inc : (p+1).toNat = p.toNat+1 := by
    rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by change p.toNat + 1 < 2^32; omega)]; rfl
  refine ⟨by rw [inc]; omega,fun j hj => ?_⟩
  rw [inc,Nat.add_assoc,Nat.add_comm 1]
  exact h.get (j+1) (by simp; omega)

theorem Window.head {p : UInt32} {x : SinterSlot} {xs : Slots}
    (h : Window f p (x::xs)) : f.getSlot? p.toNat = some x := h.get 0 (by simp)

def Same (m n : SinterModule) (i : UInt16) : Prop := m.funcs[i.toNat]? = n.funcs[i.toNat]?

def Stack (m n : SinterModule) (fs : List CallFrame) : Prop :=
  ∀ fr ∈ fs, Same m n fr.callerFunc

open LoopFacts AlgebraicAnalysis AlgebraicAnalysis.Guarded

inductive Active (m n : SinterModule) (s : ExecState) : Prop
  | same (eq : Same m n s.funcId)
  | line {f t g xs ys} (cur : Current f m s) (dst : Current t n s)
      (src : Window f s.pc xs) (out : Window t s.pc ys)
      (body : Line g xs ys) (ok : g.Valid s) (clean : Clean g s)

  | loop {f t l xs ys x p} (cur : Current f m s) (dst : Current t n s)
      (valid : Guard.Valid f t l) (size : s.regs.size = l.size)
      (en : l.Entry s.blkId x) (pr : l.Prefix p x (bank s))
      (src : Guard.matchesAt f s.pc xs) (out : Guard.matchesAt t s.pc ys)
      (body : Guard.walk f l s.blkId p xs = some ys)

namespace Guard
variable {l : Loop} {x : Registers} {p : Summary}

theorem start (v : Valid f t l) (cur : Current f m s) (dst : Current t n s)
    (size : s.regs.size = l.size) (en : l.Entry s.blkId (bank s)) (entry : Entry f s) :
    Active m n s := by
  obtain ⟨bs,ok⟩ := v.cert
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  have rowOk := ok.2 s.blkId.toNat (List.mem_range.mpr cur.2)
  obtain ⟨b,hb,pc⟩ := entry
  simp only [hb,List.getElem?_toArray,List.getElem?_map,List.getElem?_range cur.2,
    Option.map_some,row,show s.blkId.toNat.toUInt16 = s.blkId by simp] at rowOk
  cases hx : bs[s.blkId.toNat]? with
  | none => simp [hx] at rowOk
  | some xs =>
    cases hw : walk f l s.blkId l.init xs with
    | none => simp [hx,hw] at rowOk
    | some ys =>
      simp only [hx,Option.bind_some,hw,Bool.and_eq_true] at rowOk
      exact .loop cur dst v size en (l.initial _) (pc.symm ▸ rowOk.1) (pc.symm ▸ rowOk.2) hw

theorem first (v : Valid f t l) (cur : Current f m s) (dst : n.funcs[s.funcId.toNat]? = some t)
    (size : s.regs.size = f.numRegs.toNat) (blk : s.blkId = 0) (entry : Entry f s) :
    Active m n s := by
  obtain ⟨bs,ok⟩ := v.cert
  simp only [check,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨_,rfl⟩ := v.packed
  refine start v cur ⟨dst,cur.2⟩ (size.trans ok.1.1.1.symm) ?_ entry
  rw [blk]
  exact ⟨fun h => (ok.1.1.2 h.symm).elim,fun h => (ok.1.2 h.symm).elim⟩

end Guard

theorem enter (l : Link m n) {i : UInt16} (hi : i.toNat < m.funcs.size)
    (hb : 0 < m.funcs[i.toNat].blocks.size) (func : s.funcId = i) (blk : s.blkId = 0)
    (pc : s.pc = m.funcs[i.toNat].blocks[0].startOp)
    (size : s.regs.size = m.funcs[i.toNat].numRegs.toNat)
    (zero : nullary m.funcs[i.toNat] = true → s.regsHi = #[] ∨
      s.regsHi = Array.replicate s.regs.size 0) :
    Active m n s := by
  have hi' : i.toNat < n.funcs.size := l.size ▸ hi
  have src : m.funcs[s.funcId.toNat]? = some m.funcs[i.toNat] := by rw [func]; exact Array.getElem?_eq_getElem hi
  have dst : n.funcs[s.funcId.toNat]? = some n.funcs[i.toNat] := by rw [func]; exact Array.getElem?_eq_getElem hi'
  rcases l.proc _ hi hi' with same|mod
  · exact .same (by rw [Same,src,dst,same])
  rcases mod with mod|v
  case loop =>
    have bound : s.blkId.toNat < m.funcs[i.toNat].blocks.size := by rw [blk]; exact hb
    exact Guard.first v ⟨src,bound⟩ dst size blk
      ⟨_,by rw [blk]; exact Array.getElem?_eq_getElem hb,pc⟩
  obtain ⟨b,xs,ys,blocks,start,_,_,dec,h,e⟩ := mod.info
  rw [e] at dst
  have first : m.funcs[i.toNat].blocks[0] = b := by
    have bs : m.funcs[i.toNat].blocks = #[b] := Array.ext' blocks
    simp [bs]
  rw [first,start] at pc
  have bound : s.blkId.toNat < m.funcs[i.toNat].blocks.size := by rw [blk]; exact hb
  exact .line ⟨src,bound⟩ ⟨dst,bound⟩ (pc.symm ▸ window dec)
    (pc.symm ▸ window (decode_pack dec h.length)) h ⟨⟨Nat.le_of_eq size.symm,by simp [initial]⟩,by simp [initial]⟩
    (fun h => (zero h).symm.imp_right fun e => ⟨e,rfl⟩)

def Sound (m n : SinterModule) (s : ExecState) :=
  stepState m s = stepState n s ∧
  ∀ t, stepState m s = some (.next t) → Active m n t ∧ Stack m n t.frames

def scalarStep (s : ExecState) (d : VReg) (e : Expr) :=
  match e.eval s with
  | some v => StepOutcome.next (put s d v)
  | none => .trapped (match e with | .len .. => 2 | _ => 1) s.arenas s.snaps

theorem scalar_step {d : VReg} {e : Expr} (cur : Current f m s)
    (op : f.getSlot? s.pc.toNat = some (e.slot d)) :
    stepState m s = some (scalarStep s d e) := by
  rw [fetch_eq cur op]
  clear op
  obtain ⟨hf,hb⟩ := cur
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
  cases e <;> simp only [Expr.slot,suppliedStep,stepWith,hi,hb,↓reduceDIte,scalarStep,
    Expr.eval,put] <;> try rfl
  case bin op x y => cases evalAlu op (rdReg s.regs x) (rdReg s.regs y) <;> rfl
  case imm op x k =>
    rw [show (Int32.ofBitVec k.toBitVec).toBitVec = k.toBitVec from rfl]
    cases evalAlu op (rdReg s.regs x) (UInt64.ofBitVec (k.toBitVec.signExtend 64)) <;> rfl
  case mux => split <;> rfl
  case len v tok => by_cases h : v.toNat < s.arenas.size <;> simp [h]


theorem restored (stk : Stack m n s.frames) (fr : CallFrame) (fs : List CallFrame)
    (eq : s.frames = fr::fs) (a : u.funcId = fr.callerFunc) (b : u.frames = fs) :
    Active m n u ∧ Stack m n u.frames := by
  rw [eq] at stk
  exact ⟨.same (a.symm ▸ stk fr (by simp)),b.symm ▸ fun r h => stk r (List.mem_cons_of_mem _ h)⟩

theorem unchanged (l : Link m n) (eq : Same m n s.funcId) (stk : Stack m n s.frames) :
    Sound m n s := by
  have stay {u : ExecState} (a : u.funcId = s.funcId) (b : u.frames = s.frames) :
      Active m n u ∧ Stack m n u.frames := ⟨.same (a.symm ▸ eq),b.symm ▸ stk⟩
  have same := eq
  unfold Sound stepState stepWith
  by_cases hf : s.funcId.toNat < m.funcs.size
  · have ht : s.funcId.toNat < n.funcs.size := l.size ▸ hf
    simp only [Same,Array.getElem?_eq_getElem hf,Array.getElem?_eq_getElem ht,Option.some.injEq] at eq
    simp only [hf,ht,↓reduceDIte,← eq]
    split <;> try exact ⟨rfl,by simp⟩
    cases m.funcs[s.funcId.toNat].getSlot? s.pc.toNat with
    | none => exact ⟨rfl,by simp⟩
    | some op =>
      cases op <;> dsimp only
      case call ty d tok c off cnt k | tailCall c off cnt k =>
        by_cases a : c.toNat < m.funcs.size
        · have b : c.toNat < n.funcs.size := l.size ▸ a
          have hd := header (l.proc _ a b)
          simp only [a,b,↓reduceDIte,← hd.args,← hd.regs]
          rw [← hd.blocks]
          refine ⟨rfl,fun u hu => ?_⟩
          repeat' first | contradiction | split at hu
          all_goals
            cases hu
            constructor
            · apply enter l a (by assumption) rfl rfl
              · first | rfl | exact getElem!_pos _ _ (by assumption) | simp [getElem!_pos, *]
              · simp [Dce.size_bind]
              · intro hn
                right
                simp only [nullary,Array.getElem?_eq_getElem (by assumption : 0 < m.funcs[c.toNat].blocks.size),
                  beq_iff_eq] at hn
                simp only [Dce.size_bind,Array.size_replicate]
                try simp only [getElem!_pos m.funcs[c.toNat].blocks 0 (by assumption : 0 < m.funcs[c.toNat].blocks.size)] at *
                rename_i args formals _ hf'
                rw [hn] at hf'
                cases hf'
                rfl
            · first
              | exact stk
              | intro r hr
                rcases List.mem_cons.mp hr with rfl|hr
                · exact same
                · exact stk r hr
        · have b : ¬ c.toNat < n.funcs.size := by rwa [← l.size]
          simp only [a,b,↓reduceDIte]
          simp
      case ret =>
        refine ⟨rfl, fun u hu => ?_⟩
        cases h : s.frames with
        | nil => simp [h] at hu
        | cons fr fs => rw [h] at hu; cases hu; exact restored stk fr fs h rfl rfl
      all_goals
        refine ⟨rfl,fun u hu => ?_⟩
        repeat' first | contradiction | split at hu
        all_goals cases hu <;> exact stay rfl rfl
  · have ht : ¬ s.funcId.toNat < n.funcs.size := by rwa [← l.size]
    simp [hf,ht]

namespace Guard
variable {l : Loop} {x : Registers} {p : Summary}

private theorem jump (cur : Current f m s) (dst : Current t n s)
    (v : Valid f t l) (size : s.regs.size = l.size)
    (en : l.Entry s.blkId x) (pr : l.Prefix p x (bank s)) (stk : Stack m n s.frames)
    {d o tok : UInt16} {k : UInt8} {c : Option VReg}
    (allow : allowed f l s.blkId p c d o k)
    (yes : ∀ r, c = some r → bank s r ≠ 0)
    (a : stepState m s = suppliedStep (.br d o k tok) m s)
    (b : stepState n s = suppliedStep (.br d o k tok) n s) : Sound m n s := by
  unfold allowed at allow
  cases he : resolve f d o k with
  | none => simp [he] at allow
  | some e =>
    simp only [he,Option.any_some] at allow
    have tr := LoopFacts.edge (s := s) e
    rw [size] at tr
    have into := Loop.permits_ok en pr tr allow yes
    have sz := (stable_edge s e).size.trans size
    simp only [resolve,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at he
    obtain ⟨bl,hb,ps,hp,args,ha,rfl⟩ := he
    obtain ⟨rows,rfl⟩ := v.packed
    obtain ⟨hm,bm⟩ := cur
    obtain ⟨hn,bn⟩ := dst
    obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hm
    obtain ⟨hj,ht⟩ := Array.getElem?_eq_some_iff.mp hn
    obtain ⟨hd,rfl⟩ := Array.getElem?_eq_some_iff.mp hb
    unfold Sound
    rw [a,b]
    have blocks : n.funcs[s.funcId.toNat].blocks = m.funcs[s.funcId.toNat].blocks := by rw [ht]; rfl
    have ar : n.funcs[s.funcId.toNat].getArgs = m.funcs[s.funcId.toNat].getArgs := by rw [ht]; rfl
    simp only [suppliedStep,stepWith,hi,hj,blocks,ar,bm,hd,↓reduceDIte,hp,ha]
    refine ⟨trivial,fun u hu => ?_⟩
    cases hu
    simp only [Edge.bind,List.toList_toArray] at into sz
    exact ⟨start v ⟨Array.getElem?_eq_getElem hi,hd⟩
      ⟨(Array.getElem?_eq_getElem hj).trans (congrArg some ht),hd⟩ sz into
      ⟨_,Array.getElem?_eq_getElem hd,rfl⟩,stk⟩

private theorem endStep (cur : Current f m s) (dst : Current t n s)
    (v : Valid f t l) (size : s.regs.size = l.size)
    (en : l.Entry s.blkId x) (pr : l.Prefix p x (bank s)) (stk : Stack m n s.frames)
    {op : SinterSlot} (ok : terminator f l s.blkId p op)
    (a : f.getSlot? s.pc.toNat = some op) (b : t.getSlot? s.pc.toNat = some (l.term s.blkId p op)) :
    Sound m n s := by
  have left := fetch_eq cur a
  have right := fetch_eq dst b
  cases op <;> try contradiction
  case br => exact jump cur dst v size en pr stk ok (by simp) left right
  case brCond c i o k j u w tok =>
    simp only [terminator,Bool.and_eq_true] at ok
    by_cases hc : rdReg s.regs c ≠ 0
    · apply jump (tok := tok) cur dst v size en pr stk ok.1
      · intro r e; cases e; exact hc
      · rw [left]; simp [suppliedStep,stepWith,hc]
      · rw [right,Loop.term]; split <;> simp [suppliedStep,stepWith,hc]
    · have no : ¬ l.taken s.blkId p c := fun h => hc (Loop.taken_ok en pr h)
      have zero := Decidable.not_not.mp hc
      apply jump (tok := tok) cur dst v size en pr stk ok.2 (by simp)
      · rw [left]; simp [suppliedStep,stepWith,zero]
      · rw [right,Loop.term,ite_eq_right no]; simp [suppliedStep,stepWith,zero]
  all_goals
    unfold Sound
    rw [left,right]
    obtain ⟨hf,hb⟩ := cur
    obtain ⟨ht,hc⟩ := dst
    obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
    obtain ⟨hj,rfl⟩ := Array.getElem?_eq_some_iff.mp ht
    simp only [Loop.term,suppliedStep,stepWith,hi,hj,hb,hc,↓reduceDIte]
    refine ⟨trivial,fun u hu => ?_⟩
    first
    | cases hu
    | cases he : s.frames with
      | nil => simp [he] at hu
      | cons fr fs => rw [he] at hu; cases hu; exact restored stk fr fs he rfl rfl

private theorem replace_eq (en : l.Entry s.blkId x) (pr : l.Prefix p x (bank s))
    (op : SinterSlot) : suppliedStep (l.replace s.blkId p op) m s = suppliedStep op m s := by
  unfold Loop.replace
  split <;> try rfl
  split <;> try rfl
  rename_i hit
  simp only [Bool.and_eq_true,beq_iff_eq] at hit
  have hot := en.2 hit.1.1
  have cmp := Loop.proves_ok hot pr.tracks hit.2
  have one := (pr.tracks.keep hit.1.2).trans hot.2.2
  unfold bank at cmp one
  simp [suppliedStep,stepWith,cmp,one,evalAlu]

private theorem ordinaryStep {op : SinterSlot} (cur : Current f m s) (dst : Current t n s)
    (nt : transfer op = false) :
    suppliedStep op m s = suppliedStep op n s ∧
    ∀ u, suppliedStep op m s = some (.next u) →
      u.funcId = s.funcId ∧ u.blkId = s.blkId ∧ u.pc = s.pc+1 ∧ u.frames = s.frames := by
  obtain ⟨hf,hb⟩ := cur
  obtain ⟨ht,hc⟩ := dst
  obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
  obtain ⟨hj,rfl⟩ := Array.getElem?_eq_some_iff.mp ht
  cases op <;> try contradiction
  all_goals
    simp only [suppliedStep,stepWith,hi,hj,hb,hc,↓reduceDIte]
    refine ⟨trivial,fun u h => ?_⟩
    repeat' first | contradiction | split at h
    all_goals cases h <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem step (cur : Current f m s) (dst : Current t n s) (v : Valid f t l)
    (size : s.regs.size = l.size) (en : l.Entry s.blkId x) (pr : l.Prefix p x (bank s))
    {xs ys : Slots} (src : matchesAt f s.pc xs) (out : matchesAt t s.pc ys)
    (body : walk f l s.blkId p xs = some ys) (stk : Stack m n s.frames) : Sound m n s := by
  match xs with
  | [] => contradiction
  | [op] =>
    rw [walk] at body
    split at body <;> try contradiction
    cases body
    simp only [matchesAt,Bool.and_true,beq_iff_eq] at src out
    exact endStep cur dst v size en pr stk (by assumption) src out
  | op :: q :: ss =>
    rw [walk] at body
    split at body <;> try contradiction
    rename_i nt
    have no := Bool.eq_false_iff.mpr nt
    obtain ⟨rest,hr,rfl⟩ := Option.map_eq_some_iff.mp body
    rw [matchesAt,Bool.and_eq_true,beq_iff_eq] at src out
    obtain ⟨eq,more⟩ := ordinaryStep cur dst no
    unfold Sound
    rw [fetch_eq cur src.1,fetch_eq dst out.1,replace_eq en pr]
    refine ⟨eq,fun u hu => ?_⟩
    obtain ⟨id,blk,pc,frames⟩ := more u hu
    obtain ⟨tr,sz⟩ := LoopFacts.slot cur no hu
    rw [size] at tr
    have cu : Current f m u := by rw [Current,id,blk]; exact cur
    have du : Current t n u := by rw [Current,id,blk]; exact dst
    refine ⟨.loop (xs := q :: ss) (ys := rest) cu du v (sz.trans size) (blk.symm ▸ en) (pr.slot tr) ?_ ?_ ?_,frames.symm ▸ stk⟩
    · rw [pc]; exact src.2
    · rw [pc]; exact out.2
    · rw [blk]; exact hr

end Guard

theorem step (l : Link m n) (a : Active m n s) (stk : Stack m n s.frames) : Sound m n s := by
  cases a with
  | same eq => exact unchanged l eq stk
  | loop cur dst v sz en pr src out body => exact Guard.step cur dst v sz en pr src out body stk
  | @line f t g xs ys cur dst src out body ok clean =>
    cases body with
    | @set g xs ys d e rest =>
      rw [emit_slot] at out
      have same : scalarStep s d (encoded (select g d e)) = scalarStep s d e := by
        rw [select]
        split
        · rename_i w hw
          obtain ⟨val,eq⟩ := fold_ok ok clean hw
          simp only [scalarStep,encoded,val]
          exact congrArg StepOutcome.next eq
        simp only [scalarStep,reuse_ok ok]
        cases er : e.eval s <;> try rfl
        simp only [reuse,scalar,RegionCSE.rule]
        cases found : g.cse.available.find? (fun b => decide (b.e = e)) with
        | none =>
          cases e <;> try rfl
          simp only [encoded,specialize,Option.map_none]
          split <;> first | rfl | grind
        | some b =>
          simp only [Option.map_some,RegionCSE.reuse]
          cases hr : b.reg with
          | none =>
            cases e <;> try rfl
            simp only [encoded,specialize]
            split <;> first | rfl | grind
          | some x =>
            have h := ok.1.2 b (List.mem_of_find?_eq_some found)
            have same := List.find?_some found
            have he : b.e = e := of_decide_eq_true same
            simp [Binding.valid,hr,he,er] at h
      unfold Sound
      rw [scalar_step cur src.head,scalar_step dst out.head,same]
      refine ⟨rfl,fun u hu => ?_⟩
      unfold scalarStep at hu
      split at hu <;> cases hu
      exact ⟨.line cur dst src.tail out.tail rest (advance_valid ok (by assumption))
        (clean_next clean (by assumption)),stk⟩
    | @obs g xs ys i k rest =>
      unfold Sound
      rw [fetch_eq cur src.head,fetch_eq dst out.head]
      obtain ⟨hf,hb⟩ := cur
      obtain ⟨ht,hc⟩ := dst
      obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
      obtain ⟨hj,rfl⟩ := Array.getElem?_eq_some_iff.mp ht
      simp only [suppliedStep,stepWith,hi,hj,hb,hc,↓reduceDIte]
      refine ⟨trivial,fun u hu => ?_⟩
      cases hu
      exact ⟨.line ⟨Array.getElem?_eq_getElem hi,hb⟩ ⟨Array.getElem?_eq_getElem hj,hc⟩
        src.tail out.tail rest ok clean,stk⟩
    | ret =>
      unfold Sound
      rw [fetch_eq cur src.head,fetch_eq dst out.head]
      obtain ⟨hf,hb⟩ := cur
      obtain ⟨ht,hc⟩ := dst
      obtain ⟨hi,rfl⟩ := Array.getElem?_eq_some_iff.mp hf
      obtain ⟨hj,rfl⟩ := Array.getElem?_eq_some_iff.mp ht
      simp only [suppliedStep,stepWith,hi,hj,hb,hc,↓reduceDIte]
      refine ⟨trivial,fun u hu => ?_⟩
      cases he : s.frames with
      | nil => simp [he] at hu
      | cons fr fs => rw [he] at hu; cases hu; exact restored stk fr fs he rfl rfl

theorem run (l : Link m n) (fuel : Nat) (a : Active m n s) (stk : Stack m n s.frames) :
    runSteps fuel n s = runSteps fuel m s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ k ih =>
    have eq := step l a stk
    rw [runSteps,runSteps,← eq.1]
    cases h : stepState m s with
    | none => rfl
    | some o =>
      cases o <;> try rfl
      exact ih (eq.2 _ h).1 (eq.2 _ h).2

theorem Link.eval (l : Link m n) (fuel : Nat) (args : List UInt64) (mem : Array ArenaView) :
    evalModule fuel n args mem = evalModule fuel m args mem := by
  unfold evalModule
  rw [← l.entry]
  by_cases a : m.entryFunc.toNat < m.funcs.size
  · have b : m.entryFunc.toNat < n.funcs.size := l.size ▸ a
    have hd := header (l.proc _ a b)
    simp only [a,b,↓reduceDIte,← hd.regs,← hd.args]
    rw [← hd.blocks]
    split <;> try rfl
    rename_i hb
    cases m.funcs[m.entryFunc.toNat].getArgs m.funcs[m.entryFunc.toNat].blocks[0].paramsOff
      m.funcs[m.entryFunc.toNat].blocks[0].paramsCnt <;> try rfl
    dsimp only
    split <;> try rfl
    apply run l
    · exact enter l a hb rfl rfl rfl (by simp [Dce.size_bind]) (fun _ => .inl rfl)
    · simp [Stack]
  · have b : ¬ m.entryFunc.toNat < n.funcs.size := by rwa [← l.size]
    simp [a,b]

/-- The exact, fixed-layout phase agrees with the structured interpreter
even on malformed input, arbitrary upper banks in callees and fuel exhaustion. -/
theorem lower_eval (k fuel : Nat) (m : SinterModule) (args : List UInt64) (mem : Array ArenaView) :
    evalModule fuel (lowerFrom k m) args mem = evalFunc fuel m args mem := by
  rw [evalFunc_eq_evalModule]
  exact (link k m).eval ..

/-- The pair selector can also run directly on lifted blocks, without
a register-count assumption or the preceding scalar analyses. -/
theorem vectorized_entry (cur : Current f m s) (en : Entry f s) (id : s.blkId = 0)
    (ρ : Cache) (n : Nat) :
    finish m (evalRegion m ρ (autoVectorizeRegion (liftFunc f)) n s) = runSteps n m s := by
  rw [autoVectorize_sound]
  exact (lift_ok f cur en id n ρ).done

def middle (start : Nat) (m : SinterModule) :=
  mapFrom start Dce.published (lowerFrom start m)

theorem middle_wf (k : Nat) (wf : checkModuleWf m = true) :
    checkModuleWf (middle k m) = true :=
  compactFrom_wf _ _ ((link k m).wf wf)

theorem middle_eval (k : Nat) (m : SinterModule) (args : List UInt64)
    (mem : Array ArenaView) (o : StepOutcome) :
    (∃ j, evalModule j (middle k m) args mem = some o) ↔
    (∃ j, evalModule j m args mem = some o) := by
  rw [middle,← dcePairs_evalModule (dce_pairs ..)]
  simp only [(link k m).eval]

theorem middle_forward (k : Nat) {fuel : Nat} {args : List UInt64}
    {mem : Array ArenaView} {o : StepOutcome} (h : evalModule fuel m args mem = some o) :
    evalModule fuel (middle k m) args mem = some o :=
  dcePairs_forward (dce_pairs ..) args mem o fuel (((link k m).eval ..).trans h)

/- A nonzero seed, a nonunit stride, a signed test, a tag test and a
   redundant bounds branch. The last block can also inject a bad edge. -/
private def guardFixture (limit : SinterSlot) (stride : UInt32) (last : SinterSlot := .trap 11) : SinterFunc :=
  SinterFunc.ofSlots "loop" 0 .i64
    #[.tok, .i64, .i64, .i64, .tok, .i64, .tok, .i64, .i64, .i64, .i64, .i64, .i64, .tok, .tok, .i64]
    #[⟨0,3,0,0,0⟩,⟨3,6,1,1,4⟩,⟨6,14,0,0,6⟩,⟨14,15,0,0,13⟩,⟨15,16,0,0,14⟩]
    #[.const64 .i64 1 4, limit, .br 1 0 1 0,
      .observePt 7 4, .cmp .ult false 5 3 2, .brCond 5 2 0 0 3 0 0 4,
      .const64 .i64 7 (2^62), .cmp .slt false 8 3 2, .cmp .ult false 9 3 7, .const64 .i64 10 4,
      .cmp .uge false 11 3 10, .aluImm .add64 12 3 stride, .cmp .ult false 15 3 2,
      .brCond 15 1 2 1 4 0 0 6, .ret .i64 3 13, last] #[1,3,12]

#guard
  let src := guardFixture (.const64 .i64 2 10) 2
  let t := lower src
  checkFuncWf #[] src && checkFuncWf #[] t &&
  t.getSlot? 3 == some (.observePt 7 4) &&
  t.getSlot? 7 == some (.aluImm .add64 8 5 0) &&
  t.getSlot? 8 == some (.aluImm .add64 9 5 0) &&
  t.getSlot? 10 == some (.aluImm .add64 11 5 0) &&
  t.getSlot? 12 == some (.aluImm .add64 15 5 0) &&
  t.getSlot? 13 == some (.br 1 2 1 6)

#guard
  let t := lower (guardFixture (.viewLen 2 0 0) 1)
  t.getSlot? 7 == some (.cmp .slt false 8 3 2) &&
  t.getSlot? 8 == some (.cmp .ult false 9 3 7) &&
  t.getSlot? 13 == some (.br 1 2 1 6)

#guard (Guard.lower? (guardFixture (.const64 .i64 2 (2^64-1)) 2)).isNone
#guard (Guard.lower? (guardFixture (.const64 .i64 2 10) 2 (.br 2 0 0 14))).isNone

end RegionLower
end Sinter.Core
