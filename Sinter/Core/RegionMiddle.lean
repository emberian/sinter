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
  obtain ⟨_,_,_,_,_,_,_,_,_,rfl⟩ := m.info
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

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

inductive Active (m n : SinterModule) (s : ExecState) : Prop
  | same (eq : Same m n s.funcId)
  | line {f t g xs ys} (cur : Current f m s) (dst : Current t n s)
      (src : Window f s.pc xs) (out : Window t s.pc ys)
      (body : Line g xs ys) (ok : g.Valid s) (clean : Clean g s)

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

theorem step (l : Link m n) (a : Active m n s) (stk : Stack m n s.frames) : Sound m n s := by
  cases a with
  | same eq => exact unchanged l eq stk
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

end RegionLower
end Sinter.Core
