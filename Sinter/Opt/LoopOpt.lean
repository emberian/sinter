-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Opt.LoopMotion

set_option autoImplicit false
namespace Sinter.Opt.LoopOpt
open Sinter.Ir
variable {f g : SinterFunc}

def hoist (f : SinterFunc) (h : Nat) : Nat → SinterFunc
  | 0 => f
  | k+1 => match Motion.pick f h with
    | some c => if c.enabled f then hoist (c.apply f) h k else f
    | none => f

def reduceChecks (f : SinterFunc) : List Bounds.Fact → SinterFunc
  | [] => f
  | c::cs => reduceChecks (if c.enabled f then c.apply f else f) cs

def facts (f : SinterFunc) (ls : List Loop) : List Bounds.Fact :=
  let body := (ls.flatMap (·.body)).eraseDups
  if body.isEmpty then [] else
  match AeGraph.splitBlockSlices f with
  | some bSlices =>
    let dom := AeGraph.computeDomInfoFromSlices f f.blocks.size bSlices
    body.flatMap (Bounds.candidatesFromSlices f bSlices dom body)
  | none =>
    body.flatMap (Bounds.candidates f (AeGraph.computeDomInfo f) body)

-- Dominator construction is unnecessary unless a preheader can
-- contribute a movable instruction or a guard can have a matching use.
private def hasWork (f : SinterFunc) : Bool := Id.run do
  let some ops := f.decodeAllSlots | return true
  if let some pre := f.blocks[0]? then
    if let some (SinterSlot.br h ..) := f.slotReader (pre.endOp - 1).toNat then
      if (Motion.pick f h.toNat).isSome then return true
  let mut seen : List (VReg × VReg × Bool) := []
  for op in ops do
    if let .cmp cc w _ x y := op then
      if cc == .ult || cc == .uge then
        if seen.contains (x,y,w) then return true
        seen := (x,y,w) :: seen
  return false

def optimize (f : SinterFunc) :=
  if !hasWork f then f else
  let ls := naturalLoops f
  let g := match ls.find? (fun l => l.outside == [0]) with
    | some l => hoist f l.header 32
    | none => f
  reduceChecks g (facts g ls)

theorem checks_seq (f : SinterFunc) (cs : List Bounds.Fact) :
    Sequence f (reduceChecks f cs) := by
  induction cs generalizing f with
  | nil => exact .refl _
  | cons c cs ih =>
    rw [reduceChecks]
    split
    next h => exact .cons (Bounds.sound h) (Bounds.scalar_apply h) (ih _)
    next => exact ih _

theorem hoist_seq (f : SinterFunc) (h k : Nat) (rest : SinterFunc → SinterFunc)
    (ok : ∀ g, Sequence g (rest g)) : Sequence f (rest (hoist f h k)) := by
  induction k generalizing f with
  | zero => exact ok f
  | succ k ih =>
    rw [hoist]
    split
    · split
      next en => exact .cons (Motion.sound en) (Motion.scalar_apply en) (ih _)
      next => exact ok f
    · exact ok f

theorem optimize_seq (f : SinterFunc) : Sequence f (optimize f) := by
  unfold optimize
  split
  · exact .refl _
  dsimp only
  split
  · exact hoist_seq f _ _ (fun g => reduceChecks g (facts g (naturalLoops f))) (fun _ => checks_seq ..)
  · exact checks_seq ..

/-- A single sequential pass avoids indexing the slab once for every
    PC during kernel reduction. Retain the partial decoder on bad input. -/
private def scalarStream (f : SinterFunc) :=
  match f.decodeAllSlots with
  | some xs => xs.all scalarSlot
  | none => scalar f

private theorem scalarStream_eq (f : SinterFunc) : scalarStream f = scalar f := by
  unfold scalarStream
  split
  next xs h =>
    apply Bool.eq_iff_iff.mpr
    rw [scalar, allOps_eq_slow, allOpsSlow, List.all_eq_true, List.all_eq_true]
    constructor
    · intro ok i hi
      have lt : i < xs.length := by rw [SinterFunc.length_of_decode h]; exact List.mem_range.mp hi
      rw [SinterFunc.getSlot?_of_decode h i lt]
      exact ok _ (List.getElem_mem ..)
    · intro ok x hx
      obtain ⟨i,lt,rfl⟩ := List.getElem_of_mem hx
      have hi := ok i (List.mem_range.mpr (by rwa [← SinterFunc.length_of_decode h]))
      rw [SinterFunc.getSlot?_of_decode h i lt] at hi
      exact hi
  · rfl

def hiSafe (f : SinterFunc) : Bool :=
  scalarStream f || hiBoundaryClean f (hiCleanMask f)

def hiSafeList (xs : List SinterFunc) := ∀ x ∈ xs, hiSafe x = true

def optimizeIfScalar (f : SinterFunc) : SinterFunc :=
  if scalarStream f then optimize f else f

def scalarList (xs : List SinterFunc) := ∀ x ∈ xs, scalar x = true

theorem Sequence.scalar_ok (h : Sequence f g) : scalar f = true → scalar g = true := by
  induction h with
  | refl => exact id
  | cons _ sc _ ih => exact fun eq => ih (sc eq)

def Row (x y : Option SinterFunc) :=
  match x,y with
  | none,none => True
  | some a,some b => a = b ∨ (scalar a = true ∧ correct a b)
  | _,_ => False

theorem row_self (x : Option SinterFunc) : Row x x := by
  cases x
  · trivial
  · exact .inl rfl

theorem row_change (hsc : scalar f = true) (ok : correct f g) (before after : List SinterFunc) (i : Nat) :
    Row (before ++ f :: after)[i]? (before ++ g :: after)[i]? := by
  induction before generalizing i with
  | nil =>
    cases i with
    | zero => exact .inr ⟨hsc, ok⟩
    | succ => exact row_self _
  | cons x xs ih =>
    cases i with
    | zero => exact .inl rfl
    | succ => exact ih _

def completes (m : SinterModule) (args : List UInt64) (a : Mem) (o : StepOutcome)
    (fs : List SinterFunc) :=
  ∃ k, evalModule k {m with funcs := fs.toArray} args a = some o

variable (m : SinterModule) (args : List UInt64) (a : Mem) (o : StepOutcome)

theorem table_step {xs ys : List SinterFunc} (safe : hiSafeList xs)
    (rows : ∀ i : Nat, Row xs[i]? ys[i]?) :
    completes m args a o xs ↔ completes m args a o ys := by
  refine module_sound (m := {m with funcs := xs.toArray}) (n := {m with funcs := ys.toArray})
    ?_ rfl args a o
  intro id
  have r := rows id.toNat
  by_cases h : id.toNat < xs.toArray.size <;> by_cases k : id.toNat < ys.toArray.size
  · have hlt : id.toNat < xs.length := by simpa using h
    have klt : id.toNat < ys.length := by simpa using k
    have get := List.getElem?_eq_getElem hlt
    have get' := List.getElem?_eq_getElem klt
    rw [get,get'] at r
    rcases r with eq | ⟨hsc, ⟨P,law⟩⟩
    · have hs := safe xs[id.toNat] (by simp)
      rw [hiSafe, scalarStream_eq] at hs
      rcases Bool.or_eq_true_iff.mp hs with hsc | hclean
      · obtain ⟨P, law⟩ := unchanged xs[id.toNat]
        exact .inr (.opt _ _ P ⟨law, h, k, by simp, by simp [eq], hsc⟩)
      · exact .inr (.exact h k (by simp [eq]) (hiCleanMask xs[id.toNat]) (by simpa using hclean))
    · exact .inr (.opt _ _ P ⟨law, h, k, by simp, by simp, hsc⟩)
  · simp only [List.size_toArray] at h k
    rw [List.getElem?_eq_getElem h,List.getElem?_eq_none (by omega)] at r
    contradiction
  · simp only [List.size_toArray] at h k
    rw [List.getElem?_eq_getElem k,List.getElem?_eq_none (by omega)] at r
    contradiction
  · exact .inl ⟨Nat.le_of_not_gt h,Nat.le_of_not_gt k⟩

theorem chain (hsc : scalar f = true) (h : Sequence f g) (before after : List SinterFunc)
    (safe : hiSafeList (before ++ f :: after)) :
    completes m args a o (before ++ f :: after) ↔ completes m args a o (before ++ g :: after) := by
  induction h with
  | refl => rfl
  | cons ok sc _ ih =>
    refine (table_step m args a o safe (row_change hsc ok before after)).trans (ih (sc hsc) ?_)
    simp only [hiSafeList,List.mem_append,List.mem_cons] at safe ⊢
    rintro z (hz|rfl|hz)
    · exact safe _ (.inl hz)
    · rw [hiSafe, scalarStream_eq]; exact Bool.or_eq_true_iff.mpr (.inl (sc hsc))
    · exact safe _ (.inr (.inr hz))

theorem visit_table (before fs : List SinterFunc) (safe : hiSafeList (before ++ fs)) :
    completes m args a o (before ++ fs) ↔ completes m args a o (before ++ fs.map optimizeIfScalar) := by
  induction fs generalizing before with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons]
    by_cases hsc : scalar f = true
    · have hopt : optimizeIfScalar f = optimize f := by simp [optimizeIfScalar, scalarStream_eq, hsc]
      rw [hopt]
      refine (chain m args a o hsc (optimize_seq f) before fs safe).trans ?_
      have ok : hiSafeList ((before ++ [optimize f]) ++ fs) := by
        simp only [hiSafeList,List.append_assoc,List.cons_append,List.nil_append,List.mem_append,
          List.mem_cons] at safe ⊢
        rintro z (hz|rfl|hz)
        · exact safe _ (.inl hz)
        · rw [hiSafe, scalarStream_eq]; exact Bool.or_eq_true_iff.mpr (.inl ((optimize_seq f).scalar_ok hsc))
        · exact safe _ (.inr (.inr hz))
      simpa using ih _ ok
    · have hopt : optimizeIfScalar f = f := by simp [optimizeIfScalar, scalarStream_eq, hsc]
      rw [hopt]
      have ok : hiSafeList ((before ++ [f]) ++ fs) := by
        simpa [List.append_assoc] using safe
      simpa [List.append_assoc] using ih (before ++ [f]) ok

/-- #tooth An unused old value cannot license DCE or LICM. -/
theorem tooth_atomic_motion_refused (o : MemOrder) (op : AtomicRmwOp) :
    let slots : List SinterSlot :=
      [.atomicLoad64 2 3 o 0 0 1 0, .atomicStore64 3 o 0 0 0 1 0,
       .atomicCas64 2 3 o 0 0 0 0 1 8, .atomicRmw64 op 2 3 o 0 0 0 1 8, .atomicFence 3 o 1]
    slots.all (fun s => (Motion.read s).isNone && !Dce.dropSlot ⟨false, ByteArray.empty⟩ s) = true := rfl

private def atomicPair (a b c : SinterSlot) (tok : VReg) : SinterModule :=
  { funcs := #[SinterFunc.ofSlots "atomic_pair" 1 .i64
      #[.i64,.tok,.i64,.tok,.i64,.tok,.tok] #[⟨0,4,0,1,1⟩]
      #[a,b,c,.ret .i64 4 tok] #[0]], entryFunc := 0 }

set_option maxRecDepth 65536 in
/-- #tooth Both the forged programs and the originals are well-formed.
    Only the original has the right sequence of observable operations. -/
theorem tooth_atomic_reorder_refused :
    let a := SinterSlot.atomicLoad64 2 3 .acquire 0 0 1 8
    let f := SinterSlot.atomicFence 5 .seqCst 3
    let m := atomicPair a f (.atomicLoad64 4 6 .acquire 0 0 5 8) 6
    let cse := atomicPair a f (.mov .i64 4 2) 5
    let swapped := atomicPair a (.atomicLoad64 4 5 .acquire 0 0 3 8) (.atomicFence 6 .seqCst 5) 6
    let t : AeGraph.AeModTrace := { funcs := #[{ steps := #[.id,.id,.id,.id] }] }
    checkModuleWf cse && checkModuleWf swapped && AeGraph.checkAeRewrite m m t &&
      !AeGraph.checkAeRewrite m cse AeGraph.sampleIllegalAcrossStoreTrace &&
      !AeGraph.checkAeRewrite m swapped t := by decide +kernel

set_option maxRecDepth 65536 in
/-- #tooth An acquire also invalidates ordinary load numbering. -/
theorem tooth_fence_gvn_refused :
    let m := atomicPair (.sliceLoad .w64 true 2 0 0 1 0) (.atomicFence 3 .acquire 1)
    let src := m (.sliceLoad .w64 true 4 0 0 3 0) 3
    let dst := m (.mov .i64 4 2) 3
    checkModuleWf src && checkModuleWf dst &&
      !AeGraph.checkAeRewrite src dst AeGraph.sampleIllegalAcrossStoreTrace := by decide +kernel

end Sinter.Opt.LoopOpt

namespace Sinter.Opt
open Sinter.Ir

def loopOpt (m : SinterModule) : SinterModule :=
  if m.funcs.toList.all LoopOpt.hiSafe then
    {m with funcs := m.funcs.map LoopOpt.optimizeIfScalar}
  else m

theorem loopOpt_evalModule_sound (m : SinterModule) (args : List UInt64) (mem : Array ArenaView)
    (o : StepOutcome) :
    (∃ k, evalModule k (loopOpt m) args mem = some o) ↔
    (∃ k, evalModule k m args mem = some o) := by
  unfold loopOpt
  split
  next h =>
    simpa [LoopOpt.completes,← Array.toList_map] using (LoopOpt.visit_table m args mem o [] m.funcs.toList
      (List.all_eq_true.mp h)).symm
  · rfl

end Sinter.Opt
