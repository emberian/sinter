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
  if body.isEmpty then [] else body.flatMap (Bounds.candidates f (AeGraph.computeDomInfo f) body)

def optimize (f : SinterFunc) :=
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
  dsimp only
  split
  · exact hoist_seq f _ _ (fun g => reduceChecks g (facts g (naturalLoops f))) (fun _ => checks_seq ..)
  · exact checks_seq ..

#trjitt_verify_axioms optimize_seq

def scalarList (xs : List SinterFunc) := ∀ x ∈ xs, scalar x = true

theorem Sequence.scalar_ok (h : Sequence f g) : scalar f = true → scalar g = true := by
  induction h with
  | refl => exact id
  | cons _ sc _ ih => exact fun eq => ih (sc eq)

def Row (x y : Option SinterFunc) :=
  match x,y with
  | none,none => True
  | some a,some b => correct a b
  | _,_ => False

theorem row_self (x : Option SinterFunc) : Row x x := by
  cases x
  · trivial
  · exact unchanged _

theorem row_change (ok : correct f g) (before after : List SinterFunc) (i : Nat) :
    Row (before ++ f :: after)[i]? (before ++ g :: after)[i]? := by
  induction before generalizing i with
  | nil =>
    cases i with
    | zero => exact ok
    | succ => exact row_self _
  | cons x xs ih =>
    cases i with
    | zero => exact unchanged _
    | succ => exact ih _

def completes (m : SinterModule) (args : List UInt64) (a : Mem) (o : StepOutcome)
    (fs : List SinterFunc) :=
  ∃ k, evalModule k {m with funcs := fs.toArray} args a = some o

variable (m : SinterModule) (args : List UInt64) (a : Mem) (o : StepOutcome)

theorem table_step {xs ys : List SinterFunc} (low : scalarList xs)
    (rows : ∀ i : Nat, Row xs[i]? ys[i]?) :
    completes m args a o xs ↔ completes m args a o ys := by
  refine module_sound (m := {m with funcs := xs.toArray}) (n := {m with funcs := ys.toArray})
    ?_ rfl args a o
  intro id
  have r := rows id.toNat
  by_cases h : id.toNat < xs.toArray.size <;> by_cases k : id.toNat < ys.toArray.size
  · have get := List.getElem?_eq_getElem (show id.toNat < xs.length by simpa using h)
    have get' := List.getElem?_eq_getElem (show id.toNat < ys.length by simpa using k)
    rw [get,get'] at r
    obtain ⟨P,law⟩ := r
    exact .inr ⟨_,_,P,⟨law,h,k,by simp,by simp,low _ (by simp)⟩⟩
  · simp only [List.size_toArray] at h k
    rw [List.getElem?_eq_getElem h,List.getElem?_eq_none (by omega)] at r
    contradiction
  · simp only [List.size_toArray] at h k
    rw [List.getElem?_eq_getElem k,List.getElem?_eq_none (by omega)] at r
    contradiction
  · exact .inl ⟨Nat.le_of_not_gt h,Nat.le_of_not_gt k⟩

theorem chain (h : Sequence f g) (before after : List SinterFunc)
    (low : scalarList (before ++ f :: after)) :
    completes m args a o (before ++ f :: after) ↔ completes m args a o (before ++ g :: after) := by
  induction h with
  | refl => rfl
  | cons ok sc _ ih =>
    refine (table_step m args a o low (row_change ok before after)).trans (ih ?_)
    simp only [scalarList,List.mem_append,List.mem_cons] at low ⊢
    rintro z (hz|rfl|hz)
    · exact low _ (.inl hz)
    · exact sc (low _ (.inr (.inl rfl)))
    · exact low _ (.inr (.inr hz))

theorem visit_table (before fs : List SinterFunc) (low : scalarList (before ++ fs)) :
    completes m args a o (before ++ fs) ↔ completes m args a o (before ++ fs.map optimize) := by
  induction fs generalizing before with
  | nil => rfl
  | cons f fs ih =>
    rw [List.map_cons]
    refine (chain m args a o (optimize_seq f) before fs low).trans ?_
    have ok : scalarList ((before ++ [optimize f]) ++ fs) := by
      simp only [scalarList,List.append_assoc,List.cons_append,List.nil_append,List.mem_append,
        List.mem_cons] at low ⊢
      rintro z (hz|rfl|hz)
      · exact low _ (.inl hz)
      · exact (optimize_seq f).scalar_ok (low _ (.inr (.inl rfl)))
      · exact low _ (.inr (.inr hz))
    simpa using ih _ ok

#trjitt_verify_axioms checks_seq
#trjitt_verify_axioms hoist_seq
#trjitt_verify_axioms Sequence.scalar_ok
#trjitt_verify_axioms row_self
#trjitt_verify_axioms row_change
#trjitt_verify_axioms table_step
#trjitt_verify_axioms chain
#trjitt_verify_axioms visit_table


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

#trjitt_verify_axioms tooth_atomic_motion_refused
#trjitt_verify_axioms tooth_atomic_reorder_refused
#trjitt_verify_axioms tooth_fence_gvn_refused

end Sinter.Opt.LoopOpt

namespace Sinter.Opt
open Sinter.Ir

def loopOpt (m : SinterModule) : SinterModule :=
  if m.funcs.toList.all LoopOpt.scalar then {m with funcs := m.funcs.map LoopOpt.optimize}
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

#trjitt_verify_axioms loopOpt_evalModule_sound
end Sinter.Opt
