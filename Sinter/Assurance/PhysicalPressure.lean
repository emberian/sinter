/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.PhysicalFailure
import Sinter.Assurance.PhysicalRetry

/-! Turn the recorded failure path into SafeSteps. Determinism fixes the
last ordinary transition immediately before the trap. -/
set_option autoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 4000000
namespace Sinter.Assurance.HeapSim.Pressure
open Ir Cert Cert.LogicalRelation Sinter.Runtime
open Allocator (procedure observe)

def Reached (n : Nat) (s : ExecState) (vs : Arenas) :=
  ∃ k t u log, k < n ∧ SafeSteps code s.arenas k s t ∧
    stepState code t = some (.next u) ∧
    t.funcId = procAllocIdx ∧ t.blkId = 10 ∧ u.funcId = procAllocIdx ∧ u.blkId = 20 ∧
    stepState code u = some (.trapped 10 vs log)

def Terminal (t u : ExecState) (vs : Arenas) :=
  t.funcId = procAllocIdx ∧ t.blkId = 10 ∧ u.funcId = procAllocIdx ∧ u.blkId = 20 ∧
  ∃ log, stepState code u = some (.trapped 10 vs log)

theorem walk_sound {prev s : ExecState} {n p vs} (iso : Isolated s.arenas) (pair : s.arenas.size ≤ 2)
    (guard : (walk n code prev s p).1) (result : (walk n code prev s p).2 = retry vs) :
    0 < n ∧ (Terminal prev s vs ∨ Reached (n-1) s vs) := by
  induction n generalizing prev s p with
  | zero => contradiction
  | succ n ih =>
    refine ⟨Nat.zero_lt_succ _,?_⟩
    simp only [walk] at guard result
    cases e : (Path.next code s p).2.2 with
    | none => rw [e] at result; simp [retry,observe] at result
    | some out =>
      rw [e] at guard result
      cases out with
      | returned => simp [retry,observe] at result
      | trapped k arenas log =>
        have edge := (Path.next_ok code s p guard).symm.trans e
        simp only [retry,observe,Option.some.injEq,Prod.mk.injEq,Allocator.Result.trap.injEq] at result
        obtain ⟨a,b,c,d,rfl,rfl⟩ := result
        exact .inl ⟨a,b,c,d,log,edge⟩
      | next u =>
        have ok := Path.splitEdge guard
        have edge := (Path.next_ok code s p ok.1).symm.trans e
        have f := private_step iso (.inr pair) edge
        obtain ⟨pos,done|more⟩ := ih (prev := s) (s := u) (p := (Path.next code s p).2.1)
          f.1 (by rw [← f.2.1]; exact pair) ok.2 result
        · obtain ⟨a,b,c,d,log,stop⟩ := done
          exact .inr ⟨0,s,u,log,pos,.zero _ (.refl iso),edge,a,b,c,d,stop⟩
        · obtain ⟨k,t,v,log,lt,steps,endEdge⟩ := more
          exact .inr ⟨k+1,t,v,log,by omega,.step edge (.refl iso) (steps.rebase f),endEdge⟩

theorem checked {s : ExecState} {n p vs} (iso : Isolated s.arenas) (pair : s.arenas.size ≤ 2)
    (guard : (check n s p).1) (result : (check n s p).2 = retry vs) : Reached n s vs := by
  rcases (walk_sound (prev := s) (n := n+1) (p := p) iso pair guard result).2 with done|rest
  · have eq := done.2.1.symm.trans done.2.2.2.1
    exact False.elim (by revert eq; decide)
  · exact rest

theorem replay {s : ExecState} {vs : Arenas} {p : Path.Path} {guard : Prop}
    (iso : Isolated vs) (pair : vs.size ≤ 2) (same : s.arenas = vs)
    (cert : check 255 s p = (guard,retry vs)) (ok : guard) : Reached 255 s vs := by
  refine checked (p := p) (by rw [same]; exact iso) (by rw [same]; exact pair) ?_ ?_
  · rw [cert]; exact ok
  · rw [cert]

theorem exhausted_prefix {w : World} {u : ArenaView} {small : Bool} {layout : UInt64}
    (ok : HeapOK w) (views : w.views = #[w.heap,u]) (tag : UInt64)
    (empty : Allocator.exhausted w.heap u layout small) :
    ∃ s, start (CompositionalLink.closedEnv code) procAllocIdx [tag,layout] #[] w.views = some s ∧
      s.arenas = w.views ∧ Reached 255 s w.views := by
  have iso := ok.spatial
  rw [views] at iso ⊢
  let s := beginAt tag layout w.heap u
  have same : s.arenas = #[w.heap,u] := by path_refl
  refine ⟨s,by path_refl,same,?_⟩
  cases small
  · exact replay (p := path false) iso (Nat.le_refl _) same (regular w.heap u tag layout) empty
  · exact replay (p := path true) iso (Nat.le_refl _) same (compact w.heap u tag layout) empty

/-- Mutation of the retry edge before refill gained a drain. -/
def staleEdge (s t : ExecState) :=
  (s.funcId = procAllocIdx ∧ s.blkId = 7 ∧ t.funcId = s.funcId ∧ t.blkId = 18) ∨
  (s.funcId = Perceus.ArrayLayout.alloc ∧ t.funcId = s.funcId) ∨
  (s.funcId = Perceus.ByteOp.idx .reserve ∧ t.funcId = s.funcId)


theorem rejected {t u : ExecState} (fn : t.funcId = procAllocIdx) (blk : t.blkId = 10) :
    ¬ staleEdge t u := by
  rw [staleEdge,fn,blk]
  rintro (⟨_,e,_⟩|⟨e,_⟩|⟨e,_⟩) <;> revert e <;> decide

variable {m : SinterModule} {s t u v x : ExecState} {a b c d : Arenas} {i j : Nat}
  {l r : List ObserveSnap}

theorem continues (steps : SafeSteps m a i s t) (edge : stepState m t = some (.next u)) :
    ∃ y, stepState m s = some (.next y) := by
  cases steps with
  | zero => exact ⟨u,edge⟩
  | step first _ _ => exact ⟨_,first⟩

/-- Determinism pins the predecessor of the trap even when a witness is
allowed to choose its own prefix length. -/
theorem predecessor (left : SafeSteps m a i s t) (right : SafeSteps m b j s v)
    (one : stepState m t = some (.next u)) (two : stepState m v = some (.next x))
    (stop : stepState m u = some (.trapped 10 c l))
    (halt : stepState m x = some (.trapped 10 d r)) : t = v := by
  induction left generalizing j with
  | zero =>
    cases right with
    | zero => rfl
    | step first _ more =>
      rw [one] at first
      cases first
      obtain ⟨_,next⟩ := continues more two
      rw [stop] at next
      cases next
  | step first _ more ih =>
    cases right with
    | zero =>
      rw [two] at first
      cases first
      obtain ⟨_,next⟩ := continues more one
      rw [halt] at next
      cases next
    | step second _ rest =>
      rw [first] at second
      cases second
      exact ih rest one

theorem no_safe {w : World} {u : ArenaView} {small : Bool} {layout : UInt64}
    (ok : HeapOK w) (views : w.views = #[w.heap,u]) (tag : UInt64)
    (empty : Allocator.exhausted w.heap u layout small) (log : List ObserveSnap) :
    let run : Run := ⟨[tag,layout],w,256,w.views,log,.outOfMemory⟩
    ¬ run.safeWith code staleEdge := by
  obtain ⟨s,entry,_,k,t,y,_,_,steps,edge,fn,blk,_,_,trap⟩ :=
    exhausted_prefix ok views tag empty
  intro run bad
  dsimp only [Run.safeWith,run] at bad
  obtain ⟨s',init,j,v,x,_,other,next,oom,halt⟩ := bad
  have eq : s = s' := Option.some.inj (entry.symm.trans init)
  subst s'
  have same := predecessor steps other edge next trap halt
  subst v
  exact rejected fn blk oom

/-- Both compact and regular exhaustion execute, frame and decode at
the same budget. The prefix fixes the actual final log. -/
theorem safe_failure {w : World} {u : ArenaView} {small : Bool} {layout : UInt64}
    (ok : HeapOK w) (limit : HeapLimit w) (views : w.views = #[w.heap,u]) (tag : UInt64)
    (empty : Allocator.exhausted w.heap u layout small) :
    ∃ log, let run : Run := ⟨[tag,layout],w,256,w.views,log,.outOfMemory⟩
           run.exec code ∧ run.safe code ∧ (∀ v h, run.decoded v h) ∧
             ¬ run.safeWith code staleEdge := by
  obtain ⟨s,entry,same,k,t,y,log,lt,steps,edge,fn,blk,dest,last,trap⟩ :=
    exhausted_prefix ok views tag empty
  rw [same] at steps
  let r : Run := ⟨[tag,layout],w,256,w.views,log,.outOfMemory⟩
  have safe : r.safe code :=
    ⟨s,entry,k,t,y,Nat.succ_lt_succ lt,steps,edge,
      .inl ⟨fn,blk,dest.trans fn.symm,last⟩,trap⟩
  exact ⟨log,Run.exec_of_safe safe,safe,fun _ _ =>
    ⟨Preserved.refl ok.spatial,w,rfl,ok,limit.2⟩,no_safe ok views tag empty log⟩

end Sinter.Assurance.HeapSim.Pressure
