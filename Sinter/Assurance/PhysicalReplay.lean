/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.PhysicalHeap

/-! Replaying an SSA prefix with a write-set check. The check is local to
the executed instructions. Uncalled procedures can still write guest views. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace Sinter.Assurance
open Ir Ir.Slab Cert Cert.LogicalRelation
variable {m : SinterModule} {s t u : ExecState} {a b : Arenas} {n k : Nat}

theorem SafeSteps.last (steps : SafeSteps m a n s t) : Preserved a t.arenas := by
  induction steps with
  | zero _ f => exact f
  | step _ _ _ ih => exact ih

theorem SafeSteps.rebase (steps : SafeSteps m b n s t) (f : Preserved a b) :
    SafeSteps m a n s t := by
  induction steps with
  | zero _ g => exact .zero _ (f.trans g)
  | step e g _ ih => exact .step e (f.trans g) ih

theorem SafeSteps.append (x : SafeSteps m a n s t) (y : SafeSteps m t.arenas k t u) :
    SafeSteps m a (n+k) s u := by
  induction x with
  | zero _ f => rw [Nat.zero_add]; exact y.rebase f
  | step e f _ ih => rw [Nat.succ_add]; exact .step e f (ih y)

namespace HeapSim

def privateWrite : Option SinterSlot → Bool
  | some (.sliceStore _ _ i ..) | some (.atomicOr64 _ i ..)
  | some (.atomicStore64 _ _ i ..) | some (.atomicCas64 _ _ _ i ..)
  | some (.atomicRmw64 _ _ _ _ i ..) => decide (i.toNat < 2)
  | _ => true

def allowed (m : SinterModule) (s : ExecState) :=
  privateWrite (m.funcs[s.funcId.toNat]!.indexedReader s.pc.toNat)

theorem shape_store (v : ArenaView) (width : MemWidth) (x y : UInt64) (d : UInt32) :
    Shape v (v.writeMasked width x d y) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  cases width <;> simp [ArenaView.writeMasked]
  split <;> simp

theorem private_step (iso : Isolated s.arenas) (perm : allowed m s = true ∨ s.arenas.size ≤ 2)
    (e : stepState m s = some (.next t)) : Preserved s.arenas t.arenas := by
  have resize {i : Nat} (hi : i < s.arenas.size)
      (guard : decide (i < 2) = true ∨ s.arenas.size ≤ 2) : i < 2 :=
    guard.elim of_decide_eq_true (Nat.lt_of_lt_of_le hi)
  unfold stepState stepWith at e
  split at e
  · rename_i hf
    split at e
    · simp only [allowed,hf,getElem!_pos,SinterFunc.indexedReader_eq,
        SinterFunc.slotReader_eq] at perm
      cases sl : m.funcs[s.funcId.toNat].getSlot? s.pc.toNat with
      | none => rw [sl] at e; contradiction
      | some op =>
        rw [sl] at perm e
        dsimp only at e
        cases op <;> dsimp only at e
        case sliceStore width _ i _ _ _ _ =>
          split at e
          · rename_i hi
            cases e
            apply Shape.replace iso (resize hi perm)
              (getElem?_pos s.arenas i.toNat hi)
            split
            · exact ⟨rfl,rfl,rfl,by simp [ArenaView.writeMasked128]⟩
            · exact shape_store ..
          · cases e
        case atomicCas64 _ _ _ i _ _ _ _ _ =>
          split at e
          · rename_i hi
            cases e
            dsimp only
            split
            · exact Shape.replace iso (resize hi perm)
                (getElem?_pos s.arenas i.toNat hi) (shape_store ..)
            · exact Preserved.refl iso
          · cases e
        case atomicOr64 _ i _ _ | atomicStore64 _ _ i _ _ _ _ | atomicRmw64 _ _ _ _ i _ _ _ _ =>
          split at e
          · rename_i hi
            cases e
            exact Shape.replace iso (resize hi perm)
              (getElem?_pos s.arenas i.toNat hi) (shape_store ..)
          · cases e
        all_goals
          repeat' first | contradiction | (cases e <;> exact Preserved.refl iso) | split at e
    · contradiction
  · contradiction

/-- Symbolically execute exactly n ordinary transitions. A trap or return
inside the prefix invalidates the certificate. -/
def prefixSteps : Nat → SinterModule → ExecState → Path.Path → Prop × Option ExecState
  | 0,_,s,_ => (True,some s)
  | n+1,m,s,bs =>
    let e := Path.next m s bs
    match e.2.2 with
    | some (.next t) =>
      let rest := prefixSteps n m t e.2.1
      (Path.requireEdge e.1 rest.1,if allowed m s then rest.2 else none)
    | _ => (False,none)

theorem prefix_sound {bs} (iso : Isolated s.arenas) (guard : (prefixSteps n m s bs).1)
    (last : (prefixSteps n m s bs).2 = some t) : SafeSteps m s.arenas n s t := by
  induction n generalizing bs s with
  | zero =>
    change some s = some t at last
    cases last; exact .zero _ (.refl iso)
  | succ n ih =>
    simp only [prefixSteps] at guard last
    cases e : (Path.next m s bs).2.2 with
    | none => rw [e] at last; contradiction
    | some step =>
      rw [e] at guard last
      cases step with
      | returned | trapped => contradiction
      | next u =>
        have pair := Path.splitEdge guard
        have step := (Path.next_ok m s bs pair.1).symm.trans e
        cases ok : allowed m s with
        | false => rw [ok] at last; contradiction
        | true =>
          rw [ok] at last
          have frame := private_step iso (.inl ok) step
          exact .step step (.refl iso) ((ih frame.1 pair.2 last).rebase frame)

/-- For the two-view procedure ABI no guest is present. Every successful
call, including recursive and tail calls, has a safe prefix at its real fuel. -/
theorem returned_steps {word vs log} (iso : Isolated s.arenas) (pair : s.arenas.size ≤ 2)
    (run : runSteps n m s = some (.returned word vs log)) :
    ∃ k t, k < n ∧ SafeSteps m s.arenas k s t ∧
      stepState m t = some (.returned word vs log) := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [runSteps] at run
    cases edge : stepState m s with
    | none => rw [edge] at run; contradiction
    | some out =>
      rw [edge] at run
      cases out with
      | trapped => cases run
      | returned =>
        cases run
        exact ⟨0,s,Nat.zero_lt_succ _,.zero _ (.refl iso),edge⟩
      | next u =>
        have f := private_step iso (.inr pair) edge
        obtain ⟨k,t,lt,steps,ret⟩ := ih f.1 (by rw [← f.2.1]; exact pair) run
        exact ⟨k+1,t,Nat.succ_lt_succ lt,.step edge (.refl iso) (steps.rebase f),ret⟩

theorem eval_steps (m : SinterModule) (n : Nat) (xs : AbiWords) (vs : Arenas) :
    evalModule n m xs vs = (start (CompositionalLink.closedEnv m) m.entryFunc xs #[] vs).bind
      (runSteps n m) := by
  have run : ∀ k, (CompositionalLink.closedEnv m).run k = runSteps k m := by
    intro k
    induction k with
    | zero => funext x; rfl
    | succ k ih =>
      funext x
      rw [CompositionalLink.Environment.run,runSteps,ih]
      simp only [CompositionalLink.Environment.tick,CompositionalLink.closedEnv]
      cases stepState m x with
      | none => rfl
      | some out => cases out <;> rfl
  have e := CompositionalLink.eval_closed m m.entryFunc n xs vs
  rw [eval_start,run] at e
  exact e.symm

theorem successful {r : Run} {y : UInt64} (answer : r.result = .answer y)
    (iso : Isolated r.initial.views) (pair : r.initial.views.size ≤ 2) (exec : r.exec m) :
    r.safe m := by
  rw [Run.exec,answer,eval_steps] at exec
  cases entry : start (CompositionalLink.closedEnv m) m.entryFunc r.args #[] r.initial.views with
  | none => rw [entry] at exec; contradiction
  | some s =>
    rw [entry,Option.bind_some] at exec
    have base : s.arenas = r.initial.views := by
      unfold start at entry
      cases h : (CompositionalLink.closedEnv m).code.funcs[m.entryFunc.toNat]? with
      | none => simp [h] at entry
      | some fn =>
        simp only [h,Option.bind_some,Option.bind_eq_bind] at entry
        split at entry
        · rename_i hb
          cases e : fn.getArgs fn.blocks[0].paramsOff fn.blocks[0].paramsCnt with
          | none => simp [e] at entry
          | some args =>
            simp only [e,Option.bind_some] at entry
            split at entry <;> cases entry
            rfl
        · contradiction
    refine ⟨s,entry,?_⟩
    rw [answer,← base]
    exact returned_steps (base.symm ▸ iso) (by rw [base]; exact pair) exec

theorem invoke_safe {id args heap work word post} {w : World}
    (ok : HeapOK w) (views : w.views = #[heap,work])
    (call : Allocator.observe (Allocator.invoke id args heap work) = .ok word post) :
    ∃ log, let r : Run := ⟨args,w,256,post,log,.answer word⟩
           r.exec (Allocator.procedure id) ∧ r.safe (Allocator.procedure id) := by
  have actual : ∃ log, Allocator.invoke id args heap work = some (.returned word post log) := by
    cases h : Allocator.invoke id args heap work with
    | none => rw [h] at call; contradiction
    | some out =>
      rw [h] at call
      cases out with
      | next | trapped => contradiction
      | returned y a l => cases call; exact ⟨l,rfl⟩
  obtain ⟨log,exec⟩ := actual
  let r : Run := ⟨args,w,256,post,log,.answer word⟩
  have run : r.exec (Allocator.procedure id) := by
    change evalModule 256 _ args w.views = some (.returned word post log)
    rw [views]; exact exec
  exact ⟨log,run,successful rfl ok.spatial (by change w.views.size ≤ 2; rw [views]; exact Nat.le_refl _) run⟩

end HeapSim
end Sinter.Assurance
