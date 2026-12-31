/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Path
import Sinter.Cert.OpenWorldLink

/-! Replay in an arbitrary fixed heap. A predicted word removes the
abstract arena from the execution of a load. The residual obligation
requires both the actual masked read and a live extent. All branches
use the same path tests as the SSA interpreter. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Assurance.PapTrace
open Sinter.Ir Sinter.Cert.LogicalRelation Sinter.Cert.CompositionalLink

def Read (W : World) (p : UInt64) (d : UInt32) (v : UInt64) :=
  Covers W (W.heap.maskedOff p d) 8 ∧ W.heap.readMasked .w64 true p d = v

abbrev Reads := UInt32 → UInt64

private def plain : Option SinterSlot → Prop
  | some (.sliceLoad ..) | some (.sliceStore ..)
  | some (.atomicLoad64 ..) | some (.atomicStore64 ..) | some (.atomicCas64 ..)
  | some (.atomicRmw64 ..) | some (.atomicOr64 ..) => False
  | _ => True

private theorem plain_ok {m s W} (h : plain (current (closedEnv m) s)) :
    Allowed W W (closedEnv m) s := by
  unfold Allowed
  cases e : current (closedEnv m) s with
  | none => trivial
  | some op =>
    rw [e] at h
    cases op <;> first | contradiction | trivial

def step (m : SinterModule) (s : ExecState) (W : World) (r : Reads) (bs : Path.Path) :
    Option Prop × Prop × Path.Path × Option StepOutcome :=
  match (m.funcs[s.funcId.toNat]?.bind fun f => f.indexedReader s.pc.toNat) with
  | some (.sliceLoad .w64 true dst 0 idx _ d) =>
    (some (Read W (rdReg s.regs idx) d (r d)),True,bs,
      stepWith (fun _ _ => some (.const64 .i64 dst (r d))) m s)
  | _ =>
    let a := Path.next m s bs
    (a.1,plain (m.funcs[s.funcId.toNat]?.bind fun f => f.indexedReader s.pc.toNat),a.2)

variable {W : World} {F : Frame} {m : SinterModule} {s : ExecState}
  {r : Reads} {bs : Path.Path} {n : Nat} {x : UInt64}

private theorem step_ok (ok : HeapOK W) (views : s.arenas = W.views)
    (guard : Path.holds (step m s W r bs).1) (allow : (step m s W r bs).2.1) :
    (step m s W r bs).2.2.2 = stepState m s ∧ Allowed W W (closedEnv m) s := by
  unfold step at guard allow ⊢
  rw [SinterFunc.indexedReader_eq,SinterFunc.slotReader_eq] at guard allow ⊢
  revert guard allow
  split <;> intro guard allow
  · rename_i dst idx tok d he
    change Read W (rdReg s.regs idx) d (r d) at guard
    have slot : current (closedEnv m) s = _ := he
    constructor
    · unfold stepState stepWith
      split
      next hf =>
        rw [getElem?_pos m.funcs s.funcId.toNat hf,Option.bind_some] at he
        split
        · rw [he]
          obtain ⟨hv,eq⟩ := getElem?_eq_some_iff.mp ok.arena
          have lt : (0 : UInt16).toNat < s.arenas.size := by rw [views]; exact hv
          have heap : s.arenas[(0 : UInt16).toNat] = W.heap := by
            simp only [views]; exact eq
          simp only [lt,heap,↓reduceDIte]
          have read := guard.2
          rw [read]; rfl
        · rfl
      · rfl
    · rw [Allowed,slot]
      exact ⟨W.heap,ok.arena,.inl guard.1⟩
  · exact ⟨Path.next_ok _ _ _ guard,plain_ok allow⟩

/-- The last instruction is checked separately. A nonempty return stack
is a transition back to the caller, not a successful external return. -/
def finish (m : SinterModule) (s : ExecState) : Option UInt64 := do
  let f ← m.funcs[s.funcId.toNat]?
  guard (s.blkId.toNat < f.blocks.size)
  let .ret _ v _ ← f.indexedReader s.pc.toNat | none
  match s.frames with
  | [] => some (rdReg s.regs v)
  | _ => none

private theorem finish_ok (h : finish m s = some x) :
    stepState m s = some (.returned x s.arenas s.snaps) := by
  simp only [finish,SinterFunc.indexedReader_eq,SinterFunc.slotReader_eq] at h
  cases hf : m.funcs[s.funcId.toNat]? with
  | none => rw [hf] at h; contradiction
  | some f =>
    rw [hf] at h
    obtain ⟨i,eq⟩ := getElem?_eq_some_iff.mp hf
    by_cases hb : s.blkId.toNat < f.blocks.size
    · simp [hb,guard] at h
      unfold stepState stepWith
      simp only [i,eq,hb,↓reduceDIte]
      cases sl : f.getSlot? s.pc.toNat with
      | none => rw [sl] at h; contradiction
      | some op =>
        rw [sl] at h
        cases op <;> try contradiction
        cases fr : s.frames <;> simp [fr] at h ⊢
        rw [h]
    · simp [hb,guard] at h; contradiction

def walk (m : SinterModule) (W : World) (r : Reads) :
    Nat → ExecState → Path.Path → Prop × Prop × Option UInt64
  | 0,s,_ => (True,s.arenas = W.views,finish m s)
  | n+1,s,bs =>
    let a := step m s W r bs
    match a.2.2.2 with
    | some (.next t) =>
      let b := walk m W r n t a.2.2.1
      (Path.requireEdge a.1 b.1,s.arenas = W.views ∧ a.2.1 ∧ b.2.1,b.2.2)
    | _ => (False,False,none)

theorem sound (ok : HeapOK W) (valid : F.Valid W)
    (guards : (walk m W r n s bs).1) (safe : (walk m W r n s bs).2.1)
    (result : (walk m W r n s bs).2.2 = some x) :
    ∃ snaps, Trace (closedEnv m) F (n+1) s W W (some (.returned x W.views snaps)) := by
  induction n generalizing s bs with
  | zero =>
    change s.arenas = W.views at safe
    have ret := finish_ok (m := m) (s := s) result
    rw [safe] at ret
    exact ⟨_,.ret safe ok valid ret⟩
  | succ n ih =>
    simp only [walk] at guards safe result
    split at result <;> try contradiction
    next t e =>
      rw [e] at guards safe
      obtain ⟨views,allow,rest⟩ := safe
      obtain ⟨edge,more⟩ := Path.splitEdge guards
      obtain ⟨tick,permitted⟩ := step_ok ok views edge allow
      obtain ⟨snaps,tail⟩ := ih more rest result
      have idle : Transition F W W :=
        ⟨ok,ok,valid,valid,.refl ..,.inl rfl,fun _ => ⟨rfl,rfl⟩,fun _ l h => (h l).elim⟩
      exact ⟨snaps,.next views (tick.symm.trans e) permitted (.inl rfl) idle tail⟩

def stable (W : World) : Nat → Prop
  | 0 => W.views = W.views
  | n+1 => W.views = W.views ∧ True ∧ stable W n

theorem stable_ok (W : World) (n : Nat) : stable W n := by
  induction n with
  | zero => exact rfl
  | succ _ ih => exact ⟨rfl,trivial,ih⟩


/-- A successful trace gives a safe observation at any budget. Before
the final step it gives a timeout. No step bounds are transferred from
the source to the target or conversely. -/
theorem resize {e : Environment} {U : World} {snaps}
    (trace : Trace e F n s W U (some (.returned x U.views snaps))) (fuel : Nat) :
    (∃ V, Trace e F fuel s W V none) ∨
      Trace e F fuel s W U (some (.returned x U.views snaps)) := by
  induction n generalizing fuel s W with
  | zero => cases trace
  | succ n ih =>
    cases trace with
    | ret views ok valid tick =>
      cases fuel with
      | zero => exact .inl ⟨_,.timeout views ok valid⟩
      | succ => exact .inr (.ret views ok valid tick)
    | next views tick permit sync step rest =>
      cases fuel with
      | zero => exact .inl ⟨_,.timeout views step.old step.valid⟩
      | succ k =>
        rcases ih rest k with ⟨_,timeout⟩|done
        · exact .inl ⟨_,.next views tick permit sync step timeout⟩
        · exact .inr (.next views tick permit sync step done)

end Sinter.Assurance.PapTrace
