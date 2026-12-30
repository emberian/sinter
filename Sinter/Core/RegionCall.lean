/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionIR

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Sinter.Core
open Sinter.Ir

def frame (s : ExecState) (d : VReg) : CallFrame :=
  ⟨s.funcId,s.blkId,s.pc+1,d,s.regs,s.regsHi⟩

structure Restored (fr : CallFrame) (t : ExecState) : Prop where
  func : t.funcId = fr.callerFunc
  block : t.blkId = fr.callerBlk
  pc : t.pc = fr.resumePc
  lo : ∃ v, t.regs = wrReg fr.callerRegs fr.retDst v
  hi : ∃ v, t.regsHi = wrRegHi t.regs.size fr.callerRegsHi fr.retDst v

inductive StackStep (s t : ExecState) : Prop where
  | same : t.frames = s.frames → StackStep s t
  | push (fr) : t.frames = fr :: s.frames → StackStep s t
  | pop (fr) : s.frames = fr :: t.frames → Restored fr t → StackStep s t

variable {m : SinterModule} {s t : ExecState}
theorem frame_step (eq : stepState m s = some (.next t)) : StackStep s t := by
  unfold stepState stepWith at eq
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  rename_i op _
  cases op <;> dsimp only at eq
  all_goals
    repeat' first | contradiction | split at eq
    all_goals cases eq
  all_goals first | exact .same rfl | exact .push _ rfl |
    exact .pop _ (by assumption) ⟨rfl,rfl,rfl,⟨_,rfl⟩,⟨_,rfl⟩⟩

theorem call_done (m : SinterModule) (depth n : Nat) (s : ExecState) :
    finish m (callUntil m depth n s) = runSteps n m s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [callUntil,runSteps]
    cases stepState m s with
    | none => rfl
    | some o =>
      cases o <;> try rfl
      simp only
      split <;> first | rfl | exact ih _

theorem call_exit {fr : CallFrame} {n k : Nat} {below extra : List CallFrame}
    (stack : s.frames = extra ++ fr :: below)
    (run : callUntil m below.length n s = some (k,.next t)) :
    k < n ∧ Restored fr t := by
  induction n generalizing s extra with
  | zero => contradiction
  | succ n ih =>
    rw [callUntil] at run
    split at run <;> try contradiction
    next u eq =>
      have resume (xs : List CallFrame) (hu : u.frames = xs ++ fr :: below) :
          k < n+1 ∧ Restored fr t := by
        have ne : u.frames.length ≠ below.length := by simp [hu]; omega
        rw [ite_eq_right (by simpa using ne)] at run
        obtain ⟨lt,h⟩ := ih hu run
        exact ⟨by omega,h⟩
      cases frame_step eq with
      | same h => exact resume _ (h.trans stack)
      | push p h => exact resume (p::extra) (by simp [h,stack])
      | pop p h ok =>
        cases extra with
        | cons a xs =>
          rw [stack,List.cons_append,List.cons.injEq] at h
          exact resume xs h.2.symm
        | nil =>
          rw [stack,List.nil_append,List.cons.injEq] at h
          obtain ⟨rfl,h⟩ := h
          rw [ite_eq_left (by simp [h])] at run
          cases run
          exact ⟨Nat.lt_succ_self _,ok⟩
    next o hn => cases run; exact (o _ rfl).elim

theorem call_frame {ty : ValTy} {d tokOut id off tok : UInt16} {cnt : UInt8}
    (eq : suppliedStep (.call ty d tokOut id off cnt tok) m s = some (.next t)) :
    t.frames = frame s d :: s.frames := by
  simp only [suppliedStep, stepWith] at eq
  repeat first | contradiction | split at eq
  all_goals cases eq <;> rfl

end Sinter.Core
