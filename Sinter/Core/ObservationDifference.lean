-- SPDX-License-Identifier: AGPL-3.0-only
/-! A finite-difference summary for a counted transition. The complete
summary supports arbitrary callers. A smaller checkpoint discards one
coordinate under a condition on the caller's state. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.Difference

def pairs (n : Nat) := n * (n-1) / 2
def triples (n : Nat) := pairs n * (n-2) / 3

theorem pairs_succ (n : Nat) : pairs (n+1) = pairs n + n := by
  unfold pairs
  have split : (n+1) * (n+1-1) = n * (n-1) + n*2 := by
    cases n with
    | zero => rfl
    | succ n =>
      change (n.succ.succ * n.succ) = n.succ * n + n.succ * 2
      rw [Nat.succ_mul n.succ, Nat.mul_succ n.succ, Nat.mul_two, Nat.add_assoc]
  rw [split, Nat.add_mul_div_right _ _ (by decide)]

private theorem twice (n : Nat) : pairs n + pairs n = n * (n-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs_succ]
    have expand : (n+1) * (n+1-1) = n * (n-1) + n + n := by
      cases n with
      | zero => rfl
      | succ n =>
        change (n.succ.succ * n.succ) = n.succ * n + n.succ + n.succ
        rw [Nat.succ_mul n.succ, Nat.mul_succ n.succ]
    rw [expand, ← ih]
    simp only [Nat.add_left_comm, Nat.add_comm]

theorem triples_succ (n : Nat) : triples (n+1) = triples n + pairs n := by
  have expand : pairs (n+1) * (n+1-2) = pairs n * (n-2) + pairs n * 3 := by
    rw [pairs_succ]
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        change (pairs (n+2) + (n+2)) * (n+1) = pairs (n+2) * n + pairs (n+2) * 3
        have dbl : pairs (n+2) + pairs (n+2) = (n+2)*(n+1) := twice (n+2)
        rw [Nat.add_mul, Nat.mul_succ, ← dbl, Nat.mul_succ _ 2, Nat.mul_two]
        simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  unfold triples
  rw [expand, Nat.add_mul_div_right _ _ (by decide)]

/-- Three local laws determine the observable part of any number of
    transitions. The hidden state can have arbitrary type and size. -/
theorem chunk {S : Type} (step : S → S) (a b i : S → Nat) (d : Nat)
    (A : ∀ s, a (step s) = a s + b s)
    (B : ∀ s, b (step s) = b s + i s)
    (I : ∀ s, i (step s) = i s + d)
    (s : S) (n : Nat) :
    let t := Nat.repeatTR step n s
    a t = a s + b s * n + i s * pairs n + d * triples n ∧
    b t = b s + i s * n + d * pairs n ∧
    i t = i s + d * n := by
  rw [← Nat.repeat_eq_repeatTR]
  induction n with
  | zero => simp [Nat.repeat, pairs, triples]
  | succ n ih =>
    obtain ⟨ea,eb,ei⟩ := ih
    simp only [Nat.repeat, A, B, I, ea, eb, ei, pairs_succ, triples_succ,
      Nat.mul_add, Nat.mul_one, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, and_self]

abbrev State := Nat × Nat × Nat

def seed (k : Nat) : State := (k,0,0)
def advance (s : State) : State := (s.1+s.2.1,s.2.1+s.2.2,s.2.2+1)
def push (s : State) (m : Nat) : State := Nat.repeatTR advance m s
def resume (s : State) (n : Nat) := (push s n).1

/-- A property of an incoming state, regardless of its provenance. -/
def Fits (s : State) : Prop := s.2.1 = pairs s.2.2

theorem seed_fits (k : Nat) : Fits (seed k) := by
  change 0 = pairs 0
  decide +kernel

theorem advance_fits (s : State) (h : Fits s) : Fits (advance s) := by
  change s.2.1 + s.2.2 = pairs (s.2.2 + 1)
  rw [pairs_succ, show s.2.1 = _ from h]

theorem push_fits (s : State) (m : Nat) (h : Fits s) : Fits (push s m) := by
  unfold push
  rw [← Nat.repeat_eq_repeatTR]
  induction m with
  | zero => exact h
  | succ m ih => exact advance_fits _ ih

/-- A checkpoint contains only the total and position. -/
def freeze (s : State) := (s.1,s.2.2)

def fromCheckpoint (c : Nat × Nat) (n : Nat) :=
  c.1 + pairs c.2 * n + c.2 * pairs n + triples n

def fast (s : State) (n : Nat) := fromCheckpoint (freeze s) n

private theorem resume_eq (s : State) (n : Nat) :
    resume s n = s.1 + s.2.1 * n + s.2.2 * pairs n + triples n := by
  simpa only [resume,push,Nat.one_mul] using (chunk advance Prod.fst (fun t => t.2.1)
    (fun t => t.2.2) 1 (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) s n).1

theorem resume_fast (s : State) (n : Nat) (h : Fits s) : resume s n = fast s n := by
  rw [resume_eq, show s.2.1 = _ from h]
  rfl

/-- The exact weakest condition for this residual. Even a single future
    step distinguishes a missing increment. At zero steps the guard is
    unnecessary. -/
theorem resume_fast_iff (s : State) (n : Nat) :
    resume s n = fast s n ↔ n = 0 ∨ Fits s := by
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos n with hz | hp
    · exact Or.inl hz
    rw [resume_eq] at h
    exact Or.inr (Nat.mul_right_cancel hp
      (Nat.add_left_cancel (Nat.add_right_cancel (Nat.add_right_cancel h))))
  · rintro (rfl | h)
    · simp [resume_eq, fast, fromCheckpoint, freeze, pairs, triples]
    · exact resume_fast s n h

theorem open_iff (s : State) : (∀ n, resume s n = fast s n) ↔ Fits s := by
  refine ⟨fun h => ?_,fun h n => resume_fast s n h⟩
  exact ((resume_fast_iff s 1).mp (h 1)).resolve_left (by decide)

/-- Prefixes compose independently of how a caller segmented the work. -/
theorem push_add (s : State) (i j : Nat) : push (push s i) j = push s (i+j) := by
  unfold push
  rw [← Nat.repeat_eq_repeatTR]
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.add_succ]
    exact congrArg advance ih

/-- A context that still knows the original seed and elapsed position can
    avoid reading any checkpoint payload. -/
theorem resume_seed (k i n : Nat) : resume (push (seed k) i) n = k + triples (i+n) := by
  unfold resume
  rw [push_add]
  change resume (seed k) (i+n) = _
  simp [resume_eq, seed]

end Sinter.Core.Observation.Difference
