-- SPDX-License-Identifier: AGPL-3.0-only
/-!
# Observing a block of state transitions

The total *uncapped* advance of a block is a sufficient observation when
the final value is below the cap. Every advance is nonnegative, so this
guard covers all intermediate states. In the other case run the original
transitions, including every wrap, from the untouched entry state.
-/
set_option autoImplicit false
namespace Sinter.Core.Observation.Block

/-- A unit stride folds the remaining count into the state. Zero stride
    covers autonomous recurrences. -/
def phase (stride i : Nat) : Nat :=
  if stride = 1 then i else if stride = 0 then 0 else i * stride

private theorem phase_add (r i j : Nat) : phase r (i+j) = phase r i + phase r j := by
  unfold phase
  by_cases h : r = 1 <;> by_cases z : r = 0 <;> simp [h,z,Nat.add_mul]

def window (f : Nat → Nat) (r b m lo : Nat) : Nat → Nat → Nat
  | 0,s => s
  | k+1,s => window f r b m lo k ((s + f (s + phase r (lo+k)) + b) % m)

/-- Cumulative advance from the current state plus the low phase. -/
def delta (f : Nat → Nat) (r b : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,x =>
    let d := f (x + phase r k) + b
    d + delta f r b k (x+d)

variable (f : Nat → Nat) (r b m : Nat)

theorem noWrap (lo k s : Nat) (ok : s + delta f r b k (s + phase r lo) < m) :
    window f r b m lo k s = s + delta f r b k (s + phase r lo) := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [delta, ← Nat.add_assoc] at ok ⊢
    rw [window, phase_add, ← Nat.add_assoc, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) ok)]
    rw [ih] <;> simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] at * <;> assumption

theorem periodic (p : Nat) (h : ∀ x, f (x % p) = f x) (k x : Nat) :
    delta f r b k (x % p) = delta f r b k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    have key (a : Nat) : f (x%p + a) = f (x+a) := by
      rw [← h (x%p+a),Nat.mod_add_mod,h]
    simp only [delta,key]
    rw [← ih (x%p+_),Nat.mod_add_mod,ih]

/-- The high half runs first. Its result shifts the low half's
    initial value. The phase of the high half includes the low count. -/
theorem split (k n x : Nat) :
    delta f r b (k+n) x =
      delta f r b n (x + phase r k) +
        delta f r b k (x + delta f r b n (x + phase r k)) := by
  induction n generalizing x with
  | zero => simp [delta]
  | succ n ih =>
    rw [Nat.add_succ, delta, phase_add]
    dsimp only
    rw [ih, delta]
    simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

def twice (r k : Nat) (jump : Nat → Nat) (x : Nat) : Nat :=
  let v := jump (x + phase r k)
  v + jump (x + v)

theorem double (k : Nat) (jump : Nat → Nat)
    (valid : ∀ x, delta f r b k x = jump x) (x : Nat) :
    delta f r b (k+k) x = twice r k jump x := by
  rw [split]
  simp only [twice,valid]

def chunks (f : Nat → Nat) (r b m w : Nat) (jump : Nat → Nat) (tail : Nat) : Nat → Nat → Nat
  | 0,s => window f r b m 0 tail s
  | j+1,s =>
    let lo := tail + w*j
    let finish := s + jump (s + phase r lo)
    let next := if finish < m then finish else window f r b m lo w s
    chunks f r b m w jump tail j next

def fast (f : Nat → Nat) (r b m w : Nat) (jump : Nat → Nat) (n s : Nat) : Nat :=
  chunks f r b m w jump (n%w) (n/w) s

theorem correct (orig : Nat → Nat → Nat) (w : Nat) (jump : Nat → Nat)
    (base : ∀ s, orig 0 s = s)
    (step : ∀ i s, orig (i+1) s = orig i ((s + f (s + phase r i) + b) % m))
    (summary : ∀ x, delta f r b w x = jump x) :
    orig = fast f r b m w jump := by
  have span (lo k s : Nat) : orig (lo+k) s = orig lo (window f r b m lo k s) := by
    induction k generalizing s with
    | zero => rfl
    | succ k ih => rw [Nat.add_succ,step,window,ih]
  have loop (tail j s : Nat) :
      orig (tail + w*j) s = chunks f r b m w jump tail j s := by
    induction j generalizing s with
    | zero => simpa [chunks,base] using span 0 tail s
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, span, ih, chunks]
      simp only [← summary]
      split
      · rw [noWrap f r b m _ _ _ (by assumption)]
      · rfl
  funext n s
  simpa only [Nat.mod_add_div,fast] using loop (n%w) (n/w) s

end Sinter.Core.Observation.Block
