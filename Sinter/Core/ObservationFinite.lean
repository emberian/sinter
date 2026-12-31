-- SPDX-License-Identifier: AGPL-3.0-only
/-! A Boolean observation of a natural number can be constant off a
finite set. Compose those sets through the source, then choose a new
representation of the *answer*. Check both supports so a newly introduced
bit in a hole, or even an extra word far away, cannot escape validation. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.Finite

inductive Question where
  | member (xs : List Nat)
  | const (b : Bool)
  | neg (p : Question)
  | conj (p q : Question)
  | disj (p q : Question)
  deriving Repr, Inhabited

namespace Question

def ask : Question → Nat → Bool
  | .member xs, n => xs.contains n
  | .const b, _ => b
  | .neg p, n => !(p.ask n)
  | .conj p q, n => p.ask n && q.ask n
  | .disj p q, n => p.ask n || q.ask n

def outside : Question → Bool
  | .member _ => false
  | .const b => b
  | .neg p => !p.outside
  | .conj p q => p.outside && q.outside
  | .disj p q => p.outside || q.outside

def keys : Question → List Nat
  | .member xs => xs
  | .const _ => []
  | .neg p => p.keys
  | .conj p q | .disj p q => p.keys ++ q.keys

theorem away (p : Question) (n : Nat) (h : n ∉ p.keys) : p.ask n = p.outside := by
  induction p with
  | member xs =>
    simp only [keys] at h
    change xs.contains n = false
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [List.mem_cons, not_or] at h
      rw [List.contains_cons]
      change (decide (n = a) || xs.contains n) = false
      rw [decide_eq_false h.left, ih h.right]
      rfl
  | const => rfl
  | neg p ih => simp [ask, outside, ih h]
  | conj p q ih jh | disj p q ih jh =>
    simp only [keys, List.mem_append, not_or] at h
    simp [ask, outside, ih h.left, jh h.right]

end Question

/-- Each block toggles the default on a set of exceptions. Blocks may
    overlap. Query first in Nat so large inputs cannot alias a bit. -/
inductive Layout where
  | done
  | point (key : Nat) (rest : Layout)
  | word (base : Nat) (bits : UInt64) (rest : Layout)
  deriving Repr, Inhabited

def bit (base : Nat) (bits : UInt64) (n : Nat) : Bool :=
  if n < base || n >= base + 64 then false
  else decide (((bits >>> (n - base).toUInt64) % 2) = 1)

def equal (n k : Nat) : Bool := decide (n = k)

namespace Layout

def hit : Layout → Nat → Bool
  | .done, _ => false
  | .point k rest, n => equal n k || rest.hit n
  | .word lo bits rest, n => bit lo bits n || rest.hit n

def keys : Layout → List Nat
  | .done => []
  | .point k rest => k :: rest.keys
  | .word lo _ rest => List.range' lo 64 ++ rest.keys

theorem away (t : Layout) (n : Nat) (h : n ∉ t.keys) : t.hit n = false := by
  induction t with
  | done => rfl
  | point k rest ih =>
    simp only [keys, List.mem_cons, not_or] at h
    simp only [hit, equal, decide_eq_false h.left, ih h.right, Bool.or_false]
  | word lo bits rest ih =>
    simp only [keys, List.mem_append, not_or] at h
    have bad : n < lo ∨ n ≥ lo + 64 := by
      have hn := h.left
      simp only [List.mem_range'] at hn
      by_cases l : n < lo
      · exact Or.inl l
      right
      apply Nat.le_of_not_gt
      intro u
      have hle := Nat.le_of_not_gt l
      exact hn ⟨n-lo, Nat.sub_lt_left_of_lt_add hle u, by rw [Nat.one_mul, Nat.add_sub_of_le hle]⟩
    rcases bad with l | r
    · simp [hit, bit, l, ih h.right]
    · simp [hit, bit, r, ih h.right]

def read (t : Layout) (fallback : Bool) (n : Nat) : Bool :=
  if fallback then !(t.hit n) else t.hit n

end Layout

def check (q : Question) (t : Layout) : Bool :=
  (q.keys ++ t.keys).all fun n => decide (q.ask n = t.read q.outside n)

theorem sound (q : Question) (t : Layout) (ok : check q t = true) :
    q.ask = t.read q.outside := by
  funext n
  apply Decidable.byContradiction
  intro ne
  have h : n ∉ q.keys ++ t.keys :=
    fun mem => ne (of_decide_eq_true (List.all_eq_true.mp ok n mem))
  simp only [List.mem_append, not_or] at h
  apply ne
  rw [q.away n h.left, Layout.read, t.away n h.right]
  cases q.outside <;> rfl

end Sinter.Core.Observation.Finite
