-- SPDX-License-Identifier: AGPL-3.0-only
import Init.Data.String.Lemmas.Iterate

/-! A fragment answers a fold by acting on the incoming state.
    No associativity or commutativity of the user's operation is assumed. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.Concat
universe u

theorem appendL {α : Type u} (f : α → Char → α) (a : α) (s t : String) :
    (s ++ t).foldl f a = t.foldl f (s.foldl f a) := by
  simp only [String.foldl_eq_foldl_toList,String.toList_append,List.foldl_append]

theorem appendR {α : Type u} (f : Char → α → α) (a : α) (s t : String) :
    (s ++ t).foldr f a = s.foldr f (t.foldr f a) := by
  simp only [String.foldr_eq_foldr_toList,String.toList_append,List.foldr_append]

theorem pushL {α : Type u} (f : α → Char → α) (a : α) (s : String) (c : Char) :
    (s.push c).foldl f a = f (s.foldl f a) c := by
  simp only [String.foldl_eq_foldl_toList,String.toList_push,List.foldl_append,
    List.foldl_cons,List.foldl_nil]

theorem pushR {α : Type u} (f : Char → α → α) (a : α) (s : String) (c : Char) :
    (s.push c).foldr f a = s.foldr f (f c a) := by
  simp only [String.foldr_eq_foldr_toList,String.toList_push,List.foldr_append,
    List.foldr_cons,List.foldr_nil]

theorem listL {α : Type u} (f : α → Char → α) (a : α) (s : String) :
    s.toList.foldl f a = s.foldl f a := String.foldl_eq_foldl_toList.symm

theorem listR {α : Type u} (f : Char → α → α) (a : α) (s : String) :
    s.toList.foldr f a = s.foldr f a := String.foldr_eq_foldr_toList.symm

/-- A fragment containing characters c₁…cₖ acts by an affine map
    followed by a remainder. An empty string must preserve even an
    unreduced input. -/
def weight (base : Nat) : List Char → Nat × Nat
  | [] => (1,0)
  | c::cs =>
    let (scale,offset) := weight base cs
    (base * scale, c.toNat * scale + offset)

private theorem reduce (b m : Nat) (cs : List Char) (z : Nat) :
    cs.foldl (fun a c => (a*b+c.toNat)%m) (z%m) =
    (z*(weight b cs).1 + (weight b cs).2)%m := by
  induction cs generalizing z with
  | nil => simp [weight]
  | cons c rest ih =>
    have step : (z%m*b+c.toNat)%m = (z*b+c.toNat)%m := by
      rw [← Nat.mod_add_mod,Nat.mod_mul_mod,Nat.mod_add_mod]
    rw [List.foldl_cons,step,ih,weight]
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

def summary (b : Nat) (s : String) : Option (Nat × Nat) :=
  if s.toList.isEmpty then none else some (weight b s.toList)

def evaluate (m z : Nat) (a : Option (Nat × Nat)) : Nat :=
  match a with
  | none => z
  | some (scale,offset) => (z*scale+offset)%m

theorem action (b m z : Nat) (s : String) :
    s.foldl (fun a c => (a*b+c.toNat)%m) z = evaluate m z (summary b s) := by
  rw [String.foldl_eq_foldl_toList,summary]
  cases s.toList with
  | nil => rfl
  | cons c cs =>
    simp only [List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,evaluate,
      List.foldl_cons,weight]
    rw [reduce]
    simp only [Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]

def decode (q v : Nat) : Option (Nat × Nat) :=
  if v == 0 then none else some (v/q,v%q)

/-- Closed evidence for every row, including absent/empty results.
    The kernel checks the proposed packing and decision function. -/
def Rows (a : Array String) (b q : Nat) (f : Nat → Nat) : Nat → Prop
  | 0 => True
  | n+1 => Rows a b q f n ∧
    decode q (f n) = summary b (if h : n < a.size then a[n] else "")

private theorem readRow (a : Array String) (b q : Nat) (f : Nat → Nat)
    (n : Nat) (h : Rows a b q f n) (i : Fin a.size) (lt : i.val < n) :
    decode q (f i.val) = summary b a[i] := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ lt)
  | succ n ih =>
    rw [Rows] at h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with l | rfl
    · exact ih h.1 l
    · have last := h.2
      rw [dite_eq_left i.isLt] at last
      exact last

theorem table (a : Array String) (b q : Nat) (f : Nat → Nat)
    (h : Rows a b q f a.size) (i : Fin a.size) (m z : Nat) :
    a[i].foldl (fun x c => (x*b+c.toNat)%m) z =
      (let v := f i.val
       if v == 0 then z else (z*(v/q)+v%q)%m) := by
  rw [action,← readRow a b q f a.size h i i.isLt]
  unfold decode
  by_cases hv : (f i.val == 0) = true
  · simp only [ite_eq_left hv,evaluate]
  · simp only [ite_eq_right hv,evaluate]

/-- A concrete finite action lookup. The row equations check every
    reachable index, including the zero code for an empty fragment. -/
def packed (xs : Array Nat) (i : Nat) : Nat := xs[i]?.getD 0

/-- Direct iteration keeps the step and its captures loop-invariant. -/
def descend (advance : Nat → Nat → Nat) (n state : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat) (fun x => x)
    (fun i go s => go (advance i s)) n state

theorem descend_eq (source advance : Nat → Nat → Nat)
    (zero : ∀ z, source 0 z = z)
    (step : ∀ i z, source (i+1) z = source i (advance i z)) :
    source = descend advance := by
  funext n z
  induction n generalizing z with
  | zero => exact zero z
  | succ i ih => exact (step i z).trans (ih _)

end Sinter.Core.Observation.Concat
