-- SPDX-License-Identifier: AGPL-3.0-only
/-! A loop can ask the same closed question repeatedly without having a
kernel reduction rule for its answer. Compute it at the first actual
request. No hypothetical request is evaluated ahead of the loop. -/
set_option autoImplicit false
namespace Sinter.Core.Observation.Reduce

inductive Cache where
  | empty
  | add (key value : Nat) (rest : Cache)

def Cache.find (i : Nat) : Cache → Option Nat
  | .empty => none
  | .add j y ys => if i == j then some y else ys.find i

def Cache.Sound (f : Nat → Nat) (c : Cache) :=
  ∀ i y, c.find i = some y → f i = y

theorem Cache.Sound.extend {f : Nat → Nat} {c : Cache} (valid : c.Sound f)
    (k : Nat) : (Cache.add k (f k) c).Sound f := by
  intro i y h
  rw [Cache.find] at h
  cases eq : (i == k) with
  | true =>
    rw [ite_eq_left eq] at h
    have heq : i = k := Nat.eq_of_beq_eq_true eq
    subst i
    exact Option.some.inj h
  | false =>
    rw [ite_eq_right (fun e => Bool.false_ne_true (eq.symm.trans e))] at h
    exact valid i y h

def run (z : Nat → Nat) (select : Nat → Nat → Nat) (answer : Nat → Nat)
    (advance : Nat → Nat → Nat → Nat) : Nat → Nat → Cache → Nat
  | 0,s,_ => z s
  | n+1,s,c =>
    let k := select n s
    match c.find k with
    | some v => run z select answer advance n (advance n s v) c
    | none =>
      let v := answer k
      run z select answer advance n (advance n s v) (.add k v c)

theorem correct (source : Nat → Nat → Nat) (z : Nat → Nat)
    (select : Nat → Nat → Nat) (answer : Nat → Nat) (advance : Nat → Nat → Nat → Nat)
    (zero : ∀ s, source 0 s = z s)
    (succ : ∀ i s, source (i+1) s = source i (advance i s (answer (select i s)))) :
    source = fun n s => run z select answer advance n s .empty := by
  suffices whole : ∀ n s c, Cache.Sound answer c → source n s = run z select answer advance n s c by
    funext n s
    exact whole n s .empty (fun _ _ h => by cases h)
  intro n
  induction n with
  | zero => intro s _ _; exact zero s
  | succ i ih =>
    intro s c valid
    rw [succ,run]
    cases h : c.find (select i s) with
    | none => simpa only [h] using ih (advance i s (answer (select i s))) _ (valid.extend (select i s))
    | some v =>
      have hv := valid _ _ h
      simpa only [h,hv] using ih (advance i s v) c valid

/-- An instrumented semantics, used only in the proof. The list records
    the keys on which the residual producer actually runs. -/
def trace (z : Nat → Nat) (select : Nat → Nat → Nat) (answer : Nat → Nat)
    (advance : Nat → Nat → Nat → Nat) : Nat → Nat → Cache → Nat × List Nat
  | 0,s,_ => (z s,[])
  | n+1,s,c =>
    let k := select n s
    match c.find k with
    | some v => trace z select answer advance n (advance n s v) c
    | none =>
      let v := answer k
      let r := trace z select answer advance n (advance n s v) (.add k v c)
      (r.1,k::r.2)

section
variable (z : Nat → Nat) (select : Nat → Nat → Nat) (answer : Nat → Nat)
    (advance : Nat → Nat → Nat → Nat) (width : Nat)

theorem trace_fst (n s : Nat) (c : Cache) :
    (trace z select answer advance n s c).1 = run z select answer advance n s c := by
  induction n generalizing s c with
  | zero => rfl
  | succ n ih =>
    rw [trace,run]
    cases h : c.find (select n s) <;> simp only [h,ih]

/-- A miss cannot repeat a previously cached question. This is true even
    if the next question is an arbitrary function of earlier answers. -/
theorem trace_misses (n s : Nat) (c : Cache) (bound : ∀ i j, select i j < width) :
    let ks := (trace z select answer advance n s c).2
    ks.Nodup ∧ ∀ k ∈ ks, k < width ∧ c.find k = none := by
  induction n generalizing s c with
  | zero => simp [trace]
  | succ n ih =>
    rw [trace]
    cases h : c.find (select n s) with
    | some v =>
      simpa only [h] using ih (advance n s v) c
    | none =>
      let a := select n s
      let c' := Cache.add a (answer a) c
      let s' := advance n s (answer a)
      let ks := (trace z select answer advance n s' c').2
      obtain ⟨nodup,properties⟩ := ih s' c'
      have fresh : a ∉ ks := by
        intro mem
        have bad := (properties a mem).2
        unfold c' at bad
        rw [Cache.find, ite_eq_left (show (a == a) = true from Nat.beq_refl a)] at bad
        contradiction
      simp only [h]
      refine ⟨List.nodup_cons.mpr ⟨fresh,nodup⟩,?_⟩
      intro k mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact ⟨bound n s,h⟩
      · obtain ⟨lt,hit⟩ := properties k mem
        have diff : k ≠ a := by rintro rfl; exact fresh mem
        unfold c' at hit
        rw [Cache.find, ite_eq_right (fun h : (k == a) = true => diff (Nat.eq_of_beq_eq_true h))] at hit
        exact ⟨lt,hit⟩

/-- The general library bound uses classical equality. Here a witness
    of membership directly splits the available positions. -/
private theorem fit {xs ys : List Nat} (distinct : xs.Nodup) (inside : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x tail ih =>
    obtain ⟨left,right,rfl⟩ := List.append_of_mem (inside List.mem_cons_self)
    obtain ⟨none,rest⟩ := List.nodup_cons.mp distinct
    have sub : tail ⊆ left ++ right := by
      intro a m
      rcases List.mem_append.mp (inside (List.mem_cons_of_mem x m)) with l | r
      · exact List.mem_append.mpr (.inl l)
      rcases List.mem_cons.mp r with rfl | t
      · exact False.elim (none m)
      · exact List.mem_append.mpr (.inr t)
    simpa only [List.length_append,List.length_cons,← Nat.add_assoc] using
      Nat.succ_le_succ (ih rest sub)

theorem trace_bound (n s : Nat) (bound : ∀ i j, select i j < width) :
    (trace z select answer advance n s .empty).2.length ≤ width := by
  obtain ⟨nodup,properties⟩ := trace_misses z select answer advance width n s .empty bound
  rw [← List.length_range (n := width)]
  apply fit nodup
  exact fun a m => List.mem_range.mpr (properties a m).1
end

end Sinter.Core.Observation.Reduce
