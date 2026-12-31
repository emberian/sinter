/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Stacklet

/-! The linearization point is the successful locked/exclusive update.
The machine model assumes aligned atomic accesses, a fresh slot per
lifetime, a correct ObservePt ownership map and a stack budget checked
by the caller. Counts describe local counted references at the boundary
of drop_lazy, before the deferred traversal of last-reference children. -/

set_option autoImplicit false
namespace Sinter.Runtime.Stacklet

/-- Both backends mask the low bits and reject unsigned carry before
CAS. AArch64 detects carry by comparing the wrapped sum with the input. -/
def machineClaim (word ticket : UInt64) (resume : Bool) : Option UInt64 :=
  let next := ticket + (if resume then 3 else 1)
  if ticket &&& 3 = 2 ∧ ¬ next < ticket ∧ word = ticket then some next else none

theorem machineClaim_spec (i : Nat) (word ticket : UInt64) (resume : Bool) :
    (machineClaim word ticket resume).map UInt64.toNat =
      claim i word.toNat ⟨i,ticket.toNat⟩ resume := by
  have tag : (ticket &&& 3).toNat = ticket.toNat % 4 := by
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 2
  let delta := if resume then resumeDelta else 1
  let inc : UInt64 := if resume then 3 else 1
  have di : inc.toNat = delta := by unfold inc delta; cases resume <;> rfl
  have bound := ticket.toNat_lt
  have carry : (¬ ticket + inc < ticket) ↔ ticket.toNat + delta < 2^64 := by
    rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add, di]
    have small : delta ≤ 3 := by unfold delta; cases resume <;> decide
    omega
  have same : (ticket &&& 3 = 2 ∧ ¬ ticket + inc < ticket ∧ word = ticket) ↔
      (i = i ∧ ticket.toNat = word.toNat ∧ ticket.toNat % tagBase = 2 ∧
       ticket.toNat + delta < 2^64) := by
    constructor
    · rintro ⟨mask,noCarry,eq⟩
      exact ⟨rfl, congrArg UInt64.toNat eq.symm, tag.symm.trans (congrArg UInt64.toNat mask),
        carry.mp noCarry⟩
    · rintro ⟨_,eq,mask,fits⟩
      exact ⟨UInt64.toNat_inj.mp (tag.trans mask), carry.mpr fits, UInt64.toNat_inj.mp eq.symm⟩
  change (if ticket &&& 3 = 2 ∧ ¬ ticket + inc < ticket ∧ word = ticket then
      some (ticket + inc) else none).map UInt64.toNat =
    if i = i ∧ ticket.toNat = word.toNat ∧ ticket.toNat % tagBase = 2 ∧
        ticket.toNat + delta < 2^64 then some (ticket.toNat + delta) else none
  by_cases ok : ticket &&& 3 = 2 ∧ ¬ ticket + inc < ticket ∧ word = ticket
  · have valid := same.mp ok
    rw [ite_eq_left ok, ite_eq_left valid, Option.map_some, UInt64.toNat_add, di,
      Nat.mod_eq_of_lt valid.2.2.2]
  · rw [ite_eq_right ok, ite_eq_right (mt same.mpr ok), Option.map_none]

theorem resume_iff (i g : Nat) (h : Handle) (next : Nat) :
    claim i (parked g) h true = some next ↔
    h = ⟨i,parked g⟩ ∧ next = running (g+1) ∧ next < 2^64 := by
  cases h
  simp only [claim, parked, running, resumeDelta, tagBase, Handle.mk.injEq]
  split <;> simp_all <;> omega

theorem drop_iff (i g : Nat) (h : Handle) (next : Nat) :
    claim i (parked g) h false = some next ↔
    h = ⟨i,parked g⟩ ∧ next = closed g ∧ next < 2^64 := by
  cases h
  simp only [claim, closed, parked, running, resumeDelta, tagBase, Handle.mk.injEq]
  split <;> simp_all <;> omega

/-- Once either consumer wins, even an old reader delayed across more
suspensions cannot win a second time using its original handle. -/
theorem consumed {i old new : Nat} {h : Handle} {op : Bool}
    (won : claim i old h op = some new) (later : Nat) (mono : new ≤ later)
    (retry : Bool) : claim i later h retry = none := by
  have lt : h.ticket < new := by
    cases op <;> simp [claim, resumeDelta, tagBase] at won <;> omega
  simp [claim, show h.ticket ≠ later by omega]

def InFrame (l : Layout) (base slot addr : Nat) : Prop :=
  l.slot base slot ≤ addr ∧ addr < l.slot base slot + l.bytes

/-- Includes the whole header and red zone. The stride can differ between
arenas and need not be a power of two. -/
theorem frame_disjoint (l : Layout) {base parent child addr : Nat}
    (distinct : parent ≠ child) (hp : InFrame l base parent addr) :
    ¬ InFrame l base child addr := by
  intro hc
  unfold InFrame Layout.slot at hp hc
  rcases Nat.lt_or_gt_of_ne distinct with lt | gt
  · have bound := Nat.mul_le_mul_left l.bytes (show parent+1 ≤ child from lt)
    rw [Nat.mul_succ] at bound
    omega
  · have bound := Nat.mul_le_mul_left l.bytes (show child+1 ≤ parent from gt)
    rw [Nat.mul_succ] at bound
    omega

abbrev Counts := UInt64 → Nat

/-- Each element denotes one owned, counted reference. Equal words in
different slots represent aliases. The native loop pops from the end. -/
def release : List UInt64 → Counts → Counts
  | [], rc => rc
  | v :: vs, rc => release vs (fun w => if w = v then rc w - 1 else rc w)

theorem release_exact (vs : List UInt64) (rc : Counts) (w : UInt64) :
    release vs rc w = rc w - vs.count w := by
  induction vs generalizing rc with
  | nil => simp [release]
  | cons v vs ih =>
    rw [release, ih, List.count_cons]
    by_cases h : w = v
    · subst v
      simp only [↓reduceIte, BEq.rfl]
      omega
    · simp [h, Ne.symm h]

structure Fiber where
  slot : Nat
  word : Nat
  owners : List UInt64
  refs : Counts

def Fiber.retire (s : Fiber) (word : Nat) : Fiber :=
  { s with word, owners := [], refs := release s.owners.reverse s.refs }

def Fiber.balanced (s : Fiber) (outside : Counts) :=
  ∀ w, s.refs w = outside w + s.owners.count w

/-- Between ownership changes, switching transfers the responsibility for
the vector intact. Each ownership change must supply a new balanced vector.
A failed comparison has no successor. -/
inductive Step : Fiber → Fiber → Prop where
  | perform (s : Fiber) (g : Nat) (active : s.word = running g)
      (fits : parked g < 2^64) : Step s { s with word := parked g }
  | resume (s : Fiber) (h : Handle) (n : Nat)
      (won : claim s.slot s.word h true = some n) : Step s { s with word := n }
  | complete (s : Fiber) (g : Nat) (active : s.word = running g)
      (fits : closed g < 2^64) : Step s (s.retire (closed g))
  | drop (s : Fiber) (h : Handle) (n : Nat)
      (won : claim s.slot s.word h false = some n) : Step s (s.retire n)

theorem Step.advances {s t : Fiber} (st : Step s t) :
    t.slot = s.slot ∧ s.word < t.word := by
  cases st with
  | perform g active _ => simp [active, parked]
  | complete g active _ =>
    refine ⟨rfl, ?_⟩
    simp only [Fiber.retire, active, closed, parked]
    omega
  | resume h n won | drop h n won =>
    refine ⟨rfl, show s.word < n from ?_⟩
    simp [claim, resumeDelta, tagBase] at won
    omega

inductive Path : Fiber → Fiber → Prop where
  | refl (s : Fiber) : Path s s
  | more {s t u : Fiber} (p : Path s t) (st : Step t u) : Path s u

theorem Path.stable {s t : Fiber} (p : Path s t) :
    t.slot = s.slot ∧ s.word ≤ t.word := by
  induction p with
  | refl => exact ⟨rfl,Nat.le_refl _⟩
  | more _ st ih =>
    exact ⟨st.advances.1.trans ih.1, Nat.le_trans ih.2 (Nat.le_of_lt st.advances.2)⟩

theorem oneShot {s t : Fiber} {h : Handle} {n : Nat}
    (won : claim s.slot s.word h true = some n)
    (p : Path {s with word := n} t) (retry : Bool) :
    claim t.slot t.word h retry = none := by
  rw [p.stable.1]
  exact consumed won _ p.stable.2 retry

theorem switches_preserve_frames {s t : Fiber} (p : Path s t)
    (l : Layout) {base parent addr : Nat} (distinct : parent ≠ s.slot)
    (hp : InFrame l base parent addr) : ¬ InFrame l base t.slot addr := by
  rw [p.stable.1]
  exact frame_disjoint l distinct hp

theorem retire_exact {s : Fiber} {outside : Counts} (ok : s.balanced outside)
    (n : Nat) : (s.retire n).refs = outside := by
  funext w
  simp [Fiber.retire, release_exact, ok w]

theorem Step.transfer {s t : Fiber} (st : Step s t) {outside : Counts}
    (ok : s.balanced outside) : t.balanced outside := by
  cases st with
  | perform | resume => exact ok
  | complete g _ _ | drop _ g _ =>
    intro w
    rw [retire_exact ok]
    simp [Fiber.retire]

theorem Path.transfer {s t : Fiber} (p : Path s t) {outside : Counts}
    (ok : s.balanced outside) : t.balanced outside := by
  induction p with
  | refl => exact ok
  | more _ st ih => exact st.transfer ih

/-- The same outside counts survive arbitrarily many yields and either
terminal operation. Closed is detected from the actual control word. -/
theorem noLeak {s t : Fiber} {outside : Counts} (ok : s.balanced outside)
    (p : Path s t) (start : s.word = running 0) (finished : t.word % 4 = 3) :
    t.owners = [] ∧ t.refs = outside := by
  have result := p.transfer ok
  have empty : t.owners = [] := by
    cases p with
    | refl => simp [start, running, tagBase] at finished
    | more _ st =>
      cases st with
      | perform =>
        simp only [parked, running, tagBase] at finished
        omega
      | resume h n won =>
        change n % 4 = 3 at finished
        simp [claim, resumeDelta, tagBase] at won
        omega
      | complete | drop => rfl
  refine ⟨empty, ?_⟩
  funext w
  simpa [empty] using result w

end Sinter.Runtime.Stacklet
