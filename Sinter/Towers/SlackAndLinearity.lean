/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Towers.Core
import Sinter.Builtins
import Sinter.Runtime.IncineratorFastInline
import Sinter.Runtime.Allocator
import Sinter.Runtime.DomainEffects

/-!
# Reservations and publication

SpendingSlack and Linearizability from François-René Rideau's *Towers*.
The counted transitions below use the runtime's word leases and slab model.
Channel histories expose the atomic DomainEffects actions, including the
returned packet. A client can pause before or after such an action.
-/

set_option autoImplicit false
open Trjitt.SkewSpan
namespace Sinter.Towers

namespace SpendingSlack

/-- Finite segments count requests, independently of how they are grouped. -/
inductive Segment {X : Type} (step : X → X → Prop) (x : X) : Nat → X → Prop
  | start : Segment step x 0 x
  | next {n y z} : Segment step x n y → step y z → Segment step x (n+1) z

variable {X : Type} {step : X → X → Prop} {x y : X} {n : Nat}

theorem countdown (remaining : X → Nat)
    (decrease : ∀ {u v}, step u v → remaining v + 1 ≤ remaining u)
    (s : Segment step x n y) : n + remaining y ≤ remaining x := by
  induction s with
  | start => simp
  | next _ h ih => have := decrease h; omega

variable {A C : Comp} {I : Skew A C} {S : Test A}

structure Measure (A : Comp) where
  size : ∀ {x y}, A.Run x y → Nat
  add : ∀ {x y z} (f : A.Run x y) (g : A.Run y z), size (A.seq f g) = size f + size g

def remaining (m : Measure A) (x : Ahead I S) := m.size x.p

/-- A residual square. We require the original bridge's abstract
effect to have size zero. A silent concrete transition alone won't do. -/
def spends (m : Measure A) (x y : Ahead I S) : Prop :=
  ∃ (f : A.Run x.a y.a) (h : I.B.Run x.x y.x),
    A.seq x.p (I.up.run h) = A.seq f y.p ∧ 0 < m.size f ∧ m.size (I.up.run h) = 0

theorem decreases {m : Measure A} {u v : Ahead I S} (h : spends m u v) :
    remaining m v + 1 ≤ remaining m u := by
  obtain ⟨f, g, sq, pos, empty⟩ := h
  have eq := congrArg m.size sq
  rw [m.add, m.add, empty] at eq
  unfold remaining
  omega

theorem bound {m : Measure A} {u v : Ahead I S} (h : Segment (spends m) u n v) :
    n + remaining m v ≤ remaining m u :=
  countdown (remaining m) decreases h

#trjitt_verify_axioms countdown
#trjitt_verify_axioms decreases
#trjitt_verify_axioms bound

/-- Natural balances are advances on the one-state clock. An actual
runtime decrease supplies the residual square, with the inner leg idle. -/
abbrev clock := Examples.clock
def units : Measure clock := ⟨fun f => f.val, fun _ _ => rfl⟩

def credit (n : Nat) : Ahead (identity clock) (anyRun clock) :=
  ⟨(), (), ⟨n, by
    change iter Examples.tick n () = some ()
    induction n with
    | zero => rfl
    | succ n ih => exact ih⟩, trivial⟩

theorem spend_credit {i j : Nat} (less : j < i) : spends units (credit i) (credit j) := by
  refine ⟨(credit (i-j)).p, clock.stay (), Subtype.ext ?_, Nat.sub_pos_of_lt less, rfl⟩
  exact (Nat.sub_add_cancel (Nat.le_of_lt less)).symm

theorem account (balance : X → Nat) (debit : ∀ {u v}, step u v → balance v < balance u)
    (s : Segment step x n y) : n + balance y ≤ balance x := by
  have squares : Segment (spends units) (credit (balance x)) n (credit (balance y)) := by
    induction s with
    | start => exact .start
    | next _ h ih => exact .next ih (spend_credit (debit h))
  exact bound squares

theorem Segment.cons {z : X} (h : step x y) (s : Segment step y n z) :
    Segment step x (n+1) z := by
  induction s with
  | start => exact .next .start h
  | next _ e ih => exact .next ih e

/-- #tooth Two requests cannot be answered with a single unit of credit. -/
theorem tooth_no_double_spend :
    spends units (credit 1) (credit 0) ∧
    ¬ Segment (spends units) (credit 1) 2 (credit 0) := by
  refine ⟨spend_credit (by decide), fun h => ?_⟩
  have bad : 2 + 0 ≤ 1 := bound h
  omega

#trjitt_verify_axioms credit
#trjitt_verify_axioms spend_credit
#trjitt_verify_axioms account
#trjitt_verify_axioms Segment.cons
#trjitt_verify_axioms tooth_no_double_spend

end SpendingSlack

namespace Lease
open Sinter.Runtime.IncineratorFastInline Sinter.Runtime.IncineratorGc

def balance (l : WordLease) := popcount l.remaining

theorem claim_budget (a : WordMaps) (black : Bool) :
    balance (claimFreeWord a black) = popcount (~~~a.alloc) ∧
    balance (claimFreeWord a black) ≤ 64 :=
  ⟨rfl, BitVec.toNat_cpop_le _⟩

/-- Counting a single deleted bit. The other 63 positions may be arbitrary. -/
theorem clear_one {m p : UInt64} {i : Nat} (hi : i < 64)
    (hit : bit m i = true) (gone : bit p i = false)
    (same : ∀ j, j ≠ i → j < 64 → bit p j = bit m j) :
    popcount p + 1 = popcount m := by
  have count (n : Nat) (hn : n ≤ 64) :
      p.toBitVec.cpopNatRec n 0 + (if i < n then 1 else 0) = m.toBitVec.cpopNatRec n 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      specialize ih (by omega)
      rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_succ,
          BitVec.cpopNatRec_add, BitVec.cpopNatRec_add]
      by_cases h : n = i
      · subst n
        unfold bit at hit gone
        rw [hit, gone]
        simp at ih ⊢
        omega
      · unfold bit at same
        simp only [same n h hn, show (i < n+1) = (i < n) by apply propext; omega]
        omega
  unfold popcount
  rw [BitVec.toNat_cpop, BitVec.toNat_cpop]
  simpa only [ite_eq_left hi] using count 64 (by decide)

/-- A fast pop touches only the lease remainder. It cannot be taken on zero. -/
def Pop (l r : WordLease) : Prop := l.remaining ≠ 0 ∧ r = afterPop l

theorem debit (l : WordLease) (nz : l.remaining ≠ 0) :
    balance (afterPop l) + 1 = balance l ∧
    (afterPop l).committed = l.committed ∧ (popFreeBitBlsr l.remaining).1 < 64 := by
  obtain ⟨hit, gone, same⟩ := blsr_clears_ctz_and_preserves_others _ nz
  exact ⟨clear_one (ctz_bound nz) hit gone same, rfl, ctz_bound nz⟩

theorem segment_bound {x y : WordLease} {n} (s : SpendingSlack.Segment Pop x n y) :
    n + balance y ≤ balance x := by
  apply SpendingSlack.account balance _ s
  rintro l _ ⟨nz, rfl⟩
  exact Nat.le_of_eq (debit l nz).1

theorem popMany_exact (w : Nat) (l : WordLease) (n : Nat) (enough : n ≤ balance l) :
    let y := (popMany w l n).2
    SpendingSlack.Segment Pop l n y ∧ n + balance y = balance l ∧ y.committed = l.committed := by
  induction n generalizing l with
  | zero => exact ⟨.start, Nat.zero_add _, rfl⟩
  | succ n ih =>
    have nz : l.remaining ≠ 0 := by
      intro e
      have zero : balance l = 0 := by unfold balance; rw [e]; rfl
      omega
    obtain ⟨step, same, _⟩ := debit l nz
    obtain ⟨seg, eq, maps⟩ := ih (afterPop l) (by omega)
    refine ⟨SpendingSlack.Segment.cons ⟨nz, rfl⟩ seg, ?_, maps.trans same⟩
    change n+1 + balance (popMany w (afterPop l) n).2 = balance l
    omega

/-- The fast path is enabled precisely up to the original reservation count. -/
theorem can_pop_iff (w : Nat) (l : WordLease) (k : Nat) (enough : k ≤ balance l) :
    let y := (popMany w l k).2
    (∃ z, Pop y z) ↔ k < balance l := by
  intro y
  have eq : k + balance y = balance l := (popMany_exact w l k enough).2.1
  constructor
  · rintro ⟨z, nz, _⟩
    have := (debit y nz).1
    omega
  · intro lt
    refine ⟨afterPop y, ?_, rfl⟩
    intro empty
    have zero : balance y = 0 := by unfold balance; rw [empty]; rfl
    omega

#trjitt_verify_axioms can_pop_iff

/-- At any early handoff return unused reservations. The returned maps
and slot sequence agree with scalar allocation, including black marking. -/
theorem lease_flush (h : Heap) (w : Nat) (hw : w < 32)
    (start : h.seg.cursor = w*64) (clean : (maps h.seg w).clean)
    (black : Bool) (k : Nat) (enough : k ≤ popcount (~~~(maps h.seg w).alloc)) :
    let l := claimFreeWord (maps h.seg w) black
    let run := popMany w l k
    k + balance run.2 = balance l ∧ balance l ≤ 64 ∧ run.2.committed = l.committed ∧
    run.1.length = k ∧ run.1.Pairwise (· < ·) ∧
    ∃ out, scalarMany h black k = some (run.1,out) ∧ flushUnusedLease run.2 = maps out.seg w := by
  obtain ⟨_, eq, unchanged⟩ := popMany_exact w (claimFreeWord (maps h.seg w) black) k enough
  exact ⟨eq, (claim_budget _ _).2, unchanged,
    wordLease_commit_and_flush_exact h w hw start clean black k enough⟩

set_option maxRecDepth 4096 in
/-- #tooth The helper is total. Calling it a 65th time would return
an out-of-word index, so it cannot witness another Pop. -/
theorem tooth_empty_lease :
    let l := claimFreeWord ⟨0,0,0⟩ true
    let y := (popMany 0 l 64).2
    balance l = 64 ∧ balance y = 0 ∧ (popFreeBitBlsr y.remaining).1 = 64 ∧
    ¬ Pop y (afterPop y) := by
  intro l y
  have full : balance l = 64 := by decide +kernel
  have exhausted : ¬ ∃ z, Pop y z :=
    fun h => Nat.not_lt.mpr (Nat.le_of_eq full) ((can_pop_iff 0 l 64 (Nat.le_of_eq full.symm)).mp h)
  have empty : y.remaining = 0 := Decidable.byContradiction fun nz =>
    exhausted ⟨afterPop y, nz, rfl⟩
  exact ⟨full, by unfold balance; rw [empty]; rfl, by rw [empty]; rfl,
    fun h => exhausted ⟨_, h⟩⟩

#trjitt_verify_axioms claim_budget
#trjitt_verify_axioms clear_one
#trjitt_verify_axioms debit
#trjitt_verify_axioms segment_bound
#trjitt_verify_axioms popMany_exact
#trjitt_verify_axioms lease_flush
#trjitt_verify_axioms tooth_empty_lease

end Lease

namespace Drain
open Sinter.Runtime

def Pop (s t : SlabModel) : Prop := drainDropsStepSpec s = some t

theorem segment (budget : Nat) (s : SlabModel) :
    SpendingSlack.Segment Pop s (drainDropsSpec budget s).1 (drainDropsSpec budget s).2 := by
  induction budget generalizing s with
  | zero => exact .start
  | succ b ih =>
    rw [drainDropsSpec]
    cases h : drainDropsStepSpec s with
    | none => exact .start
    | some t => exact SpendingSlack.Segment.cons h (ih t)

/-- Fan-out can increase the queue length. Charge the slab potential
and the slice budget separately. -/
theorem slice (s : SlabModel) (budget : Nat) :
    let run := drainDropsSpec budget s
    run.1 ≤ budget ∧ run.1 + drainMeasure run.2 ≤ drainMeasure s :=
  ⟨drainDropsSpec_steps_le_maxSteps budget s,
   SpendingSlack.account drainMeasure (fun {x y} h => drainDropsSpec_measure_decreases x y h)
     (segment budget s)⟩

theorem slice64 (s : SlabModel) :
    let run := drainDropsSpec 64 s
    run.1 ≤ 64 ∧ run.1 + drainMeasure run.2 ≤ drainMeasure s ∧
    (drainMeasure s ≤ 64 → run.2.worklist = []) :=
  ⟨(slice s 64).1, (slice s 64).2, drainDropsSpec_complete_of_measure_le 64 s⟩

/-- #tooth A pop may enqueue another child. Queue length alone
would predict at most one step on this three-node chain. -/
theorem tooth_queue_is_not_potential :
    (drainDropsSpec 64 sampleChainSlab).1 = 3 ∧
    (drainDropsSpec 64 sampleChainSlab).2.worklist = [] ∧
    ¬ ((drainDropsSpec 2 sampleChainSlab).1 ≤ sampleChainSlab.worklist.length) :=
  ⟨rfl, rfl, by decide⟩

#trjitt_verify_axioms segment
#trjitt_verify_axioms slice
#trjitt_verify_axioms slice64
#trjitt_verify_axioms tooth_queue_is_not_potential

end Drain

/-! ## Legal pairs and functorial sections -/

namespace Linearization
variable {A C : Comp} (Legal : C.State → A.State → Prop)

def Pointwise : Prop := ∀ c, ∃ a, Legal c a

structure StrongLinearizability where
  choose : C.State → A.State
  legal : ∀ c, Legal c (choose c)
  extend : ∀ {c d}, C.Run c d → A.Run (choose c) (choose d)

structure Pair where
  concrete : C.State
  sequential : A.State
  legal : Legal concrete sequential

/-- All simultaneous extensions, with no additional synchronization filter. -/
def pairs : Comp where
  State := Pair (A := A) (C := C) Legal
  Run x y := A.Run x.sequential y.sequential × C.Run x.concrete y.concrete
  stay _ := (A.stay _, C.stay _)
  seq f g := (A.seq f.1 g.1, C.seq f.2 g.2)
  stay_seq _ := Prod.ext (A.stay_seq _) (C.stay_seq _)
  seq_stay _ := Prod.ext (A.seq_stay _) (C.seq_stay _)
  assoc _ _ _ := Prod.ext (A.assoc _ _ _) (C.assoc _ _ _)

def concreteLeg : Leg (pairs (A := A) (C := C) Legal) C :=
  ⟨fun p => p.concrete, Prod.snd, fun _ => rfl, fun _ _ => rfl⟩

/-- The composite with the concrete leg is identity on objects *and* runs. -/
structure FunctorialSection where
  lift : Leg C (pairs (A := A) (C := C) Legal)
  objects : ∀ c, (concreteLeg (A := A) (C := C) Legal).at_ (lift.at_ c) = c
  arrows : ∀ {c d} (f : C.Run c d),
    HEq ((concreteLeg (A := A) (C := C) Legal).run (lift.run f)) f

variable {Legal}

def sectionOfStrong (thinA : ∀ a b, Subsingleton (A.Run a b))
    (s : StrongLinearizability (A := A) (C := C) Legal) :
    FunctorialSection (A := A) (C := C) Legal where
  lift := {
    at_ := fun c => ⟨c, s.choose c, s.legal c⟩
    run := fun h => (s.extend h, h)
    run_stay := fun _ => Prod.ext ((thinA _ _).elim _ _) rfl
    run_seq := fun _ _ => Prod.ext ((thinA _ _).elim _ _) rfl }
  objects _ := rfl
  arrows _ := HEq.rfl

def strongOfSection (s : FunctorialSection (A := A) (C := C) Legal) :
    StrongLinearizability (A := A) (C := C) Legal where
  choose c := (s.lift.at_ c).sequential
  legal c := by
    have h := (s.lift.at_ c).legal
    have e : (s.lift.at_ c).concrete = c := s.objects c
    exact (congrArg (fun d => Legal d (s.lift.at_ c).sequential) e).mp h
  extend h := (s.lift.run h).1

theorem strong_iff_section (thinA : ∀ a b, Subsingleton (A.Run a b)) :
    Nonempty (StrongLinearizability (A := A) (C := C) Legal) ↔
    Nonempty (FunctorialSection (A := A) (C := C) Legal) :=
  ⟨fun ⟨s⟩ => ⟨sectionOfStrong thinA s⟩, fun ⟨s⟩ => ⟨strongOfSection s⟩⟩

#trjitt_verify_axioms sectionOfStrong
#trjitt_verify_axioms strongOfSection
#trjitt_verify_axioms strong_iff_section

end Linearization

namespace OverlappingWrites
open Linearization

/-- Both writes have returned. The same internal prefix can be extended
by a read of either value. The last writer fixes the sequential order. -/
def Before (x y : Option Bool) := ∀ v, x = some v → y = some v

def concurrent := thin (Option Bool) Before (fun _ _ h => h)
  (fun f g v h => g v (f v h))

def sequential := thin (Bool × Option Bool)
  (fun x y => x.1 = y.1 ∧ Before x.2 y.2) (fun _ => ⟨rfl, fun _ h => h⟩)
  (fun f g => ⟨f.1.trans g.1, fun v h => g.2 v (f.2 v h)⟩)

def Legal (x : Option Bool) (s : Bool × Option Bool) :=
  x = s.2 ∧ ∀ v, x = some v → s.1 = v

abbrev Strong := StrongLinearizability (A := sequential) (C := concurrent) Legal
abbrev Section := FunctorialSection (A := sequential) (C := concurrent) Legal

theorem pointwise : Pointwise (A := sequential) (C := concurrent) Legal := by
  intro c
  change Option Bool at c
  cases c with
  | none => exact ⟨(false,none), rfl, fun _ h => nomatch h⟩
  | some v => exact ⟨(v,some v), rfl, fun _ h => Option.some.inj h⟩

/-- #tooth The choice at the common prefix would have to be both orders. -/
theorem tooth_overlapping_writes : ¬ Nonempty Strong ∧ ¬ Nonempty Section := by
  have bad : ¬ Nonempty Strong := by
    rintro ⟨s⟩
    have forced (v : Bool) : (s.choose none).1 = v := by
      have h : concurrent.Run none (some v) := ⟨fun _ e => nomatch e⟩
      exact (s.extend h).down.1.trans ((s.legal (some v)).2 v rfl)
    exact Bool.noConfusion ((forced false).symm.trans (forced true))
  exact ⟨bad, fun ⟨s⟩ => bad ⟨strongOfSection s⟩⟩

#trjitt_verify_axioms pointwise
#trjitt_verify_axioms tooth_overlapping_writes
end OverlappingWrites

namespace Channel
open Sinter.Runtime Linearization
abbrev Packet := Sinter.Domain.TransferPacket UInt64

/-- A full packet supplies the unique handle on a send. -/
inductive Call where
  | send (src dst : Nat) (h : UInt64)
  | recv (dst : Nat)

structure Action where
  client : Nat
  call : Call
  result : Packet

inductive Event where
  | invoke (client : Nat) (call : Call)
  | commit (act : Action)
  | respond (client : Nat) (result : Packet)

inductive Phase where
  | idle
  | waiting (op : Call)
  | ready (result : Packet)

abbrev Clients := Nat → Phase
def update (s : Clients) (i : Nat) (v : Phase) : Clients := fun j => if j = i then v else s j

/-- Atomic effects at the scheduler boundary. A refusal is a completed
operation with an unchanged pool and the caller's packet returned. -/
inductive EffectStep (p : DomainPool) : Call → Packet → DomainPool → Prop
  | send {i j h q} : domainSendLinear p i j h = .ok q → EffectStep p (.send i j h) .empty q
  | recv {j h q} : p.peek j = some h → domainRecvLinear p j = .ok q →
      EffectStep p (.recv j) (.full h) q
  | refused {i j h e} : domainSendLinear p i j h = .error e →
      EffectStep p (.send i j h) (.full h) p
  | empty {j e} : domainRecvLinear p j = .error e → EffectStep p (.recv j) .empty p

/-- Every client has at most one outstanding request. Other clients
can act between invocation, atomic transfer and return. -/
inductive History (initial : DomainPool) : List Event → Clients → DomainPool → Prop
  | start : History initial [] (fun _ => .idle) initial
  | invoke {es s p i op} : History initial es s p → s i = .idle →
      History initial (es ++ [.invoke i op]) (update s i (.waiting op)) p
  | commit {es s p i op v q} : History initial es s p → s i = .waiting op →
      EffectStep p op v q →
      History initial (es ++ [.commit ⟨i,op,v⟩]) (update s i (.ready v)) q
  | respond {es s p i v} : History initial es s p → s i = .ready v →
      History initial (es ++ [.respond i v]) (update s i .idle) p

def publicEvent : Event → Option Event
  | .commit _ => none
  | e => some e

def action : Event → Option Action
  | .commit a => some a
  | _ => none

/-- The external order test sees only invocations and responses. It may
place a pending operation anywhere within its interval. Returned results
must match. A completed operation must be placed before a later call. -/
inductive Order : List Event → List Action → Clients → Prop
  | start : Order [] [] (fun _ => .idle)
  | invoke {es as s i op} : Order es as s → s i = .idle →
      Order (es ++ [.invoke i op]) as (update s i (.waiting op))
  | linearize {es as s i op v} : Order es as s → s i = .waiting op →
      Order es (as ++ [⟨i,op,v⟩]) (update s i (.ready v))
  | respond {es as s i v} : Order es as s → s i = .ready v →
      Order (es ++ [.respond i v]) as (update s i .idle)

/-- The sequential specification uses the actual bounded inbox and requires
exclusive transfer to the queue or to the receiver on success. -/
inductive Serial (initial : DomainPool) : List Action → DomainPool → Prop
  | start : Serial initial [] initial
  | send {as p i j h q client} : Serial initial as p → domainSendLinear p i j h = .ok q →
      q.inFlight h → (∀ d, h ∉ (q.domain d).ownedHandles) →
      Serial initial (as ++ [⟨client,.send i j h,.empty⟩]) q
  | recv {as p j h q client} : Serial initial as p → p.peek j = some h →
      domainRecvLinear p j = .ok q → h ∈ (q.domain j).ownedHandles → ¬q.inFlight h →
      (∀ i, i ≠ j → h ∉ (q.domain i).ownedHandles) →
      Serial initial (as ++ [⟨client,.recv j,.full h⟩]) q
  | refused {as p i j h e client} : Serial initial as p → domainSendLinear p i j h = .error e →
      Serial initial (as ++ [⟨client,.send i j h,.full h⟩]) p
  | empty {as p j e client} : Serial initial as p → domainRecvLinear p j = .error e →
      Serial initial (as ++ [⟨client,.recv j,.empty⟩]) p

variable {initial : DomainPool}

theorem project {es s p} (safe : initial.ledger.Safe) (h : History initial es s p) :
    Order (es.filterMap publicEvent) (es.filterMap action) s ∧
    Serial initial (es.filterMap action) p ∧ p.ledger.Safe := by
  induction h with
  | start => exact ⟨.start, .start, safe⟩
  | invoke _ idle ih =>
    simp only [List.filterMap_append, List.filterMap_cons, publicEvent, action,
      List.filterMap_nil, List.append_nil]
    exact ⟨.invoke ih.1 idle, ih.2⟩
  | respond _ ready ih =>
    simp only [List.filterMap_append, List.filterMap_cons, publicEvent, action,
      List.filterMap_nil, List.append_nil]
    exact ⟨.respond ih.1 ready, ih.2⟩
  | commit _ wait effect ih =>
    simp only [List.filterMap_append, List.filterMap_cons, publicEvent, action,
      List.filterMap_nil, List.append_nil]
    obtain ⟨ord, legal, inv⟩ := ih
    refine ⟨.linearize ord wait, ?_⟩
    cases effect with
    | @send i j h q ok =>
      obtain ⟨flight, excl⟩ := domainSendLinear_exclusive inv ok
      exact ⟨.send legal ok flight excl, domainStep_safe (op := .send i j h) inv ok⟩
    | @recv j h q front ok =>
      obtain ⟨own, nf, excl⟩ := domainRecvLinear_exclusive inv front ok
      exact ⟨.recv legal front ok own nf excl, domainStep_safe (op := .recv j) inv ok⟩
    | refused err => exact ⟨.refused legal err, inv⟩
    | empty err => exact ⟨.empty legal err, inv⟩

abbrev Prefix (p : DomainPool) := { es : List Event // ∃ s q, History p es s q }

def executions (p : DomainPool) := thin (Prefix p) (fun x y => List.IsPrefix x.val y.val)
  (fun _ => ⟨[], List.append_nil _⟩) (fun f g => f.trans g)

def sequences := thin (List Action) List.IsPrefix (fun _ => ⟨[], List.append_nil _⟩)
  (fun f g => f.trans g)

def Legal (x : Prefix initial) (as : List Action) :=
  (∃ s, Order (x.val.filterMap publicEvent) as s) ∧ ∃ p, Serial initial as p

def strong (safe : initial.ledger.Safe) :
    StrongLinearizability (A := sequences) (C := executions initial) (Legal (initial := initial)) where
  choose x := x.val.filterMap action
  legal x := by
    obtain ⟨s, p, h⟩ := x.property
    obtain ⟨ord, serial, _⟩ := project safe h
    exact ⟨⟨s, ord⟩, p, serial⟩
  extend := by
    intro x y f
    apply PLift.up
    obtain ⟨tail, eq⟩ := f.down
    refine ⟨tail.filterMap action, ?_⟩
    exact (List.filterMap_append (f := action)).symm.trans (congrArg (List.filterMap action) eq)

def channelSection (safe : initial.ledger.Safe) :
    FunctorialSection (A := sequences) (C := executions initial) (Legal (initial := initial)) :=
  sectionOfStrong (fun _ _ => ⟨by rintro ⟨_⟩ ⟨_⟩; rfl⟩) (strong safe)

#trjitt_verify_axioms project
#trjitt_verify_axioms strong
#trjitt_verify_axioms channelSection
/-- Overlap the receive with the send, publish first, and return to
the receiver before the sender. Both responses are forced by the ledger. -/
def funded : DomainPool :=
  { samplePool with ledger := (samplePool.ledger.advance 0).insert (.owned 0) 128 }

def published : DomainPool :=
  match domainSendLinear funded 0 1 128 with
  | .ok p => p
  | .error _ => funded

def delivered : DomainPool :=
  match domainRecvLinear published 1 with
  | .ok p => p
  | .error _ => published

def overlap : List Event :=
  [.invoke 0 (.send 0 1 128), .invoke 1 (.recv 1),
   .commit ⟨0, .send 0 1 128, .empty⟩, .commit ⟨1, .recv 1, .full 128⟩,
   .respond 1 (.full 128), .respond 0 .empty]

theorem funded_safe : funded.ledger.Safe :=
  domainStep_safe (p := samplePool) (op := .alloc 0) (domainInit_safe _ _ _) rfl

theorem overlap_runs : ∃ s, History funded overlap s delivered := by
  have hi := History.invoke (initial := funded) (i := 0) (op := .send 0 1 128) .start rfl
  have hj := History.invoke (i := 1) (op := .recv 1) hi rfl
  have pub := History.commit (i := 0) (op := .send 0 1 128) (q := published) hj rfl (.send rfl)
  have recv := History.commit (i := 1) (op := .recv 1) (q := delivered) pub rfl
    (.recv (h := 128) rfl rfl)
  exact ⟨_, .respond (i := 0) (v := .empty)
    (.respond (i := 1) (v := .full 128) recv rfl) rfl⟩

theorem overlap_linearizes :
    Legal (initial := funded) ⟨overlap, by
      obtain ⟨s, h⟩ := overlap_runs
      exact ⟨s, delivered, h⟩⟩ [⟨0,.send 0 1 128,.empty⟩, ⟨1,.recv 1,.full 128⟩] ∧
    borrowMutable delivered 1 128 = .ok 128 := by
  obtain ⟨s, h⟩ := overlap_runs
  exact ⟨(strong funded_safe).legal ⟨overlap, s, delivered, h⟩, rfl⟩

/-- #tooth Replaying the dequeue returns an empty packet. The ordinary
Lean intrinsics have exactly the disconnected/refusal behavior. -/
theorem tooth_replayed_packet :
    EffectStep delivered (.recv 1) .empty delivered ∧
    (∀ q, ¬ EffectStep delivered (.recv 1) (.full 128) q) ∧
    Sinter.Domain.recvLinear (α := UInt64) 1 = .empty ∧
    Sinter.Domain.sendLinear 0 1 (.full (128 : UInt64)) = .full 128 := by
  refine ⟨.empty (e := .empty) rfl, ?_, rfl, rfl⟩
  intro q h
  cases h with
  | recv front _ =>
    have e : delivered.peek 1 = none := rfl
    rw [e] at front
    contradiction

#trjitt_verify_axioms funded_safe
#trjitt_verify_axioms overlap_runs
#trjitt_verify_axioms overlap_linearizes
#trjitt_verify_axioms tooth_replayed_packet

end Channel

end Sinter.Towers
