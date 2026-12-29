/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Towers.Core
import Sinter.Cert.NativeIsaSim

/-!
# Step diagrams at arbitrary instruction boundaries

A deterministic specialization of François-René Rideau's *Towers*,
Appendix CompCert, with a quantitative suffix bound. A match may include
a simulation index. A well-founded order on empty replies suffices to
find the next nonempty block. For halt reflection and a unique reading
at every crossing we use the stronger positive-reply hypothesis.

We fix a starting match and stamp concrete states with elapsed instructions.
This ghost counter never influences execution. Without it a loop can revisit
the very same PC and data half way through a reply. The cut at which we
interpret a run must identify a visit as well as a state.
-/

set_option autoImplicit false
open Trjitt.SkewSpan
namespace Sinter.Towers.CompCert

variable {S T E : Type} {a : S → Option S} {c : T → Option T} {M : Nat}

/-- Events on successful steps. Even a silent step costs one instruction. -/
def trace (step : S → Option S) (emit : S → List E) : Nat → S → List E
  | 0, _ => []
  | n+1, s => match step s with
    | none => []
    | some t => emit s ++ trace step emit n t

theorem trace_add (emit : S → List E) {x y : S} {n} (p : iter a n x = some y) (k : Nat) :
    trace a emit (n+k) x = trace a emit n x ++ trace a emit k y := by
  induction n generalizing x with
  | zero =>
    cases p
    simp [trace]
  | succ n ih =>
    cases e : a x with
    | none => simp [iter, e] at p
    | some t =>
      simp only [iter, e, Option.bind_some] at p
      simp [Nat.succ_add, trace, e, ih p, List.append_assoc]

def clocked (c : T → Option T) (x : T × Nat) : Option (T × Nat) :=
  (c x.1).map fun z => (z, x.2 + 1)

/-- Erasure and unique lifting at *every* boundary, including inside a reply. -/
theorem clocked_iter (c : T → Option T) (n : Nat) (x : T) (t : Nat) :
    iter (clocked c) n (x,t) = (iter c n x).map (fun z => (z, t+n)) := by
  induction n generalizing x t with
  | zero => rfl
  | succ n ih =>
    cases h : c x <;> simp [iter, clocked, h, ih, Nat.add_assoc, Nat.add_comm 1]

/-- A chosen step strategy. The two stop clauses express forward coverage
and CanRespond respectively. Width and event equality concern one reply only. -/
structure Diagram (a : S → Option S) (c : T → Option T) (E : Type) (M : Nat) where
  Match : Type
  src : Match → S
  tgt : Match → T
  emitA : S → List E
  emitC : T → List E
  next : Match → Option Match
  width : Match → Nat
  reply : ∀ {x y}, next x = some y →
    a (src x) = some (src y) ∧ iter c (width x) (tgt x) = some (tgt y) ∧
    width x ≤ M ∧ emitA (src x) = trace c emitC (width x) (tgt x)
  stop : ∀ x, next x = none → a (src x) = none ∧ c (tgt x) = none

namespace Diagram
variable (D : Diagram a c E M)

def Positive := ∀ {x y}, D.next x = some y → 0 < D.width x

def Ranked := WellFounded (fun y x => D.next x = some y ∧ D.width x = 0)

theorem Positive.ranked {D : Diagram a c E M} (h : D.Positive) : D.Ranked :=
  ⟨fun x => Acc.intro x fun _ e => False.elim (Nat.ne_of_gt (h e.1) e.2)⟩

def jump (p : D.Match × Nat) : Option (D.Match × Nat) :=
  (D.next p.1).map fun y => (y, p.2 + D.width p.1)

structure Cut (seed : D.Match) where
  point : D.Match
  index : Nat
  time : Nat
  reached : iter D.jump index (seed, 0) = some (point, time)

variable {D} {seed : D.Match}

def start (D : Diagram a c E M) (seed : D.Match) : D.Cut seed :=
  ⟨seed, 0, 0, rfl⟩

def Cut.advance (x : D.Cut seed) {y} (e : D.next x.point = some y) : D.Cut seed :=
  ⟨y, x.index+1, x.time+D.width x.point, by
    rw [iter_add, x.reached]
    simp [iter, jump, e]⟩

/-- Between two ordered cuts both executions really ran. Their traces
agree, and duration is strictly increasing for nonempty replies. -/
theorem interval {n t u : Nat} {x y : D.Match}
    (run : iter D.jump n (x,t) = some (y,u)) :
    t ≤ u ∧ iter a n (D.src x) = some (D.src y) ∧
    iter c (u-t) (D.tgt x) = some (D.tgt y) ∧
    trace a D.emitA n (D.src x) = trace c D.emitC (u-t) (D.tgt x) ∧
    (D.Positive → 0 < n → t < u) := by
  induction n generalizing x t with
  | zero =>
    simp [iter] at run
    obtain ⟨rfl, rfl⟩ := run
    simp [iter, trace]
  | succ n ih =>
    cases e : D.next x with
    | none => simp [iter, jump, e] at run
    | some z =>
      simp only [iter, jump, e, Option.map_some, Option.bind_some] at run
      obtain ⟨ha, hc, _, events⟩ := D.reply e
      obtain ⟨le, ar, cr, eq, _⟩ := ih run
      have split : u-t = D.width x + (u-(t+D.width x)) := by omega
      refine ⟨by omega, by simp [iter, ha, ar], ?_, ?_, ?_⟩
      · rw [split, iter_add, hc]
        exact cr
      · rw [split, trace_add _ hc]
        simp [trace, ha, events, eq]
      · intro pos _
        have := pos e
        omega

theorem Cut.segment (x y : D.Cut seed) (le : x.index ≤ y.index) :
    iter D.jump (y.index-x.index) (x.point,x.time) = some (y.point,y.time) :=
  iter_rest x.reached y.reached le

theorem Cut.mono (x y : D.Cut seed) (le : x.index ≤ y.index) : x.time ≤ y.time :=
  (interval (x.segment y le)).1

def bridge (D : Diagram a c E M) (seed : D.Match) : Comp :=
  thin (D.Cut seed) (fun x y => x.index ≤ y.index) (fun _ => Nat.le_refl _) Nat.le_trans

def skew (D : Diagram a c E M) (seed : D.Match) : Skew (runs a) (runs (clocked c)) where
  B := D.bridge seed
  RealizePt := D.Cut seed
  ObservePt := D.Cut seed
  realizeAt := id
  observeAt := id
  up := {
    at_ := fun x => D.src x.point
    run := fun {x y} h => ⟨y.index-x.index, (interval (Cut.segment x y h.down)).2.1⟩
    run_stay := fun x => Subtype.ext (Nat.sub_self _)
    run_seq := by
      intro x y z f g
      apply Subtype.ext
      change z.index-x.index = y.index-x.index + (z.index-y.index)
      have := f.down
      have := g.down
      omega }
  down := {
    at_ := fun x => (D.tgt x.point,x.time)
    run := fun {x y} h => ⟨y.time-x.time, by
      obtain ⟨le, _, hc, _⟩ := interval (Cut.segment x y h.down)
      rw [clocked_iter, hc, Nat.add_sub_cancel' le]
      rfl⟩
    run_stay := fun x => Subtype.ext (Nat.sub_self _)
    run_seq := by
      intro x y z f g
      apply Subtype.ext
      change z.time-x.time = y.time-x.time + (z.time-y.time)
      have := Cut.mono x y f.down
      have := Cut.mono y z g.down
      omega }

theorem trace_agreement (x y : D.Cut seed) (g : (D.bridge seed).Run x y) :
    trace a D.emitA ((D.skew seed).up.run g).val (D.src x.point) =
    trace c D.emitC ((D.skew seed).down.run g).val (D.tgt x.point) :=
  (interval (x.segment y g.down)).2.2.2.1

#trjitt_verify_axioms Positive.ranked
#trjitt_verify_axioms Cut.advance
#trjitt_verify_axioms interval
#trjitt_verify_axioms Cut.segment
#trjitt_verify_axioms Cut.mono
#trjitt_verify_axioms skew
#trjitt_verify_axioms trace_agreement

/-- Finite realization needs no rank. Empty concrete replies are allowed. -/
theorem matchRun (x : D.Cut seed) {n z} (f : iter a n (D.src x.point) = some z) :
    ∃ y : D.Cut seed, y.index = x.index+n ∧ D.src y.point = z := by
  induction n generalizing x with
  | zero => exact ⟨x, rfl, Option.some.inj f⟩
  | succ n ih =>
    cases e : D.next x.point with
    | none => simp [iter, (D.stop _ e).1] at f
    | some v =>
      simp only [iter, (D.reply e).1, Option.bind_some] at f
      obtain ⟨y, hy, hz⟩ := ih (x.advance e) f
      change y.index = x.index+1+n at hy
      exact ⟨y, by omega, hz⟩

theorem realizes (D : Diagram a c E M) (seed : D.Match) :
    (D.skew seed).Realizes (NoSlack (runs a)) := by
  intro x z f
  obtain ⟨y, hy, rfl⟩ := matchRun (D := D) (seed := seed) x f.property
  refine ⟨y, ⟨by change x.index ≤ y.index; omega⟩, (runs a).stay _, .stay _, ?_⟩
  apply Subtype.ext
  change y.index-x.index = f.val + 0
  omega

/-- Search through zero replies by accessibility, retaining the *last*
abstract step and the exact width of its positive concrete response. -/
theorem block (wf : D.Ranked) (x : D.Cut seed) (go : c (D.tgt x.point) ≠ none) :
    ∃ b y : D.Cut seed, x.index ≤ b.index ∧ b.time = x.time ∧
      y.index = b.index+1 ∧ D.next b.point = some y.point ∧
      y.time = b.time+D.width b.point ∧ 0 < D.width b.point ∧ D.width b.point ≤ M := by
  induction x using (InvImage.wf (fun v : D.Cut seed => v.point) wf).induction with
  | h x ih =>
    cases e : D.next x.point with
    | none => exact (go (D.stop _ e).2).elim
    | some v =>
      by_cases empty : D.width x.point = 0
      · have eq := (D.reply e).2.1
        rw [empty, iter] at eq
        have go' : c (D.tgt v) ≠ none := by rwa [← Option.some.inj eq]
        obtain ⟨b, y, h, t, rest⟩ := ih (x.advance e) ⟨e, empty⟩ go'
        change x.index + 1 ≤ b.index at h
        change b.time = x.time + D.width x.point at t
        exact ⟨b, y, by omega, by omega, rest⟩
      · exact ⟨x, x.advance e, Nat.le_refl _, rfl, rfl, e, rfl, Nat.pos_of_ne_zero empty,
          (D.reply e).2.2.1⟩

/-- Replay an arbitrary *unstamped* machine prefix. For a positive stop
the last reply starts strictly before the stop and ends at or after it.
The continuation is the actual suffix, even if the step emits events. -/
theorem finish (wf : D.Ranked) (x : D.Cut seed) {n z}
    (f : iter c n (D.tgt x.point) = some z) :
    ∃ y : D.Cut seed, x.index ≤ y.index ∧ x.time+n ≤ y.time ∧
      iter c (y.time-(x.time+n)) z = some (D.tgt y.point) ∧
      y.time-(x.time+n) ≤ M ∧
      (0 < n → ∃ b : D.Cut seed, x.index ≤ b.index ∧ b.time < x.time+n ∧
        y.index = b.index+1 ∧ D.next b.point = some y.point ∧
        y.time = b.time+D.width b.point ∧ y.time-(x.time+n) < D.width b.point) := by
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih =>
    by_cases hn : n = 0
    · subst n
      exact ⟨x, Nat.le_refl _, Nat.le_refl _, by rw [Nat.add_zero, Nat.sub_self]; exact f.symm,
        by omega, by omega⟩
    have go : c (D.tgt x.point) ≠ none := by
      intro stopped
      cases n with
      | zero => contradiction
      | succ k => simp [iter, stopped] at f
    obtain ⟨b, y, xb, bt, yi, e, yt, pos, cap⟩ := block wf x go
    have xy : x.index ≤ y.index := by omega
    have run := (interval (x.segment y xy)).2.2.1
    by_cases inside : x.time+n ≤ y.time
    · have suffix := iter_rest f run (by omega)
      rw [show y.time-x.time-n = y.time-(x.time+n) by omega] at suffix
      exact ⟨y, xy, inside, suffix, by omega,
        fun _ => ⟨b, xb, by omega, yi, e, yt, by omega⟩⟩
    · have rest := iter_rest run f (by omega)
      have t : y.time + (n - (y.time-x.time)) = x.time+n := by omega
      obtain ⟨w, yw, le, k, bound, last⟩ := ih _ (by omega) y rest
      rw [t] at le k bound last
      obtain ⟨v, yv, vt, vw⟩ := last (Nat.sub_pos_of_lt (by clear last; omega))
      exact ⟨w, Nat.le_trans xy yw, le, k, bound, fun _ => ⟨v, Nat.le_trans xy yv, vt, vw⟩⟩

theorem observes (wf : D.Ranked) (seed : D.Match) :
    (D.skew seed).Observes (fun k => k.val ≤ M) := by
  rintro x ⟨z,t⟩ ⟨n, f⟩
  change iter (clocked c) n (D.tgt x.point, x.time) = some (z,t) at f
  rw [clocked_iter] at f
  cases eq : iter c n (D.tgt x.point) with
  | none => simp [eq] at f
  | some v =>
    simp only [eq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at f
    obtain ⟨rfl, rfl⟩ := f
    obtain ⟨y, xy, le, run, cap, last⟩ := finish wf x eq
    clear last
    refine ⟨y, ⟨xy⟩, ⟨y.time-(x.time+n), ?_⟩, cap, Subtype.ext ?_⟩
    · change iter (clocked c) _ (v, x.time+n) = some (D.tgt y.point, y.time)
      rw [clocked_iter, run, Nat.add_sub_cancel' le]
      rfl
    · change y.time-x.time = n + (y.time-(x.time+n))
      omega

theorem observesWithin (wf : D.Ranked) (seed : D.Match) :
    (D.skew seed).ObservesWithin (fun k => k.val ≤ M) (steps (clocked c)).of :=
  ⟨M, (observes wf seed).mono fun _ h => ⟨h, h⟩⟩

/-- A concrete run between stamped cuts fixes the abstract interval.
Thinness of the bridge then gives agreement for *all* lifts. -/
def splitInterprets (pos : D.Positive) (seed : D.Match) : (D.skew seed).SplitInterprets where
  lift := by
    intro x y f
    have h : iter (clocked c) f.val (D.tgt x.point, x.time) = some (D.tgt y.point, y.time) :=
      f.property
    rw [clocked_iter] at h
    cases eq : iter c f.val (D.tgt x.point) with
    | none => simp [eq] at h
    | some z =>
      simp only [eq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      have le : x.index ≤ y.index := by
        apply Nat.le_of_not_gt
        intro bad
        have := (interval (Cut.segment y x (by omega))).2.2.2.2 pos (by omega)
        omega
      refine ⟨⟨le⟩, Subtype.ext ?_⟩
      change y.time-x.time = f.val
      omega
  agrees := by intro r o g h _; rfl

#trjitt_verify_axioms matchRun
#trjitt_verify_axioms realizes
#trjitt_verify_axioms block
#trjitt_verify_axioms finish
#trjitt_verify_axioms observes
#trjitt_verify_axioms observesWithin
#trjitt_verify_axioms splitInterprets

/-- Enough instructions for n blocks give at least n abstract steps.
Empty replies between blocks consume no part of the concrete budget. -/
theorem progressPrefix (wf : D.Ranked) (x : D.Cut seed) {k z}
    (f : iter c k (D.tgt x.point) = some z) (n : Nat) (enough : n * M ≤ k)
    (positive : 0 < M) :
    ∃ y : D.Cut seed, x.index + n ≤ y.index ∧ y.time ≤ x.time+k := by
  induction n generalizing x k with
  | zero => exact ⟨x, Nat.le_refl _, Nat.le_add_right _ _⟩
  | succ n ih =>
    rw [Nat.succ_mul] at enough
    have go : c (D.tgt x.point) ≠ none := by
      intro stop
      cases k with
      | zero => omega
      | succ m => simp [iter, stop] at f
    obtain ⟨b, y, xb, bt, yi, _, yt, pos, cap⟩ := block wf x go
    have hc := (interval (x.segment y (by omega))).2.2.1
    obtain ⟨w, hw, time⟩ := ih y (iter_rest hc f (by omega)) (by omega)
    exact ⟨w, by omega, by omega⟩

theorem boundedLive (wf : D.Ranked) (seed : D.Match) (positive : 0 < M) (n : Nat) :
    (D.skew seed).BoundedLive (ticks a n).toProgress
      (ticks (clocked c) ((n+1)*M-1)).toProgress := by
  rintro x ⟨z,t⟩ ⟨k,h⟩ enough
  change (n+1)*M-1 < k at enough
  change iter (clocked c) k (D.tgt x.point, x.time) = some (z,t) at h
  have raw : iter c k (D.tgt x.point) = some z := by
    rw [clocked_iter] at h
    cases eq : iter c k (D.tgt x.point) <;> simp_all
  obtain ⟨y, hy, bound⟩ := progressPrefix wf x raw (n+1) (by omega) positive
  let g : (D.bridge seed).Run x y := ⟨by change x.index ≤ y.index; omega⟩
  have hr : iter (clocked c) (y.time-x.time) (D.tgt x.point, x.time) =
      some (D.tgt y.point, y.time) := ((D.skew seed).down.run g).property
  refine ⟨y, g, ⟨_, iter_rest hr h (by omega)⟩, Subtype.ext ?_, ?_⟩
  · change k = y.time-x.time + (k-(y.time-x.time))
    omega
  · change n < y.index-x.index
    omega

theorem uniformLiveness (wf : D.Ranked) (seed : D.Match) (positive : 0 < M) :
    UniformLiveness (D.skew seed) (ticks a) (ticks (clocked c)) :=
  fun n => ⟨_, boundedLive wf seed positive n⟩

theorem haltedSoundness (pos : D.Positive) (seed : D.Match) :
    HaltedSoundness (D.skew seed) (ticks a 0) (ticks (clocked c) 0) := by
  apply progressRealizability_haltedSoundness
  · intro x y g p
    change 0 < y.index - x.index at p
    change 0 < y.time - x.time
    have := (interval (Cut.segment x y g.down)).2.2.2.2 pos p
    omega
  · rintro x ⟨z, f, hf⟩
    obtain ⟨y, eq, _⟩ := matchRun (D := D) (seed := seed) x f.property
    change 0 < f.val at hf
    refine ⟨y, ⟨by change x.index ≤ y.index; omega⟩, ?_⟩
    change 0 < y.index-x.index
    omega

theorem runningSoundness (D : Diagram a c E M) (seed : D.Match) :
    RunningSoundness (D.skew seed) (ticks a 0) (ticks (clocked c) 0) := by
  rintro x ⟨z, ⟨n,f⟩, p⟩
  cases e : D.next x.point with
  | none =>
    change iter (clocked c) n (D.tgt x.point, x.time) = some z at f
    change 0 < n at p
    cases n with
    | zero => omega
    | succ m => simp [iter, clocked, (D.stop _ e).2] at f
  | some y =>
    refine ⟨D.src y, ⟨1, ?_⟩, Nat.le_refl _⟩
    change iter a 1 (D.src x.point) = _
    simp [iter, (D.reply e).1]

/-- In the opposite direction a productive abstract family cannot be
implemented entirely with empty replies. No uniform rank bound is needed. -/
theorem forward_liveness (wf : D.Ranked) (seed : D.Match) :
    Liveness (converse (D.skew seed)) (ticks (clocked c) 0) (ticks a 0) := by
  intro r T root more
  have forever (x : D.Cut seed) (hx : r.index ≤ x.index) : D.next x.point ≠ none := by
    intro stop
    obtain ⟨z, f, _, large⟩ := ticks_longEnough a (x.index-r.index+1) T root more
    have h := (interval (Cut.segment r x hx)).2.1
    have e := iter_rest h f.property (by omega)
    obtain ⟨m, hm⟩ : ∃ m, f.val-(x.index-r.index) = m+1 := ⟨_, (Nat.sub_add_cancel (by omega :
      1 ≤ f.val-(x.index-r.index))).symm⟩
    rw [hm] at e
    simp [iter, (D.stop _ stop).1] at e
  have seek (x : D.Cut seed) (hx : r.index ≤ x.index) :
      ∃ y : D.Cut seed, r.index ≤ y.index ∧ x.time < y.time := by
    induction x using (InvImage.wf (fun v : D.Cut seed => v.point) wf).induction with
    | h x ih =>
      cases e : D.next x.point with
      | none => exact (forever x hx e).elim
      | some v =>
        have le : r.index ≤ (x.advance e).index := Nat.le.step hx
        by_cases empty : D.width x.point = 0
        · obtain ⟨y, hy, lt⟩ := ih (x.advance e) ⟨e, empty⟩ le
          change x.time + D.width x.point < y.time at lt
          exact ⟨y, hy, by omega⟩
        · exact ⟨x.advance e, le, Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero empty)⟩
  obtain ⟨y, le, lt⟩ := seek r (Nat.le_refl _)
  obtain ⟨z, f, tf, large⟩ := ticks_longEnough a (y.index-r.index) T root more
  have h := (interval (Cut.segment r y le)).2.1
  refine ⟨y, ⟨le⟩, ⟨z, f, ⟨_, iter_rest h f.property large⟩, tf, Subtype.ext ?_⟩, ?_⟩
  · exact (Nat.add_sub_cancel' large).symm
  · exact Nat.sub_pos_of_lt lt

#trjitt_verify_axioms progressPrefix
#trjitt_verify_axioms boundedLive
#trjitt_verify_axioms uniformLiveness
#trjitt_verify_axioms haltedSoundness
#trjitt_verify_axioms runningSoundness
#trjitt_verify_axioms forward_liveness

/-- Erase the clock for clients interested only in the original machines.
Each concrete run is now measured directly by the underlying instruction count. -/
def raw (D : Diagram a c E M) (seed : D.Match) : Skew (runs a) (runs c) where
  B := D.bridge seed
  up := (D.skew seed).up
  RealizePt := D.Cut seed
  ObservePt := D.Cut seed
  realizeAt := id
  observeAt := id
  down := {
    at_ := fun x => D.tgt x.point
    run := fun {x y} h => ⟨y.time-x.time, (interval (Cut.segment x y h.down)).2.2.1⟩
    run_stay := fun x => Subtype.ext (Nat.sub_self _)
    run_seq := fun f g => by
      have lengths := congrArg Subtype.val ((D.skew seed).down.run_seq f g)
      exact Subtype.ext lengths }

/-- The uninstrumented machine can return from any prefix. The equality
of emitted events charges the suffix to the very same abstract run. -/
theorem raw_completion (wf : D.Ranked) (x : D.Cut seed) {n z}
    (f : iter c n (D.tgt x.point) = some z) :
    ∃ (y : D.Cut seed) (g : (D.bridge seed).Run x y) (k : Nat),
      k ≤ M ∧ iter c k z = some (D.tgt y.point) ∧
      ((D.raw seed).down.run g).val = n+k ∧
      trace a D.emitA (y.index-x.index) (D.src x.point) =
        trace c D.emitC n (D.tgt x.point) ++ trace c D.emitC k z := by
  obtain ⟨y, le, t, run, cap, _⟩ := finish wf x f
  have duration : y.time-x.time = n+(y.time-(x.time+n)) := by
    rw [← Nat.sub_sub]
    exact (Nat.add_sub_cancel' (by omega)).symm
  refine ⟨y, ⟨le⟩, _, cap, run, duration, ?_⟩
  rw [(interval (x.segment y le)).2.2.2.1, duration, trace_add _ f]

theorem raw_observesWithin (wf : D.Ranked) (seed : D.Match) :
    (D.raw seed).ObservesWithin (fun k => k.val ≤ M) (steps c).of := by
  refine ⟨M, ?_⟩
  intro x z f
  obtain ⟨y, g, k, cap, run, eq, _⟩ := raw_completion wf x f.property
  exact ⟨y, g, ⟨k,run⟩, ⟨cap,cap⟩, Subtype.ext eq⟩

#trjitt_verify_axioms raw
#trjitt_verify_axioms raw_completion
#trjitt_verify_axioms raw_observesWithin

/-- All guarantees concern the same skew, the same visit at entry,
and the same instruction counter. The index n requests n+1 steps. -/
structure Implementation (D : Diagram a c E M) (seed : D.Match) where
  observe : (D.skew seed).ObservesWithin (fun k => k.val ≤ M) (steps (clocked c)).of
  realize : (D.skew seed).Realizes (NoSlack (runs a))
  read : (D.skew seed).SplitInterprets
  bound : ∀ n, (D.skew seed).BoundedLive (ticks a n).toProgress
    (ticks (clocked c) ((n+1)*M-1)).toProgress
  live : ∀ n, Liveness (D.skew seed) (ticks a n) (ticks (clocked c) 0)
  halt : HaltedSoundness (D.skew seed) (ticks a 0) (ticks (clocked c) 0)
  running : RunningSoundness (D.skew seed) (ticks a 0) (ticks (clocked c) 0)

def lift (pos : D.Positive) (cap : 0 < M) (seed : D.Match) : D.Implementation seed :=
  ⟨observesWithin pos.ranked seed, realizes D seed, splitInterprets pos seed,
    boundedLive pos.ranked seed cap, fun n => live_of_ticks (boundedLive pos.ranked seed cap n),
    haltedSoundness pos seed, runningSoundness D seed⟩

#trjitt_verify_axioms lift

end Diagram
#trjitt_verify_axioms trace_add
#trjitt_verify_axioms clocked_iter
namespace Examples

def slot : Bool → Option Bool
  | true => some false
  | false => none

def machine : Nat → Option Nat
  | 0 => none
  | k+1 => some k

/-- A visible output only on the seventh instruction. -/
def seven : Diagram slot machine Nat 12 where
  Match := Bool
  src := id
  tgt := fun x => if x then 7 else 0
  emitA := fun _ => [42]
  emitC := fun pc => if pc = 1 then [42] else []
  next := slot
  width := fun _ => 7
  reply := by
    intro x y h
    cases x with
    | false => contradiction
    | true => cases h; exact ⟨rfl, rfl, by decide, rfl⟩
  stop := by intro x h; cases x <;> first | exact ⟨rfl,rfl⟩ | contradiction

def implemented : seven.Implementation true :=
  Diagram.lift (D := seven) (by intro x y _; exact Nat.zero_lt_succ 6) (by decide) true

def entry := seven.start true
def exitCut : seven.Cut true := entry.advance (y := false) rfl

theorem seven_mid_reply :
    let I := seven.skew true
    let f : (runs (clocked machine)).Run (7,0) (4,3) := ⟨3,rfl⟩
    let k : (runs (clocked machine)).Run (4,3) (0,7) := ⟨4,rfl⟩
    let g := (runs (clocked machine)).seq f k
    I.Trip (fun s => s.val = 4) entry f ∧
    (implemented.read.read entry exitCut g).val = 1 ∧
    trace machine seven.emitC f.val 7 = [] ∧ trace machine seven.emitC k.val 4 = [42] ∧
    Halted (ticks slot 0) (I.up.at_ exitCut) := by
  intro I f k g
  refine ⟨⟨exitCut, ⟨Nat.zero_le _⟩, k, rfl, rfl⟩, rfl, rfl, rfl,
    implemented.halt exitCut ?_⟩
  rintro ⟨z, ⟨n,h⟩, p⟩
  change 0 < n at p
  change iter (clocked machine) n (0,7) = some z at h
  cases n with
  | zero => omega
  | succ n => contradiction

/-- #tooth At pc 4 three more steps cannot reach either cut. -/
theorem tooth_short_suffix :
    ¬ (seven.skew true).Observes (fun k => k.val ≤ 3) := by
  intro obs
  obtain ⟨o, g, ⟨n, run⟩, le, _⟩ := obs entry (z := (4,3)) ⟨3,rfl⟩
  change iter (clocked machine) n (4,3) = some (seven.tgt o.point,o.time) at run
  change n ≤ 3 at le
  have split : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases split with rfl|rfl|rfl|rfl <;> cases h : o.point <;>
    simp [h, iter, clocked, machine, seven] at run

def idle (_ : Unit) : Option Unit := none

def erased : Diagram Sinter.Towers.Examples.tick idle Unit 1 where
  Match := Unit
  src := id
  tgt := id
  emitA _ := []
  emitC _ := []
  next := Sinter.Towers.Examples.tick
  width _ := 0
  reply := by rintro ⟨⟩ ⟨⟩ _; exact ⟨rfl,rfl,Nat.zero_le _,rfl⟩
  stop := by intro _ h; contradiction

/-- #tooth Finite realization accepts every request. The converse
liveness obligation fails on the productive family of all source runs. -/
theorem tooth_unranked_stutter_breaks_liveness :
    (erased.skew ()).Realizes (NoSlack (runs Sinter.Towers.Examples.tick)) ∧
    ¬ Liveness (converse (erased.skew ())) (ticks (clocked idle) 0)
      (ticks Sinter.Towers.Examples.tick 0) ∧ ¬ erased.Ranked := by
  have bad : ¬ Liveness (converse (erased.skew ())) (ticks (clocked idle) 0)
      (ticks Sinter.Towers.Examples.tick 0) := by
    intro live
    obtain ⟨y, g, _, pos⟩ := live (erased.start ()) (fun _ => True) trivial
      (fun _ => fun _ => ⟨(), ⟨1,rfl⟩, Nat.le_refl _, trivial⟩)
    let f := (erased.skew ()).down.run g
    have h : iter (clocked idle) f.val ((),0) = some ((), y.time) := f.property
    change 0 < f.val at pos
    cases e : f.val with
    | zero => omega
    | succ n => rw [e] at h; contradiction
  exact ⟨erased.realizes (), bad, fun wf => bad (Diagram.forward_liveness wf ())⟩

/-- #tooth Both silent reads are possible before a decision. Once zero has
been read, no continuation can accommodate the still-legal request for one. -/
theorem tooth_premature_branch_slack_refused :
    Branch.self.Observes Branch.Silent ∧
    (∀ Q, ¬ Residual Branch.comp Q Branch.read0 Branch.read1) ∧
    ¬ Simulates Branch.self Branch.Silent Branch.said Branch.said.of :=
  ⟨Branch.self_observes, Branch.no_residual, Branch.no_simulation⟩

#trjitt_verify_axioms seven
#trjitt_verify_axioms implemented
#trjitt_verify_axioms seven_mid_reply
#trjitt_verify_axioms tooth_short_suffix
#trjitt_verify_axioms erased
#trjitt_verify_axioms tooth_unranked_stutter_breaks_liveness
#trjitt_verify_axioms tooth_premature_branch_slack_refused
/-- An eliminated instruction alternates with a real instruction forever.
The rank pays for exactly one empty reply at a time. -/
def alternating : Diagram (fun b : Bool => some (!b)) Sinter.Towers.Examples.tick Unit 1 where
  Match := Bool
  src := id
  tgt _ := ()
  next b := some (!b)
  width b := if b then 1 else 0
  emitA _ := []
  emitC _ := []
  stop := by intro _ h; contradiction
  reply := by
    intro x y h
    cases h
    cases x <;> exact ⟨rfl,rfl,by decide,rfl⟩

theorem alternating_ranked : alternating.Ranked := by
  apply Subrelation.wf _ (measure (fun b : Bool => if b then 0 else 1)).wf
  rintro x y ⟨next, empty⟩
  change some (!y) = some x at next
  cases next
  cases y with
  | false => exact Nat.le_refl 1
  | true => contradiction

/-- #tooth The rank suffices for liveness in both directions but cannot
justify reading a later cut as an earlier one at the same concrete time. -/
theorem tooth_rank_does_not_separate_visits :
    let I := alternating.skew false
    Liveness I (ticks (fun b : Bool => some (!b)) 0)
      (ticks (clocked Sinter.Towers.Examples.tick) 0) ∧
    Liveness (converse I) (ticks (clocked Sinter.Towers.Examples.tick) 0)
      (ticks (fun b : Bool => some (!b)) 0) ∧ ¬ Nonempty I.SplitInterprets := by
  intro I
  refine ⟨live_of_ticks (Diagram.boundedLive alternating_ranked false (by decide) 0),
    Diagram.forward_liveness alternating_ranked false, ?_⟩
  rintro ⟨s⟩
  let x := alternating.start false
  let y := x.advance (y := true) rfl
  have bad : 1 ≤ 0 := (s.lift y x ⟨0,rfl⟩).val.down
  exact Nat.not_succ_le_zero _ bad

#trjitt_verify_axioms alternating
#trjitt_verify_axioms alternating_ranked
#trjitt_verify_axioms tooth_rank_does_not_separate_visits

/-- Each abstract tick requires two concrete instructions. Every state
recurs, and the half-reply ends at the very same machine state. -/
def paired : Diagram Sinter.Towers.Examples.tick Sinter.Towers.Examples.tick Unit 2 where
  Match := Unit
  src := id
  tgt := id
  next := Sinter.Towers.Examples.tick
  width _ := 2
  emitA _ := []
  emitC _ := []
  reply := by rintro ⟨⟩ ⟨⟩ _; exact ⟨rfl,rfl,Nat.le_refl _,rfl⟩
  stop := by intro _ h; contradiction

/-- #tooth A raw one-instruction loop cannot lift between two copies of
the initial cut. Stamping distinguishes the intermediate visit. -/
theorem tooth_unstamped_loop :
    Nonempty (paired.Implementation ()) ∧ ¬ Nonempty (paired.raw ()).SplitInterprets := by
  refine ⟨⟨Diagram.lift (D := paired) (by intro _ _ _; exact Nat.zero_lt_succ _) (by decide) ()⟩, ?_⟩
  rintro ⟨s⟩
  let x := paired.start ()
  have bad : 0 = 1 := congrArg Subtype.val (s.lift x x ⟨1,rfl⟩).property
  contradiction

#trjitt_verify_axioms paired
#trjitt_verify_axioms tooth_unstamped_loop

end Examples

/-! ## Actual emitted instruction windows -/

namespace Native
open Sinter.Ir Sinter.Cert Sinter.Cert.Scalar ZellicX86

/-- Restrict a deterministic machine to a fragment, stopping at its exit. -/
def window (step : S → Option S) : Nat × S → Option (Nat × S)
  | (0, _) => none
  | (k+1, x) => (step x).map fun y => (k, y)

theorem window_run {n : Nat} {x y : S} (f : iter a n x = some y) (left : Nat) :
    iter (window a) n (left+n, x) = some (left, y) := by
  induction n generalizing x with
  | zero => cases f; rfl
  | succ n ih =>
    cases h : a x with
    | none => simp [iter, h] at f
    | some t =>
      simp only [iter, h, Option.bind_some] at f
      simp only [iter, window, h, Option.map_some, Option.bind_some]
      exact ih f

theorem silent_trace (a : S → Option S) (x : S) (n : Nat) :
    trace a (fun _ => ([] : List Unit)) n x = [] := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => cases h : a x <;> simp [trace, h, ih]

/-- One abstract body slot and its bounded machine fragment.
The endpoints themselves are execution states, including the oracle cursor. -/
def fragment {x y : S} {s t : T} {k : Nat}
    (step : a x = some y) (run : iter c k s = some t) (bound : k ≤ 12) :
    Diagram (window a) (window c) Unit 12 where
  Match := Bool
  src b := if b then (1,x) else (0,y)
  tgt b := if b then (k,s) else (0,t)
  next := Examples.slot
  width _ := k
  emitA _ := []
  emitC _ := []
  reply := by
    intro b d h
    cases b with
    | false => contradiction
    | true =>
      cases h
      refine ⟨by simp [window, step], ?_, bound, (silent_trace _ _ _).symm⟩
      simpa using window_run run 0
  stop := by intro b h; cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

def xStep (o : Oracle) (p : State × Nat) := runX64Steps baseProfile o 1 p.1 p.2
def armStep (s : ArmState) := some (stepi s)
def irStep (s : ExecState) : Option ExecState := do
  let .next s' ← stepState aluModule s | none
  some s'

theorem x_iter (o : Oracle) (n : Nat) (s : State) (t : Nat) :
    iter (xStep o) n (s,t) = runX64Steps baseProfile o n s t := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [iter, show n+1 = 1+n from Nat.add_comm _ _, runX64Steps_add]
    unfold xStep
    cases runX64Steps baseProfile o 1 s t with
    | none => rfl
    | some p => exact ih p.1 p.2

theorem arm_iter (n : Nat) (s : ArmState) :
    iter armStep n s = some (runArm64Steps n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [iter, show n+1 = 1+n from Nat.add_comm _ _, runArm64Steps_add]
    exact ih (stepi s)

theorem widths (p q : Boundary) (hp : p ∈ points) (hq : q ∈ points)
    (h : q.slot = p.slot + 1) :
    (0 < q.xSteps-p.xSteps ∧ q.xSteps-p.xSteps ≤ 12) ∧
    (0 < q.aSteps-p.aSteps ∧ q.aSteps-p.aSteps ≤ 12) := by
  have ok : (points.all fun i => points.all fun j =>
      j.slot != i.slot+1 || (i.xSteps < j.xSteps && j.xSteps-i.xSteps ≤ 12 &&
        i.aSteps < j.aSteps && j.aSteps-i.aSteps ≤ 12)) = true := by decide
  have pair := List.all_eq_true.mp (List.all_eq_true.mp ok p hp) q hq
  simp [h] at pair
  omega

/-- On every adjacent pair of the emitted scalar procedure's body
boundaries, produce both skew implementations and preserve the live
register relations at the exit of the *same* replies. -/
theorem body_slot_skew (o : Oracle) (x y : UInt64) (p q : Boundary)
    (hp : p ∈ points) (hq : q ∈ points) (h : q.slot = p.slot + 1) :
    ∃ (st st' : ExecState) (s s' : State) (t u : Nat),
      ssaState x y p.slot = some st ∧ xs o x y p.xSteps = some (s,t) ∧
      SimulatesRegsX64 xPlan st.regs s.cpu p.live ∧
      SimulatesRegsArm64 aPlan st.regs (ars x y p.aSteps) p.live ∧
      read_err (ars x y q.aSteps) = .None ∧
      SimulatesRegsX64 xPlan st'.regs s'.cpu q.live ∧
      SimulatesRegsArm64 aPlan st'.regs (ars x y q.aSteps) q.live ∧
      ∃ (i : irStep st = some st')
        (f : iter (xStep o) (q.xSteps-p.xSteps) (s,t) = some (s',u))
        (g : iter armStep (q.aSteps-p.aSteps) (ars x y p.aSteps) = some (ars x y q.aSteps)),
        Nonempty ((fragment i f (widths p q hp hq h).1.2).Implementation true) ∧
        Nonempty ((fragment i g (widths p q hp hq h).2.2).Implementation true) := by
  obtain ⟨st, st', s, s', t, u, hs, step, hx, startX, startA, xr, ar, ok, sx, sa⟩ :=
    body_slot_simulates o x y p q hp hq h
  have i : irStep st = some st' := by simp [irStep, step]
  have f : iter (xStep o) (q.xSteps-p.xSteps) (s,t) = some (s',u) := by rw [x_iter, xr]
  have g : iter armStep (q.aSteps-p.aSteps) (ars x y p.aSteps) = some (ars x y q.aSteps) := by
    rw [arm_iter, ar]
  have bounds := widths p q hp hq h
  refine ⟨st, st', s, s', t, u, hs, hx, startX, startA, ok, sx, sa, i, f, g,
    ⟨Diagram.lift ?_ (by decide) _⟩,
    ⟨Diagram.lift ?_ (by decide) _⟩⟩
  · exact fun _ => bounds.1.1
  · exact fun _ => bounds.2.1

#trjitt_verify_axioms window_run
#trjitt_verify_axioms silent_trace
#trjitt_verify_axioms fragment
#trjitt_verify_axioms x_iter
#trjitt_verify_axioms arm_iter
#trjitt_verify_axioms widths
#trjitt_verify_axioms body_slot_skew

end Native

end Sinter.Towers.CompCert
