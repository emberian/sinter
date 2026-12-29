/- SPDX-License-Identifier: AGPL-3.0-only -/
import Trjitt.SkewSpan

/-!
# Returning across a skew bridge

The set-level part of François-René Rideau's *Towers* v2. A journey carries
the two crossing maps of the interface. Its converse exchanges the legs and
the maps together. All the composite proofs use SkewSpan's actual cospan
cells, so they also work when the crossing points never coincide.
-/

set_option autoImplicit false
open Trjitt.SkewSpan

namespace Sinter.Towers

variable {A M C : Comp}

abbrev Journey := Skew

def converse (I : Journey A C) : Journey C A :=
  ⟨I.B, I.down, I.up, I.ObservePt, I.RealizePt, I.observeAt, I.realizeAt⟩

theorem converse_involutive (I : Journey A C) : converse (converse I) = I := rfl

/-- Request, recovery and home effect are three independent tests. -/
def BoundedTrips (I : Journey A C) (P : Test C) (Q : Test A) (S : Test C) : Prop :=
  ∀ (r : I.RealizePt) {z} (f : C.Run (I.down.at_ (I.realizeAt r)) z), P f →
    ∃ (o : I.ObservePt) (g : I.B.Run (I.realizeAt r) (I.observeAt o))
      (k : C.Run z (I.down.at_ (I.observeAt o))),
      S k ∧ I.down.run g = C.seq f k ∧ Q (I.up.run g)

def BoundsTranslations (I : Journey A C) (P : Test C) (Q : Test A) : Prop :=
  ∀ (r : I.RealizePt) (o : I.ObservePt) (g : I.B.Run (I.realizeAt r) (I.observeAt o)),
    P (I.down.run g) → Q (I.up.run g)

def ComposableTests (P S W : Test C) : Prop :=
  ∀ {x y z} (f : C.Run x y) (k : C.Run y z), P f → S k → W (C.seq f k)

theorem boundTrips {I : Journey A C} {P S W : Test C} {Q : Test A}
    (add : ComposableTests P S W) (travel : I.Observes S)
    (bound : BoundsTranslations I W Q) : BoundedTrips I P Q S := by
  intro r z f pf
  obtain ⟨o, g, k, sk, eq⟩ := travel r f
  exact ⟨o, g, k, sk, eq, bound r o g (eq.symm ▸ add f k pf sk)⟩

#trjitt_verify_axioms converse_involutive
#trjitt_verify_axioms boundTrips

def anyRun (X : Comp) : Test X := fun _ => True

/-- In the reverse direction the departure is an observation point.
The same equation accounts for all the work before resumption. -/
theorem realizes_iff_return (I : Skew A C) (S : Test A) :
    I.Realizes S ↔ BoundedTrips (converse I) (anyRun A) (anyRun C) S := by
  constructor
  · intro h o z f _
    obtain ⟨r, g, k, sk, e⟩ := h o f
    exact ⟨r, g, k, sk, e, trivial⟩
  · intro h o z f
    obtain ⟨r, g, k, sk, e, _⟩ := h o f trivial
    exact ⟨r, g, k, sk, e⟩

section Costs
variable {U : Skew A M} {L : Skew M C} {down up Q T W : Test M}

/-- The lower report must fit upstairs together with the initial advance. -/
theorem reportCompose {P S : Test C} {H : Test A}
    (add : ComposableTests down Q T)
    (hi : BoundedTrips U T H up) (lo : BoundedTrips L P Q S) :
    BoundedTrips (U.compose L down up) P H S := by
  rintro ⟨l, u, d, hd⟩ z f pf
  obtain ⟨l', g, k, sk, eq, q⟩ := lo l f pf
  obtain ⟨u', h, e, se, p, a⟩ := hi u (M.seq d (L.up.run g)) (add _ _ hd q)
  obtain ⟨cell⟩ := (Skew.cell_out d e (U.down.run h) (L.up.run g)).mpr p.symm
  exact ⟨⟨l', u', e, se⟩, ⟨h, g, cell⟩, k, sk, eq, a⟩

theorem resumeCompose {P S : Test A} {H : Test C}
    (add : ComposableTests up Q T)
    (hi : BoundedTrips (converse U) P Q S) (lo : BoundedTrips (converse L) T H down) :
    BoundedTrips (converse (U.compose L down up)) P H S := by
  rintro ⟨l, u, d, hd⟩ z f pf
  obtain ⟨u', h, k, sk, eq, q⟩ := hi u f pf
  obtain ⟨l', g, e, se, p, a⟩ := lo l (M.seq d (U.down.run h)) (add _ _ hd q)
  obtain ⟨cell⟩ := (Skew.cell_back d e (U.down.run h) (L.up.run g)).mpr p.symm
  exact ⟨⟨l', u', e, se⟩, ⟨h, g, cell⟩, k, sk, eq, a⟩

/-- Charge both advances even if the original request was empty. -/
theorem translationsCompose {P : Test C} {H : Test A}
    (pre : ComposableTests down Q T) (post : ComposableTests T up W)
    (hi : BoundsTranslations U W H) (lo : BoundsTranslations L P Q) :
    BoundsTranslations (U.compose L down up) P H := by
  rintro ⟨l, u, d, hd⟩ ⟨l', u', e, he⟩ g p
  apply hi u u' g.u
  erw [← (Skew.cell_out d e _ _).mp ⟨g.cell⟩]
  exact post _ _ (pre _ _ hd (lo l l' g.l p)) he

theorem realizationBoundsCompose {P : Test A} {H : Test C}
    (pre : ComposableTests up Q T) (post : ComposableTests T down W)
    (hi : BoundsTranslations (converse U) P Q) (lo : BoundsTranslations (converse L) W H) :
    BoundsTranslations (converse (U.compose L down up)) P H := by
  rintro ⟨l, u, d, hd⟩ ⟨l', u', e, he⟩ g p
  apply lo l l' g.l
  change W (L.up.run g.l)
  rw [← (Skew.cell_back d e _ _).mp ⟨g.cell⟩]
  exact post _ _ (pre _ _ hd (hi u u' g.u p)) he

end Costs

#trjitt_verify_axioms realizes_iff_return
#trjitt_verify_axioms reportCompose
#trjitt_verify_axioms resumeCompose
#trjitt_verify_axioms translationsCompose
#trjitt_verify_axioms realizationBoundsCompose

/-! ## Progress and halting -/

/-- SkewSpan needs only prefix closure. The two additional laws exclude
identities and prevent a later suffix from erasing an accomplishment. -/
structure Progress (X : Comp) extends Skew.Progress X where
  nontrivial : ∀ x, ¬ is (X.stay x)
  after : ∀ {x y z} (f : X.Run x y) (g : X.Run y z), is f → is (X.seq f g)

def Running (P : Progress A) (x : A.State) : Prop :=
  ∃ y, ∃ (f : A.Run x y), P.is f

def Halted (P : Progress A) (x : A.State) : Prop := ¬ Running P x

def RunningSoundness (I : Skew A C) (P : Progress A) (Q : Progress C) : Prop :=
  ∀ x, Running Q (I.down.at_ x) → Running P (I.up.at_ x)

def HaltedSoundness (I : Skew A C) (P : Progress A) (Q : Progress C) : Prop :=
  ∀ o, Halted Q (I.down.at_ (I.observeAt o)) → Halted P (I.up.at_ (I.observeAt o))

def HaltedPreservation (I : Skew A C) (P : Progress A) (Q : Progress C) : Prop :=
  HaltedSoundness (converse I) Q P

def ProgressRealizability (I : Skew A C) (P : Progress A) : Prop :=
  ∀ x, Running P (I.up.at_ x) → ∃ y, ∃ (g : I.B.Run x y), P.is (I.up.run g)

def ProgressPreservation (I : Skew A C) (P : Progress A) (Q : Progress C) : Prop :=
  ∀ {x y} (g : I.B.Run x y), P.is (I.up.run g) → Q.is (I.down.run g)

section Halting
variable {I : Skew A C} {P : Progress A} {Q : Progress C}

theorem runningBefore {x y} (f : A.Run x y) (h : Running P y) : Running P x := by
  obtain ⟨z, g, p⟩ := h
  exact ⟨z, A.seq f g, P.before _ _ p⟩

theorem haltedAfter {x y} (f : A.Run x y) (h : Halted P x) : Halted P y :=
  fun r => h (runningBefore f r)

theorem haltedSound (sound : HaltedSoundness I P Q) {z} (stop : Halted Q z)
    (o : I.ObservePt) (k : C.Run z (I.down.at_ (I.observeAt o))) :
    Halted P (I.up.at_ (I.observeAt o)) :=
  sound o (haltedAfter k stop)

theorem runningSoundness_haltedPreservation (sound : RunningSoundness I P Q) :
    HaltedPreservation I P Q :=
  fun r stop run => stop (sound (I.realizeAt r) run)

theorem progressRealizability_haltedSoundness (preserve : ProgressPreservation I P Q)
    (advance : ProgressRealizability I P) : HaltedSoundness I P Q := by
  intro o stop run
  obtain ⟨y, g, p⟩ := advance (I.observeAt o) run
  exact stop ⟨_, I.down.run g, preserve g p⟩

end Halting

#trjitt_verify_axioms runningBefore
#trjitt_verify_axioms haltedAfter
#trjitt_verify_axioms haltedSound
#trjitt_verify_axioms runningSoundness_haltedPreservation
#trjitt_verify_axioms progressRealizability_haltedSoundness

/-! ## Productive families of finite prefixes -/

abbrev Prefixes (X : Comp) (x : X.State) := ∀ {y}, X.Run x y → Prop

def Productive (Q : Progress C) {x} (T : Prefixes C x) : Prop :=
  ∀ {y} (f : C.Run x y), T f → ∃ z, ∃ (g : C.Run y z), Q.is g ∧ T (C.seq f g)

def PrefixOf {x} (T : Prefixes C x) {y} (g : C.Run x y) : Prop :=
  ∃ z, ∃ (f : C.Run x z) (k : C.Run y z), T f ∧ f = C.seq g k

def Liveness (I : Skew A C) (P : Progress A) (Q : Progress C) : Prop :=
  ∀ (r : I.RealizePt) (T : Prefixes C (I.down.at_ (I.realizeAt r))),
    T (C.stay _) → Productive Q T →
    ∃ y, ∃ (g : I.B.Run (I.realizeAt r) y), PrefixOf (C := C) T (I.down.run g) ∧ P.is (I.up.run g)

def UniformLiveness (I : Skew A C) (F : Nat → Progress A) (G : Nat → Progress C) : Prop :=
  ∀ n, ∃ m, I.BoundedLive (F n).toProgress (G m).toProgress

section Live
variable {U : Skew A M} {L : Skew M C} {down up : Test M}
    {F : Nat → Progress A} {G : Nat → Progress M} {H : Nat → Progress C}
    {P : Progress A} {Q : Progress M} {R : Progress C}

theorem uniformLivenessCompose (hi : UniformLiveness U F G) (lo : UniformLiveness L G H) :
    UniformLiveness (U.compose L down up) F H := by
  intro n
  obtain ⟨m, h⟩ := hi n
  obtain ⟨k, l⟩ := lo m
  exact ⟨k, Skew.compose_boundedLive h l⟩

theorem boundedOverLivenessCompose (hi : U.BoundedLive P.toProgress Q.toProgress)
    (lo : Liveness L Q R) : Liveness (U.compose L down up) P R := by
  rintro ⟨l, u, d, hd⟩ T root more
  obtain ⟨v, g, tf, q⟩ := lo l T root more
  obtain ⟨w, h, t, ht, p⟩ := hi u (M.seq d (L.up.run g)) (Q.before _ _ q)
  obtain ⟨cell⟩ := (Skew.cell_along d t (U.down.run h) (L.up.run g)).mpr ht
  exact ⟨⟨w, v, Skew.companion t⟩, ⟨h, g, cell⟩, tf, p⟩

theorem uniformOverLivenessCompose (hi : UniformLiveness U F G)
    (lo : ∀ m, Liveness L (G m) R) (n : Nat) : Liveness (U.compose L down up) (F n) R := by
  obtain ⟨m, h⟩ := hi n
  exact boundedOverLivenessCompose h (lo m)

end Live

#trjitt_verify_axioms uniformLivenessCompose
#trjitt_verify_axioms boundedOverLivenessCompose
#trjitt_verify_axioms uniformOverLivenessCompose

/-! ## Store the two continuations in identity layers -/

inductive NoSlack (X : Comp) : ∀ {x y}, X.Run x y → Prop
  | stay (x) : NoSlack X (X.stay x)

def identity (X : Comp) : Skew X X where
  B := X
  up := ⟨id, id, fun _ => rfl, fun _ _ => rfl⟩
  down := ⟨id, id, fun _ => rfl, fun _ _ => rfl⟩
  RealizePt := X.State
  ObservePt := X.State
  realizeAt := id
  observeAt := id

theorem identity_observes (X : Comp) : (identity X).Observes (NoSlack X) :=
  fun _ z f => ⟨z, f, X.stay z, .stay _, (X.seq_stay f).symm⟩

theorem identity_realizes (X : Comp) : (identity X).Realizes (NoSlack X) :=
  fun _ z f => ⟨z, f, X.stay z, .stay _, (X.seq_stay f).symm⟩

def stored (I : Skew A C) (P : Test A) (S : Test C) : Skew A C :=
  ((identity A).compose I P (NoSlack A)).compose (identity C) (NoSlack C) S

section Store
variable {I : Skew A C} {P : Test A} {S : Test C}

theorem storeObservation (obs : I.Observes S) : (stored I P S).Observes (NoSlack C) :=
  Skew.compose_observes (Skew.compose_observes (identity_observes A) obs) (identity_observes C)

theorem storeRealization (run : I.Realizes P) : (stored I P S).Realizes (NoSlack A) :=
  Skew.compose_realizes (Skew.compose_realizes (identity_realizes A) run) (identity_realizes C)

/-- Remove the outer identity while retaining the budget on the same continuation. -/
theorem unpack {x y z w} (f : C.Run x y) (e : C.Run y z) (he : NoSlack C e)
    (k : C.Run z w) (sk : S k) (g : C.Run x w)
    (eq : C.seq (C.seq f e) k = g) : ∃ d : C.Run y w, S d ∧ g = C.seq f d := by
  cases he
  rw [C.seq_stay] at eq
  exact ⟨k, sk, eq.symm⟩

theorem recoverObservation (ids : ∀ x, P (A.stay x))
    (obs : (stored I P S).Observes (NoSlack C)) : I.Observes S := by
  intro r z f
  let start : (stored I P S).RealizePt :=
    ⟨I.down.at_ (I.realizeAt r), ⟨r, I.up.at_ (I.realizeAt r), A.stay _, ids _⟩,
      C.stay _, .stay _⟩
  obtain ⟨⟨c, ⟨o, a, d, hd⟩, k, sk⟩, g, e, he, eq⟩ := obs start f
  have h : C.seq (C.seq (C.stay _) g.l) k = I.down.run g.u.l :=
    (Skew.cell_out _ _ _ _).mp ⟨g.cell⟩
  change g.l = C.seq f e at eq
  erw [C.stay_seq, eq] at h
  exact ⟨o, g.u.l, unpack f e he k sk _ h⟩

theorem recoverRealization (ids : ∀ x, S (C.stay x))
    (run : (stored I P S).Realizes (NoSlack A)) : I.Realizes P := by
  intro o z f
  let start : (stored I P S).ObservePt :=
    ⟨I.down.at_ (I.observeAt o), ⟨o, I.up.at_ (I.observeAt o), A.stay _, .stay _⟩,
      C.stay _, ids _⟩
  obtain ⟨⟨c, ⟨r, a, k, pk⟩, d, hd⟩, g, e, he, eq⟩ := run start f
  have h : A.seq (A.seq (A.stay _) g.u.u) k = I.up.run g.u.l :=
    (Skew.cell_back _ _ _ _).mp ⟨g.u.cell⟩
  change g.u.u = A.seq f e at eq
  erw [A.stay_seq, eq] at h
  exact ⟨r, g.u.l, unpack f e he k pk _ h⟩

end Store

#trjitt_verify_axioms identity_observes
#trjitt_verify_axioms identity_realizes
#trjitt_verify_axioms storeObservation
#trjitt_verify_axioms storeRealization
#trjitt_verify_axioms unpack
#trjitt_verify_axioms recoverObservation
#trjitt_verify_axioms recoverRealization

/-- Positive thresholds indexed from zero. Even the first excludes a stay. -/
def ticks {X : Type} (step : X → Option X) (n : Nat) : Progress (runs step) where
  is f := n < f.val
  before _ _ h := Nat.lt_of_lt_of_le h (Nat.le_add_left _ _)
  nontrivial _ := Nat.not_lt_zero _
  after _ _ h := Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

theorem ticks_longEnough {X : Type} (step : X → Option X) (n : Nat) {x}
    (T : Prefixes (runs step) x) (root : T ((runs step).stay _))
    (more : Productive (ticks step 0) T) :
    ∃ y, ∃ (f : (runs step).Run x y), T f ∧ n ≤ f.val := by
  induction n with
  | zero => exact ⟨_, _, root, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨y, f, tf, hf⟩ := ih
    obtain ⟨z, g, hg, tg⟩ := more f tf
    exact ⟨z, _, tg, Nat.add_le_add hf hg⟩

/-- Every threshold can be reached along any productive execution. -/
theorem live_of_ticks {X : Type} {step : X → Option X} {I : Skew A (runs step)}
    {P : Progress A} {n : Nat} (h : I.BoundedLive P.toProgress (ticks step n).toProgress) :
    Liveness I P (ticks step 0) := by
  intro r T root more
  obtain ⟨z, f, tf, hf⟩ := ticks_longEnough step (n + 1) T root more
  obtain ⟨y, g, e, eq, p⟩ := h r f hf
  exact ⟨y, g, ⟨z, f, e, tf, eq⟩, p⟩

#trjitt_verify_axioms ticks
#trjitt_verify_axioms ticks_longEnough
#trjitt_verify_axioms live_of_ticks

namespace Examples

def tick (_ : Unit) := some ()
abbrev clock := runs tick
abbrev idClock := identity clock
def budget (n : Nat) : Test clock := fun f => f.val ≤ n
def one : clock.Run () () := ⟨1, rfl⟩

theorem addBudget (n m : Nat) : ComposableTests (budget n) (budget m) (budget (n+m)) :=
  fun _ _ hf hg => Nat.add_le_add hf hg

theorem clockTrips (n : Nat) : BoundedTrips idClock (budget n) (budget n) (budget 0) :=
  fun _ z f h => ⟨z, f, clock.stay z, Nat.le_refl _, (clock.seq_stay _).symm, h⟩

theorem clockBounds {n m : Nat} (le : n ≤ m) : BoundsTranslations idClock (budget n) (budget m) :=
  fun _ _ _ h => Nat.le_trans h le

/-- A pair of identity layers with a nonempty middle advance in either direction. -/
abbrev skewClock := idClock.compose idClock (budget 1) (budget 1)

theorem skewClock_costs :
    BoundedTrips skewClock (budget 0) (budget 1) (budget 0) ∧
    BoundedTrips (converse skewClock) (budget 0) (budget 1) (budget 0) ∧
    BoundsTranslations skewClock (budget 0) (budget 2) ∧
    BoundsTranslations (converse skewClock) (budget 0) (budget 2) := by
  have trips : BoundedTrips idClock (budget 1) (budget 1) (budget 1) :=
    fun _ z f h => ⟨z, f, clock.stay z, Nat.zero_le _, (clock.seq_stay _).symm, h⟩
  exact ⟨reportCompose (addBudget 1 0) trips (clockTrips 0),
    resumeCompose (addBudget 1 0) (clockTrips 0) trips,
    translationsCompose (addBudget 1 0) (addBudget 1 1) (clockBounds (Nat.le_refl 2)) (clockBounds (Nat.le_refl 0)),
    realizationBoundsCompose (addBudget 1 0) (addBudget 1 1) (clockBounds (Nat.le_refl 0)) (clockBounds (Nat.le_refl 2))⟩

/-- #tooth An empty request still costs one tick for a chosen return.
A universal bound must also pay for the second advance. -/
theorem tooth_missing_advance :
    ¬ BoundedTrips skewClock (budget 0) (budget 0) (budget 0) ∧
    ¬ BoundsTranslations skewClock (budget 0) (budget 1) := by
  let r : skewClock.RealizePt := ⟨(), (), one, Nat.le_refl _⟩
  let o : skewClock.ObservePt := ⟨(), (), one, Nat.le_refl _⟩
  constructor
  · intro back
    obtain ⟨⟨l, u, e, he⟩, g, k, _, _, hp⟩ := back r (clock.stay ()) (Nat.le_refl _)
    have eq := (Skew.cell_out one e _ _).mp ⟨g.cell⟩
    change g.u.val ≤ 0 at hp
    have h : 1 + g.l.val + e.val = g.u.val := congrArg Subtype.val eq
    omega
  · intro all
    obtain ⟨cell⟩ := (Skew.cell_out one one (clock.seq one one) (clock.stay ())).mpr rfl
    have h : 2 ≤ 1 := all r o ⟨clock.seq one one, clock.stay (), cell⟩ (Nat.le_refl _)
    omega

theorem clockLive (n : Nat) :
    idClock.BoundedLive (ticks tick n).toProgress (ticks tick n).toProgress :=
  fun _ z f h => ⟨z, f, clock.stay _, (clock.seq_stay _).symm, h⟩

theorem skewClock_live :
    UniformLiveness skewClock (ticks tick) (ticks tick) ∧
    ∀ n, Liveness skewClock (ticks tick n) (ticks tick 0) := by
  have u : UniformLiveness idClock (ticks tick) (ticks tick) := fun n => ⟨n, clockLive n⟩
  exact ⟨uniformLivenessCompose u u,
    uniformOverLivenessCompose u (fun n => live_of_ticks (clockLive n))⟩

def never (X : Comp) : Progress X where
  is _ := False
  before _ _ h := h.elim
  after _ _ h := h.elim
  nontrivial _ h := h

/-- #tooth Running soundness and concrete halt reflection are distinct. -/
theorem tooth_premature_halt :
    RunningSoundness idClock (ticks tick 0) (never clock) ∧
    ¬ HaltedSoundness idClock (ticks tick 0) (never clock) ∧
    ¬ UniformLiveness idClock (fun _ => never clock) (ticks tick) := by
  have stop (x) : Halted (never clock) x := by rintro ⟨_, _, h⟩; exact h
  refine ⟨fun x r => (stop x r).elim, fun h => h () (stop ()) ⟨(), one, Nat.le_refl _⟩, ?_⟩
  intro h
  obtain ⟨n, live⟩ := h 0
  have run (k : Nat) : iter tick k () = some () := by
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  obtain ⟨_, _, _, _, bad⟩ := live () (z := ()) ⟨n+1, run _⟩ (Nat.le_refl _)
  exact bad

/-- The original interface demands a whole tick as recovery. Both
outer calls can stop immediately, with that tick retained on the bridge. -/
theorem stored_tick :
    (stored idClock (budget 0) (fun k => k.val = 1)).Observes (NoSlack clock) ∧
    (stored idClock (budget 0) (fun k => k.val = 1)).Realizes (NoSlack clock) := by
  constructor
  · apply storeObservation
    rintro _ ⟨⟩ f
    exact ⟨(), clock.seq f one, one, rfl, rfl⟩
  · apply storeRealization
    exact fun _ z f => ⟨z, f, clock.stay z, Nat.le_refl _, (clock.seq_stay _).symm⟩

/-- #tooth With no admissible departure, storage can hide an impossible return. -/
theorem tooth_recovery_needs_departure :
    let reject : Test clock := fun _ => False
    (stored idClock reject reject).Observes (NoSlack clock) ∧ ¬ idClock.Observes reject := by
  intro reject
  constructor
  · rintro ⟨_, ⟨_, _, _, bad⟩, _⟩
    exact False.elim bad
  · intro h
    obtain ⟨_, _, _, bad, _⟩ := h () one
    exact bad

#trjitt_verify_axioms addBudget
#trjitt_verify_axioms clockTrips
#trjitt_verify_axioms clockBounds
#trjitt_verify_axioms skewClock_costs
#trjitt_verify_axioms tooth_missing_advance
#trjitt_verify_axioms clockLive
#trjitt_verify_axioms skewClock_live
#trjitt_verify_axioms tooth_premature_halt
#trjitt_verify_axioms stored_tick
#trjitt_verify_axioms tooth_recovery_needs_departure

end Examples

/-- A thin computation generated by a reflexive transitive relation.
Used both for execution prefixes and for ordered cuts of a simulation. -/
def thin (X : Type) (R : X → X → Prop) (refl : ∀ x, R x x)
    (trans : ∀ {x y z}, R x y → R y z → R x z) : Comp where
  State := X
  Run x y := PLift (R x y)
  stay x := ⟨refl x⟩
  seq f g := ⟨trans f.down g.down⟩
  stay_seq _ := rfl
  seq_stay _ := rfl
  assoc _ _ _ := rfl

end Sinter.Towers
