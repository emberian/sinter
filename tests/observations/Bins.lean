-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Gpu.BinObservation
import Sinter.Elab.Observation

namespace Sinter.Gpu.BinExample
open AtomicBins Sinter.Core.Omni Sinter.Core.Observation
set_option autoImplicit false

abbrev Summary := UInt32 × Option UInt32

def tally : Reduction 2 UInt32 UInt32 where
  zero := 0
  one _ := 1
  join := (· + ·)
  left := UInt32.zero_add
  right := UInt32.add_zero
  assoc := UInt32.add_assoc

-- The last present paint wins. Empty chunks leave the color untouched.
def latest : Reduction 2 UInt32 (Option UInt32) where
  zero := none
  one h := some h.2
  join a b := b.or a
  left := by intro x; cases x <;> rfl
  right _ := rfl
  assoc := by intro x y z; cases z <;> rfl

def ordered := tally.product latest

def draws : Step 2 UInt32 UInt32 := fun a _ => a+1
def paint : Step 2 UInt32 (Option UInt32) := fun _ h => some h.2

attribute [local sinter_observation] bin_fold AtomicBins.pair

def report (xs : Hits 2 UInt32) (t : Fin 2) : Summary :=
  let entries := bin xs t
  (entries.foldl draws 0,entries.foldl paint none)

splice_observations report as fused
example : fused = fun xs t => direct xs t (together draws paint) (0,none) := rfl

-- A verified implementation relation connects the physical interface to
-- the source observation. The compiler rewrite above uses only pure laws.
theorem packed {xs : Hits 2 UInt32} (fits : xs.length < 2^32)
    {co : List (Fin 2)} (p : co.Perm (List.finRange 2)) (t : Fin 2) :
    let entries := readBin xs co t
    (entries.foldl draws 0,entries.foldl paint none) = fused xs t := by
  rw [(compact fits p).2.1 t, ← fused_correct]
  rfl

theorem parallel (s : Reduction.Schedule 2 UInt32) (t : Fin 2) :
    ordered.execute t s = fused s.stream t := by
  rw [ordered, Reduction.execute_product, tally.execute_eq, latest.execute_eq]
  exact AtomicBins.pair s.stream t draws paint 0 none

/-- The generated splice is the intermediate answer between two observations
    of the same tile and the scheduled implementation. -/
theorem scheduled {E : EffectSig} (s : Reduction.Schedule 2 UInt32)
    (fits : s.stream.length < 2^32) {co : List (Fin 2)}
    (p : co.Perm (List.finRange 2)) (t : Fin 2) :
    Answers (E := E) (.ret (readBin s.stream co t))
      (fun hits => (hits.foldl draws 0, hits.foldl paint none)) (.ret (ordered.execute t s)) := by
  apply Answers.pure
  exact (packed fits p t).trans (parallel s t).symm

-- A count-only client can decode the scheduled pair without a second traversal.
example {E : EffectSig} (s : Reduction.Schedule 2 UInt32)
    (fits : s.stream.length < 2^32) {co : List (Fin 2)}
    (p : co.Perm (List.finRange 2)) (t : Fin 2) :
    Answers (E := E) (.ret (readBin s.stream co t)) (fun hits => hits.foldl draws 0)
      (.ret (ordered.execute t s).1) :=
  (scheduled (E := E) s fits p t).decode Prod.fst (fun _ => rfl)

-- A valid flag distinguishes no paint from painting color 0. The
-- initial color is available only at the end of the reduction.
def overwrite : Step 2 UInt32 UInt32 := fun _ h => h.2

def lateBackground : ordered.Realizes overwrite where
  apply s bg := s.2.getD bg
  empty _ := rfl
  single _ _ := rfl
  merge := by
    rintro ⟨a,x⟩ ⟨b,_|y⟩ bg <;> rfl

theorem background (s : Reduction.Schedule 2 UInt32) (t : Fin 2) (bg : UInt32) :
    (ordered.execute t s).2.getD bg = direct s.stream t overwrite bg :=
  lateBackground.schedule t s bg

/-- Even when the last draw fixes the result, the client still performs
    its visible background request. -/
abbrev Background : EffectSig := ⟨Fin 2, fun _ => UInt32⟩

theorem visibleBackground (s : Reduction.Schedule 2 UInt32) (t : Fin 2)
    (fits : s.stream.length < 2^32) {co : List (Fin 2)} (p : co.Perm (List.finRange 2)) :
    Answers (E := Background)
      (.vis t fun bg => .ret ((readBin s.stream co t).foldl overwrite bg))
      (fun color => color)
      (.vis t fun bg => .ret ((ordered.execute t s).2.getD bg)) :=
  lateBackground.resume t s fits p (trigger (E := Background) t)

def xs : Hits 2 UInt32 := [(0,10),(1,80),(0,20)]
def a : List (Fin 2) := [0,1]
def b : List (Fin 2) := [1,0]

theorem order_boundary :
    a.Perm (List.finRange 2) ∧ b.Perm (List.finRange 2) ∧
    readBin xs a 0 = readBin xs b 0 ∧
    (allocation xs a).1 0 ≠ (allocation xs b).1 0 ∧
    fused xs 0 = (2,some 20) ∧ fused xs.reverse 0 = (2,some 10) := by decide +kernel
example : direct ([] : Hits 2 UInt32) 0 overwrite 37 = 37 ∧
    direct [(0,0)] 0 overwrite 37 = 0 := by decide +kernel

theorem regroup (l m r : Reduction.Schedule 2 UInt32) (t : Fin 2) :
    ordered.execute t (.fork (.fork l m) r) =
      ordered.execute t (.fork l (.fork m r)) :=
  ordered.assoc _ _ _

theorem order_matters :
    let l := Reduction.Schedule.chunk ([(0,10)] : Hits 2 UInt32)
    let r := Reduction.Schedule.chunk ([(1,80),(0,20)] : Hits 2 UInt32)
    (ordered.execute 0 (.fork l r)).1 = (ordered.execute 0 (.fork r l)).1 ∧
      (ordered.execute 0 (.fork l r)).2 ≠ (ordered.execute 0 (.fork r l)).2 := by
  decide +kernel

/-- Reserving the two bins in different orders leaves the summary
    available to the same continuation. The scheduled plan drops order. -/
theorem orderFrame {E : EffectSig} {R : Type} (k : Summary → OmniTree E R) :
    k ((readBin xs a 0).foldl ordered.step ordered.zero) =
      k ((readBin xs b 0).foldl ordered.step ordered.zero) :=
  (ordered.plan (E := E) 0).frame
    (i := ⟨.chunk xs, a, by decide +kernel, order_boundary.1⟩)
    (j := ⟨.chunk xs, b, by decide +kernel, order_boundary.2.1⟩) rfl k

/-- Knowing the entire ordered content still cannot recover its physical offset. -/
theorem noOffsetDecoder :
    ¬ ∃ read : Hits 2 UInt32 → UInt32, ∀ co, read (readBin xs co 0) = (allocation xs co).1 0 :=
  cannot_decode (f := fun co => readBin xs co 0) (want := fun co => (allocation xs co).1 0)
    (x := a) (y := b) order_boundary.2.2.1 order_boundary.2.2.2.1

/-- Erasing the background read preserves this particular color, but a
    continuation can still distinguish the missing command. -/
theorem rejectMissingRead :
    ¬ Answers (E := Background) (.vis 0 fun _ => .ret (20 : UInt32))
      (fun color => color) (.ret 20) := by
  intro h
  have impossible := h UInt32 .ret
  simp [OmniTree.bind] at impossible

#print axioms fused_correct
#print axioms parallel
#print axioms packed
#print axioms scheduled
#print axioms visibleBackground

/-- A single request determines the order of the chunks. Reissuing it
    independently for each consumer could return different answers. -/
def adaptive : Producer NondetE (Hits 2 UInt32) :=
  .after (trigger (E := NondetE) 2) fun i =>
    let l := Producer.leaf (E := NondetE) ([(0,10)] : Hits 2 UInt32)
    let r := Producer.leaf (E := NondetE) ([(1,80),(0,20)] : Hits 2 UInt32)
    if i == 0 then .fork l r else .fork r l

def combined := adaptive.run ((tally.chunkFold 1).both (latest.chunkFold 0))

theorem sharedRequest :
    Answers (adaptive.run Reduction.concatenate)
      (fun hits => (tally.summarize hits 1, latest.summarize hits 0)) combined :=
  tally.observeChunks adaptive latest 1 0

theorem bothOrders :
    Exec demonic combined () (1,some 20) () .idle ∧
    Exec demonic combined () (1,some 10) () .idle := by
  constructor
  · exact .vis (h := demonic (S := Unit)) (e := 2) (a := 0) (g := .idle) (b := .idle)
      ⟨by decide,rfl,rfl⟩ (.ret ..)
  · exact .vis (h := demonic (S := Unit)) (e := 2) (a := 1) (g := .idle) (b := .idle)
      ⟨by decide,rfl,rfl⟩ (.ret ..)


/-- The callback sees the count before choosing a background. The
    unrevealed state consists of just the optional winning paint. -/
def later : Deferred (fun hs : Hits 2 UInt32 => hs.foldl draws 0) (fun _ => UInt32)
    (fun hs bg => (hs.foldl paint none).getD bg) (Option UInt32) where
  save hs := hs.foldl paint none
  read _ winner bg := winner.getD bg
  correct _ _ := rfl

abbrev PickColor : EffectSig := ⟨UInt32, fun _ => UInt32⟩

def reportPlan (t : Fin 2) : Plan (Reduction.Request.read (E := PickColor) t) later.pack where
  Input := Reduction.Schedule 2 UInt32
  project := Reduction.Request.schedule
  run s := .ret (ordered.execute t s)
  correct i := scheduled i.schedule i.fits i.permitted t

theorem afterCount (t : Fin 2) (i : Reduction.Request 2 UInt32)
    {R : Type} (k : UInt32 → UInt32 → UInt32 → OmniTree PickColor R) :
    let xs := readBin i.schedule.stream i.order t
    let out := ordered.execute t i.schedule
    Answers (E := PickColor)
      (.vis (xs.foldl draws 0) (fun bg => k (xs.foldl draws 0) bg ((xs.foldl paint none).getD bg))) id
      (.vis out.1 (fun bg => k out.1 bg (out.2.getD bg))) :=
  (later.serve (reportPlan t) (trigger (E := PickColor)) k).correct i

end Sinter.Gpu.BinExample
