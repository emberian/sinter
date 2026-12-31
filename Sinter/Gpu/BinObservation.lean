-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Gpu.AtomicBins
import Sinter.Core.ObservationFold

/-!
# Ordered observations of GPU bins

A client can ask for a fold of the ordered hits in one tile. Physical
offsets and the backing payload are outside this observation. These laws
compare the values delivered to arbitrary continuations. An actual GPU
dispatch still needs a memory and synchronization proof.
-/
set_option autoImplicit false
namespace Sinter.Gpu.AtomicBins
open Sinter.Core.Omni Sinter.Core.Observation

variable {n : Nat} {α σ τ : Type} {E : EffectSig}

abbrev Step (n : Nat) (α σ : Type) := σ → Fin n × α → σ

def selectStep (t : Fin n) (step : Step n α σ) : Step n α σ :=
  fun s h => if h.1 = t then step s h else s

/-- Pull a bin consumer through the filter without constructing a bin. -/
def direct (xs : Hits n α) (t : Fin n) (step : Step n α σ) (s : σ) :=
  xs.foldl (selectStep t step) s

theorem bin_fold (xs : Hits n α) (t : Fin n) (step : Step n α σ) (s : σ) :
    (bin xs t).foldl step s = direct xs t step s := by
  unfold bin direct
  induction xs generalizing s with
  | nil => rfl
  | cons h hs ih =>
    by_cases tag : h.1 = t <;> simp [List.filter, selectStep, tag, ih]

theorem read_fold {xs : Hits n α} (fits : xs.length < 2^32)
    {co : List (Fin n)} (p : co.Perm (List.finRange n))
    (t : Fin n) (step : Step n α σ) (s : σ) :
    (readBin xs co t).foldl step s = direct xs t step s := by
  rw [(compact fits p).2.1,bin_fold]

def together (f : Step n α σ) (g : Step n α τ) : Step n α (σ × τ) :=
  fun s h => (f s.1 h,g s.2 h)

/-- Two clients of the same bin, one traversal and one membership test. -/
theorem pair (xs : Hits n α) (t : Fin n) (f : Step n α σ) (g : Step n α τ)
    (s : σ) (r : τ) :
    (direct xs t f s, direct xs t g r) = direct xs t (together f g) (s,r) := by
  unfold direct
  induction xs generalizing s r with
  | nil => rfl
  | cons h hs ih =>
    simp only [List.foldl_cons]
    rw [ih]
    by_cases tag : h.1 = t <;> simp [selectStep, together, tag]

/-- A client that only observes a fold cannot distinguish a packed bin
    from a traversal that skips the other tiles. -/
theorem read_answers {xs : Hits n α} (fits : xs.length < 2^32)
    {co : List (Fin n)} (p : co.Perm (List.finRange n))
    (t : Fin n) (f : Step n α σ) (z : σ) :
    Answers (E := E) (.ret (readBin xs co t)) (fun hits => hits.foldl f z)
      (.ret (direct xs t f z)) :=
  Answers.pure (read_fold fits p t f z)

/-- A parallel implementation exhibits an associative summary.
    Commutativity is unnecessary when adjacent chunks keep their order. -/
structure Reduction (n : Nat) (α σ : Type) where
  zero : σ
  one : Fin n × α → σ
  join : σ → σ → σ
  left : ∀ x, join zero x = x
  right : ∀ x, join x zero = x
  assoc : ∀ a b c, join (join a b) c = join a (join b c)

namespace Reduction
variable (r : Reduction n α σ)

/-- Combine independently chosen summaries. Their chunk boundaries and
    merge order are shared, even when the two joins do not commute. -/
def product (q : Reduction n α τ) : Reduction n α (σ × τ) where
  zero := (r.zero, q.zero)
  one h := (r.one h, q.one h)
  join a b := (r.join a.1 b.1, q.join a.2 b.2)
  left x := Prod.ext (r.left x.1) (q.left x.2)
  right x := Prod.ext (r.right x.1) (q.right x.2)
  assoc x y z := Prod.ext (r.assoc x.1 y.1 z.1) (q.assoc x.2 y.2 z.2)

def step : Step n α σ := fun a h => r.join a (r.one h)

def summarize (xs : Hits n α) (t : Fin n) := direct xs t r.step r.zero

theorem action (xs : Hits n α) (t : Fin n) (s : σ) :
    direct xs t r.step s = r.join s (r.summarize xs t) := by
  unfold summarize direct
  induction xs generalizing s with
  | nil => exact (r.right s).symm
  | cons h hs ih =>
    simp only [List.foldl_cons]
    rw [ih,ih (selectStep t r.step r.zero h)]
    by_cases tag : h.1 = t <;> simp [selectStep, tag, step, r.left, r.assoc]

theorem split (xs ys : Hits n α) (t : Fin n) :
    r.summarize (xs ++ ys) t = r.join (r.summarize xs t) (r.summarize ys t) := by
  change (xs ++ ys).foldl (selectStep t r.step) r.zero = _
  rw [List.foldl_append]
  exact r.action ys t _

/-- The materializing client of a producer of consecutive hit chunks. -/
def concatenate : Fold (Hits n α) (Hits n α) := ⟨id,List.append⟩

/-- A late choice of tile and reduction changes the carrier at every
    internal node. The producer still controls which chunks it emits. -/
def chunkFold (t : Fin n) : Fold (Hits n α) σ :=
  ⟨fun xs => r.summarize xs t,r.join⟩

theorem chunkHom (t : Fin n) :
    Fold.Hom concatenate (r.chunkFold t) (fun xs => r.summarize xs t) :=
  ⟨fun _ => rfl,fun l u => r.split l u t⟩

/-- The two consumers may ask about different tiles. Pair the folds
    over one producer, including all commands selecting its chunks. -/
theorem observeChunks (p : Producer E (Hits n α)) (q : Reduction n α τ)
    (t u : Fin n) :
    Answers (p.run concatenate) (fun xs => (r.summarize xs t,q.summarize xs u))
      (p.run ((r.chunkFold t).both (q.chunkFold u))) :=
  p.fusion ((r.chunkHom t).pair (q.chunkHom u))

/-- Arbitrary parenthesization of contiguous chunks, including empty ones. -/
inductive Schedule (n : Nat) (α : Type)
  | chunk (xs : Hits n α)
  | fork (l r : Schedule n α)

def Schedule.stream : Schedule n α → Hits n α
  | .chunk xs => xs
  | .fork a b => a.stream ++ b.stream

def execute (t : Fin n) : Schedule n α → σ
  | .chunk xs => r.summarize xs t
  | .fork l u => r.join (execute t l) (execute t u)

theorem execute_eq (t : Fin n) (a : Schedule n α) :
    r.execute t a = r.summarize a.stream t := by
  induction a with
  | chunk => rfl
  | fork l u il iu => rw [execute,il,iu,Schedule.stream,r.split]

theorem execute_product (q : Reduction n α τ) (t : Fin n) (s : Schedule n α) :
    (r.product q).execute t s = (r.execute t s, q.execute t s) := by
  rw [execute_eq,execute_eq,execute_eq]
  exact (pair s.stream t r.step q.step r.zero q.zero).symm

/-- A scheduled reduction can implement the packed-bin observation even
    when the allocation order differs from the order of the stream. -/
theorem answers (t : Fin n) (s : Schedule n α) (fits : s.stream.length < 2^32)
    {co : List (Fin n)} (p : co.Perm (List.finRange n)) :
    Answers (E := E) (.ret (readBin s.stream co t))
      (fun hits => hits.foldl r.step r.zero) (.ret (r.execute t s)) := by
  rw [r.execute_eq]
  exact read_answers fits p t r.step r.zero

/-- Inputs for a comparison against the packed implementation. The
    physical reservation order is required only by that implementation. -/
structure Request (n : Nat) (α : Type) where
  schedule : Schedule n α
  order : List (Fin n)
  fits : schedule.stream.length < 2^32
  permitted : order.Perm (List.finRange n)

def Request.read (t : Fin n) (x : Request n α) : OmniTree E (Hits n α) :=
  .ret (readBin x.schedule.stream x.order t)

def plan (t : Fin n) :
    Plan (Request.read (E := E) t) (fun hits => hits.foldl r.step r.zero) where
  Input := Schedule n α
  project := Request.schedule
  run s := .ret (r.execute t s)
  correct x := r.answers t x.schedule x.fits x.permitted

/-- A chunk summary can act on an arbitrary incoming state. In particular,
    the initial value (such as a background color) need not be known when
    partial results are computed. -/
structure Realizes (step : Step n α τ) where
  apply : σ → τ → τ
  empty : ∀ z, apply r.zero z = z
  single : ∀ h z, apply (r.one h) z = step z h
  merge : ∀ a b z, apply (r.join a b) z = apply b (apply a z)

variable {r} {f : Step n α τ}

theorem Realizes.read (a : r.Realizes f) (t : Fin n) (xs : Hits n α) (z : τ) :
    a.apply (r.summarize xs t) z = direct xs t f z := by
  induction xs generalizing z with
  | nil => exact a.empty z
  | cons h hs ih =>
    rw [← List.singleton_append, r.split, a.merge, ih]
    have first : a.apply (r.summarize [h] t) z = selectStep t f z h := by
      by_cases tag : h.1 = t <;>
        simp [summarize, direct, selectStep, tag, step, r.left, a.single, a.empty]
    rw [first]
    rfl

theorem Realizes.schedule (a : r.Realizes f) (t : Fin n) (s : Schedule n α) (z : τ) :
    a.apply (r.execute t s) z = direct s.stream t f z := by
  rw [r.execute_eq,a.read]

/-- The answer is a function of the incoming state. A continuation may
    request that state through effects after the summary is available. -/
theorem Realizes.answers (a : r.Realizes f) (t : Fin n) (s : Schedule n α)
    (fits : s.stream.length < 2^32) {co : List (Fin n)} (p : co.Perm (List.finRange n)) :
    Answers (E := E) (.ret (readBin s.stream co t)) (fun hits z => hits.foldl f z)
      (.ret (a.apply (r.execute t s))) := by
  apply Answers.pure
  funext z
  exact (read_fold fits p t f z).trans (a.schedule t s z).symm

/-- A state supplied by an effectful producer is requested exactly where
    it was requested by the original client. This also covers the case
    where the summary ignores the state because a paint overwrites it. -/
theorem Realizes.resume (a : r.Realizes f) (t : Fin n) (s : Schedule n α)
    (fits : s.stream.length < 2^32) {co : List (Fin n)} (p : co.Perm (List.finRange n))
    (later : OmniTree E τ) :
    Answers (later.bind fun z => .ret ((readBin s.stream co t).foldl f z))
      (fun result => result) (later.bind fun z => .ret (a.apply (r.execute t s) z)) :=
  Answers.bind (a.answers (E := E) t s fits p)
    (u := fun hits => later.bind fun z => .ret (hits.foldl f z))
    (v := fun resume => later.bind fun z => .ret (resume z))
    (fun _ => Answers.id _)

/-- Every pure step admits this construction. The functions can close
    over unbounded data, so the law alone does not imply a useful kernel. -/
def actions (f : Step n α τ) : Reduction n α (τ → τ) where
  zero := id
  one h z := f z h
  join a b := b ∘ a
  left _ := rfl
  right _ := rfl
  assoc _ _ _ := rfl

def actionLaw (f : Step n α τ) : (actions f).Realizes f where
  apply g x := g x
  empty _ := rfl
  single _ _ := rfl
  merge _ _ _ := rfl

end Reduction
end Sinter.Gpu.AtomicBins
