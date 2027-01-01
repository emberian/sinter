-- SPDX-License-Identifier: AGPL-3.0-only
import Work
import Sinter.Elab.ObservationIterator

/-!
# The upstream Sigma iterator

Import the unmodified up_sigma module staged as Work. Its partial
consumer f is opaque. The closed fold replacement only applies to the
standard client. For the original, localLink records the exact remaining
proof obligations without declaring an axiom or a compiler rule.
-/
set_option autoImplicit false
namespace IteratorSigma
open Std Std.Iterators Std.Iterators.Types Sinter.Core.Observation.Iterator
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

theorem sigmaStep {β γ : Type} {α : γ → Type}
    [∀ i, Iterator (α i) Id β] {param : γ} (it : Iter (α := α param) β) :
    (it.sigma (α := α) (param := param)).step.val =
      match it.step.val with
      | .yield it' x => .yield (it'.sigma (α := α) (param := param)) x
      | .skip it' => .skip (it'.sigma (α := α) (param := param))
      | .done => .done := by
  have fusion (u : it.toIterM.Step) :
      IterStep.mapIterator IterM.toIter
        (SigmaIterator.Monadic.modifyStep (it.sigma (α := α) (param := param)).toIterM u) =
        match u.toPure.val with
        | .yield it' x => .yield (it'.sigma (α := α) (param := param)) x
        | .skip it' => .skip (it'.sigma (α := α) (param := param))
        | .done => .done := by
    cases u using PlausibleIterStep.casesOn <;> rfl
  rw [Iter.step_eq (step := _) (it := it.sigma (α := α) (param := param))]
  simp only [Iter.sigma, Iter.toIterM, IterM.step, Id.run, Functor.map, Shrink.inflate_deflate, IterM.Step.toPure]
  exact fusion it.toIterM.step.run.inflate

theorem sigmaList {β γ : Type} {α : γ → Type}
    [∀ i, Iterator (α i) Id β] [∀ i, Finite (α i) Id] {param : γ} (it : Iter (α := α param) β) :
    (it.sigma (α := α) (param := param)).toList = it.toList := by
  induction it using Iter.inductSteps with | step it iy iskip =>
  rw [Iter.toList_eq_match_step, sigmaStep, Iter.toList_eq_match_step (it := it)]
  cases it.step using PlausibleIterStep.casesOn
  · rename_i _ h
    exact congrArg (_ :: ·) (iy h)
  · rename_i h
    exact iskip h
  · rfl

theorem globalLink
    (h : ∀ {α} [Iterator α Id Nat], Consumes (α := α) f (fun a b => a+b)) (n : Nat) :
    bench n = n*(n-1)/2 := by
  unfold bench g Id.run
  rw [collect h, sigmaList, Iter.toList_filter, rangeList]
  change ((List.range n).filter (fun _ => true)).foldl (fun a b => a+b) 0 = _
  rw [Sinter.Core.Observation.Iterator.all, sumRange, Nat.zero_add]
#print axioms sumRange
#print axioms globalLink

def cursor (n i : Nat) := ((i...n).iter.filter (fun _ => True)).sigma (α := fun _ => _) (param := 0)
def running (i : Nat) : Nat := (List.range i).foldl (fun x y => x+y) 0

theorem first (n : Nat) : bench n = f (cursor n 0) (running 0) := rfl

theorem exactStep (n i : Nat) :
    (cursor n i).step.val = if i<n then .yield (cursor n (i+1)) i else .done := by
  unfold cursor
  rw [sigmaStep, Iter.val_step_filter, Rxo.Iterator.step_eq_step]
  simp only [Rxo.Iterator.step,Rco.iter]
  by_cases h : i < n
  · simp only [h, ↓reduceIte]; rfl
  · simp only [h, ↓reduceIte]

/-- One equation on the unique reachable state at position i. -/
def stepAt (n i : Nat) :=
  f (cursor n i) (running i) =
    match (cursor n i).step.val with
    | .yield next x => f next (running i + x)
    | .skip next => f next (running i)
    | .done => running i

/-- n yield equations and one done equation suffice. There is no skip
    state to account for and no premise about unrelated accumulators. -/
theorem localLink (n : Nat) (h : ∀ i, i ≤ n → stepAt n i) :
    bench n = n*(n-1)/2 := by
  suffices aux : ∀ i, i ≤ n → bench n = f (cursor n i) (running i) by
    rw [aux n (Nat.le_refl _)]
    have e := h n (Nat.le_refl _)
    unfold stepAt at e
    rw [exactStep, ite_eq_right (Nat.lt_irrefl n)] at e
    rw [e]
    change running n = _
    rw [running, sumRange, Nat.zero_add]
  intro i
  induction i with
  | zero => exact fun _ => first n
  | succ i ih =>
    intro hi
    have lt : i < n := hi
    have e := h i (Nat.le_of_lt lt)
    unfold stepAt at e
    rw [exactStep,ite_eq_left lt] at e
    have inc : running (i+1) = running i + i := by
      rw [running,List.range_succ,List.foldl_append]
      rfl
    rw [ih (Nat.le_of_lt lt),e,inc]

#print axioms localLink


/-- Same iterator, replacing only the opaque terminal consumer with
    the standard fold, whose step behavior is available to Lean. -/
def standardBench (n : Nat) :=
  (((*...n).iter.filter (fun _ => True)).sigma (α := fun _ => _) (param := 0)).fold
    (fun acc x => acc+x) 0

specialize_iterator standardBench as accelerated using [sigmaList]
#print accelerated
example (n : Nat) : accelerated n = n*(n-1)/2 := rfl
theorem original_if (n : Nat) (h : ∀ i, i ≤ n → stepAt n i) :
    bench n = accelerated n := localLink n h

#print axioms accelerated
#print axioms accelerated_link
#print axioms original_if
end IteratorSigma
