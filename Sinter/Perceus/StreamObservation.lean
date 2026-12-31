-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Core.Observation
import Sinter.Perceus.Uplift

/-!
A counted stream exposes the answer of its stages and sink. The consumer
may continue with arbitrary effects after that answer becomes available.

The pure ANF segment has a settled result of type `Option PureVal`.
If no fuel produces a value, the result is `none` and the client cannot start.
The bill in `exec_iff` counts only the continuation's effects.
-/
set_option autoImplicit false
namespace Sinter.Perceus.Uplift.StreamObservation
open Sinter.Core.Observation Sinter.Core.Omni TailModMonoid

variable {E : EffectSig} {X R S : Type} {ds : Table} {f : Nat}

/-- The only observation of the generated list needed by this pipeline.
    This includes collection, which can expose the entire transformed list. -/
def query (ss : Stages) (s : Sink) (z : PureVal) (xs : List UInt64) : Option PureVal :=
  consume s (through ss xs) z

/-- Apply all stages to one element before advancing the source. -/
def element : Stages → UInt64 → Option UInt64
  | [], x => some x
  | (_,stage)::ss, x => (stage.apply x).bind (element ss)

private theorem through_cons (ss : Stages) (x : UInt64) (xs : List UInt64) :
    through ss (x::xs) = (element ss x).toList ++ through ss xs := by
  induction ss generalizing x xs with
  | nil => rfl
  | cons p ss ih =>
    obtain ⟨_,stage⟩ := p
    cases hx : stage.apply x <;> simp [through,element,hx,ih]

/-- Executable scalar loop. Only a collecting sink constructs list cells.
    A rejected item does not inspect the accumulator. -/
def loop (stride : UInt64) (ss : Stages) (s : Sink) : Nat → UInt64 → PureVal → Option PureVal
  | 0, _, z => some z
  | n+1, i, z =>
    let next := loop stride ss s n (i+stride)
    match element ss i with
    | none => next z
    | some x =>
      match s,z with
      | .collect,_ => (next z).map (consV (.scalar x))
      | .fold op,.scalar a => next (.scalar (evalAnfPrim op a x))
      | .length,.scalar a => next (.scalar (a+1))
      | _,_ => none

theorem loop_eq (stride : UInt64) (ss : Stages) (s : Sink) (n : Nat) (i : UInt64) (z : PureVal) :
    loop stride ss s n i z = query ss s z (generate stride n i) := by
  unfold query
  induction n generalizing i z with
  | zero => simp [loop,generate,through_nil,consume]
  | succ n ih =>
    rw [loop,generate,through_cons]
    cases hx : element ss i with
    | none => exact ih _ _
    | some x => cases s <;> cases z <;> simp [consume,ih]

/-- Retain the count and start value instead of a materialized stream. -/
def plan (stride : UInt64) (ss : Stages) (s : Sink) (z : PureVal) :
    Sinter.Core.Observation.Plan (E := E)
      (fun input : UInt64 × UInt64 => .ret (generate stride input.1.toNat input.2))
      (query ss s z) where
  Input := UInt64 × UInt64
  project := id
  run input := .ret (loop stride ss s input.1.toNat input.2 z)
  correct input := Answers.pure (loop_eq stride ss s input.1.toNat input.2 z).symm

/-- The loop used by the plan agrees with the actual emitted recursive
    function, including invalid accumulator types and collecting sinks. -/
theorem loop_call {stride : UInt64} {ss : Stages} {s : Sink}
    (hf : Has ds f [0,1,2] (fused f stride ss s)) (n i : UInt64) (z : PureVal) :
    loop stride ss s n.toNat i z = call ds f [.scalar n,.scalar i,z] := by
  rw [loop_eq, fused_eq hf n.toNat n rfl i z]
  rfl

/-- Interpret the actual materializing ANF pipeline at its entry point. -/
theorem pipeline_answers {src sink : Nat} {stride : UInt64} {ss : Stages} {s : Sink}
    (hs : Has ds src [0,1] (sourceBody src stride))
    (ok : validStages ds ss)
    (hk : Has ds sink [0,1] (sinkBody sink s))
    (hf : Has ds f [0,1,2] (pipeline src sink ss))
    (n i : UInt64) (z : PureVal) :
    Answers (E := E) (.ret (generate stride n.toNat i)) (query ss s z)
      (.ret (call ds f [.scalar n,.scalar i,z])) := by
  apply Answers.pure
  rw [hf.eqn]
  simp [pipeline,let_call,evalPureAtom,evalPureAtoms,PureEnv.bindMany,
    PureEnv.bind,PureEnv.lookup?,source_eq hs n.toNat n rfl i]
  exact (passes_eq hk ss ok _ z 3 (by decide) _ rfl rfl).symm

/-- An accepted ANF change transports the contract of every caller.
    A declined change preserves the same contract. -/
theorem commit_answers {g : Nat} {args : List PureVal} {source : OmniTree E X}
    {ask : X → Option PureVal} (c : Option (Change ds f))
    (h : Answers source ask (.ret (call ds g args))) :
    Answers source ask (.ret (call (commit ds f c) g args)) := by
  rwa [← commit_sound f c g args]

/-- The compiler's recognizer determines the installed code. The original
    pipeline and the generated loop have the same observation boundary. -/
theorem fuse_answers {src sink : Nat} {stride : UInt64} {ss : Stages} {s : Sink}
    (hs : Has ds src [0,1] (sourceBody src stride))
    (ok : validStages ds ss)
    (hk : Has ds sink [0,1] (sinkBody sink s))
    (hf : Has ds f [0,1,2] (pipeline src sink ss))
    (n i : UInt64) (z : PureVal) :
    Answers (E := E) (.ret (generate stride n.toNat i)) (query ss s z)
      (.ret (call (commit ds f (fuse? ds f)) f [.scalar n,.scalar i,z])) :=
  commit_answers _ (pipeline_answers hs ok hk hf n i z)

/-- Realize a pure answer at the ANF execution boundary. Each side runs
    the same effectful continuation from the same state, with the same
    admissible replies, final state and grade. No equal fuel bound is required. -/
theorem exec_iff {args : List PureVal} {x : X} {ask : X → Option PureVal}
    (contract : Answers (E := E) (.ret x) ask (.ret (call ds f args)))
    (h : Handler E S) (k : PureVal → OmniTree E R) (s : S) (r : R) (u : S) (b : Bill) :
    (∃ v, ask x = some v ∧ Exec h (k v) s r u b) ↔
      ∃ fuel v, evalPureModule fuel ⟨ds,f⟩ args = some v ∧ Exec h (k v) s r u b := by
  have eq : ask x = call ds f args :=
    OmniTree.ret.inj (contract _ OmniTree.ret)
  rw [eq]
  constructor
  · rintro ⟨v,hv,hk⟩
    obtain ⟨i,hi⟩ := (call_ok ds f args v).mp hv
    exact ⟨i,v,hi,hk⟩
  · rintro ⟨i,v,hi,hk⟩
    exact ⟨v,(call_ok ds f args v).mpr ⟨i,hi⟩,hk⟩

end Sinter.Perceus.Uplift.StreamObservation
