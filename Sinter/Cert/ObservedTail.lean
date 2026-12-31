/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.OpenWorldMany

/-!
# Tail calls after observation points

The observation log is append-only. Prefixing it before a step preserves
the entire computation, including snapshots recorded by a callee and
the caller's authority to make a GC transition at an observation point.
-/

set_option autoImplicit false

namespace Sinter.Ir

def StepOutcome.prependSnaps (xs : List ObserveSnap) : StepOutcome → StepOutcome
  | .next t => .next { t with snaps := xs ++ t.snaps }
  | .returned w vs ys => .returned w vs (xs ++ ys)
  | .trapped code vs ys => .trapped code vs (xs ++ ys)

set_option maxHeartbeats 1200000 in
theorem stepWith_prependSnaps (fetch : SinterFunc → Nat → Option SinterSlot)
    (m : SinterModule) (s : ExecState) (xs : List ObserveSnap) :
    stepWith fetch m { s with snaps := xs ++ s.snaps } =
      (stepWith fetch m s).map (StepOutcome.prependSnaps xs) := by
  simp only [stepWith]
  split
  next hf =>
    split
    · cases fetch m.funcs[s.funcId.toNat] s.pc.toNat with
      | none => rfl
      | some slot =>
        cases slot <;> dsimp only
        case observePt => rw [List.append_assoc]; rfl
        all_goals repeat' first | rfl | (split <;> try simp only [*]) | contradiction
    · rfl
  · rfl

end Sinter.Ir

namespace Sinter.Cert.LogicalRelation
open Sinter.Ir Sinter.Perceus Sinter.Cert.CompositionalLink Sinter.Ir.Slab

theorem tick_prependSnaps (e : Environment) (s : ExecState) (xs : List ObserveSnap) :
    e.tick { s with snaps := xs ++ s.snaps } =
      (e.tick s).map (StepOutcome.prependSnaps xs) := by
  simp only [Environment.tick]
  split
  · exact stepWith_prependSnaps _ _ _ _
  · cases s.frames <;> rfl

variable {e : Environment} {F : Frame} {k : Nat} {s : ExecState}
    {W U : World} {out : Option StepOutcome}

/-- All permissions, heap transitions and steps remain valid with an
earlier history. A return exposes the concatenated log in order. -/
theorem Trace.prependSnaps (h : Trace e F k s W U out) (xs : List ObserveSnap) :
    Trace e F k { s with snaps := xs ++ s.snaps } W U
      (out.map (StepOutcome.prependSnaps xs)) := by
  induction h with
  | timeout vs heap frame => exact .timeout vs heap frame
  | ret vs heap frame tick =>
    refine .ret vs heap frame ?_
    rw [tick_prependSnaps, tick]
    rfl
  | next vs tick allow hand trans _ ih =>
    refine .next vs ?_ ?_ hand trans ih
    · rw [tick_prependSnaps, tick]
      rfl
    · simpa only [Allowed, current, Access, AtomicAccess] using allow

theorem Lift.prependSnaps {R : Rel} {t : Ty} {v : Option PureVal}
    (h : Lift R e t F W k v (some s)) (xs : List ObserveSnap) :
    Lift R e t F W k v (some { s with snaps := xs ++ s.snaps }) := by
  obtain ⟨_, U, out, eq, trace, answer⟩ := h
  cases eq
  refine ⟨_, U, _, rfl, trace.prependSnaps xs, ?_⟩
  cases v <;> cases out with
  | none => exact answer
  | some o => cases o <;> exact answer

/-- Use the callee's ordinary entry contract after any number of observations.
The caller's pending log is carried through the tail transfer. -/
theorem Calls.observedTail {C : Language} {s : BoundarySig} {fuel credit : Nat} {vs F W}
    {st : ExecState} {f : SinterFunc} {off count tok} {actual : List VReg}
    (call : Calls C fuel s)
    (args : Enter (ValRel C (credit + fuel)) s.params vs (actual.map (rdReg st.regs)) F W)
    (code : C.machine.code.funcs[st.funcId.toNat]? = some f)
    (localCode : C.machine.handlers st.funcId = none)
    (block : st.blkId.toNat < f.blocks.size)
    (op : f.getSlot? st.pc.toNat = some (.tailCall s.abi.slot off count tok))
    (read : f.getArgs off count = some actual)
    (frames : st.frames = []) (arenas : st.arenas = W.views) :
    ExpRel C credit s.result F W (fuel+1) (s.source fuel vs) (some st) := by
  have clean := call.tailCall (st := {st with snaps := []}) (actual := actual)
    args code localCode block op read frames arenas rfl
  simpa only [List.append_nil] using clean.prependSnaps st.snaps

end Sinter.Cert.LogicalRelation
