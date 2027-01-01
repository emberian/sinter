-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenQuery

/-!
# Bounded search over suspended eliminations

One turn checks one goal or asks about one cut. A FIFO interleaves the
remaining cuts with their children. The conversion proof is attached
to the demand, so a caller can discharge even a partially explored
frontier without replaying its path. All demands in the frontier are
alternatives, never a conjunction.

A failed comparison gives no disequality evidence. A completed search
may therefore be pending or refused. Exhaustion is a separate result.
-/
set_option autoImplicit false
namespace Sinter.Jit.OpenNbe.Frontier
open Frontend
variable {env : KEnv} {source target : KExpr}

inductive Status where
  | solved | pending | refused | exhausted
  deriving Repr, DecidableEq, Inhabited

inductive HeadKind where
  | rigid | blocked | concrete | equal
  deriving Repr, DecidableEq, Inhabited

/-- Goal 0 is the root. Child i+1 is at pending[i]. Repeated goals
    keep their original index, so a diamond remains visible in the trace. -/
inductive Event where
  | visit (goal : Nat) (kind : HeadKind)
  | cut (goal index : Nat) (fresh repeated : List Nat) (clipped : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Per-query ceilings. Fuel bounds evaluation depth per comparison.
    Neither turns nor depth is a bound on bytes in a single expression. -/
structure Limits where
  maxGoals : Nat := 256
  maxTurns : Nat := 4096
  deriving Repr, Inhabited

private inductive Job (env : KEnv) (source target : KExpr) where
  | visit (id : Nat) (d : Demand env source target)
  | saved (t : Task env source)
  | cut (id : Nat) (d : Demand env source target) (t : Task env d.need)
      (index : Nat)

structure Report (env : KEnv) (source target : KExpr) where
  fuel : Nat
  limits : Limits := {}
  proof? : Option (PLift (CicDefEq env source target)) := none
  pending : Array (Demand env source target) := #[]
  trace : Array Event := #[]
  clipped : Nat := 0
  private root? : Option KExpr := none
  private front : List (Job env source target) := []
  private back : List (Job env source target) := []

namespace Report

def remaining (r : Report env source target) : Nat :=
  r.front.length + r.back.length

/-- Constant-time emptiness query for an outer scheduler. Work can
    still be queued after a hard limit stops expansion. -/
def hasWork (r : Report env source target) : Bool :=
  !r.front.isEmpty || !r.back.isEmpty

def status (r : Report env source target) : Status :=
  if r.proof?.isSome then .solved
  else if r.hasWork || r.clipped != 0 then .exhausted
  else if r.pending.isEmpty then .refused else .pending

theorem sound (r : Report env source target) (ok : r.status = .solved) :
    CicDefEq env source target := by
  cases h : r.proof? with
  | some cert => exact cert.down
  | none => simp [status,h] at ok; split at ok <;> simp_all <;> split at ok <;> contradiction

private def push (r : Report env source target) (job : Job env source target) :=
  {r with back := job :: r.back}

private def pop? (r : Report env source target) :
    Option (Job env source target × Report env source target) :=
  match r.front with
  | j::js => some (j,{r with front := js})
  | [] =>
    match r.back.reverse with
    | [] => none
    | j::js => some (j,{r with front := js,back := []})

private def enqueue (r : Report env source target) (id : Nat) (d : Demand env source target)
    (t : Task env d.need) : Report env source target :=
  let kind := match t.head with | .fvar _ => HeadKind.rigid | .blocked _ => .blocked
  let r := {r with trace := r.trace.push (.visit id kind)}
  -- A saved task keys the root by its residual. Its original prefix
  -- may have been much larger and can already have been retired.
  let r := if id == 0 then {r with root? := some d.need} else r
  if t.frames.isEmpty then r else r.push (.cut id d t 0)

private def won (r : Report env source target) (id : Nat) (h : CicDefEq env source target) :=
  {r with proof? := some ⟨h⟩, trace := r.trace.push (.visit id .equal), front := [], back := []}

/-- Ask about a single frame using a cached inspection of the current
    demand. This is the same composition as Demand.expand with the
    inspection shared between cuts. -/
private def expand (r : Report env source target) (id : Nat) (d : Demand env source target)
    (t : Task env d.need) (index : Nat) : Report env source target := Id.run do
  let mut r := r
  let mut fresh := []
  let mut repeated := []
  let mut clipped := 0
  for localGoal in t.ask d.expected 0 r.fuel do
    let next := d.refine localGoal
    if r.root? == some next.need && next.expected == target then
      repeated := 0 :: repeated
      continue
    let i := r.pending.findIdx fun g => g.need == next.need && g.expected == next.expected
    if i < r.pending.size then
      repeated := (i+1) :: repeated
    else if i >= r.limits.maxGoals then
      clipped := clipped+1
    else
      fresh := (i+1) :: fresh
      r := {r with pending := r.pending.push next}
      r := r.push (.visit (i+1) next)
  -- Keep the newly plugged prefix for the next cut. Repeatedly asking
  -- from the original head would rebuild every earlier prefix.
  match ht : t.frames with
  | f::g::rest =>
    let z := f.plug (subject t.head)
    let advanced : Task env d.need := ⟨.blocked z,g::rest,by
      have h := t.sound
      rw [ht] at h
      exact h⟩
    r := r.push (.cut id d advanced (index+1))
  | _ => pure ()
  return {r with
    clipped := r.clipped+clipped,
    trace := r.trace.push (.cut id index fresh.reverse repeated.reverse clipped)}

private def tick (r : Report env source target) : Job env source target → Report env source target
  | .visit id d =>
    let a := eval env r.fuel d.need
    let b := eval env r.fuel d.expected
    let key := reifyNbe a.val
    if h : key = reifyNbe b.val then
      r.won id (d.close (.trans a.sound (.trans (h ▸ CicDefEq.refl) (.symm b.sound))))
    else
      match a.task? with
      | some t => r.enqueue id d t
      | none => {r with trace := r.trace.push (.visit id .concrete)}
  | .saved t =>
    let b := eval env r.fuel target
    let key := t.residual
    if h : key = reifyNbe b.val then
      r.won 0 (.trans t.sound (.trans (h ▸ CicDefEq.refl) (.symm b.sound)))
    else
      let d : Demand env source target := ⟨key,target,fun h => .trans t.sound h⟩
      r.enqueue 0 d ⟨t.head,t.frames,.refl⟩
  | .cut id d t index => r.expand id d t index

private def turn? (r : Report env source target) : Option (Report env source target) := do
  guard (r.trace.size < r.limits.maxTurns && !r.proof?.isSome)
  let (job,rest) ← r.pop?
  return rest.tick job

/-- Add a turn budget to a suspended search. Never resets the cumulative
    ceilings. A hard limit can still leave useful conditional answers. -/
def resume (r : Report env source target) : Nat → Report env source target
  | 0 => r
  | k+1 =>
    match r.turn? with
    | none => r
    | some next => next.resume k

/-- Giving a search time in chunks preserves every retained demand,
    its proof, the trace, and the queue order, including at hard limits. -/
theorem resume_add (r : Report env source target) (a b : Nat) :
    r.resume (a+b) = (r.resume a).resume b := by
  induction a generalizing r with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add]
    cases h : r.turn? with
    | none => cases b <;> simp [resume,h]
    | some next => simpa only [resume,h] using ih next

end Report

def search (env : KEnv) (source target : KExpr) (fuel budget : Nat) (limits : Limits := {}) :
    Report env source target :=
  Report.resume {fuel,limits,front := [.visit 0 ⟨source,target,id⟩]} budget

/-- Start from an existing suspension. Only the target and subgoals
    need evaluation. The original source contributes its proof index. -/
def searchTask (t : Task env source) (target : KExpr) (fuel budget : Nat) (limits : Limits := {}) :
    Report env source target :=
  Report.resume {fuel,limits,front := [.saved t]} budget

end Sinter.Jit.OpenNbe.Frontier
