-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenPattern
import Sinter.Jit.OpenWake
import Sinter.Jit.OpenFrontier

/-! A persistent worklist for conditional open evaluation. A branch is
a value. Assigning an input visits just its subscribers. A search turn
advances one ready job, which rejoins the queue behind its siblings.
The store only certifies scope. An answer has to connect a concrete
instantiation of the original family to its requested target. -/
set_option autoImplicit false
namespace Sinter.Jit.OpenNbe
open Frontend

variable {env : KEnv}

structure Job (env : KEnv) where
  inputs : List Nat
  source : List KExpr → KExpr
  program : Family env (List KExpr) source
  target : KExpr
  fuel : Nat := 64
  limits : Frontier.Limits := {}

def Job.one {src : KExpr → KExpr} (p : Family env KExpr src) (id : Nat)
    (target : KExpr) : Job env where
  inputs := [id]
  source xs := src (xs.headD default)
  program := ⟨fun xs => p.residual (xs.headD default),fun xs => p.correct (xs.headD default)⟩
  target

/-- Submit the smaller residual as an ordinary conversion job. Its
    pointwise answer is lifted by Network.Certificate.lift? below.
    An empty support needs no declaration or fabricated slot value. -/
def Family.Support.job {I : Type} {src : I → KExpr} {p : Family env I src}
    (a : Family.Support p) (target : KExpr) : Job env where
  inputs := a.keys
  source := a.read
  program := ⟨a.read, fun _ => .refl⟩
  target

def Job.arguments (j : Job env) (s : Holes.Store) : Option (List KExpr) :=
  j.inputs.mapM s.value?

structure Progress (j : Job env) where
  values : List KExpr
  report : Frontier.Report env (j.program.residual values) j.target

structure Slot (env : KEnv) where
  job : Job env
  progress : Option (Progress job) := none

/-- Only a proof of the residual's answer, composed with the original
    family law, can solve the job. -/
theorem Progress.sound {j : Job env} (p : Progress j) (ok : p.report.status = .solved) :
    CicDefEq env (j.source p.values) j.target :=
  .trans (j.program.correct p.values) (p.report.sound ok)

/-- An oriented pattern equation in its own occurrence context. A
    rejected orientation makes no assertion of disequality. -/
structure Equation where
  lhs : Pattern.Occurrence
  rhs : Pattern.Rhs
  context : List KName := []
  depth : Nat := 0

inductive Phase where
  | openGoal | assigned | occurs | rejected
  deriving DecidableEq, Repr

private inductive Work (env : KEnv) where
  | conversion (slot : Slot env)
  | equation (q : Equation) (phase : Phase)

structure Network (env : KEnv) where
  private bindings : Holes.Store := {}
  private agenda : Wake.Agenda := {}
  private jobs : Array (Work env) := #[]
  private front : List Nat := []
  private back : List Nat := []
  turns : Nat := 0

namespace Network

def store (s : Network env) := s.bindings
def size (s : Network env) := s.jobs.size
def get? (s : Network env) (id : Nat) : Option (Slot env) := do
  let .conversion slot ← s.jobs[id]? | none
  return slot

def equation? (s : Network env) (id : Nat) : Option Equation := do
  let .equation q _ ← s.jobs[id]? | none
  return q
def watchers (s : Network env) (key : Nat) := s.agenda.watchers key
def blockedOn (s : Network env) (id : Nat) := s.agenda.keys id
def ready (s : Network env) := s.front ++ s.back.reverse

def declare? (s : Network env) (id : Nat) (allowed : List KName := []) :
    Option (Network env) := do
  return {s with bindings := ← s.bindings.declare id allowed}

private def schedule (s : Network env) (id : Nat) : Network env := Id.run do
  let some slot := s.get? id | return {s with back := id :: s.back}
  let keys := slot.job.inputs.filter fun k => (s.store.value? k).isNone
  if keys.isEmpty then return {s with back := id :: s.back}
  return {s with agenda := s.agenda.watch id keys}

/-- The new job ID is the previous size. Dependencies must name declared
    slots. Repeated occurrences share an assignment but retain argument order. -/
def submit? (s : Network env) (job : Job env) : Option (Network env) := do
  guard (job.inputs.all fun k => (s.store.allowed? k).isSome)
  let out := {s with jobs := s.jobs.push (.conversion {job})}
  return out.schedule s.size

/-- Equations enter the same FIFO as conversion requests. Probing
    and orienting a constraint costs one turn, including a failed attempt. -/
def submitEq (s : Network env) (q : Equation) : Network env :=
  {s with jobs := s.jobs.push (.equation q .openGoal), back := s.size :: s.back}

def set? (s : Network env) (id : Nat) (v : KExpr) : Option (Network env) := do
  let bindings ← s.store.assign id v
  let (affected,agenda) := s.agenda.wake id
  return affected.foldl schedule {s with bindings,agenda}

private def pop? (s : Network env) : Option (Nat × Network env) :=
  match s.front with
  | i::rest => some (i,{s with front := rest})
  | [] => match s.back.reverse with
    | [] => none
    | i::rest => some (i,{s with front := rest,back := []})

private def advance (s : Network env) (id : Nat) (j : Job env)
    (p : Option (Progress j)) : Network env := Id.run do
  let next : Progress j ← match p with
    | some r => pure {r with report := r.report.resume 1}
    | none =>
      let some vs := j.arguments s.store | return s.schedule id
      pure ⟨vs,Frontier.search env (j.program.residual vs) j.target j.fuel 1 j.limits⟩
  let r := next.report
  let more := r.hasWork && r.trace.size < r.limits.maxTurns && r.proof?.isNone
  return {s with
    jobs := s.jobs.setIfInBounds id (.conversion ⟨j,some next⟩)
    back := if more then id :: s.back else s.back
    turns := s.turns + 1}

private def equationStep (s : Network env) (id : Nat) (q : Equation) : Network env :=
  let finish := fun (b : Network env) phase =>
    {b with jobs := b.jobs.setIfInBounds id (.equation q phase), turns := b.turns+1}
  match Pattern.probe s.store q.context q.depth q.lhs q.rhs with
  | .blocked keys => finish {s with agenda := s.agenda.watch id (q.lhs.id :: keys)} .openGoal
  | .occurs => finish s .occurs
  | .rejected => finish s .rejected
  | .solved _ _ z =>
    -- Use the same write path as external assignments. This is what
    -- wakes a consumer of the newly inferred implementation.
    match s.set? q.lhs.id z.body with
    | none => finish s .rejected
    | some next => finish next .assigned

def step? (s : Network env) : Option (Network env) := do
  let (id,rest) ← s.pop?
  match ← rest.jobs[id]? with
  | .conversion slot => return rest.advance id slot.job slot.progress
  | .equation q _ => return rest.equationStep id q

def run (s : Network env) : Nat → Network env
  | 0 => s
  | k+1 => match s.step? with
    | none => s
    | some next => next.run k

/-- A pause is only a scheduling boundary. Splitting the turn budget
    cannot change the result, including when the queue drains early. -/
theorem run_add (s : Network env) (m n : Nat) : s.run (m+n) = (s.run m).run n := by
  induction m generalizing s with
  | zero => simp [run]
  | succ m ih =>
    rw [Nat.succ_add, run, run]
    cases h : s.step? with
    | some next => exact ih next
    | none =>
      cases n with
      | zero => rfl
      | succ n => simp [run,h]

inductive Status where
  | waiting | queued | oriented (phase : Phase) | finished (status : Frontier.Status)
  deriving DecidableEq, Repr

def status? (s : Network env) (id : Nat) : Option Status := do
  if let some (.equation _ phase) := s.jobs[id]? then
    if phase == .openGoal then return if (s.blockedOn id).isEmpty then .queued else .waiting
    return .oriented phase
  let slot ← s.get? id
  match slot.progress with
  | none => return if (s.blockedOn id).isEmpty then .queued else .waiting
  | some p =>
    if p.report.hasWork && p.report.trace.size < p.report.limits.maxTurns then
      return .queued
    return .finished p.report.status

/-- A checked assignment can be replayed against this branch, including
    any solutions used on its right side. It certifies an expression
    equation only. Kernel typing is a separate check. -/
structure Assignment (s : Network env) (id : Nat) where
  equation : Equation
  registered : s.equation? id = some equation
  value : KExpr
  lhs : equation.lhs.read? s.store equation.context equation.depth = some value
  rhs : equation.rhs.read? s.store equation.context equation.depth = some value

def assignment? (s : Network env) (id : Nat) : Option (Assignment s id) := do
  guard (s.status? id == some (.oriented .assigned))
  match h : s.equation? id with
  | none => none
  | some q =>
    match a : q.lhs.read? s.store q.context q.depth with
    | none => none
    | some v =>
      if b : q.rhs.read? s.store q.context q.depth = some v then
        return ⟨q,h,v,a,b⟩
      none

/-- The equality refers to this exact branch, not just the ordinal
    that happened to identify the job on an earlier branch. -/
structure Certificate (s : Network env) (id : Nat) where
  slot : Slot env
  registered : s.get? id = some slot
  values : List KExpr
  current : slot.job.arguments s.store = some values
  proof : CicDefEq env (slot.job.source values) slot.job.target

def certificate? (s : Network env) (id : Nat) : Option (Certificate s id) :=
  match h : s.get? id with
  | none => none
  | some slot => do
    let p ← slot.progress
    if valid : slot.job.arguments s.store = some p.values then
      if ok : p.report.status = .solved then
        return ⟨slot,h,p.values,valid,p.sound ok⟩
    none

section
variable {I : Type} {src : I → KExpr} {p : Family env I src}
    {s : Network env} {id : Nat}

/-- A checked residual certificate plus its applicability conditions.
    Every completion agreeing on the observed slots has the same answer.
    The original network certificate still checks the full declared
    arguments of the submitted job in this exact snapshot. -/
structure Supported (a : Family.Support p) (s : Network env) (id : Nat)
    (target : KExpr) where
  base : Certificate s id
  keys : base.slot.job.inputs = a.keys
  question : base.slot.job.source base.values = a.read base.values
  answer : base.slot.job.target = target

theorem Supported.current {a : Family.Support p} {target : KExpr}
    (c : Supported a s id target) : a.keys.mapM s.store.value? = some c.base.values := by
  rw [← c.keys]
  exact c.base.current

theorem Supported.sound {a : Family.Support p} {target : KExpr}
    (c : Supported a s id target) (i : I) (matchInputs : a.project i = c.base.values) :
    CicDefEq env (src i) target := by
  apply CicDefEq.trans (p.correct i)
  rw [a.enough, matchInputs]
  have proof := c.base.proof
  rw [c.question, c.answer] at proof
  exact proof

/-- A nullary residual can certify all completions at once. In
    particular this does not choose an arbitrary value for a live slot. -/
theorem Supported.uniform {a : Family.Support p} {target : KExpr}
    (c : Supported a s id target) (keys : a.keys = [])
    (independent : ∀ i, a.project i = []) (i : I) : CicDefEq env (src i) target := by
  have eq := c.current
  rw [keys] at eq
  have nil : [] = c.base.values := Option.some.inj eq
  exact c.sound i ((independent i).trans nil)

/-- Works for a locally evaluated or independently shared certificate.
    A coincident ordinal, equal arity, or another target cannot suffice. -/
def Certificate.lift? (c : Certificate s id) (a : Family.Support p) (target : KExpr) :
    Option (Supported a s id target) := do
  if k : c.slot.job.inputs = a.keys then
    if t : c.slot.job.target = target then
      if q : c.slot.job.source c.values = a.read c.values then return ⟨c,k,q,t⟩
  none

def supported? (s : Network env) (id : Nat) (a : Family.Support p) (target : KExpr) :
    Option (Supported a s id target) := do
  let c ← s.certificate? id
  c.lift? a target

end

end Network
end Sinter.Jit.OpenNbe
