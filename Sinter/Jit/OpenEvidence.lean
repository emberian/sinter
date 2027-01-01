-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Jit.OpenNetwork

/-!
# Positive conversion evidence shared across suspended clients

The alternatives in a frontier are disjunctive. A proof of *one* premise
discharges its root, which can itself be a premise of another client.
Intern the ordered pairs of terms, keep each client's own implication, and
detach all losing subscriptions on wakeup. Each pair can be answered once.
A cycle cannot seed itself.

A table belongs to one immutable network snapshot. External providers give
an actual conversion proof under the same environment. No ordinal, hash,
lookup result, failed check or mere assignment supplies such a proof.
-/
set_option autoImplicit false
namespace Sinter.Jit.OpenNbe.Evidence
open Frontend

structure Question where
  need : KExpr
  expected : KExpr
  deriving DecidableEq, Repr

-- Bounded routing hash only. In particular universes and subterms below
-- the cutoff can collide. Equality always compares both complete terms.
private def route : Nat → KExpr → UInt64
  | 0, _ => 0
  | _+1, .fvar n => mixHash 1 n.indexHash
  | _+1, .const n _ => mixHash 2 n.indexHash
  | _+1, .lit (.natVal n) => mixHash 3 (hash n)
  | _+1, .lit (.strVal s) => mixHash 4 (hash s)
  | d+1, .app f a => mixHash (route d f) (route d a)
  | d+1, .lam _ t b | d+1, .forallE _ t b => mixHash (route d t) (route d b)
  | d+1, .letE _ _ v b => mixHash (route d v) (route d b)
  | d+1, .proj _ i x => mixHash (hash i) (route d x)
  | _+1, .bvar i => mixHash 5 (hash i)
  | _+1, .sort _ => 6

instance : Hashable Question := ⟨fun q => mixHash (route 8 q.need) (route 8 q.expected)⟩

abbrev Question.Holds (q : Question) (env : KEnv) := CicDefEq env q.need q.expected

variable {env : KEnv} {branch : Network env} {src dst : KExpr}

/-- Replay a proof against the particular frontier. This path also works
    independently of the index, including for a kernel-checked replay of
    the selected derivation with no dependency on hash computation. -/
def discharge? (r : Frontier.Report env src dst) (q : Question) (h : q.Holds env) :
    Option (PLift (CicDefEq env src dst)) := do
  for d in r.pending do
    if a : q.need = d.need then
      if b : q.expected = d.expected then
        have p : CicDefEq env d.need d.expected := by rw [← a,← b]; exact h
        return ⟨d.close p⟩
  none

private structure Cell (env : KEnv) where
  goal : Question
  proof? : Option (PLift (goal.Holds env)) := none

private structure Client (env : KEnv) where
  goal : Question
  report : Frontier.Report env goal.need goal.expected

structure Limits where
  maxClients : Nat := 256
  maxCells : Nat := 1024
  maxAlternatives : Nat := 64

structure Table {env : KEnv} (branch : Network env) where
  limits : Limits := {}
  private clients : Array (Client env) := #[]
  private ids : Std.HashMap Question Nat := {}
  private cells : Array (Cell env) := #[]
  private agenda : Wake.Agenda := {}
  private arrivals : Array Nat := #[]
  private cursor : Nat := 0

namespace Table

def size (s : Table branch) := s.clients.size
def questions (s : Table branch) := s.cells.size
def answered (s : Table branch) := s.arrivals.size
def pending (s : Table branch) := s.arrivals.size - s.cursor

def watchers (s : Table branch) (q : Question) : List Nat :=
  match s.ids[q]? with
  | none => []
  | some k => s.agenda.watchers k

def demands (s : Table branch) (id : Nat) : List Question :=
  (s.agenda.keys id).filterMap fun k => s.cells[k]?.map (·.goal)

def answer? (s : Table branch) (q : Question) : Option (PLift (q.Holds env)) := do
  let k ← s.ids[q]?
  let cell ← s.cells[k]?
  if h : cell.goal = q then return h ▸ (← cell.proof?)
  none

theorem sound (s : Table branch) (q : Question) (ok : (s.answer? q).isSome) :
    CicDefEq env q.need q.expected := ((s.answer? q).get ok).down

private def intern? (s : Table branch) (q : Question) : Option (Nat × Table branch) := do
  if let some k := s.ids[q]? then return (k,s)
  let k := s.cells.size
  guard (k < s.limits.maxCells)
  return (k,{s with ids := s.ids.insert q k, cells := s.cells.push {goal := q}})

/-- Accept evidence only for an existing unanswered question. A queue
    entry is added exactly when a cell first receives its proof. -/
def supply? (s : Table branch) (q : Question) (h : q.Holds env) :
    Option (Table branch) := do
  let k ← s.ids[q]?
  let c ← s.cells[k]?
  guard (c.goal == q && c.proof?.isNone)
  return {s with
    cells := s.cells.setIfInBounds k ⟨q,some ⟨h⟩⟩
    arrivals := s.arrivals.push k}

theorem supply_new {s t : Table branch} {q : Question} {h : q.Holds env}
    (ok : s.supply? q h = some t) :
    (s.answer? q).isNone ∧ (t.answer? q).isSome ∧ t.answered = s.answered + 1 := by
  unfold supply? at ok
  cases a : s.ids[q]? with
  | none => simp [a] at ok
  | some k =>
    cases b : s.cells[k]? with
    | none => simp [a,b] at ok
    | some c =>
      rcases c with ⟨q',p⟩
      by_cases e : q' = q
      · subst q'
        cases p with
        | some p => simp [a,b,guard] at ok; contradiction
        | none =>
          have bound := (Array.getElem?_eq_some_iff.mp b).choose
          simp [a,b,guard] at ok
          subst t
          constructor
          · simp [answer?,a,b]
          · simp [answered,answer?,a,bound]
      · simp [a,b,e,guard] at ok; contradiction

/-- One optional provider. Failure does not change any subscriber. -/
def probe? (s : Table branch) (q : Question) (fuel : Nat) : Option (Table branch) := do
  guard (!(s.watchers q).isEmpty && (s.answer? q).isNone)
  let h ← checkDefEq env fuel q.need q.expected
  s.supply? q h.down

private def install? (s : Table branch) (id : Nat) (c : Client env) :
    Option (Table branch) := do
  let (root,s) ← s.intern? c.goal
  let s := {s with agenda := s.agenda.watch id []}
  if (s.answer? c.goal).isSome then return s
  if let some pf := c.report.proof? then return ← s.supply? c.goal pf.down
  guard (c.report.pending.size ≤ s.limits.maxAlternatives)
  -- A late subscriber can win even when no space remains for its
  -- *other* alternatives. Look for answers before allocating new cells.
  for d in c.report.pending do
    if let some h := s.answer? ⟨d.need,d.expected⟩ then
      return ← s.supply? c.goal (d.close h.down)
  let mut s := s
  let mut keys := [root]
  for d in c.report.pending do
    let (k,t) ← s.intern? ⟨d.need,d.expected⟩
    s := t
    keys := k :: keys
  return {s with agenda := s.agenda.watch id keys}

/-- The next client ID equals the old size. A cap refusal leaves the
    old snapshot intact. The root can itself receive independent evidence. -/
def attach? (s : Table branch) (r : Frontier.Report env src dst) : Option (Table branch) := do
  guard (s.size < s.limits.maxClients)
  let c : Client env := ⟨⟨src,dst⟩,r⟩
  install? {s with clients := s.clients.push c} s.size c

/-- Continue the saved frontier under its original cumulative limits.
    A subscriber may stop expanding and still receive an external proof. -/
def resume? (s : Table branch) (id turns : Nat) : Option (Table branch) := do
  let c ← s.clients[id]?
  if (s.answer? c.goal).isSome then return s
  let c := {c with report := c.report.resume turns}
  install? {s with clients := s.clients.setIfInBounds id c} id c

private def deliver (q : Question) (h : q.Holds env) (s : Table branch) (id : Nat) :
    Table branch := Id.run do
  let some c := s.clients[id]? | return s
  if (s.answer? c.goal).isSome then return s
  let some p := discharge? c.report q h | return s
  return (s.supply? c.goal p.down).getD s

/-- One propagation turn visits only clients attached to one new fact.
    Fanout and retained alternatives are bounded by the table limits.
    No frontier evaluation or recursive replay occurs in this loop. -/
private def step? (s : Table branch) : Option (Table branch) := do
  let k ← s.arrivals[s.cursor]?
  let c ← s.cells[k]?
  let h ← c.proof?
  let (jobs,agenda) := s.agenda.wake k
  return jobs.foldl (deliver c.goal h.down) {s with agenda, cursor := s.cursor+1}

def propagate (s : Table branch) : Nat → Table branch
  | 0 => s
  | n+1 => match s.step? with
    | none => s
    | some next => next.propagate n

theorem propagate_add (s : Table branch) (m n : Nat) :
    s.propagate (m+n) = (s.propagate m).propagate n := by
  induction m generalizing s with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    rw [Nat.succ_add]
    cases h : s.step? with
    | none => cases n <;> simp [propagate,h]
    | some next => simpa only [propagate,h] using ih next

/-- Subscribe the residual of a saved job, without replaying its prefix. -/
def subscribe? (s : Table branch) (job : Nat) : Option (Table branch) := do
  let slot ← branch.get? job
  let p ← slot.progress
  guard (slot.job.arguments branch.store == some p.values)
  s.attach? p.report

/-- Lift a shared residual answer to the original family. Both the
    certificate and the table are indexed by the precise snapshot. -/
def certificate? (s : Table branch) (job : Nat) :
    Option (Network.Certificate branch job) :=
  match registered : branch.get? job with
  | none => none
  | some slot => do
    match current : slot.job.arguments branch.store with
    | none => none
    | some vs =>
      let h ← s.answer? ⟨slot.job.program.residual vs,slot.job.target⟩
      return ⟨slot,registered,vs,current,.trans (slot.job.program.correct vs) h.down⟩

end Table
end Sinter.Jit.OpenNbe.Evidence
