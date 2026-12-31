-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationPlanner
import Sinter.Perceus.ObservationSearch
import Sinter.Perceus.ObservationCheck
import Sinter.Perceus.ObservationVirtual

/-! Rank candidate bodies for a tail client, then validate the selected body
again against the current table. Discovery, graph flow and cost estimates
are outside the correctness argument. -/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationOptimize
open ObservationPlanner ObservationSearch ObservationRecipe TailModMonoid Uplift

def defaultPolicy : Policy := {Policy.speed with opportunityWeight := 1}

/-- Only the client is replaced. Charge for its new code and credit one
    invocation each of the displaced producer and observer. They still
    occupy space for other clients. This static estimate counts both arms,
    assumes no particular recursion depth and predicts no spill savings. -/
def credit (p : Policy) (ds : Table) (r : Request) : Nat :=
  let cost := measure ((r.key.producer :: r.key.observers).filterMap (ds[·]?))
  p.weights.score {
    alloc := cost.alloc, words := cost.words, calls := cost.calls,
    branches := cost.branches, rc := cost.rc}

def rank (p : Policy) (ds : Table) (r : Request) (rs : List Recipe) : Decision Recipe :=
  let trials := rs.map fun q =>
    let reason := if q.request != r then some "wrong occurrence"
      else if (ObservationCheck.validate? ds q).isNone then some "unverified worker"
      else none
    {item := q, rows := [q.worker], rejected := reason, credit := credit p ds r : Draft Recipe}
  select p ds[r.caller]?.toList trials

def decideAt (p : Policy) (ds : Table) (r : Request) : Decision Recipe :=
  rank p ds r (ObservationCheck.proposals ds r)

def step (p : Policy) (ds : Table) (r : Request) : Table :=
  match (decideAt p ds r).pick with
  | none => ds
  | some q => ObservationCheck.install ds q

theorem step_sound (p : Policy) (ds : Table) (r : Request) (g : Nat) (xs : List PureVal) :
    call ds g xs = call (step p ds r) g xs := by
  unfold step
  split
  · rfl
  · exact commit_sound _ _ g xs

theorem many_sound (p : Policy) (rs : List Request) (ds : Table) (g : Nat) (xs : List PureVal) :
    call ds g xs = call (rs.foldl (step p) ds) g xs := by
  induction rs generalizing ds with
  | nil => rfl
  | cons r rs ih => exact (step_sound p ds r g xs).trans (ih _)

/-- Only the initial request order survives a table change. Reconstruct
    proposals and revalidate the source and target on every iteration. -/
def candidates (a : Index) : List Request :=
  (a.requests.filter fun r => r.scalarTail?.isSome).toList

def run (m : AnfModule) (p : Policy := defaultPolicy) : AnfModule :=
  {m with funcs := (candidates (analyze m)).foldl (step p) m.funcs}

theorem sound (m : AnfModule) (p : Policy) (xs : List PureVal) (v : PureVal) :
    results m xs v ↔ results (run m p) xs v := by
  unfold results run
  change (∃ j, invoke m.funcs j m.entryFunc xs = some v) ↔
    (∃ j, invoke _ j m.entryFunc xs = some v)
  rw [← call_ok,← call_ok,many_sound p (candidates (analyze m)) m.funcs]

/-- A second cut can cross a recursive caller when the other endpoint
    can be exposed independently. Avoid expanding the back edge itself. -/
inductive Side where
  | both | producer | consumer
  deriving Repr, Inhabited, DecidableEq

def Side.targets (s : Side) (caller producer consumer : Nat) : List Nat :=
  (match s with
   | .both => [producer,consumer]
   | .producer => [producer]
   | .consumer => [consumer]).filter (· != caller)

def targets (a : Index) (groups : Array (Array Cut)) (ds : Array AnfFunDecl)
    (side : Side) : List ObservationVirtual.Site := Id.run do
  let mut rows := Array.replicate ds.size ([] : List Nat)
  for h : i in [:groups.size] do
    let some cap := Cut.target? groups[i] | continue
    let some call := a.graph.calls[i]? | continue
    let (producer,consumer,_) := cap.key
    let ts := side.targets call.caller producer consumer
    rows := rows.modify call.caller fun xs => ts ++ xs
  let mut todo := []
  for h : i in [:rows.size] do
    if rows[i].isEmpty then continue
    let some d := ds[i]? | continue
    let size := Inline.size d.body
    if size ≤ 200 then todo := (i,size,rows[i].eraseDups) :: todo
    if todo.length == 128 then break
  return todo.reverse

def exposure (m : AnfModule) : List ObservationVirtual.Site :=
  let a := analyze m
  let ds := m.funcs.toArray
  targets a (a.cuts ds) ds .both

/-- Discovery chooses which bodies to expose. The inliner can expose
    other uses of the same functions. Charge the entire resulting table,
    including any residual calls. Keep the simulation through slot closure. -/
def trial (m : AnfModule) (todo : List ObservationVirtual.Site) : Specialize.Bundle m :=
  let t := ObservationVirtual.step m todo
  ⟨ObservationVirtual.close t.out,[],fun xs v =>
    (t.sound xs v).trans (ObservationVirtual.close_sound t.out xs v)⟩

def options (m : AnfModule) (a : Index) : List (Side × List ObservationVirtual.Site) :=
  let ds := m.funcs.toArray
  let groups := a.cuts ds
  ([.both,.producer,.consumer] : List Side).map fun side => (side,targets a groups ds side)

def unique (plans : List (Side × List ObservationVirtual.Site)) :=
  (plans.filter (fun plan => !plan.2.isEmpty)).eraseDupsBy fun x y => x.2 == y.2

def search (m : AnfModule) (p : Policy) (plans : List (Side × List ObservationVirtual.Site)) :
    Decision (Side × Specialize.Bundle m) × List (Side × Specialize.Bundle m) :=
  let alternatives := unique plans
  let drafts := (alternatives.take p.limit).map fun (side,todo) =>
    let t := trial m todo
    {item := (side,t), rows := t.out.funcs : Draft (Side × Specialize.Bundle m)}
  let d := select p m.funcs drafts
  ({d with truncated := p.limit < alternatives.length},drafts.map (·.item))

def capture (m : AnfModule) (p : Policy := .speed) : Specialize.Bundle m :=
  let (d,_) := search m p (options m (analyze m))
  (d.pick.map Prod.snd).getD ⟨m,[],fun _ _ => Iff.rfl⟩

end Sinter.Perceus.ObservationOptimize
