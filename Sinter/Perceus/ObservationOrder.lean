-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationSearch
import Sinter.Perceus.Optimize

/-!
Compare transformations in a context. A pass proposes a checked change on
the *current* program. Its availability can change after any other pass.
The trial tree records successes and refusals separately from untried
orders. Intermediate programs remain eligible even if they look expensive.

The continuation can be an arbitrary downstream compilation. Keep the
exact selected artifact and its relation to the chosen ANF. Equivalence
covers the prefix. No soundness of downstream lowering is assumed here.
-/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationOrder
open ObservationSearch Specialize

structure Pass where
  label : String
  apply? : (m : AnfModule) → Option (Bundle m)

structure Node (m : AnfModule) where
  order : List Nat
  plan : Bundle m

def root (m : AnfModule) : Node m := ⟨[],m,[],fun _ _ => Iff.rfl⟩

def Node.extend {m : AnfModule} (p : Node m) (i : Nat) (b : Bundle p.plan.out) : Node m :=
  ⟨p.order ++ [i], b.out, p.plan.keys ++ b.keys, fun xs v =>
    (p.plan.sound xs v).trans (b.sound xs v)⟩

structure Attempt where
  parent : Nat
  pass : Nat
  child : Option Nat
  deriving Repr, DecidableEq

structure Tree (m : AnfModule) where
  nodes : Array (Node m)
  attempts : Array Attempt
  truncated : Bool

/-- Breadth first, at most once per pass per path. The budget counts
    attempts including failures. A refusal on one branch is local. -/
def explore (m : AnfModule) (passes : Array Pass) (budget : Nat) : Tree m := Id.run do
  let mut nodes := #[root m]
  let mut attempts := #[]
  for i in [:budget+1] do
    let some p := nodes[i]? | break
    for h : j in [:passes.size] do
      if p.order.contains j then continue
      if attempts.size == budget then return ⟨nodes,attempts,true⟩
      match passes[j].apply? p.plan.out with
      | none => attempts := attempts.push ⟨i,j,none⟩
      | some b =>
        attempts := attempts.push ⟨i,j,some nodes.size⟩
        nodes := nodes.push (p.extend j b)
  return ⟨nodes,attempts,false⟩

/-- None means no evidence either way. A pass that already ran is
    ineligible and must not look like a lost opportunity. -/
def Tree.available {m : AnfModule} (t : Tree m) (parent pass : Nat) : Option Bool :=
  (t.attempts.find? fun a => a.parent == parent && a.pass == pass).map (·.child.isSome)

inductive Change where
  | enabled | lost | retained | absent
  deriving Repr, DecidableEq

def Tree.change {m : AnfModule} (t : Tree m) (a b pass : Nat) : Option Change := do
  let x ← t.available a pass
  let y ← t.available b pass
  return if x then (if y then .retained else .lost) else (if y then .enabled else .absent)

variable {β : Type} {m : AnfModule}

structure Image (m : AnfModule) (finish : AnfModule → β) where
  node : Node m
  value : β
  exact : value = finish node.plan.out

def image (finish : AnfModule → β) (n : Node m) : Image m finish :=
  ⟨n,finish n.plan.out,rfl⟩

structure Choice (m : AnfModule) (finish : AnfModule → β) where
  winner : Image m finish
  trace : List Report
  baseline : Option Cost

/-- The ranker receives a concrete cost for *each completed continuation*,
    computed at a common boundary. A singleton tree needs no measurement.
    Neither forecasts nor profiles may override prefix equivalence. -/
def choose (t : Tree m) (finish : AnfModule → β) (price : β → Cost)
    (policy : Policy := .speed) : Choice m finish := Id.run do
  let base := image finish (root m)
  if t.nodes.size ≤ 1 || policy.limit == 0 then return ⟨base,[],none⟩
  let mut drafts := #[]
  for i in [1:min t.nodes.size (policy.limit + 1)] do
    let some n := t.nodes[i]? | continue
    let x := image finish n
    drafts := drafts.push ({item := x, rows := [], hint := some (price x.value)} : Draft _)
  let policy := {policy with baselineHint := some (price base.value)}
  let d := select policy [] drafts.toList
  return ⟨d.pick.getD base,d.trace,some d.baseline⟩

/-- Derive a guarantee for the actual retained image from a downstream
    contract under arbitrary ranking and attempt budgets. -/
theorem Choice.transport {finish : AnfModule → β} (c : Choice m finish)
    {R : β → List PureVal → PureVal → Prop}
    (ok : ∀ a xs v, (∃ i, evalPureModule i a xs = some v) → R (finish a) xs v)
    {n xs v} (h : evalPureModule n m xs = some v) : R c.winner.value xs v := by
  rw [c.winner.exact]
  exact ok _ _ _ ((c.winner.node.plan.sound xs v).mp ⟨n,h⟩)

mutual
private def uses : AnfExp → List Nat
  | .letVal _ (.directCall f _) b _ | .letVal _ (.mkPap f ..) b _ => f :: uses b
  | .letVal _ (.papData _ ts ..) b _ | .letVal _ (.dispatch ts ..) b _ =>
    ts.map Prod.fst ++ uses b
  | .letVal _ _ b _ | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => uses b
  | .tailCall f _ => [f]
  | .ifScalar _ a b | .jp _ _ a b => uses a ++ uses b
  | .cases _ arms d => usesArms arms ++ (match d with | some e => uses e | none => [])
  | _ => []
private def usesArms : List AnfAlt → List Nat
  | [] => []
  | .mk _ _ _ b :: bs => uses b ++ usesArms bs
end

/-- A static approximation for the primary entry. Include captured
    functions and possible dispatch targets. Charge work per incoming
    site and double the weight downstream of a reachable cycle. Count
    code just once. This avoids treating repeated calls into a shared
    helper as a single execution. Keep the estimate local to edges,
    without multiplying the number of paths across the graph.
    This is a scheduling preference, never a reachability proof. -/
def footprint (m : AnfModule) : Cost := Id.run do
  let ds := m.funcs.toArray
  let g := ds.map fun d => uses d.body
  let init : Inline.Walk := ⟨Array.replicate g.size false,[]⟩
  let live := Inline.dfs g g.size init m.entryFunc
  let mut incoming := (Array.replicate g.size 0).setIfInBounds m.entryFunc 1
  for i in live.order do
    for j in g[i]! do incoming := incoming.modify j (· + 1)
  let mut hot := init
  for ids in Inline.components g do
    let i :: rest := ids | continue
    if live.seen[i]! && (!rest.isEmpty || g[i]!.contains i) then
      hot := Inline.dfs g g.size hot i
  let mut cost : Cost := {}
  for i in live.order do
    let c := measure [ds[i]!]
    let k := incoming[i]! * (if hot.seen[i]! then 2 else 1)
    cost := cost.combine { c with
      alloc := c.alloc*k, words := c.words*k,
      calls := c.calls*k, branches := c.branches*k, rc := c.rc*k, area := c.area*k }
  return cost

end Sinter.Perceus.ObservationOrder
