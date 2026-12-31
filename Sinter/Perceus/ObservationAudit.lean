-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationOptimize

/-! Auditing is opt-in. Rebuild each graph at its own stage. A syntactic
opportunity can be unreachable, and a change to the static cost table
does not establish that any changed instruction ran. -/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationAudit
open ObservationPlanner ObservationRecipe ObservationOptimize ObservationSearch

/-- The routes partition bound direct calls, including dead and residual
    results. Count unbound direct calls separately. Counts of captured
    arguments overlap. Deduplicate these by consumer call, not by name. -/
structure Census where
  calls : Nat
  bound : Nat
  unchecked : Nat
  joins : Nat
  demandChecked : Bool
  narrow : Nat
  routes : List (Route × Nat)
  residuals : List (String × Nat)
  captureGroups : Nat
  available : Nat
  adjacent : Nat
  recursive : Nat
  tooLarge : Nat
  deriving Repr

private def role (u : ObservationGraph.Use) : String :=
  match u.role with
  | .call .. => "unresolved call"
  | .jump .. => "jump"
  | .returned => "return"
  | .alias .. => "alias"
  | .proj .. => "projection"
  | .read .. => "packet read"
  | .cases => "cases"
  | .branch => "branch"
  | .capture => "capture"
  | .field .. => "field"
  | .other => "other"

private def residual (r : Request) : String :=
  if !r.uses.isEmpty then "observer plus other uses" else
    match (r.other.map role).eraseDups with
    | [k] => k
    | _ => "mixed"

def census (m : AnfModule) (a : Index) : Census := Id.run do
  let ds := m.funcs.toArray
  let mut counts : List (Route × Nat) := []
  let mut remaining : List (String × Nat) := []
  let mut narrow := 0
  for r in a.requests do
    let route := r.route
    let n := (counts.lookup route).getD 0
    counts := (route,n+1) :: counts.filter (·.1 != route)
    if route == .materialize .residual then
      let k := residual r
      let n := (remaining.lookup k).getD 0
      remaining := (k,n+1) :: remaining.filter (·.1 != k)
    if !(a.demand r).here.whole then narrow := narrow + 1
  let groups := (a.cuts ds).filter (!·.isEmpty)
  let mut recursive := 0
  let mut tooLarge := 0
  for xs in groups do
    let some c := Cut.target? xs | continue
    let some x := xs[0]? | continue
    let i := x.request.caller
    if c.key.1 == i || c.key.2.1 == i then recursive := recursive + 1
    if ds[i]?.any (fun d => Inline.size d.body > 200) then tooLarge := tooLarge + 1
  let bound := (a.graph.calls.filter (·.result.isSome)).size
  return ⟨a.graph.calls.size,bound,bound-a.requests.size,a.graph.joins.size,a.flow.isSome,
    narrow,counts,remaining,groups.size,(groups.filter fun xs => xs.any (·.capture.isSome)).size,
    (groups.filterMap Cut.target?).size,recursive,tooLarge⟩

/-- Exact syntax comparison even at equal cost. Ignore metadata outside
    the expression. New and deleted declarations also count as changes. -/
private partial def same : AnfExp → AnfExp → Bool
  | .ret x,.ret y => x == y
  | .tailCall f a,.tailCall g b | .jmp f a,.jmp g b => f == g && a == b
  | .letVal x r a p,.letVal y s b q => x == y && r == s && p == q && same a b
  | .ifScalar x a b,.ifScalar y c d => x == y && same a c && same b d
  | .jp i ps a b,.jp j qs c d => i == j && ps == qs && same a c && same b d
  | .dup x a,.dup y b | .drop x a,.drop y b | .dropReuse x a,.dropReuse y b =>
    x == y && same a b
  | .reset i x n ps a,.reset j y m qs b => i == j && x == y && n == m && ps == qs && same a b
  | .cases x as d,.cases y bs e =>
    x == y && as.length == bs.length &&
    (as.zip bs).all (fun (.mk i s ps a,.mk j t qs b) =>
      i == j && s == t && ps == qs && same a b) &&
    match d,e with
    | none,none => true
    | some a,some b => same a b
    | _,_ => false
  | _,_ => false

def changed (m n : AnfModule) : List Nat :=
  let a := m.funcs.toArray
  let b := n.funcs.toArray
  (List.range (max a.size b.size)).filter fun i =>
    match a[i]?, b[i]? with
    | some x,some y => !same x.body y.body
    | _,_ => true

structure Outcome where
  label : String
  rows : List Nat
  cost : Cost
  deriving Repr

def compare (m n : AnfModule) (label : String) : Outcome :=
  ⟨label,changed m n,measure n.funcs⟩

structure Audit where
  population : Census
  baseline : Cost
  treeOffers : Nat
  treeValidated : Nat
  estimates : List Report
  exposures : List (Side × Nat)
  trials : List Outcome
  selected : Option Side
  truncated : Bool
  deriving Repr

/-- Compare each pass independently against the same table. Replay
    the exact order of tree edits. Capture uses production ranking and
    retains rejected trial bodies long enough to compare their syntax. -/
def inspect (m : AnfModule) (p : Policy := .speed) (exports : List Nat := []) : Audit := Id.run do
  let a := analyze m exports
  let mut offers := 0
  let mut valid := 0
  let mut ds := m.funcs
  for r in candidates a do
    let d := decideAt defaultPolicy ds r
    offers := offers + d.trace.length
    valid := valid + (d.trace.filter (·.rejected.isNone)).length
    if let some t := d.pick then ds := ObservationCheck.install ds t
  let plans := options m a
  let (ranked,trials) := search m p plans
  let mut rows := [compare m ⟨ds,m.entryFunc⟩ "observe",compare m (ObservationVirtual.run m) "virtualize"]
  for (side,t) in trials do
    let label := match side with
      | .both => "both"
      | .producer => "producer"
      | .consumer => "consumer"
    rows := rows ++ [compare m t.out label]
  return ⟨census m a,measure m.funcs,offers,valid,ranked.trace,
    plans.map (fun (s,t) => (s,t.length)),rows,ranked.pick.map Prod.fst,ranked.truncated⟩

end Sinter.Perceus.ObservationAudit
