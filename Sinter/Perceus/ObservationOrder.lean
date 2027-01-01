-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationSearch
import Sinter.Perceus.Optimize
import Sinter.Frontend.UnitLower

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

/-- A pure result can be reused only after replaying equality of its
    input. Keep the function in the type so a result from a different
    continuation, target, or price policy cannot enter this search. -/
structure Saved {α γ : Type} (f : α → γ) where
  key : α
  value : γ
  exact : value = f key

def Saved.read? {α γ : Type} {f : α → γ} (s : Saved f)
    (same : (a b : α) → Option (PLift (a = b))) (x : α) :
    Option {y : γ // y = f x} := do
  let ⟨h⟩ ← same s.key x
  return ⟨s.value,s.exact.trans (congrArg f h)⟩

private def sameRows : (a b : List AnfFunDecl) → Option (PLift (a = b))
  | [],[] => some ⟨rfl⟩
  | x::xs,y::ys => do
    let ⟨h⟩ ← Frontend.UnitLower.sameDecl x y
    let ⟨k⟩ ← sameRows xs ys
    return ⟨by cases h; cases k; rfl⟩
  | _,_ => none

/-- Convergent prefixes may differ in history but must present the same
    declarations and entry, including layout, fresh names and origins. -/
def sameInput (a b : AnfModule) : Option (PLift (a = b)) := do
  if h : a.entryFunc = b.entryFunc then
    let ⟨k⟩ ← sameRows a.funcs b.funcs
    return ⟨by cases a; cases b; simp_all⟩
  none

/-- A shared evaluator can carry summaries across alternatives, but
    every score must remain the one determined by this output alone. -/
structure Pricing (β σ : Type) (price : β → Cost) where
  initial : σ
  step : σ → (b : β) → {c : Cost // c = price b} × σ

/-- Preserve all candidate orders and their reports. Only share the
    completed value and its cost, within the current search. -/
def chooseUsing {σ : Type} (t : Tree m) (finish : AnfModule → β)
    (price : β → Cost) (pricing : Pricing β σ price)
    (policy : Policy := .speed) : Choice m finish := Id.run do
  let base := image finish (root m)
  if t.nodes.size ≤ 1 || policy.limit == 0 then return ⟨base,[],none⟩
  let evaluate := fun a => let y := finish a; (y,price y)
  let (cost,initial) := pricing.step pricing.initial base.value
  let mut session := initial
  let mut cache : List (Saved evaluate) :=
    [⟨m,(base.value,cost.val),congrArg (Prod.mk base.value) cost.property⟩]
  let mut drafts := #[]
  for i in [1:min t.nodes.size (policy.limit+1)] do
    let some n := t.nodes[i]? | continue
    let key := n.plan.out
    let z : {p // p = evaluate key} ← match cache.findSome? (fun s => s.read? sameInput key) with
      | some v => pure v
      | none => do
        let y := finish key
        let (c,next) := pricing.step session y
        session := next
        let h : (y,c.val) = evaluate key := congrArg (Prod.mk y) c.property
        cache := ⟨key,(y,c.val),h⟩ :: cache
        pure ⟨(y,c.val),h⟩
    let x : Image m finish := ⟨n,z.val.1,congrArg Prod.fst z.property⟩
    drafts := drafts.push ({item := x, rows := [], hint := some z.val.2} : Draft _)
  let d := select {policy with baselineHint := some cost.val} [] drafts.toList
  return ⟨d.pick.getD base,d.trace,some d.baseline⟩

def choose (t : Tree m) (finish : AnfModule → β) (price : β → Cost)
    (policy : Policy := .speed) : Choice m finish :=
  chooseUsing t finish price ⟨(),fun _ b => (⟨price b,rfl⟩,())⟩ policy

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

private def localCost (d : AnfFunDecl) : Thunk Cost := Thunk.mk fun _ => measure [d]
abbrev Prices := Array (Saved localCost)

private def freshRow (d : AnfFunDecl) : Saved localCost := ⟨d,localCost d,rfl⟩

private def shareRow (prior : Prices) (i : Nat) (d : AnfFunDecl) : Saved localCost :=
  match prior[i]?.bind (fun s => s.read? Frontend.UnitLower.sameDecl d) with
  | none => freshRow d
  | some found => ⟨d,found.val,found.property⟩

private theorem shareRow_eq (prior : Prices) : shareRow prior = fun _ => freshRow := by
  funext i d
  unfold shareRow
  split
  · rfl
  next v _ =>
    obtain ⟨v,rfl⟩ := v
    rfl

/-- Cache row-local measurements only. Each complete graph still
    determines reachability, multiplicity and loop weights afresh. -/
def costs (a : AnfModule) : Prices := a.funcs.toArray.map freshRow

def shareCosts (prior : Prices) (a : AnfModule) : Prices :=
  a.funcs.toArray.mapIdx (shareRow prior)

theorem shareCosts_eq (prior : Prices) (a : AnfModule) : shareCosts prior a = costs a := by
  simp [costs,shareCosts,shareRow_eq]
  apply List.ext_getElem <;> simp

/-- A static approximation for the primary entry. Include captured
    functions and possible dispatch targets. Charge work per incoming
    site and double the weight downstream of a reachable cycle. Count
    code just once. This avoids treating repeated calls into a shared
    helper as a single execution. Keep the estimate local to edges,
    without multiplying the number of paths across the graph.
    This is a scheduling preference, never a reachability proof. -/
private def footprintUsing (rows : Prices) (entry : Nat) : Cost := Id.run do
  let g := rows.map fun r => uses r.key.body
  let init : Inline.Walk := ⟨Array.replicate g.size false,[]⟩
  let live := Inline.dfs g g.size init entry
  let mut incoming := (Array.replicate g.size 0).setIfInBounds entry 1
  for i in live.order do
    for j in g[i]! do incoming := incoming.modify j (· + 1)
  let mut hot := init
  for ids in Inline.components g do
    let i :: rest := ids | continue
    if live.seen[i]! && (!rest.isEmpty || g[i]!.contains i) then
      hot := Inline.dfs g g.size hot i
  let mut cost : Cost := {}
  for i in live.order do
    let some r := rows[i]? | continue
    let c := r.value.get
    let k := incoming[i]! * (if hot.seen[i]! then 2 else 1)
    cost := cost.combine { c with
      alloc := c.alloc*k, words := c.words*k,
      calls := c.calls*k, branches := c.branches*k, rc := c.rc*k, area := c.area*k }
  return cost

def footprint (m : AnfModule) := footprintUsing (costs m) m.entryFunc

def priceWith (prior : Prices) (m : AnfModule) :=
  footprintUsing (shareCosts prior m) m.entryFunc

theorem priceWith_eq (prior : Prices) : priceWith prior = footprint := by
  funext m
  simp [priceWith,footprint,shareCosts_eq]

/-- Changes to worker counts move entire suffixes of declarations.
    Prefer the newest same-length table as a lookup hint. Every hit
    still requires exact declaration equality. -/
def sharedPricing : Pricing AnfModule (List Prices) footprint where
  initial := []
  step history m :=
    let n := m.funcs.length
    let prior := (history.find? (·.size == n)) <|> history.head?
    let rows := match prior with
      | some b => shareCosts b m
      | none => costs m
    (⟨footprintUsing rows m.entryFunc,by
      unfold rows
      cases prior <;> simp [footprint,shareCosts_eq]⟩,rows::history)

def chooseAnf (t : Tree m) (finish : AnfModule → AnfModule)
    (policy : Policy := .speed) : Choice m finish :=
  chooseUsing t finish footprint sharedPricing policy

end Sinter.Perceus.ObservationOrder
