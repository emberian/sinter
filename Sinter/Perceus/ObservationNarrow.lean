-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationPaths
import Sinter.Perceus.ObservationVirtual
import Sinter.Perceus.ObservationSearch

/-!
Expose small boxed producers at callers with finite result questions.
The path solver distinguishes occurrences, including multiple questions
under one outer field. Exposure is coarser: the inliner expands a target
throughout one caller. A whole use in that caller vetoes that target.

Every function may be an external root. Leave the producer and its ABI
available. Commit a batch only after checking the closed residual callers
for eliminated calls and allocations. Those are static observations. The
existing inliner and specializer supply the simulation independently of
the heuristic, worklist and cost estimate.
-/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationNarrow
open ObservationVirtual (Site)

/-- Require a concrete boxed return. A sum may have another arm with
    an immediate value, and different arms can have different shapes. -/
private def returnsBox : Nat → AnfExp → Bool
  | 0, _ => false
  | k+1, e =>
    match e with
    | .letVal x (.ctorBox ..) (.ret (.var y)) _ => x == y
    | .letVal _ _ b _ => returnsBox k b
    | .ifScalar _ a b | .jp _ _ a b => returnsBox k a || returnsBox k b
    | .cases _ arms other =>
      arms.any (fun (.mk _ _ _ b) => returnsBox k b) || other.any (returnsBox k)
    | _ => false

/-- Bound operand occurrences too. A single constructor, call, or
    dispatch table can be much larger than its contribution to Inline.size. -/
private def operands : AnfRhs → Nat
  | .ctorBox _ xs | .directCall _ xs | .mkArray xs | .runtimeCall _ xs
  | .mkPap _ _ xs | .returnFields _ xs | .applyN _ xs | .reuseCtor _ _ xs => 1 + xs.length
  | .papData _ ts _ xs | .dispatch ts _ xs => 1 + ts.length + xs.length
  | _ => 3

mutual
private def volume : AnfExp → Nat
  | .letVal _ r b _ => 1 + operands r + volume b
  | .ifScalar _ a b => 2 + volume a + volume b
  | .jp _ ps a b => 1 + ps.length + volume a + volume b
  | .cases _ arms d => 2 + armVolume arms + (match d with | some b => volume b | none => 0)
  | .jmp _ xs | .tailCall _ xs => 1 + xs.length
  | .ret _ => 2
  | _ => 262145  -- RC-elaborated input is outside this pass.
private def armVolume : List AnfAlt → Nat
  | [] => 0
  | .mk _ _ ps b :: rest => 1 + ps.length + volume b + armVolume rest
end

private def producer (d : AnfFunDecl) : Bool :=
  d.signature.returns.isNone && d.params.length ≤ 32 && returnsBox 40 d.body &&
  Inline.size d.body + d.params.length ≤ 40 + Inline.moves d.body

/-- A PAP or tail edge alone cannot trigger this pass. Stop on the first
    direct result without allocating call lists for every declaration. -/
private def callsBox (boxed : Array Bool) : Nat → AnfExp → Bool
  | 0, _ => false
  | k+1, e =>
    let go := callsBox boxed k
    match e with
    | .letVal _ (.directCall f _) b _ => boxed[f]?.getD false || go b
    | .letVal _ _ b _ => go b
    | .ifScalar _ a b | .jp _ _ a b => go a || go b
    | .cases _ arms other => arms.any (fun (.mk _ _ _ b) => go b) || other.any go
    | _ => false

/-- Reject large tables and tables without a direct result from a boxed
    producer before constructing lexical scopes or propagating demand. -/
private def prepare? (m : AnfModule) : Option (Array Bool) := do
  guard (m.funcs.length ≤ 4096)
  let ds := m.funcs.toArray
  let boxed := ds.map producer
  guard (boxed.contains true)
  let mut cost := 0
  let mut hit := false
  for d in ds do
    cost := cost + 1 + d.params.length + d.signature.slots.length + volume d.body
    guard (cost ≤ 262144)
    unless hit do hit := callsBox boxed 230 d.body
  guard hit
  return boxed

/-- A nested singleton often survives outer-field simplification. Try it
    before exposing unrelated clients in the same body. Keep nested tag
    and multi-field demands as a second tier, then outer observations. -/
private def priority (d : ObservationPaths.Demand) : Nat :=
  if d.whole || d.dead then 0
  else if d.single?.any (·.length > 1) then 3
  else if d.paths.any (·.length > 1) || d.tags.any (!·.isEmpty) then 2
  else 1

/-- A projection may live inside a separate function. Expose its body
    together with the builder when all calls to that reader in this row
    consume the selected results. Count occurrences by graph call ID,
    so passing one result twice does not pay for an unrelated call. -/
private def readers (s : ObservationPaths.Solution) (boxed : Array Bool)
    (ds : Array AnfFunDecl) (i : Nat) (ids : List Nat) : List Nat := Id.run do
  let mut calls := #[]
  for id in ids do
    let some c := s.graph.calls[id]? | continue
    let some x := c.result | continue
    let some b := s.graph.bindings[x]? | continue
    for u in b.uses do
      let .call j _ := u.role | continue
      let some site := s.graph.calls[j]? | continue
      let g := site.callee
      if g == i || boxed[g]?.getD true || calls.contains (j,g) then continue
      calls := calls.push (j,g)
  if calls.isEmpty then return []
  let edges := Inline.edges ds[i]!.body
  let targets := calls.toList.map Prod.snd
  return (targets.eraseDups.filter fun j =>
    edges.count j == targets.count j && ds[j]?.any fun d =>
      d.signature.returns.isNone && Inline.size d.body + d.params.length ≤ 40 &&
      !(Inline.edges d.body).contains j).take 2

def sites (m : AnfModule) : List Site := Id.run do
  let some boxed := prepare? m | return []
  let some s := ObservationPaths.infer? m (List.range boxed.size) | return []
  let ds := m.funcs.toArray
  let mut wants := Array.replicate boxed.size ([] : List (Nat × Nat × Nat))
  let mut blocked := Array.replicate boxed.size ([] : List Nat)
  for h : i in [:s.graph.calls.size] do
    let c := s.graph.calls[i]
    if c.callee == c.caller || !boxed[c.callee]?.getD false then continue
    let rank := priority (s.call i)
    if c.result.isSome && rank > 0 then
      wants := wants.modify c.caller ((rank,c.callee,i) :: ·)
    else
      blocked := blocked.modify c.caller (c.callee :: ·)
  let mut buckets := Array.replicate 4 ([] : List Site)
  for d in m.funcs, i in [:boxed.size] do
    if wants[i]!.isEmpty || d.signature.returns.isSome then continue
    let size := Inline.size d.body
    if size > 230 || wants[i]!.length > 32 then continue
    let ready := wants[i]!.filter (fun (_,j,_) => !blocked[i]!.contains j)
    let best := ready.foldl (fun n (r,_) => max n r) 0
    if best == 0 || buckets[best]!.length ≥ 24 then continue
    -- ObservationVirtual.step selects simplification by declaration name.
    -- A collision could silently include another client in the batch.
    if (m.funcs.countP (·.name == d.name)) != 1 then continue
    let choices := ready.filter (·.1 == best)
    let ts := (choices.map (·.2.1)).eraseDups.take 4
    let ids := choices.filterMap fun (_,j,k) => if ts.contains j then some k else none
    let extra := if best ≥ 2 then readers s boxed ds i ids else []
    buckets := buckets.modify best ((i,size,ts ++ extra) :: ·)
  return (buckets[3]!.reverse ++ buckets[2]!.reverse ++ buckets[1]!.reverse).take 24

/-- The displaced boxed callees must disappear. Allow a caller's
    unrelated allocations but no extra allocation sites, constructors
    or direct edges. Count a producer's own runtime primitives separately
    from the ANF calls being eliminated. -/
def useful (m out : AnfModule) (site : Site) : Bool := Id.run do
  let (i,n,ts) := site
  let some before := m.funcs[i]? | return false
  let some after := out.funcs[i]? | return false
  let edges := Inline.edges before.body
  let builders := ts.filter fun j => m.funcs[j]?.any producer
  let lost := edges.countP builders.contains
  if Inline.size after.body > n + 32 * min 2 lost then return false
  let residual := Inline.edges after.body
  if lost == 0 || residual.any ts.contains || residual.length + lost > edges.length then return false
  let prior := ObservationSearch.measure [before]
  let cost := ObservationSearch.measure [after]
  return cost.alloc ≤ prior.alloc &&
    (Specialize.count ⟨[after],0⟩).box ≤ (Specialize.count ⟨[before],0⟩).box

structure Plan (m : AnfModule) where
  out : AnfModule
  proposed : List Site
  accepted : List Site
  productive : accepted.all (useful m out) = true
  sound : ∀ xs v, (∃ i, evalPureModule i m xs = some v) ↔
    (∃ j, evalPureModule j out xs = some v)

private def skip (m : AnfModule) (proposed : List Site) : Plan m :=
  ⟨m,proposed,[],rfl,fun _ _ => Iff.rfl⟩

/-- Retry at most once after removing disappointing rows. Recompute
    against the original table and recheck the new residual as a unit. -/
private def trial (m : AnfModule) (proposed active : List Site) : Nat → Plan m
  | 0 => skip m proposed
  | k+1 =>
    if active.isEmpty then skip m proposed else
    let b := ObservationVirtual.step m active
    let out := ObservationVirtual.close b.out
    if h : active.all (useful m out) then
      ⟨out,proposed,active,h,fun xs v =>
        (b.sound xs v).trans (ObservationVirtual.close_sound _ xs v)⟩
    else trial m proposed (active.filter (useful m out)) k

def plan (m : AnfModule) : Plan m :=
  let todo := sites m
  trial m todo todo 2

def run (m : AnfModule) := (plan m).out

theorem sound (m : AnfModule) (xs : List PureVal) (v : PureVal) :
    (∃ i, evalPureModule i m xs = some v) ↔
    (∃ j, evalPureModule j (run m) xs = some v) :=
  (plan m).sound xs v

end Sinter.Perceus.ObservationNarrow
