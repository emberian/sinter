-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationRecipe
import Sinter.Perceus.Prune
import Sinter.Core.ModularSpec

/-!
# Separate compilation of observation facts

The ordinal in a saved request only has meaning in its defining table. Route
by unique origin, check the relocated dependency cone, and bind occurrences
again in the receiving graph. No digest, including a specialization digest,
is evidence for an equation.

There are two different dependencies. An unconditional statement about a
provider needs no caller information. A statement local to a particular use
also needs its caller and possibly exclusive access to the entry. A new
export, capture or additional call can invalidate the latter alone.
-/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationLink
open CallArity ObservationRecipe ObservationGraph

private abbrev Routes := Std.HashMap WorkerOrigin (Option Nat)

-- Keep ambiguity as a negative entry, even if the same origin occurs again.
private def routes (ds : Table) : Routes := Id.run do
  let mut index : Routes := {}
  for (d,i) in ds.zipIdx do
    if let some o := d.origin then
      index := index.insert o (if index.contains o then none else some i)
  return index

private def sameTable : Core.ModularSpec.Match Table
  | [], [] => some ⟨rfl⟩
  | d :: ds, e :: es => do
    let ⟨h⟩ ← Frontend.UnitLower.sameDecl d e
    let ⟨t⟩ ← sameTable ds es
    return ⟨by cases h; cases t; rfl⟩
  | _, _ => none

/-- A compact position denotes a single old/new declaration pair. PAP
    numbers are data in pure ANF, so Prune.check requires them pinned.
    A boxed entry in a return ABI is also a reference outside the body.
    Until adapters can be relocated, require it pinned in the cone too. -/
private def closed (p : Prune.Plan) (ds : Table) : Bool :=
  let a := ds.toArray
  p.ids.all fun i => a[i]?.any fun d =>
    match d.signature.returns.bind (·.boxedEntry) with
    | none => true
    | some f => p.has f && p.slot f == f

private def align (a b : Table) (p : Prune.Plan) : Option Prune.Plan := do
  let src := routes a
  let dst := routes b
  let decls := a.toArray
  let mut ids := #[]
  let mut slots := Array.replicate b.length p.ids.size
  for i in p.ids do
    let o ← (← decls[i]?).origin
    guard (src[o]? == some (some i))
    let j ← (← dst[o]?)
    guard (j < slots.size)
    slots := slots.set! j ids.size
    ids := ids.push j
  return ⟨ids,slots⟩

def originAt (m : AnfModule) (i : Nat) := m.funcs[i]?.bind AnfFunDecl.origin

def interfaceAt (m : AnfModule) (i : Nat) :=
  m.funcs[i]?.map fun d => (d.params,d.signature)

/-- A witness for any argument vector, including ones not seen at the
    specialization site. No native, RC or effect equivalence is inferred. -/
structure Transfer (a b : AnfModule) (i : Nat) where
  dst : Nat
  origin : WorkerOrigin
  sourceOrigin : originAt a i = some origin
  targetOrigin : originAt b dst = some origin
  signature : interfaceAt a i = interfaceAt b dst
  exactCall : C a.funcs i = C b.funcs dst

/-- Share one ordinal map and one comparison across all requested
    roots, including mutually recursive workers. The DFS is untrusted. -/
structure Alignment (a b : AnfModule) where
  left : Prune.Plan
  right : Prune.Plan
  before : Prune.check left a.funcs = true
  after : Prune.check right b.funcs = true
  matching : Prune.table left a.funcs = Prune.table right b.funcs

def compare? (a b : AnfModule) (roots : List Nat) : Option (Alignment a b) := do
  let p := Prune.propose a.funcs roots
  let q ← align a.funcs b.funcs p
  if h : Prune.check p a.funcs = true ∧ Prune.check q b.funcs = true then
    guard (closed p a.funcs && closed q b.funcs)
    let ⟨eq⟩ ← sameTable (Prune.table p a.funcs) (Prune.table q b.funcs)
    return ⟨p,q,h.1,h.2,eq⟩
  else none

/-- Two checked projections meet at the same compact table and root slot. -/
def Alignment.transfer? {a b : AnfModule} (t : Alignment a b) (i : Nat) :
    Option (Transfer a b i) := do
  let j ← t.right.ids[t.left.slot i]?
  let o ← originAt a i
  if h : originAt a i = some o ∧ originAt b j = some o ∧
      interfaceAt a i = interfaceAt b j ∧ t.left.has i = true ∧
      t.right.has j = true ∧ t.left.slot i = t.right.slot j then
    return ⟨j,o,h.1,h.2.1,h.2.2.1,by
      obtain ⟨_,_,_,ha,hb,slot⟩ := h
      funext args k
      rw [Prune.sound t.before k i args ha, Prune.sound t.after k j args hb,
          t.matching, slot]⟩
  else none

/-- Independently reusable provider fact. -/
def transfer? (a b : AnfModule) (i : Nat) : Option (Transfer a b i) := do
  (← compare? a b [i]).transfer? i

/-- Transport a *relation* between two implementations, e.g. boxed answer
    followed by a projection versus a private worker. The original law is
    needed once. Neither outcome nor termination in the new table is assumed. -/
theorem Transfer.transport {a b : AnfModule} {i j : Nat}
    (p : Transfer a b i) (q : Transfer a b j)
    (law : (List PureVal → Run) → (List PureVal → Run) → Prop)
    (h : law (C a.funcs i) (C a.funcs j)) :
    law (C b.funcs p.dst) (C b.funcs q.dst) := by
  rw [← p.exactCall, ← q.exactCall]
  exact h

/-- All external names must be supplied by the linker. Graph construction
    also exposes the module entry, PAP targets and boxed ABI adapters. -/
structure Image where
  code : AnfModule
  exports : List Nat
  graph : Graph
  indexed : graph = build code exports

def prepare (code : AnfModule) (exports : List Nat) : Image :=
  ⟨code,exports,build code exports,rfl⟩

/-- The restricted fact assumes all direct invocations are in one checked
    client or recursive. Unknown dispatch prevents that conclusion, even
    when the worker itself is never mentioned as a PAP target. -/
def confined (g : Graph) (worker client : Nat) : Bool :=
  g.valid && !g.dynamicCalls && g.exposed[worker]? == some false &&
  g.calls.all (fun c => c.callee != worker || c.caller == client || c.caller == worker)

theorem confined_call {g : Graph} {w f : Nat} (h : confined g w f = true)
    {c : Call} (hc : c ∈ g.calls) (hw : c.callee = w) :
    c.caller = f ∨ c.caller = w := by
  simp only [confined, Bool.and_eq_true] at h
  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hc
  have t := Array.all_eq_true.mp h.2 i hi
  simpa [hw] using t

inductive Access where
  | unconditional
  | privateTo (client : Nat)

/-- Record exactly which assumption survived linking. A changed client
    cannot acquire the previous client's certificate by retaining its name. -/
inductive Checked (a b : Image) (i j : Nat) : Access → Type where
  | unconditional : Checked a b i j .unconditional
  | privateTo {f : Nat} (client : Transfer a.code b.code f)
      (before : confined a.graph i f = true)
      (after : confined b.graph j client.dst = true) : Checked a b i j (.privateTo f)

private def checkAccess (a b : Image) (t : Alignment a.code b.code)
    (i j : Nat) (access : Access) :
    Option (Checked a b i j access) :=
  match access with
  | .unconditional => some .unconditional
  | .privateTo f => do
    let client ← t.transfer? f
    if h : confined a.graph i f = true ∧ confined b.graph j client.dst = true then
      return .privateTo client h.1 h.2
    else none

/-- Use the ordinal *inside this caller*, even with repeated identical
    calls and shadowed names. No stable global call or binder ID is assumed.
    Scan without allocating a per-request copy of the call table. -/
def relocateCall? (a b : Image) (r : Request) (owner : Nat) : Option Nat := do
  guard (a.graph.calls[r.call]?.any (·.caller == r.caller))
  let mut rank := 0
  for i in [:r.call] do
    if a.graph.calls[i]!.caller == r.caller then rank := rank + 1
  for i in [:b.graph.calls.size] do
    if b.graph.calls[i]!.caller == owner then
      if rank == 0 then return i
      rank := rank - 1
  none

structure Offer where
  request : Request
  worker : Nat
  inputSlots : List Nat
  access : Access

/-- Single-worker offers for now. The worker must actually be in the
    table on both sides, not merely proposed by name or body hash. -/
def offerRecipe (m : Image) (r : Request) (i : Nat) (slots : List Nat) : Option Recipe := do
  let d ← m.code.funcs[i]?
  let origin ← r.workerOrigin slots false
  guard (d.origin == some origin)
  let recipe : Recipe := ⟨r,d,slots,none⟩
  discard <| recipe.recheck? m.graph m.code.funcs.toArray
  return recipe

structure Linked (a b : Image) (o : Offer) where
  caller : Transfer a.code b.code o.request.caller
  worker : Transfer a.code b.code o.worker
  access : Checked a b o.worker worker.dst o.access
  request : Request
  source : Recipe
  target : Recipe
  sourceChecked : offerRecipe a o.request o.worker o.inputSlots = some source
  targetChecked : offerRecipe b request worker.dst o.inputSlots = some target
  owner : request.caller = caller.dst
  occurrence : relocateCall? a b o.request caller.dst = some request.call

/-- Recover occurrences from fresh graph IDs. Matching the caller cone
    checks transitive producer and observer bodies, not only their ABIs.
    Refusal leaves the original boxed path available.

    This validates facts in the receiving image. A subsequent rewrite
    adding another edge must discharge its own access condition. In
    particular, privateTo cannot authorize a different client to call
    the worker just because it has an equivalent observation. -/
def link? (a b : Image) (o : Offer) : Option (Linked a b o) := do
  guard (a.graph.valid && b.graph.valid)
  let clients := match o.access with | .unconditional => [] | .privateTo f => [f]
  let t ← compare? a.code b.code (o.request.caller :: o.worker :: clients)
  let caller ← t.transfer? o.request.caller
  let worker ← t.transfer? o.worker
  let access ← checkAccess a b t o.worker worker.dst o.access
  let ⟨id,located⟩ ← (relocateCall? a b o.request caller.dst).attach
  let r ← request? b.graph b.code.funcs.toArray id
  match hs : offerRecipe a o.request o.worker o.inputSlots,
        ht : offerRecipe b r worker.dst o.inputSlots with
  | some src, some dst =>
    if h : r.caller = caller.dst ∧ r.call = id then
      return ⟨caller,worker,access,r,src,dst,hs,ht,h.1,by rw [h.2]; exact located⟩
    else none
  | _,_ => none

end Sinter.Perceus.ObservationLink
