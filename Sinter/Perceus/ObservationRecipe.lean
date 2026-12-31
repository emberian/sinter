-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationGraph

/-!
# Requests for private worker implementations

An occurrence identifies one execution site in one scope-resolved ANF
table. Several questions about that execution may share a worker. A key
can be shared by several occurrences, but does not identify executions.
The original declarations remain the fallback for other clients.

This module records what to try. Lowering still has to check the observer
laws, intervening effects, ownership, and the physical call convention.
-/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationRecipe
open ObservationGraph

/-- The target ordinals and question order in the current table. For a
    retained pair the second observer requests a transformed value. -/
structure Key where
  producer : Nat
  observers : List Nat
  retain : Bool
  deriving Repr, Inhabited, DecidableEq

namespace Key
def scalar (producer observe : Nat) : Key := ⟨producer,[observe],false⟩
def both (producer first second : Nat) : Key := ⟨producer,[first,second],false⟩
def scalar? : Key → Option (Nat × Nat)
  | ⟨g,[f],false⟩ => some (g,f)
  | _ => none
def both? : Key → Option (Nat × Nat × Nat)
  | ⟨g,[f,h],false⟩ => some (g,f,h)
  | _ => none

theorem scalar_iff {k : Key} {p f : Nat} :
    k.scalar? = some (p,f) ↔ k = scalar p f := by
  constructor
  · intro h
    unfold scalar? at h
    split at h <;> simp_all [scalar]
  · rintro rfl; rfl

theorem both_iff {k : Key} {p f g : Nat} :
    k.both? = some (p,f,g) ↔ k = both p f g := by
  constructor
  · intro h
    unfold both? at h
    split at h <;> simp_all [both]
  · rintro rfl; rfl
end Key

/-- Each use names a formal position. Environment arguments remain in
    callee order with the observed operand removed. The graph IDs retain
    the distinction between shadowed variables with the same ANF name. -/
structure Observer where
  fn : Nat
  input : Nat
  call : Nat
  site : Nat
  env : List AnfAtom
  envIds : List Arg
  origin : Option WorkerOrigin
  result : Option Nat
  rep : SlotRep
  localUse : Bool
  deriving Repr, Inhabited, DecidableEq

/-- Interpret a question by filling its one distinguished argument.
    The other arguments are captured by the environment in caller order.
    For a repeated argument this fills just the selected occurrence. -/
def plug {α : Type} (i : Nat) (env : List α) (value : α) : List α :=
  env.take i ++ value :: env.drop i

theorem plug_eraseIdx {α : Type} (args : List α) (i : Nat) (h : i < args.length) :
    plug i (args.eraseIdx i) args[i] = args := by
  induction args generalizing i with
  | nil => simp at h
  | cons a args ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h' : i < args.length := Nat.lt_of_succ_lt_succ h
      exact congrArg (List.cons a) (ih i h')

def Observer.apply (u : Observer) (value : AnfAtom) : AnfRhs :=
  .directCall u.fn (plug u.input u.env value)

/-- Check the occurrence against its resolved operands, including the
    identities of captured arguments even under variable shadowing. -/
def Observer.matchesCall (u : Observer) (id : Nat) (g : Graph) : Bool :=
  g.calls[u.call]?.any fun c =>
    u.fn == c.callee && u.site == c.site && u.input < c.args.size &&
    plug u.input u.envIds (.value id) == c.args.toList

/-- Lexical availability at the producer. In the same straight-line
    region a binding used by the observer and defined before this call
    is already in scope here. This says nothing about permission to move
    effects or extend a borrow. A later argument needs deferred supply. -/
def Observer.readyAt (u : Observer) (g : Graph) (site : Nat) : Bool := Id.run do
  if !g.valid || !u.localUse then return false
  let some c := g.calls[u.call]? | return false
  let some (.value id) := c.args[u.input]? | return false
  let some b := g.bindings[id]? | return false
  if b.site != site || b.region != c.region || !u.matchesCall id g then return false
  return u.envIds.all fun
    | .literal _ => true
    | .free _ => false
    | .value j => g.bindings[j]?.any fun arg => arg.owner == b.owner && arg.site < site

structure Request where
  key : Key
  caller : Nat
  site : Nat
  binder : AnfVar
  call : Nat
  binding : Nat
  args : List AnfAtom
  uses : List Observer
  origin : Option WorkerOrigin
  callerOrigin : Option WorkerOrigin
  other : List Use
  rep : SlotRep
  deriving Repr, Inhabited, DecidableEq

/-- A candidate targets only this occurrence. Its input slots index
    producer arguments in order. The optional worker takes an inherited
    right context after those arguments. -/
structure Recipe where
  request : Request
  worker : AnfFunDecl
  inputSlots : List Nat
  more : Option AnfFunDecl := none
  deriving Repr, Inhabited

def Recipe.workers (r : Recipe) := r.worker :: r.more.toList

namespace Request

/-- A necessary shape check for the unary consumers in the first two
    worker generators. This does not authorize moving through effects. -/
def unary (r : Request) : Bool :=
  r.other.isEmpty && r.rep == .scannedPtr 0 &&
  r.uses.map Observer.fn == r.key.observers &&
  r.uses.all (fun u => u.localUse && u.input == 0 && u.env.isEmpty && u.result.isSome)

def scalar? (r : Request) : Option (Nat × Nat) :=
  if r.unary then r.key.scalar? else none

def both? (r : Request) : Option (Nat × Nat × Nat) :=
  if r.unary then r.key.both? else none

/-- Same shared result is stronger than matching specialization keys. -/
def sameOccurrence (a b : Request) : Bool :=
  a.caller == b.caller && a.call == b.call && a.binding == b.binding

/-- Origin hashes are only routing hints. Include the stored producer
    and observer paths rather than transient declaration numbers. -/
def workerOrigin (r : Request) (keep : List Nat) (inherited : Bool) : Option WorkerOrigin := do
  let p ← r.origin
  let observers ← r.uses.mapM fun u => do return (← u.origin,u.input)
  return p.specialize "observe" (hash (observers,r.key.retain,keep,inherited))

def propose (r : Request) (worker : AnfFunDecl) (inputSlots : List Nat)
    (more : Option AnfFunDecl := none) : Recipe :=
  ⟨r,{worker with origin := r.workerOrigin inputSlots false},inputSlots,
    more.map fun d => {d with origin := r.workerOrigin inputSlots true}⟩

end Request

/-- The validator's direct tail observation has no observer result binder. -/
def Request.scalarTail? (r : Request) : Option (Nat × Nat) := do
  let [u] := r.uses | none
  guard (r.other.isEmpty && r.rep == .scannedPtr 0 && u.localUse &&
    u.input == 0 && u.env.isEmpty && u.result.isNone && r.key == .scalar r.key.producer u.fn)
  return (r.key.producer,u.fn)

private def atom? (g : Graph) : Arg → Option AnfAtom
  | .value id => do return .var (← g.bindings[id]?).name
  | .literal n => some (.scalar n)
  | .free _ => none

private def observer? (g : Graph) (ds : Array AnfFunDecl) (id : Nat)
    (b : Binding) (u : Use) : Option Observer := do
  let .call call i := u.role | none
  let c ← g.calls[call]?
  let d ← ds[c.callee]?
  guard (c.caller == b.owner && c.site == u.site && c.args[i]? == some (.value id) &&
    c.args.size == d.params.length)
  let ids := c.args.toList.eraseIdx i
  let env ← ids.mapM (atom? g)
  let rep : SlotRep ← match c.result with
    | some j => g.bindings[j]?.map Binding.rep
    | none => some d.signature.result
  return ⟨c.callee,i,call,c.site,env,ids,d.origin,c.result,rep,b.region == u.region⟩

/-- Recover one invocation and the *complete* use set of its bound result.
    Every unclassified use requires the original value to survive. -/
def request? (g : Graph) (ds : Array AnfFunDecl) (call : Nat) : Option Request := do
  let c ← g.calls[call]?
  let id ← c.result
  let b ← g.bindings[id]?
  let caller ← ds[c.caller]?
  let p ← ds[c.callee]?
  let .letVal (.directCall fn args) := b.kind | none
  guard (fn == c.callee && b.owner == c.caller && b.site == c.site &&
    c.args.size == p.params.length && c.args.toList.mapM (atom? g) == some args)
  let mut uses := #[]
  let mut other := #[]
  for u in b.uses do
    match observer? g ds id b u with
    | some o => uses := uses.push o
    | none => other := other.push u
  let key : Key := ⟨c.callee,uses.toList.map Observer.fn,!other.isEmpty⟩
  return ⟨key,c.caller,c.site,b.name,call,id,args,uses.toList,p.origin,caller.origin,
          other.toList,b.rep⟩

/-- Supply the graph for exactly this table. Dead results and residual uses
    are included so discovery losses can be measured before lowering. -/
def fromGraph (g : Graph) (m : AnfModule) : Array Request :=
  let ds := m.funcs.toArray
  (Array.range g.calls.size).filterMap (request? g ds)

def extract (m : AnfModule) : Array Request := fromGraph (build m) m

/-- A bounded explanation of why the currently available implementations
    leave a call in place. Requests retain details beyond this first cause. -/
inductive Refusal where
  | dead | residual | resultLayout | branch | repeatedOperand | environment
  | tail | unsupported
  deriving Repr, Inhabited, DecidableEq

inductive Route where
  | materialize (reason : Refusal)
  | scalar
  | scalarTail
  | both
  deriving Repr, Inhabited, DecidableEq

/-- These are candidate shapes, before effect and producer law checks. -/
def Request.route (r : Request) : Route := Id.run do
  if r.key.retain || !r.other.isEmpty then return .materialize .residual
  if r.uses.isEmpty then return .materialize .dead
  if r.rep != .scannedPtr 0 then return .materialize .resultLayout
  if r.uses.any (!·.localUse) then return .materialize .branch
  if r.uses.any (fun o => o.envIds.contains (.value r.binding)) then
    return .materialize .repeatedOperand
  if r.uses.any (fun o => o.input != 0 || !o.env.isEmpty) then return .materialize .environment
  if r.scalarTail?.isSome then return .scalarTail
  if r.uses.any (·.result.isNone) then return .materialize .tail
  if r.scalar?.isSome then return .scalar
  if r.both?.isSome then return .both
  return .materialize .unsupported

/-- Output routing is separate from order of consumption. The two-answer
    implementation returns the transformed value first, then the summary. -/
inductive Source where
  | direct
  | field (index : Nat)
  deriving Repr, Inhabited, DecidableEq

structure Answer where
  observer : Observer
  source : Source
  deriving Repr, Inhabited, DecidableEq

abbrev Inputs := List (BorrowMode × SlotRep)

structure Invocation where
  args : List AnfAtom
  original : Inputs
  inputs : Inputs
  inherited : Option Inputs
  answers : List Answer
  deriving Repr, Inhabited, DecidableEq

private def inputs (d : AnfFunDecl) : Inputs :=
  d.params.map fun (x,mode) => (mode,d.signature.rep x)

private def compatible (d : AnfFunDecl) (result : SlotRep) :=
  d.signature.returns.isNone && d.signature.result == result

/-- ABI for a single consumer with dynamic captured arguments. Within
    one table the distinguished input belongs to the specialization key.
    Actual captured values are passed at runtime and can vary per site. -/
structure Capture where
  key : Nat × Nat × Nat
  args : List AnfAtom
  inputs : Inputs
  observed : BorrowMode × SlotRep
  output : SlotRep
  deriving Repr, Inhabited, DecidableEq

/-- Factor a ready call as producer arguments followed by the observer
    environment in formal order. A generator still has to establish the
    law for this position and validate effects, ownership and placement. -/
def Request.capture? (q : Request) (g : Graph) (ds : Array AnfFunDecl) : Option Capture := do
  let [o] := q.uses | none
  guard (!q.key.retain && !o.env.isEmpty && o.readyAt g q.site &&
    request? g ds q.call == some q)
  let p ← ds[q.key.producer]?
  let d ← ds[o.fn]?
  let ins := inputs d
  let observed ← ins[o.input]?
  guard (observed.2 == q.rep && compatible p q.rep && compatible d o.rep)
  return ⟨(q.key.producer,o.fn,o.input),q.args ++ o.env,inputs p ++ ins.eraseIdx o.input,
    observed,o.rep⟩

/-- Interpret the proposal at the call boundary. Retain slot order, borrow
    modes and widths. The inherited worker consumes one extra owned suffix.
    Check eligibility for argument deletion independently of liveness.
    Body correctness, purity, actual liveness and placement remain separate
    obligations even if the routing and layouts are compatible. -/
def Recipe.invocation? (r : Recipe) (ds : Array AnfFunDecl) : Option Invocation := do
  let q := r.request
  let p ← ds[q.key.producer]?
  guard (compatible p q.rep && p.params.length == q.args.length)
  let original := inputs p
  let all := List.range original.length
  let keep := r.inputSlots
  guard (keep == all.filter keep.contains)
  let selected ← keep.mapM fun i => original[i]?
  guard (selected == inputs r.worker)
  let args ← keep.mapM fun i => q.args[i]?
  for u in q.uses do
    let d ← ds[u.fn]?
    guard (compatible d u.rep && d.paramReps == [q.rep])
  let base : Invocation := ⟨args,original,selected,none,[]⟩
  match q.route,q.uses,r.more with
  | .scalar,[a],none | .scalarTail,[a],none =>
    guard (compatible r.worker a.rep &&
      (a.rep == .tagged63 || a.rep == .rawWord 32 || a.rep == .rawWord 64))
    guard (keep == all || original.all (·.2.wide))
    return {base with answers := [⟨a,.direct⟩]}
  | .both,[a,b],some more =>
    let extra := inputs more
    guard (a.rep == q.rep && b.rep == q.rep && compatible r.worker q.rep &&
      compatible more q.rep && keep == all && extra == original ++ [(.owned,q.rep)])
    return {base with inherited := some extra, answers := [⟨a,.field 1⟩,⟨b,.field 0⟩]}
  | _,_,_ => none

/-- Re-extract on the current graph. This catches stale uses, arguments
    and layouts. Equal requests can still have different callee bodies,
    which must be independently revalidated. -/
def Recipe.recheck? (r : Recipe) (g : Graph) (ds : Array AnfFunDecl) : Option Invocation := do
  guard (request? g ds r.request.call == some r.request)
  r.invocation? ds

/-- Interpret answer sources at their original use sites. Only cross
    unrelated atom bindings. Leave the rest of the continuation intact. -/
private def replayUses? (x : AnfVar) : AnfExp → List Answer → Option AnfExp
  | k,[] => if expMentionsVar x k then none else some k
  | .letVal y (.atom a) k rep,answers => do
    guard (x != y && !atomTouchesVar x a)
    return .letVal y (.atom a) (← replayUses? x k answers) rep
  | .letVal y (.directCall f [.var a]) k rep,answer :: answers => do
    guard (a == x && x != y && answer.observer.fn == f && answer.observer.rep == rep)
    let rhs := match answer.source with
      | .direct => AnfRhs.atom (.var x)
      | .field i => AnfRhs.projField x i
    return .letVal y rhs (← replayUses? x k answers) rep
  | .tailCall f [.var a],[⟨o,.direct⟩] => do
    guard (a == x && o.fn == f)
    return .ret (.var x)
  | _,_ => none

/-- Reference interpreter for a proposal on a caller beginning with this
    exact occurrence. The candidate worker and optional suffix worker
    occupy fresh slots at the end of the table. This produces test input
    for semantic validation, never permission to install an unchecked body. -/
def Recipe.replay? (r : Recipe) (m : AnfModule) : Option AnfModule := do
  let g := build m
  let ds := m.funcs.toArray
  let q := r.request
  guard (g.valid && g.calls.findIdx (·.caller == q.caller) == q.call)
  let d ← ds[q.caller]?
  let .letVal x (.directCall f args) k rep := d.body | none
  guard (x == q.binder && f == q.key.producer && args == q.args && rep == q.rep)
  let invocation ← r.recheck? g ds
  let body ← replayUses? x k invocation.answers
  let call := AnfRhs.directCall ds.size invocation.args
  let candidate := {d with body := .letVal x call body r.worker.signature.result}
  return {m with funcs := m.funcs.set q.caller candidate ++ r.workers}

end Sinter.Perceus.ObservationRecipe
