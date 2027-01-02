-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Anf

/-!
# Scope-resolved ANF uses

Binding, call, jump and join IDs are dense array positions in this exact
table. Sites enumerate function entries first, then expressions in preorder
within each body. A region is a straight-line lexical context shared by the
lets in a spine. Entering an arm, branch, join declaration or continuation
starts a new region. Never carry these IDs across a rewrite. Worker origins
are hints for locating the new sites.

Every syntactic operand occurrence contributes a use, even repeated
arguments. To follow a call use to a formal, index `calls[id].callee` and
then `formals[callee][index]`. To follow the reverse direction, `incoming`
indexes all direct calls by callee. Unknown consumption is `Role.other`.
Keep the original value unless a separate analysis handles the operation.
-/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationGraph

inductive Arg where
  | value (binding : Nat)
  | literal (n : UInt64)
  | free (name : Nat)
  deriving Repr, Inhabited, DecidableEq

/-- How the enclosing ANF node introduces this lexical region. A join
    step can execute repeatedly with different arguments. Sibling guards
    alone cannot prove mutual exclusion across iterations. -/
inductive Control where
  | entry
  | branch (cond : Arg) (nonzero : Bool)
  | arm (scrut : Arg) (ordinal : Nat) (tag : UInt16) (isScalar : Bool)
  | fallback (scrut : Arg)
  | joinStep (id : Nat)
  | joinBody (id : Nat)
  deriving Repr, Inhabited, DecidableEq

structure Context where
  owner : Nat
  site : Nat
  parent : Option Nat
  control : Control
  deriving Repr, Inhabited, DecidableEq

inductive Kind where
  | param (index : Nat)
  | letVal (rhs : AnfRhs)
  | arm (tag : UInt16) (index : Nat) (scrut : Arg)
  | join (id index : Nat)
  | token
  | reset (index : Nat)
  deriving Repr, Inhabited, DecidableEq

inductive Role where
  | call (id index : Nat)
  | jump (id index : Nat)
  | returned
  | alias (dst : Nat)
  | proj (index dst : Nat)
  | read (index : Option Nat) (dst : Nat) (raw : Bool)
  | cases
  | branch
  | capture
  | field (index dst : Nat)
  | other
  deriving Repr, Inhabited, DecidableEq

structure Use where
  site : Nat
  region : Nat
  role : Role
  deriving Repr, Inhabited, DecidableEq

structure Binding where
  owner : Nat
  name : Nat
  site : Nat
  region : Nat
  rep : SlotRep
  kind : Kind
  uses : Array Use := #[]
  deriving Repr, Inhabited

structure Call where
  caller : Nat
  site : Nat
  region : Nat
  callee : Nat
  args : Array Arg
  result : Option Nat
  /-- Syntactic tail call or direct call with the binding immediately returned. -/
  forward : Bool
  deriving Repr, Inhabited

structure Jump where
  caller : Nat
  site : Nat
  region : Nat
  target : Nat
  args : Array Arg
  deriving Repr, Inhabited

structure Join where
  owner : Nat
  label : Nat
  site : Nat
  params : Array Nat
  incoming : Array Nat := #[]
  deriving Repr, Inhabited

structure Graph where
  bindings : Array Binding := #[]
  /-- Inputs of each let binding in operand order, including literals and reuse tokens. -/
  inputs : Array (Array Arg) := #[]
  /-- Maps each let site to the binding it defines. -/
  rhsDefs : Array (Option Nat) := #[]
  /-- Each explicit ret gives its function and resolved argument. Tail calls use calls. -/
  returns : Array (Nat × Arg) := #[]
  origins : Array (Option WorkerOrigin) := #[]
  formals : Array (Array Nat) := #[]
  calls : Array Call := #[]
  incoming : Array (Array Nat) := #[]
  joins : Array Join := #[]
  jumps : Array Jump := #[]
  exposed : Array Bool := #[]
  dynamicCalls : Bool := false
  valid : Bool := true
  sites : Nat := 0
  contexts : Array Context := #[]
  deriving Repr, Inhabited

def Graph.regions (g : Graph) := g.contexts.size

def Graph.rhsAt? (g : Graph) (site : Nat) : Option (Nat × AnfRhs) := do
  let some dst ← g.rhsDefs[site]? | none
  let .letVal r := (← g.bindings[dst]?).kind | none
  return (dst,r)

private abbrev Build := StateM Graph

private structure Scope where
  opaqueCalls : Bool := false
  /-- A nested jump may re-enter a continuation with different bindings
      in the RC machine. Lexical uses alone cannot justify merging them. -/
  guardSharing : Bool := false
  owner : Nat
  region : Nat
  values : Std.TreeMap Nat Nat := {}
  tokens : Std.TreeMap Nat Nat := {}
  labels : Std.TreeMap Nat Nat := {}

private def invalid : Build Unit := modify fun g => {g with valid := false}

private def freshRegion (ctx : Context) : Build Nat :=
  modifyGet fun g => (g.regions,{g with contexts := g.contexts.push ctx})

private def enter (s : Scope) (site : Nat) (control : Control) : Build Scope := do
  let region ← freshRegion ⟨s.owner,site,some s.region,control⟩
  return {s with region}

private def freshSite : Build Nat :=
  modifyGet fun g => (g.sites,{g with sites := g.sites+1, rhsDefs := g.rhsDefs.push none})

private def define (s : Scope) (site name : Nat) (rep : SlotRep) (kind : Kind) : Build Nat :=
  modifyGet fun g =>
    (g.bindings.size,{g with
      inputs := g.inputs.push #[]
      bindings := g.bindings.push {owner := s.owner, name, site, region := s.region, rep, kind}})

private def bindMany (s : Scope) (site : Nat) (l : FieldLayout) (vars : List Nat)
    (kind : Nat → Kind) : Build (Scope × Array Nat) := do
  let first := (← get).bindings.size
  let mut vs := s.values
  let mut ids := #[]
  for x in vars do
    -- A repeated name in this simultaneous group is ambiguous. An older
    -- binding of x in an enclosing scope may be shadowed.
    if vs[x]?.any (fun id => s.guardSharing || id >= first) then invalid
    let id ← define s site x (l.rep x) (kind ids.size)
    vs := vs.insert x id
    ids := ids.push id
  return ({s with values := vs},ids)

/-- Consume the field array independently of its parent. Inlining the
    bounds branch of Array.modify into a record update can retain the
    owner until both branches rejoin, forcing a full copy on each use. -/
@[noinline] private def addUse (bs : Array Binding) (id : Nat) (u : Use) :=
  bs.modify id fun b => {b with uses := b.uses.push u}

-- Check the arity before updating the incoming list. A later read of
-- the previous join table would keep the entire buffer shared.
@[noinline] private def addIncoming (js : Array Join) (target id arity : Nat) :
    Bool × Array Join :=
  let ok := js[target]?.any (·.params.size == arity)
  (ok,js.modify target fun j => {j with incoming := j.incoming.push id})

private def resolve (s : Scope) (site : Nat) (role : Role) (a : AnfAtom) (token : Bool) : Build Arg := do
  match a with
  | .scalar n => return .literal n
  | .var x =>
    let some id := (if token then s.tokens else s.values)[x]? | invalid; return .free x
    modify fun g => {g with bindings := addUse g.bindings id ⟨site,s.region,role⟩}
    return .value id

private def use (s : Scope) (site : Nat) (role : Role) (a : AnfAtom) (token := false) : Build Arg := do
  let arg ← resolve s site role a token
  if let some dst := (← get).rhsDefs[site]! then
    modify fun g => {g with inputs := g.inputs.modify dst (·.push arg)}
  return arg

private def expose (i : Nat) : Build Unit :=
  modify fun g =>
    if i < g.exposed.size then {g with exposed := g.exposed.set! i true} else {g with valid := false}

private def direct (s : Scope) (site callee : Nat) (as : List AnfAtom)
    (result : Option Nat) (forward : Bool) : Build Unit := do
  if s.opaqueCalls then
    for a in as do discard <| use s site .other a
    return
  let id := (← get).calls.size
  let mut args := #[]
  for a in as do
    args := args.push (← use s site (.call id args.size) a)
  modify fun g => {g with
    calls := g.calls.push ⟨s.owner,site,s.region,callee,args,result,forward⟩
    incoming := g.incoming.modify callee (·.push id)
    valid := g.valid && g.formals[callee]?.any (·.size == args.size)}

private def jump (s : Scope) (site label : Nat) (as : List AnfAtom) : Build Unit := do
  let some target := s.labels[label]? | do
    invalid
    for a in as do discard <| use s site .other a
    return
  let id := (← get).jumps.size
  let mut args := #[]
  for a in as do
    args := args.push (← use s site (.jump id args.size) a)
  modify fun g =>
    let (ok, joins) := addIncoming g.joins target id args.size
    {g with
      jumps := g.jumps.push ⟨s.owner,site,s.region,target,args⟩
      valid := g.valid && ok
      joins}

private def recordRhs (s : Scope) (site dst : Nat) (forward : Bool) (r : AnfRhs) : Build Unit := do
  let one := fun a => discard <| use s site .other a
  let mark := fun (as : List AnfAtom) (k : Nat → Role) => do
    for a in as, i in [:as.length] do discard <| use s site (k i) a
  match r with
  | .directCall f as => direct s site f as (some dst) forward
  | .atom a => discard <| use s site (.alias dst) a
  | .prim _ a b => one a; one b
  | .projField y i => discard <| use s site (.proj i dst) (.var y)
  | .readResult y i raw =>
    -- Snapshot consumption requires unique ownership even for a tag read.
    discard <| use s site (if s.guardSharing then .other else .read i dst raw) (.var y)
  | .ctorBox _ as | .returnFields _ as => mark as (.field · dst)
  | .reuseCtor t _ as =>
    discard <| use s site .other (.var t) true
    mark as (.field · dst)
  | .mkPap f ar as =>
    unless s.opaqueCalls do
      expose f
      unless as.length ≤ ar && (← get).formals[f]?.any (·.size == ar) do invalid
    mark as (fun _ => .capture)
  | .papData tag ts ar as =>
    unless s.opaqueCalls do
      for (f,_) in ts do expose f
      match ts[tag.toNat]? with
      | some (f,n) => unless n == as.length && n ≤ ar && (← get).formals[f]?.any (·.size == ar) do invalid
      | none => invalid
    mark as (fun _ => .capture)
  | .dispatch ts a as =>
    unless s.opaqueCalls do
      for (f,_) in ts do expose f
    modify fun g => {g with dynamicCalls := true}
    one a
    as.forM one
  | .applyN a as =>
    modify fun g => {g with dynamicCalls := true}
    one a
    as.forM one
  | .mkArray as | .runtimeCall _ as => as.forM one
  | .arrayReserve a => one a
  | .arrayReplicate a b => one a; one b
  | .arrayLen x => one (.var x)
  | .arrayGet x i _ | .arrayPushCow x i => one (.var x); one i
  | .arraySetCow x i j | .arraySwapCow x i j => one (.var x); one i; one j

private def visit (l : FieldLayout) : Nat → Scope → AnfExp → Build Unit
  | 0,_,_ => invalid
  | n+1,s,e => do
    let site ← freshSite
    let go := visit l n
    match e with
    | .ret a =>
      let arg ← use s site .returned a
      modify fun g => {g with returns := g.returns.push (s.owner,arg)}
    | .tailCall g as => direct s site g as none true
    | .jmp j as => jump s site j as
    | .letVal x rhs b rep =>
      if s.guardSharing && s.values.contains x then invalid
      let dst ← define s site x rep (.letVal rhs)
      modify fun g => {g with rhsDefs := g.rhsDefs.set! site (some dst)}
      let forwarded := match b with | .ret (.var y) => x == y | _ => false
      recordRhs s site dst forwarded rhs
      go {s with values := s.values.insert x dst} b
    | .jp label ps step body =>
      -- LoopInvariant.shared reuses the header label for a closed inner loop.
      -- A jump keeps the current join stack. An exit to a different outer
      -- label could therefore re-enter its step with a shadowed target.
      if s.labels.contains label && (s.guardSharing || s.labels.toList.any (fun (k,_) =>
          k != label && (jumpsTo k step || jumpsTo k body))) then invalid
      let id := (← get).joins.size
      let outer := {s with labels := s.labels.insert label id}
      let (inside,params) ← bindMany (← enter outer site (.joinStep id)) site l ps (.join id)
      modify fun g => {g with joins := g.joins.push {owner := s.owner,label,site,params}}
      go inside step
      go (← enter outer site (.joinBody id)) body
    | .ifScalar c t f =>
      let cond ← use s site .branch c
      go (← enter s site (.branch cond true)) t
      go (← enter s site (.branch cond false)) f
    | .cases x alts fb =>
      let src ← use s site .cases (.var x)
      for .mk tag scalar ps b in alts, ordinal in [:alts.length] do
        let child ← enter s site (.arm src ordinal tag scalar)
        let (arm,_) ← bindMany child site l ps (.arm tag · src)
        go arm b
      if let some b := fb then go (← enter s site (.fallback src)) b
    | .dup x b | .drop x b =>
      discard <| use s site .other (.var x)
      go s b
    | .dropReuse t b =>
      discard <| use s site .other (.var t) true
      go s b
    | .reset t x width ps b =>
      unless width == ps.length do invalid
      discard <| use s site .other (.var x)
      let id ← define s site t (.scannedPtr 0) .token
      let (nested,_) ← bindMany {s with tokens := s.tokens.insert t id} site l ps .reset
      go nested b

/-- Analyze one body at its current point in a local pass. Calls,
    captures and returns are opaque. IDs from earlier passes are invalid. -/
def isolated (d : AnfFunDecl) : Graph :=
  let go : Build Unit := do
    let site ← freshSite
    let region ← freshRegion ⟨0,site,none,.entry⟩
    let (s,ps) ← bindMany {owner := 0,region,opaqueCalls := true,guardSharing := true}
      site d.signature (d.params.map Prod.fst) .param
    modify fun g => {g with formals := #[ps], origins := #[d.origin]}
    visit d.signature (elabDepth d.body+1) s d.body
  (go.run {incoming := #[#[]], exposed := #[true]}).2

/-- Build indexes for a complete module, including unreachable functions.
    Supply all externally callable roots in addition to the module entry.
    valid checks lexical resolution and arity. Ownership and slot types are independent obligations.
    Clients relying on all incoming calls must handle dynamicCalls and exposed. -/
private def buildWith (m : AnfModule) (exports : List Nat) (guardSharing : Bool) : Graph :=
  let go : Build Unit := do
    let mut scopes := #[]
    for d in m.funcs do
      let owner := scopes.size
      let site ← freshSite
      let region ← freshRegion ⟨owner,site,none,.entry⟩
      let (s,ps) ← bindMany {owner,region,guardSharing} site d.signature (d.params.map Prod.fst) .param
      modify fun g => {g with formals := g.formals.push ps, origins := g.origins.push d.origin}
      scopes := scopes.push s
    expose m.entryFunc
    exports.forM expose
    for d in m.funcs, s in scopes do
      if let some i := d.signature.returns.bind (·.boxedEntry) then expose i
      visit d.signature (elabDepth d.body+1) s d.body
  let size := m.funcs.length
  (go.run {incoming := Array.replicate size #[], exposed := Array.replicate size guardSharing}).2

def build (m : AnfModule) (exports : List Nat := []) := buildWith m exports false

/-- Account for direct argument uses across the table. Every return is
    public, including unlisted exports. Decline ambiguous dynamic scopes. -/
def forSharing (m : AnfModule) := buildWith m [] true

end Sinter.Perceus.ObservationGraph
