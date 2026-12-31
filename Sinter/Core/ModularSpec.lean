/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.ParallelScc
import Sinter.Core.BidirFlow
import Sinter.Core.DeltaIndex
import Sinter.Frontend.UnitLower
import Sinter.Perceus.Optimize

/-!
A resident specialization path for closed ANF. There are two graphs. The
source SCCs determine content addresses before a root is requested. The
reachable *worker* graph also has edges through static dictionaries, and
can have several vertices for the same source declaration. Its SCCs
determine publication order. Both tables use local call slots until link.

Use DeltaCompiler’s shared DeltaIndex for mask tests and slab writes.
As in DeltaCompiler, each resident row carries its defining equation.
Digests route probes. Only exact inputs can transport the equation.
-/
set_option autoImplicit false
namespace Sinter.Core.ModularSpec
open Sinter.Ir Sinter.Perceus Sinter.Perceus.Specialize Sinter.Perceus.LowerM
open Sinter.Backend ParallelScc

deriving instance Hashable for BorrowMode, SlotRep, ResultArm, ResultShape, FieldLayout
deriving instance Hashable for F64Prim, AnfPrimOp, NumOp, NatArith, RefOp, ProcessOp
deriving instance Hashable for ByteOp, FlatOp, ScalarFp, RuntimeOp
deriving instance Hashable for Arena.Op, Arena.Detail, Sym
deriving instance DecidableEq for ISA

abbrev DeclDigest := UInt64

structure Info where
  decl : AnfFunDecl
  demand : List BwdDemand
  paps : List Nat
  digest : DeclDigest
  component : Nat := 0
  componentHash : DeclDigest := 0
  deriving Inhabited

/-- One arena traversal supplies both the exact source lanes to hash
and the backward facts in the declaration's original binder coordinates. -/
private def inspect (d : AnfFunDecl) : Option Info := do
  let (_,a) ← (packExp d.body).run {}
  let s := Bidir.analyze a
  guard (!s.changed)
  let mut ps := []
  for i in [:a.size] do
    match a.ops[i]! with
    | .pap => ps := (a.row i).y :: ps
    -- Closed workers must expose all code references as direct edges.
    | .dispatch | .papData => failure
    | _ => pure ()
  let head := hash (d.name, d.params, d.nextFreshId, d.signature)
  let body := hash (a.ops, a.data, a.edges, a.tags, a.extra, a.slots, a.ends, a.pool)
  return ⟨d, d.params.map (fun p => (s.atVar p.1).demand), ps, mixHash head body, 0, 0⟩

abbrev Library := Array Info

/-- Hash all members of a recursive component together, including each
outgoing component once. A back edge never reads a half-built digest. -/
def prepareLibrary (ds : Array AnfFunDecl) : Option Library := do
  let dag ← condenseCallGraph ds
  let mut rows ← ds.mapM inspect
  let mut components : Array DeclDigest := #[]
  for group in dag.members do
    let mut h := hash group
    for v in group do h := mixHash h rows[v.toNat]!.digest
    for dep in dag.deps[components.size]! do h := mixHash h (← components[dep.toNat]?)
    components := components.push h
    for v in group do
      let row := rows[v.toNat]!
      rows := rows.set! v.toNat {row with
        digest := mixHash h (hash v)
        component := group[0]!.toNat, componentHash := h}
  return rows

/-- No static library edge can target an appended entry. Extend the
condensation by exactly one (possibly recursive) SCC. -/
def appendEntry (lib : Library) (d : AnfFunDecl) : Option Library := do
  guard (lib.size + 1 < 4294967295)
  let row ← inspect d
  let mut seen : Std.HashSet Nat := {}
  let mut h := mixHash (hash #[lib.size.toUInt32]) row.digest
  for i in (calls #[d])[0]! do
    if i == lib.size then continue
    let dep ← lib[i]?
    if !seen.contains dep.component then
      seen := seen.insert dep.component
      h := mixHash h dep.componentHash
  return lib.push {row with
    digest := mixHash h (hash lib.size.toUInt32)
    component := lib.size, componentHash := h}

structure StaticArgKey where
  pattern : List Sym
  arity : Nat
  deriving DecidableEq, Hashable, Repr, Inhabited

abbrev Address := DeclDigest × StaticArgKey

/-- A hole preserves the width and position of constructor arms. It has
no free variables and introduces no code dependencies. -/
private def trim (lib : Library) (d : BwdDemand) (x : Sym) : Sym :=
  match d, x with
  | .Dead, _ => .lit 0
  | .UsedAsTagOnly, .box t fs => .box t (fs.map fun _ => .lit 0)
  | .FieldsDemanded mask 0, .box t fs =>
    .box t (fs.zipIdx.map fun (v,j) =>
      if j ≥ 64 || Delta.hit (1 <<< j.toUInt64) mask then v else .lit 0)
  | .FieldsDemanded 0 k, .pap f ar cs =>
    -- A known saturated call also gives us the demands on its captures.
    match lib[f]? with
    | some target =>
      if cs.length + k.toNat == ar && target.demand.length == ar then
        .pap f ar ((cs.zip target.demand).map fun (v,c) =>
          if c == .Dead then .lit 0 else v)
      else x
    | none => x
  | _, _ => x

mutual
private def refs : Sym → List Nat
  | .ref i => [i]
  | .box _ xs | .pap _ _ xs => allRefs xs
  | .lit _ => []
private def allRefs : List Sym → List Nat
  | [] => []
  | x :: xs => refs x ++ allRefs xs
end

mutual
private def targets : Sym → List Nat
  | .pap f _ xs => f :: allTargets xs
  | .box _ xs => allTargets xs
  | _ => []
private def allTargets : List Sym → List Nat
  | [] => []
  | x :: xs => targets x ++ allTargets xs
end

/-- The lane permutation belongs to the caller, never to the cache key.
A spare method with two captures and one with none share a worker. -/
structure Projection where
  shape : StaticArgKey
  lanes : List Nat
  deriving DecidableEq, Repr, Inhabited

def project (lib : Library) (ds : List BwdDemand) (w : Key) : Option Projection := do
  guard (w.pattern.length == ds.length && inScopeArgs w.arity w.pattern)
  let pattern := (ds.zip w.pattern).map fun (d,x) => trim lib d x
  let lanes := (allRefs pattern).eraseDups
  let perm := (List.range w.arity).map fun i => Sym.ref (lanes.idxOf i)
  return ⟨⟨pattern.map (Sym.subst perm), lanes.length⟩, lanes⟩

/-- Validate the entire proposed sparse key, including the identities,
arities and capture patterns of all demanded methods. -/
def checkKey (lib : Library) (w : Key) (proposed : StaticArgKey) : Option Projection := do
  let p ← project lib (← lib[w.fn]?).demand w
  guard (p.shape = proposed)
  return p

theorem checkKey_sound {lib : Library} {w : Key} {k : StaticArgKey} {p : Projection}
    (h : checkKey lib w k = some p) :
    p.shape = k ∧ ∃ r, lib[w.fn]? = some r ∧ project lib r.demand w = some p := by
  simp only [checkKey, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨r, hr, q, hq, _, ok, rfl⟩ := h
  exact ⟨by simpa [guard] using ok, r, hr, hq⟩

/-! ## A proof-carrying specialization store -/

variable {I O : Type}

structure Row (run : I → Option O) where
  address : Address
  input : I
  output : O
  valid : run input = some output

abbrev Bank (run : I → Option O) := Std.HashMap Address (Row run)
abbrev Match (I : Type) := (x y : I) → Option (PLift (x = y))
abbrev Service (run : I → Option O) :=
  Address → (i : I) → Option {o // run i = some o}

private def checked : (o : Option O) → Option {v // o = some v}
  | none => none
  | some v => some ⟨v,rfl⟩

private theorem complete {o : Option O} (r : {v // o = some v}) :
    some r = checked o := by
  rcases r with ⟨v,rfl⟩
  rfl

def cold (run : I → Option O) : Service run := fun _ i => checked (run i)

variable {run : I → Option O}

def probe (bank : Bank run) (same : Match I) : Service run := fun a i => do
  let row ← bank[a]?
  guard (row.address = a)
  let ⟨h⟩ ← same row.input i
  return ⟨row.output, h ▸ row.valid⟩

def reuse (bank : Bank run) (same : Match I) : Service run := fun a i =>
  probe bank same a i <|> cold run a i

theorem reuse_eq (bank : Bank run) (same : Match I) : reuse bank same = cold run := by
  funext a i
  unfold reuse
  cases probe bank same a i with
  | none => rfl
  | some result => exact complete result

private def readRow (service : Service run) (a : Address) (i : I) : Option (Row run) := do
  let ⟨v,h⟩ ← service a i
  return ⟨a,i,v,h⟩

/-! ## Specialize one declaration, without closing over the caller's module -/

private abbrev Support := List (Nat × AnfFunDecl)

private def limits : Limits := {}

structure Request where
  decl : AnfFunDecl
  key : Key
  support : Support

/-- A closed symbolic trace only consults the table for PAP layouts,
saturation and curried factories. Keep just those inputs, in source slots.
Factory chasing is bounded by the same depth as the specializer. -/
def request (lib : Library) (fn : Nat) (shape : StaticArgKey) :
    Option (Address × Request) := do
  let r ← lib[fn]?
  guard (r.decl.params.length == shape.pattern.length)
  let mut support := []
  let mut digest := r.digest
  let mut todo := (r.paps ++ allTargets shape.pattern).eraseDups
  for _ in [:limits.depth + 2] do
    if todo.isEmpty then break
    let mut next := []
    for i in todo do
      let t ← lib[i]?
      digest := mixHash digest t.digest
      support := (i,t.decl) :: support
      if let .letVal _ (.mkPap j ..) (.ret _) _ := t.decl.body then
        next := j :: next
    todo := next
  return ((digest,shape), ⟨r.decl, ⟨fn,shape.pattern,shape.arity⟩, support⟩)

private def sameSupport : Match Support
  | [], [] => some ⟨rfl⟩
  | (i,d) :: xs, (j,e) :: ys => do
    if h : i = j then
      let ⟨a⟩ ← Frontend.UnitLower.sameDecl d e
      let ⟨b⟩ ← sameSupport xs ys
      return ⟨by rw [h,a,b]⟩
    else none
  | _, _ => none

def sameRequest : Match Request
  | ⟨d,k,s⟩, ⟨e,l,t⟩ => do
    if h : k = l then
      let ⟨a⟩ ← Frontend.UnitLower.sameDecl d e
      let ⟨b⟩ ← sameSupport s t
      return ⟨by rw [h,a,b]⟩
    else none

structure Summary where
  decl : AnfFunDecl
  edges : Array Key

/-- Only misses construct the sparse table and run the actual ANF driver.
Its unresolved edges are numbered locally, independent of the root. -/
def specialize (r : Request) : Option Summary := do
  let n := r.support.foldl (fun n p => max n (p.1 + 1)) 0
  let ds := r.support.foldl (fun a p => a.set! p.1 p.2) (Array.replicate n default)
  let w ← Specialize.worker ds.toList false limits r.decl r.key
  let edges := w.keys.eraseDups
  let d := w.out edges.idxOf
  guard (!expHasApplyN d.body)
  return ⟨d,edges.toArray⟩

/-- A call site picks a local procedure and a subset of the original
dynamic operands. A local self edge always uses slot zero. -/
private abbrev Sites := Array (Nat × List Nat)

private def adapt (sites : Sites) (f : Nat) (xs : List AnfAtom) :
    Option (Nat × List AnfAtom) := do
  let (slot,lanes) ← sites[f]?
  return (slot, ← lanes.mapM fun i => xs[i]?)

mutual
private def bindCalls (sites : Sites) : AnfExp → Option AnfExp
  | .letVal x (.directCall f xs) b rep => do
    let (g,ys) ← adapt sites f xs
    return .letVal x (.directCall g ys) (← bindCalls sites b) rep
  | .letVal _ (.mkPap ..) .. | .letVal _ (.applyN ..) .. | .letVal _ (.dispatch ..) ..
  | .letVal _ (.papData ..) .. => none
  | .letVal x rhs b rep => do return .letVal x rhs (← bindCalls sites b) rep
  | .tailCall f xs => do
    let (g,ys) ← adapt sites f xs
    return .tailCall g ys
  | .jp j ps b e => do return .jp j ps (← bindCalls sites b) (← bindCalls sites e)
  | .ifScalar c l r => do return .ifScalar c (← bindCalls sites l) (← bindCalls sites r)
  | .cases x as d => do
    let arms ← bindArms sites as
    match d with
    | none => return .cases x arms none
    | some b => return .cases x arms (some (← bindCalls sites b))
  | e@(.ret _) | e@(.jmp ..) => some e
  | _ => none

private def bindArms (sites : Sites) : List AnfAlt → Option (List AnfAlt)
  | [] => some []
  | .mk t sc ps b :: bs => do
    return .mk t sc ps (← bindCalls sites b) :: (← bindArms sites bs)
end

private structure Node where
  summary : Row specialize
  slots : Array Nat
  sites : Sites

/-- Intern by the *exact* source ordinal and projected shape within this
graph. Even a collision in a cone digest cannot conflate two vertices. -/
private def discover (spec : Service specialize) (lib : Library)
    (seeds : Array (Nat × StaticArgKey)) (limit : Nat) : Option (Array Node) := do
  guard (seeds.size ≤ limit)
  let mut queue := seeds
  let mut ids : Std.HashMap (Nat × StaticArgKey) Nat := {}
  for i in [:seeds.size] do ids := ids.insert seeds[i]! i
  let mut nodes := #[]
  for i in [:limit] do
    if i == queue.size then break
    let (fn,shape) ← queue[i]?
    let (addr,input) ← request lib fn shape
    let row ← readRow spec addr input
    let mut slots := #[i]
    let mut sites := #[]
    for w in row.output.edges do
      let p ← project lib (← lib[w.fn]?).demand w
      let dest := (w.fn,p.shape)
      let id := ids.getD dest queue.size
      if id == queue.size then
        guard (id < limit)
        ids := ids.insert dest id
        queue := queue.push dest
      let slot := slots.idxOf id
      if slot == slots.size then slots := slots.push id
      sites := sites.push (slot,p.lanes)
    nodes := nodes.push (⟨row,slots,sites⟩ : Node)
  guard (nodes.size == queue.size)
  return nodes

/-! ## Callee-first publication and native relocation -/

structure NativeInput where
  isa : ISA
  decl : AnfFunDecl
  sites : Array (Nat × List Nat)
  imports : List CallABI

def sameNative : Match NativeInput
  | ⟨isa,d,sites,deps⟩, ⟨isa',d',sites',deps'⟩ => do
    if h : isa = isa' ∧ sites = sites' ∧ deps = deps' then
      let ⟨a⟩ ← Frontend.UnitLower.sameDecl d d'
      return ⟨by rw [a,h.1,h.2.1,h.2.2]⟩
    else none

structure Stencil where
  decl : AnfFunDecl
  proc : ProcArtifact

/-- Compile slot zero with exactly the ABI stubs it references. Neither a
change to an unrelated ABI nor a permutation of the final slots forces
re-emission. Self references still reach the backend's loop recognizer. -/
def lower (i : NativeInput) : Option Stencil := do
  let body ← bindCalls i.sites i.decl.body
  let d := {i.decl with body}
  let rt : RuntimeImage := ⟨i.isa, {funcs := Runtime.runtimeFuncs, entryFunc := 0}, []⟩
  let p ← ParallelScc.prepare rt (d :: i.imports.map CallABI.stub).toArray
  return ⟨d, ← p.compile (.inr 0)⟩

private def relocate (slots : Array Nat) (p : ProcArtifact) : Option ProcArtifact := do
  let base := Runtime.runtimeFuncs.size
  let mut patches := #[]
  for f in p.code.fixups do
    let .func i := f.target | failure
    let j ← if i < base then some i else (slots[i-base]?).map (base + ·)
    patches := patches.push {f with target := .func j}
  return {p with code := {p.code with fixups := patches}}

structure Cache where
  workers : Bank specialize := {}
  native : Bank lower := {}

structure Build where
  anf : AnfModule
  workers : Array (Row specialize)
  native : Array (Row lower)
  stencils : List ProcArtifact
  code : CodeBuf

/-- Commit only a complete build. Keep shapes not used by this root, so
alternating between two instantiations does not evict the first one. -/
def Cache.commit (old : Cache) (b : Build) : Cache :=
  ⟨b.workers.foldl (fun bank row => bank.insert row.address row) old.workers,
   b.native.foldl (fun bank row => bank.insert row.address row) old.native⟩

/-- Count exact successful probes for a completed batch outside the hot
path. This includes structural and ABI validation, even for hash hits. -/
def Cache.hits (old : Cache) (b : Build) : Nat × Nat :=
  (b.workers.countP fun row => (probe old.workers sameRequest row.address row.input).isSome,
   b.native.countP fun row => (probe old.native sameNative row.address row.input).isSome)

/-- Runtime creation is a once-per-toolchain operation. All procedure
artifacts share the runtime ordinals used by `lower`. -/
structure Toolchain where
  runtime : RuntimeImage
  frozen : freezeRuntime runtime.isa = some runtime

def toolchain (isa : ISA) : Option Toolchain :=
  match h : freezeRuntime isa with
  | none => none
  | some rt =>
    if e : rt.isa = isa then some ⟨rt,by rw [e,h]⟩ else none

abbrev Imports := Array (Nat × StaticArgKey)

/-- All caller-independent work, including rebinding internal references.
Exports are in request order. The procedure arrays are in SCC order. -/
structure Batch where
  exports : Array Nat
  decls : Array AnfFunDecl := #[]
  workers : Array (Row specialize) := #[]
  native : Array (Row lower) := #[]
  stencils : Array ProcArtifact := #[]

private structure Piece where
  decl : AnfFunDecl
  summary : Row specialize
  native : Row lower
  proc : ProcArtifact

private def Batch.push (b : Batch) (p : Piece) : Batch :=
  {b with decls := b.decls.push p.decl, workers := b.workers.push p.summary
          native := b.native.push p.native, stencils := b.stencils.push p.proc}

private def install (tc : Toolchain) (emit : Service lower) (ordinal : Nat)
    (summary : Row specialize) (sites : Sites) (deps : List CallABI) (slots : Array Nat) :
    Option Piece := do
  let input : NativeInput := {isa := tc.runtime.isa, decl := summary.output.decl, sites, imports := deps}
  let row ← readRow emit summary.address input
  let d := row.output.decl
  let body := Relocate.edit (fun j => slots[j]!) d.body
  -- The trace names a local slot. Give distinct instantiations their
  -- final worker ordinals only after deciding the global layout.
  let w := summary.input.key
  let name := if w = plain w.fn w.arity then d.name
    else summary.input.decl.name ++ "_spec_" ++ toString ordinal
  return ⟨{d with name,body},summary,row,← relocate slots row.output.proc⟩

private abbrev Schedule := (Nat → Option Piece) → List Nat → List (Option Piece)

/-- Once ABIs and positions are fixed the frames are independent. Avoid
task creation for small cones, and gather in the original SCC order. -/
private def schedule : Schedule := fun f ids =>
  taskMap (min 4 (1 + ids.length / 128)) f ids

private theorem schedule_eq : schedule = List.map := by
  funext f ids
  exact taskMap_eq _ f ids

private def closeCone (jobs : Schedule) (spec : Service specialize) (emit : Service lower)
    (tc : Toolchain) (lib : Library) (seeds : Imports) (limit : Nat) : Option Batch := do
  let nodes ← discover spec lib seeds limit
  guard (nodes.size + Runtime.runtimeFuncs.size ≤ 65535)
  let graph := nodes.map fun n => n.slots.extract 1 n.slots.size
  let dag ← tarjan graph
  guard (topoCheck graph dag)
  let order := dag.members.flatten.map UInt32.toNat
  let mut pos := Array.replicate nodes.size 0
  for i in [:order.size] do pos := Delta.write pos (order[i]!,i)
  let assemble := fun (i : Nat) => do
    let n ← nodes[i]?
    -- Peer ABIs are known before the first member of a cycle is emitted.
    let deps ← graph[i]!.toList.mapM fun j => do
      return CallABI.ofDecl (← nodes[j]?).summary.output.decl
    let slots ← n.slots.mapM fun j => pos[j]?
    install tc emit pos[i]! n.summary n.sites deps slots
  let mut batch : Batch := {exports := pos.extract 0 seeds.size}
  for piece in jobs assemble order.toList do batch := batch.push (← piece)
  return batch

private def finish (tc : Toolchain) (batch : Batch) (entry : Nat) : Option Build := do
  let ps := batch.stencils.toList
  let code ← stitchProcArtifacts (tc.runtime.templates ++ ps)
  return ⟨⟨batch.decls.toList,entry⟩,batch.workers,batch.native,ps,code⟩

private def publish (jobs : Schedule) (spec : Service specialize) (emit : Service lower)
    (tc : Toolchain) (lib : Library) (root limit : Nat) : Option Build := do
  let ar := (← lib[root]?).decl.params.length
  let batch ← closeCone jobs spec emit tc lib #[(root,⟨inputs ar,ar⟩)] limit
  finish tc batch (← batch.exports[0]?)

/-- Cache-free reference. Run every reachable symbolic trace and compile
every local ABI frame afresh, including RC, SSA and native emission. -/
def wholeCone (tc : Toolchain) (lib : Library) (root : Nat) (limit := 65535) :=
  publish List.map (cold specialize) (cold lower) tc lib root limit

def modularSpec (cache : Cache) (tc : Toolchain) (lib : Library) (root : Nat)
    (limit := 65535) :=
  publish schedule (reuse cache.workers sameRequest) (reuse cache.native sameNative) tc lib root limit

/-- Equality includes failure, all declarations and their order, both
kinds of saved row, unresolved procedure stencils, and the patched image.
No cache provenance, hash injectivity or well-formedness premise. -/
theorem build_eq (cache : Cache) (tc : Toolchain) (lib : Library) (root limit : Nat) :
    modularSpec cache tc lib root limit = wholeCone tc lib root limit := by
  unfold modularSpec wholeCone
  rw [schedule_eq, reuse_eq, reuse_eq]

/-- In particular a hit is indistinguishable at *the same fuel*. No
existential rescaling of the pure interpreter's budget is needed. -/
theorem modularSpec_eq_wholeCone (cache : Cache) (tc : Toolchain) (lib : Library)
    (root limit : Nat) :
    let warm := modularSpec cache tc lib root limit
    let fresh := wholeCone tc lib root limit
    warm.map Build.anf = fresh.map Build.anf ∧
    warm.map Build.stencils = fresh.map Build.stencils ∧
    warm.map Build.code = fresh.map Build.code ∧
    ∀ fuel args, (warm.bind fun b => evalPureModule fuel b.anf args) =
      (fresh.bind fun b => evalPureModule fuel b.anf args) := by
  rw [build_eq]
  exact ⟨rfl,rfl,rfl,fun _ _ => rfl⟩

/-! ## Immutable toolchain sessions

A batch hit skips even the per-worker probes. Index this second level by
the actual library and target in the type, and by the ordered, exact
import shapes at runtime. After a source edit start a new session with
the old per-worker cache. It will validate the affected rows separately.
-/

private def freshBatch (tc : Toolchain) (lib : Library) (imports : Imports) :=
  closeCone List.map (cold specialize) (cold lower) tc lib imports 65534

structure SavedBatch (tc : Toolchain) (lib : Library) where
  imports : Imports
  batch : Batch
  valid : freshBatch tc lib imports = some batch

/-- Table-dependent workers (notably curried dictionary methods) can
    travel together only with the exact source and root order. -/
structure ClosedGraph where
  source : AnfModule
  roots : List Nat
  bundle : Specialize.Bundle source
  valid : Specialize.build source roots {} = some bundle
  routes : Std.HashMap String Address

/-- A deferred session leaves the target open until after the production
    ownership, runtime slicing and region passes. Retain proof-carrying
    symbolic workers so that the final linker can use either native ABI. -/
structure DirectBank where
  rows : Std.HashMap Address (DirectRow {}) := {}
  graph : Option ClosedGraph := none

structure Session (tc : Option Toolchain) (lib : Library) where
  cache : Cache := {}
  batches : Std.HashMap Imports (tc.elim Empty (fun t => SavedBatch t lib)) := {}
  direct : DirectBank := {}

variable {tc : Toolchain} {lib : Library}

private abbrev Resolver (tc : Toolchain) (lib : Library) :=
  (imports : Imports) → Option {b // freshBatch tc lib imports = some b}

private def Session.resolve (s : Session (some tc) lib) : Resolver tc lib := fun imports => do
  if let some row := s.batches[imports]? then
    if h : row.imports = imports then return ⟨row.batch,h ▸ row.valid⟩
  let b := closeCone schedule (reuse s.cache.workers sameRequest) (reuse s.cache.native sameNative)
    tc lib imports 65534
  have ok : b = freshBatch tc lib imports := by
    unfold b freshBatch
    rw [schedule_eq,reuse_eq,reuse_eq]
  return ← ok ▸ checked b

private theorem checked_cast {a b : Option O} (h : a = b) :
    (h ▸ checked a : Option {v // b = some v}) = checked b := by
  cases h
  rfl

private theorem Session.resolve_eq (s : Session (some tc) lib) :
    s.resolve = fun imports => checked (freshBatch tc lib imports) := by
  funext imports
  unfold resolve
  split
  · split
    · exact complete _
    · simp [checked_cast]
  · simp [checked_cast]

structure EntryBuild (tc : Toolchain) (lib : Library) where
  build : Build
  saved : Option (SavedBatch tc lib)

/-- Suspend the root at its projected import boundary. If the library
would call back into the new entry (e.g. via a PAP) it cannot form a
standalone batch. In that case close the combined SCC graph instead. -/
private def entryWith (jobs : Schedule) (spec : Service specialize) (emit : Service lower)
    (tc : Toolchain) (lib : Library) (resolve : Resolver tc lib) (d : AnfFunDecl) :
    Option (EntryBuild tc lib) := do
  let src ← appendEntry lib d
  let ar := d.params.length
  let (addr,input) ← request src lib.size ⟨inputs ar,ar⟩
  let summary ← readRow spec addr input
  let mut imports : Imports := #[]
  let mut sites : Sites := #[]
  for w in summary.output.edges do
    let p ← project src (← src[w.fn]?).demand w
    let dest := (w.fn,p.shape)
    let slot := imports.idxOf dest
    if slot == imports.size then imports := imports.push dest
    sites := sites.push (slot+1,p.lanes)
  let some ⟨batch,valid⟩ := resolve imports
    | return ⟨← publish jobs spec emit tc src lib.size 65535, none⟩
  let entry := batch.decls.size
  guard (entry + 1 + Runtime.runtimeFuncs.size ≤ 65535)
  let deps ← batch.exports.toList.mapM fun i => do return CallABI.ofDecl (← batch.decls[i]?)
  let piece ← install tc emit entry summary sites deps (#[entry] ++ batch.exports)
  return ⟨← finish tc (batch.push piece) entry, some ⟨imports,batch,valid⟩⟩

def Session.compile (s : Session (some tc) lib) (d : AnfFunDecl) :=
  entryWith schedule (reuse s.cache.workers sameRequest) (reuse s.cache.native sameNative) tc lib s.resolve d

def wholeConeEntry (tc : Toolchain) (lib : Library) (d : AnfFunDecl) :=
  entryWith List.map (cold specialize) (cold lower) tc lib (fun k => checked (freshBatch tc lib k)) d

/-- The fast path can skip the entire imported graph. The reference runs
all traces and emits all stencils on every entry, with no stores. -/
theorem Session.compile_eq_wholeCone (s : Session (some tc) lib) (d : AnfFunDecl) :
    s.compile d = wholeConeEntry tc lib d := by
  unfold compile wholeConeEntry
  rw [schedule_eq, reuse_eq, reuse_eq, resolve_eq]

def Session.commit (s : Session (some tc) lib) (result : EntryBuild tc lib) : Session (some tc) lib :=
  match result.saved with
  | none => {s with cache := s.cache.commit result.build}
  | some batch =>
    if s.batches.contains batch.imports then
      -- Only the root is new. Do not rewrite the whole worker store.
      match result.build.workers.back?, result.build.native.back? with
      | some w, some n => {s with cache := {
          workers := s.cache.workers.insert w.address w
          native := s.cache.native.insert n.address n }}
      | _, _ => s
    else {s with cache := s.cache.commit result.build, batches := s.batches.insert batch.imports batch}

end Sinter.Core.ModularSpec
