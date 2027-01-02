-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationGraph
import Sinter.Core.Transport
import Std.Data.TreeMap.Lemmas

/-!
# Interprocedural observation flow

This analysis concerns logical value demands before ownership elaboration.
A dead value does not authorize erasing its producer, exceptions, transfers
of ownership or reads of a physical snapshot. The output is a checked
upper bound on the constraints extracted from this exact graph.

A call site has a local client. The callee also has an aggregate client,
formed by joining every direct site and any public or indirect use. Keeping
the two separate lets a planner propose a private worker even if the public
one must retain its entire result.
-/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationFlow
open ObservationGraph

/-- Top distinguishes escape from any finite mask. Fields are zero-based.
    Tag and field demand are independent. A read beyond bit 63 escapes. -/
structure Demand where
  whole : Bool := false
  tag : Bool := false
  fields : UInt64 := 0
  deriving Repr, DecidableEq, Inhabited

namespace Demand
def all : Demand := {whole := true,tag := true,fields := ~~~0}
def dead (d : Demand) : Bool := !d.whole && !d.tag && d.fields == 0
def bit (i : Nat) : UInt64 := 1 <<< i.toUInt64
def field (i : Nat) : Demand := if i < 64 then {fields := bit i} else all
def needs (d : Demand) (i : Nat) : Bool :=
  d.whole || (i < 64 && !(d.fields &&& bit i == 0))
def merge (a b : Demand) : Demand :=
  ⟨a.whole || b.whole, a.tag || b.tag, a.fields ||| b.fields⟩
def Below (a b : Demand) : Prop := a.merge b = b
instance (a b : Demand) : Decidable (a.Below b) := inferInstanceAs (Decidable (_ = _))

variable {a b c : Demand}

theorem Below.refl (a : Demand) : a.Below a := by
  cases a; simp [Below,merge]

theorem Below.trans (h : a.Below b) (k : b.Below c) : a.Below c := by
  have assoc (x y z : Demand) : (x.merge y).merge z = x.merge (y.merge z) := by
    simp [merge,Bool.or_assoc,UInt64.or_assoc]
  change a.merge b = b at h
  change b.merge c = c at k
  change a.merge c = c
  exact (congrArg (Demand.merge a) k.symm).trans (by rw [← assoc,h,k])

theorem Below.alive (h : a.Below b) (live : a.dead = false) : b.dead = false := by
  rw [← show a.merge b = b from h]
  cases dead' : (a.merge b).dead
  · rfl
  have : a.dead = true := by
    simp [dead,merge,UInt64.or_eq_zero_iff] at dead' ⊢
    grind
  exact this.symm.trans live

theorem Below.needs (h : a.Below b) (i : Nat) (req : a.needs i) : b.needs i := by
  rw [← show a.merge b = b from h]
  simp [Demand.needs,merge] at req ⊢
  rcases req with w | ⟨lt,nonzero⟩
  · exact .inl (.inl w)
  · refine .inr ⟨lt,fun eq => nonzero ?_⟩
    rw [← UInt64.toNat_inj,UInt64.toNat_and,UInt64.toNat_or,Nat.and_or_distrib_right] at eq
    simp [← UInt64.toNat_inj,UInt64.toNat_and] at eq ⊢
    exact eq.1

theorem Below.whole (h : all.Below b) : b = all := by
  rw [← show all.merge b = b from h]
  simp [merge,all,← UInt64.toBitVec_inj,UInt64.toBitVec_or,UInt64.toBitVec_not]

theorem empty (d : Demand) : Below {} d := by
  cases d; simp [Below,merge]

end Demand

/-- Information flows from the user of a value back to its definition.
    Constructor assembly and projection are dual directions. The mask
    covers only the outer layer, so retain the entire child when required. -/
inductive Pull where
  | copy
  | project (index : Nat)
  | embed (index : Nat)
  deriving Repr, Inhabited

def Pull.apply (p : Pull) (d : Demand) : Demand :=
  match p with
  | .copy => d
  | .project i => if d.dead then {} else .field i
  | .embed i => if d.needs i then .all else {}

theorem Pull.monotone (p : Pull) {a b : Demand} (h : a.Below b) :
    (p.apply a).Below (p.apply b) := by
  cases p with
  | copy => exact h
  | project i =>
    cases live : a.dead with
    | true => simpa only [apply,live,ite_true] using
        Demand.empty ((Pull.project i).apply b)
    | false => simp [apply,live,h.alive live,Demand.Below.refl]
  | embed i =>
    by_cases need : a.needs i = true
    · simp [apply,need,h.needs i need,Demand.Below.refl]
    · simpa [apply,need] using Demand.empty ((Pull.embed i).apply b)

/-- A result slot follows all graph binding slots. The same vertices
    serve the worklist, checker and the proof of closure. -/
def resultId (g : Graph) (fn : Nat) := g.bindings.size + fn

structure Arc where
  src : Nat
  dst : Nat
  pull : Pull := .copy
  deriving Repr, Inhabited

structure Problem where
  size : Nat
  seeds : Array (Nat × Demand) := #[]
  arcs : Array Arc := #[]
  deriving Inhabited

private def Problem.seed (p : Problem) (i : Nat) (d : Demand) : Problem :=
  {p with seeds := p.seeds.push (i,d)}

private def Problem.edge (p : Problem) (src dst : Nat) (pull : Pull := .copy) : Problem :=
  {p with arcs := p.arcs.push ⟨src,dst,pull⟩}

def callId (g : Graph) (c : Call) := c.result.getD (resultId g c.caller)

private def Problem.use (p : Problem) (g : Graph) (id : Nat) (b : Binding) (u : Use) : Problem :=
  match u.role with
  | .alias x => p.edge x id
  | .returned => p.edge (resultId g b.owner) id
  | .call c i =>
    let param := do
      let call ← g.calls[c]?
      let args ← g.formals[call.callee]?
      args[i]?
    match param with
    | some x => p.edge x id
    | none => p.seed id .all
  | .jump j i =>
    let param := do
      let jump ← g.jumps[j]?
      let join ← g.joins[jump.target]?
      join.params[i]?
    match param with
    | some x => p.edge x id
    | none => p.seed id .all
  | .cases | .read none .. => p.seed id {tag := true}
  | .read (some i) x _ | .proj i x => p.edge x id (.project i)
  | .field i x => p.edge x id (.embed i)
  | .branch | .capture | .other => p.seed id .all

private def bindingConstraints (g : Graph) : Problem := Id.run do
  let mut p : Problem := {size := g.bindings.size + g.formals.size}
  for h : i in [:g.bindings.size] do
    let b := g.bindings[i]
    if let .arm _ j (.value x) := b.kind then
      p := p.edge i x (.project j)
    for u in b.uses do
      p := p.use g i b u
  return p

def openResult (g : Graph) (fn : Nat) : Bool :=
  g.dynamicCalls || g.exposed[fn]?.getD true

def constraints (g : Graph) : Problem :=
  let p := bindingConstraints g
  let roots := (Array.range g.formals.size).filterMap fun i =>
    if openResult g i then some (resultId g i,Demand.all) else none
  let calls := g.calls.map fun c => Arc.mk (callId g c) (resultId g c.callee) .copy
  ⟨p.size,p.seeds ++ roots,p.arcs ++ calls⟩

abbrev Values := Array Demand

/-- Outside the solved table, never infer absence. -/
def lookup (v : Values) (i : Nat) : Demand := v[i]?.getD .all

def Problem.check (p : Problem) (v : Values) : Bool :=
  v.size == p.size &&
  p.seeds.all (fun (i,d) => i < v.size && decide (d.Below (lookup v i))) &&
  p.arcs.all (fun a => a.src < v.size && a.dst < v.size &&
    decide ((a.pull.apply (lookup v a.src)).Below (lookup v a.dst)))

/-- Finite paths include arbitrary traversals of recursive back edges. -/
inductive Requires (p : Problem) : Nat → Demand → Prop where
  | seed {i d} : (i,d) ∈ p.seeds → Requires p i d
  | step {e d} : e ∈ p.arcs → Requires p e.src d → Requires p e.dst (e.pull.apply d)

theorem Problem.edge_closed {p : Problem} {v : Values} (closed : p.check v)
    {e : Arc} (mem : e ∈ p.arcs) :
    (e.pull.apply (lookup v e.src)).Below (lookup v e.dst) := by
  simp only [check,Bool.and_eq_true,Array.all_eq_true,decide_eq_true_eq] at closed
  obtain ⟨k,hk,eq⟩ := Array.mem_iff_getElem.mp mem
  have sat := closed.2 k hk
  rw [eq] at sat
  exact sat.2

theorem Problem.covers {p : Problem} {v : Values} (closed : p.check v)
    {i : Nat} {d : Demand} (path : Requires p i d) : d.Below (lookup v i) := by
  induction path with
  | seed mem =>
    simp only [check,Bool.and_eq_true,Array.all_eq_true,decide_eq_true_eq] at closed
    obtain ⟨k,hk,eq⟩ := Array.mem_iff_getElem.mp mem
    have sat := closed.1.2 k hk
    rw [eq] at sat
    exact sat.2
  | step mem _ ih => exact (Pull.monotone _ ih).trans (edge_closed closed mem)

private structure State (α : Type) where
  value : Array α
  pending : List Nat := []

section
variable {α : Type} [BEq α]

@[inline] private def State.raise (s : State α) (merge : α → α → α) (id : Nat) (d : α) : State α :=
  match s.value[id]? with
  | none => s
  | some old =>
    let next := merge old d
    if old == next then s
    else ⟨s.value.setIfInBounds id next, id::s.pending⟩

@[specialize] private def propagate (next : Array (Array Arc)) (merge : α → α → α)
    (transfer : Pull → α → α) : Nat → State α → Option (Array α)
  | 0, _ => none
  | fuel+1, ⟨v,pending⟩ =>
    match pending with
    | [] => some v
    | i::todo => do
      let d ← v[i]?
      let s := (next[i]?.getD #[]).foldl (init := State.mk v todo) fun st e =>
        st.raise merge e.dst (transfer e.pull d)
      propagate next merge transfer fuel s

/-- Both directions share the bounded worklist. The checker for each
    domain is independent of the processing order and the fuel bound. -/
@[inline] def worklist (size height : Nat) (arcs : Array Arc) (seeds : Array (Nat × α))
    (bot : α) (merge : α → α → α) (transfer : Pull → α → α) : Option (Array α) :=
  let next := arcs.foldl (init := Array.replicate size (#[] : Array Arc)) fun adj a =>
    adj.modify a.src (·.push a)
  let s := seeds.foldl (init := State.mk (Array.replicate size bot) []) fun st (id,d) =>
    st.raise merge id d
  propagate next merge transfer (height*size+1) s

end

/-- Each strict insertion sets at least one of 66 bits. A budget miss
    or an unchecked edge cannot yield a usable partial solution. -/
def Problem.solve? (p : Problem) : Option {v : Values // p.check v} := do
  let v ← worklist p.size 66 p.arcs p.seeds {} Demand.merge Pull.apply
  if h : p.check v then some ⟨v,h⟩ else none

structure Solution where
  graph : Graph
  values : Values
  valid : graph.valid = true
  checked : (constraints graph).check values = true

def solve? (g : Graph) : Option Solution := do
  if h : g.valid then
    let v ← (constraints g).solve?
    return ⟨g,v.1,h,v.2⟩
  else none

def infer? (m : AnfModule) (exports : List Nat := []) : Option Solution :=
  solve? (build m exports)

namespace Solution

def binding (s : Solution) (id : Nat) : Demand :=
  if id < s.graph.bindings.size then lookup s.values id else .all

def result (s : Solution) (fn : Nat) : Demand :=
  lookup s.values (resultId s.graph fn)

def formal (s : Solution) (fn index : Nat) : Demand :=
  ((s.graph.formals[fn]?.bind (·[index]?)).map s.binding).getD .all

/-- The demand at this occurrence, before joining other callers. -/
def call (s : Solution) (id : Nat) : Demand :=
  (s.graph.calls[id]?.map fun c => lookup s.values (callId s.graph c)).getD .all

theorem covers (s : Solution) {i : Nat} {d : Demand}
    (path : Requires (constraints s.graph) i d) : d.Below (lookup s.values i) :=
  Problem.covers s.checked path

/-- All bindings of a name count, including shadowed uses. -/
def observesBy {α : Type} (s : Solution) (key : Binding → α) (x : α) (d : Demand) : Prop :=
  ∃ (i : Nat) (b : Binding), s.graph.bindings[i]? = some b ∧ key b = x ∧
    Requires (constraints s.graph) i d

section
variable {α : Type} [Ord α] (key : Binding → α)

private def recordShell (s : Solution) (m : Std.TreeMap α Bool) (i : Nat) :=
  match s.graph.bindings[i]? with
  | none => m
  | some b => m.insert (key b) (m[key b]?.getD true && !(lookup s.values i).whole)

/-- Index all bindings once per body. Missing names are refused and
    one whole use blocks every shadowed binding of that name. -/
def shellsBy (s : Solution) :=
  (List.range s.graph.bindings.size).foldl (s.recordShell key) {}

variable [Std.TransCmp (compare (α := α))] [Std.LawfulEqCmp (compare (α := α))]

private theorem blocked (s : Solution) {x : α} (is : List Nat) (m : Std.TreeMap α Bool)
    (h : m[x]? = some false) : (is.foldl (s.recordShell key) m)[x]? = some false := by
  induction is generalizing m with
  | nil => exact h
  | cons i is ih =>
    apply ih
    unfold recordShell
    split
    · exact h
    · next b _ =>
      by_cases e : key b = x <;>
        simp [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq,e,h]

private theorem whole_blocked (s : Solution) {i : Nat} {b : Binding}
    (atSite : s.graph.bindings[i]? = some b) (whole : (lookup s.values i).whole = true)
    (is : List Nat) (m : Std.TreeMap α Bool) (mem : i ∈ is) :
    (is.foldl (s.recordShell key) m)[key b]? = some false := by
  induction is generalizing m with
  | nil => contradiction
  | cons j is ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · rw [List.foldl_cons]
      apply s.blocked key is
      simp [recordShell,atSite,Std.TreeMap.getElem?_insert,whole]
    · exact ih _ later

theorem shellsBy_backward (s : Solution) {x : α} (ok : ((s.shellsBy key)[x]?).getD false = true) :
    Core.Transport.backward (s.observesBy key) (fun d => d.whole = false) x := by
  rintro d ⟨i,b,atSite,rfl,path⟩
  have hi := (Array.getElem?_eq_some_iff.mp atSite).choose
  have bound : (lookup s.values i).whole = false := by
    apply Bool.eq_false_iff.mpr
    intro whole
    have denial : (s.shellsBy key)[key b]? = some false :=
      s.whole_blocked key atSite whole _ _ (List.mem_range.mpr hi)
    simp [denial] at ok
  have eq := congrArg Demand.whole (s.covers path : d.merge (lookup s.values i) = _)
  simpa [Demand.merge,bound] using eq

end

def observes (s : Solution) := s.observesBy Binding.name
def shells (s : Solution) := s.shellsBy Binding.name
def privateShell (s : Solution) (x : AnfVar) := (s.shells[x]?).getD false

theorem privateShell_backward (s : Solution) {x : AnfVar} (ok : s.privateShell x = true) :
    Core.Transport.backward s.observes (fun d => d.whole = false) x :=
  s.shellsBy_backward Binding.name ok

theorem privateShell_forward (s : Solution) :
    ∀ d, Core.Transport.forward s.observes (fun x => s.privateShell x = true) d →
      d.whole = false :=
  (Core.Transport.adjunction ..).mpr (fun _ h => s.privateShell_backward h)

theorem no_hidden_use (s : Solution) {i j : Nat} {d : Demand}
    (path : Requires (constraints s.graph) i d) (needed : d.needs j) :
    (lookup s.values i).needs j := (s.covers path).needs _ needed

/-- The public implementation must answer at least the questions asked
    at every direct occurrence, including a forwarded tail return. -/
theorem call_below_result (s : Solution) {id : Nat} {c : Call}
    (atSite : s.graph.calls[id]? = some c) :
    (s.call id).Below (s.result c.callee) := by
  have mem : Arc.mk (callId s.graph c) (resultId s.graph c.callee) .copy ∈
      (constraints s.graph).arcs :=
    Array.mem_append.mpr (.inr (Array.mem_map.mpr ⟨c,Array.mem_of_getElem? atSite,rfl⟩))
  rw [call,atSite]
  exact Problem.edge_closed s.checked mem

theorem open_result_whole (s : Solution) {fn : Nat} (idx : fn < s.graph.formals.size)
    (h : openResult s.graph fn) : s.result fn = .all := by
  have mem : (resultId s.graph fn,Demand.all) ∈ (constraints s.graph).seeds :=
    Array.mem_append.mpr (.inr (Array.mem_filterMap.mpr ⟨fn,Array.mem_range.mpr idx,
      by simp only [h,ite_true]⟩))
  exact (s.covers (.seed mem)).whole

end Solution

end Sinter.Perceus.ObservationFlow
