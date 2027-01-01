-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationFlow

/-!
Nested questions on the exact graph used by ObservationFlow. Paths are
zero based. A whole subtree answers every question beneath it. A tag
answers only a tag question at that path. Keep each occurrence separate
from the union of all the callee's clients.

The worklist is speculative. Check closure over *uncapped* transfers,
including back edges, before publishing a solution. This proves coverage
of graph demands, leaving effects, ownership and replacement proofs to
the consumer.
-/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationPaths
open ObservationGraph
open ObservationFlow (Arc Pull Problem constraints callId resultId worklist)

abbrev Path := List Nat

structure Demand where
  paths : List Path := []
  tags : List Path := []
  deriving Repr, DecidableEq, Inhabited

namespace Demand

def all : Demand := {paths := [[]]}
def whole (d : Demand) : Bool := [] ∈ d.paths
def dead (d : Demand) : Bool := d.paths.isEmpty && d.tags.isEmpty

/-- A single nonempty subtree with no independent tag obligations. -/
def single? (d : Demand) : Option Path :=
  match d.paths, d.tags with
  | [i::p], [] => some (i::p)
  | _, _ => none

/-- The shared extractor seeds only whole and tag. Treat any other
    nonzero mask as a request for the entire value. -/
def seed (d : ObservationFlow.Demand) : Demand :=
  if d.whole || d.fields != 0 then all
  else if d.tag then {tags := [[]]} else {}

private def strip (i : Nat) : Path → Option Path
  | [] => none
  | j::p => if i = j then some p else none

def pull (op : Pull) (d : Demand) : Demand :=
  match op with
  | .copy => d
  | .project i => ⟨d.paths.map (i :: ·), d.tags.map (i :: ·)⟩
  | .embed i =>
    if d.whole then all else ⟨d.paths.filterMap (strip i),d.tags.filterMap (strip i)⟩

def width := 16
def depth := 6

/-- Keep old elements in place so redundant events cannot reorder a
    pending value. Strict increases add a question or widen to top.
    A path-growing recursive cycle therefore has a finite budget. -/
def merge (d e : Demand) : Demand := Id.run do
  if d.whole || e.whole then return all
  let add := fun (xs : List Path) p => if xs.contains p then xs else p::xs
  let paths := e.paths.foldl add d.paths
  let tags := e.tags.foldl add d.tags
  if paths.length + tags.length > width || paths.any (·.length > depth) ||
      tags.any (·.length > depth) then return all
  return ⟨paths,tags⟩

/-- A sufficient, deliberately inexpensive inclusion test. -/
def below (d e : Demand) : Bool :=
  e.whole || (d.paths.all e.paths.contains && d.tags.all e.tags.contains)

/-- A whole leaf covers its entire subtree, including all nested tags. -/
inductive Answers (d : Demand) : Path → Bool → Prop where
  | subtree {p : Path} (q : Path) (tag : Bool) : p ∈ d.paths → Answers d (p ++ q) tag
  | tag {p : Path} : p ∈ d.tags → Answers d p true

theorem answers_whole {d : Demand} (h : d.whole) (p : Path) (t : Bool) : d.Answers p t :=
  .subtree (p := []) p t (by simpa [whole] using h)

theorem Answers.mono {d e : Demand} {p : Path} {t : Bool} (h : d.Answers p t)
    (ok : d.below e) : e.Answers p t := by
  simp only [below,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,
    List.contains_iff_mem] at ok
  rcases ok with w | ⟨a,b⟩
  · exact answers_whole w p t
  cases h with
  | subtree q _ mem => exact .subtree q _ (a _ mem)
  | tag mem => exact .tag (b _ mem)

theorem Answers.project {d : Demand} {p : Path} {t : Bool} (h : d.Answers p t) (i : Nat) :
    (pull (.project i) d).Answers (i::p) t := by
  cases h with
  | @subtree p q _ mem =>
    exact .subtree (p := i::p) q _ (List.mem_map.mpr ⟨p,mem,rfl⟩)
  | @tag p mem => exact .tag (List.mem_map.mpr ⟨p,mem,rfl⟩)

theorem Answers.embed {d : Demand} {i : Nat} {p : Path} {t : Bool}
    (h : d.Answers (i::p) t) : (pull (.embed i) d).Answers p t := by
  simp only [pull]
  split
  · exact answers_whole (d := all) rfl p t
  next narrow =>
    generalize he : i::p = xs at h
    cases h with
    | @subtree a q _ mem =>
      cases a with
      | nil => exact False.elim (narrow (by simpa [whole] using mem))
      | cons j a =>
        simp only [List.cons_append,List.cons.injEq] at he
        rw [he.2]
        exact .subtree (p := a) q _ (List.mem_filterMap.mpr
          ⟨j::a,mem,by simp [strip,he.1]⟩)
    | @tag a mem =>
      rw [← he] at mem
      exact .tag (List.mem_filterMap.mpr ⟨i::p,mem,by simp [strip]⟩)

theorem Answers.single_covers {d : Demand} {chosen p : Path} {t : Bool}
    (h : d.Answers p t) (one : d.single? = some chosen) :
    ∃ suffix, p = chosen ++ suffix := by
  unfold single? at one
  split at one
  next i ps fields tags =>
    cases one
    cases h with
    | @subtree a q _ mem =>
      rw [fields,List.mem_singleton] at mem
      exact ⟨q, by rw [mem]⟩
    | tag mem => simp [tags] at mem
  next => contradiction

theorem Answers.root {d : Demand} (h : d.Answers [] false) : d.whole := by
  generalize he : ([] : Path) = p at h
  cases h with
  | @subtree a q _ mem =>
    have ha := (List.append_eq_nil_iff.mp he.symm).1
    simpa [whole,ha] using mem

end Demand

abbrev Values := Array Demand
def lookup (v : Values) (i : Nat) : Demand := v[i]?.getD .all

def check (p : Problem) (v : Values) : Bool :=
  v.size == p.size &&
  p.seeds.all (fun (i,d) => i < v.size && (Demand.seed d).below (lookup v i)) &&
  p.arcs.all (fun a => a.src < v.size && a.dst < v.size &&
    (Demand.pull a.pull (lookup v a.src)).below (lookup v a.dst))

/-- Concrete path propagation never truncates, regardless of the
    abstract limits used to search for a postfixed point. -/
inductive Follows : Pull → Path → Path → Prop where
  | copy (p) : Follows .copy p p
  | project (i p) : Follows (.project i) p (i::p)
  | embed (i p) : Follows (.embed i) (i::p) p

theorem Follows.answers {op : Pull} {a b : Path} {t : Bool} {d : Demand}
    (f : Follows op a b) (h : d.Answers a t) : (Demand.pull op d).Answers b t := by
  cases f with
  | copy => exact h
  | project i _ => exact h.project i
  | embed => exact h.embed

inductive Requires (p : Problem) : Nat → Path → Bool → Prop where
  | seed {i d path tag} : (i,d) ∈ p.seeds → (Demand.seed d).Answers path tag →
      Requires p i path tag
  | step {e a b tag} : e ∈ p.arcs → Requires p e.src a tag → Follows e.pull a b →
      Requires p e.dst b tag

theorem edge_closed {p : Problem} {v : Values} (ok : check p v) {e : Arc}
    (mem : e ∈ p.arcs) :
    (Demand.pull e.pull (lookup v e.src)).below (lookup v e.dst) := by
  simp only [check,Bool.and_eq_true,Array.all_eq_true] at ok
  obtain ⟨k,hk,eq⟩ := Array.mem_iff_getElem.mp mem
  have sat := ok.2 k hk
  rw [eq] at sat
  exact sat.2

theorem covers {p : Problem} {v : Values} (ok : check p v) {i path tag}
    (req : Requires p i path tag) : (lookup v i).Answers path tag := by
  induction req with
  | seed mem ans =>
    simp only [check,Bool.and_eq_true,Array.all_eq_true] at ok
    obtain ⟨k,hk,eq⟩ := Array.mem_iff_getElem.mp mem
    have sat := ok.1.2 k hk
    rw [eq] at sat
    exact ans.mono sat.2
  | step mem _ follows ih =>
    exact (follows.answers ih).mono (edge_closed ok mem)

def solveProblem? (p : Problem) : Option {v : Values // check p v} := do
  let seeds := p.seeds.map fun (i,d) => (i,Demand.seed d)
  let v ← worklist p.size (Demand.width + 1) p.arcs seeds {} Demand.merge Demand.pull
  if h : check p v then some ⟨v,h⟩ else none

structure Solution where
  graph : Graph
  values : Values
  valid : graph.valid = true
  checked : check (constraints graph) values = true

def solve? (g : Graph) : Option Solution := do
  if h : g.valid then
    let v ← solveProblem? (constraints g)
    return ⟨g,v.1,h,v.2⟩
  else none

def infer? (m : AnfModule) (exports : List Nat := []) : Option Solution :=
  solve? (build m exports)

/-- Interpret a concrete question using the pure ANF reader. An invalid
    projection remains a miss, including after splitting a path. -/
def observe : Path → Bool → PureVal → Option PureVal
  | [], false, x => some x
  | [], true, x => evalPureRhs 1 [] [(0,x)] (.readResult 0 none false)
  | i::p, t, x => (evalPureRhs 1 [] [(0,x)] (.projField 0 i)).bind (observe p t)

theorem observe_append (a b : Path) (t : Bool) (x : PureVal) :
    observe (a ++ b) t x = (observe a false x).bind (observe b t) := by
  induction a generalizing x with
  | nil => rfl
  | cons i a ih =>
    simp only [List.cons_append,observe]
    cases evalPureRhs 1 [] [(0,x)] (.projField 0 i) with
    | none => rfl
    | some v => exact ih v

/-- Both field operations contributing a project edge have the same
    denotation, independent of the physical slot hint. -/
theorem observe_field {env : PureEnv} {a : AnfVar} {x : PureVal}
    (found : env.lookup? a = some x) (fuel : Nat) (ds : List AnfFunDecl)
    (i : Nat) (raw : Bool) :
    evalPureRhs (fuel+1) ds env (.projField a i) = observe [i] false x ∧
    evalPureRhs (fuel+1) ds env (.readResult a (some i) raw) = observe [i] false x := by
  cases x <;> simp [observe,evalPureRhs,found] <;> rfl

theorem observe_tag {env : PureEnv} {a : AnfVar} {x : PureVal}
    (found : env.lookup? a = some x) (fuel : Nat) (ds : List AnfFunDecl) (raw : Bool) :
    evalPureRhs (fuel+1) ds env (.readResult a none raw) = observe [] true x := by
  simp only [observe,evalPureRhs,found]
  rfl

namespace Solution
def binding (s : Solution) (i : Nat) : Demand :=
  if i < s.graph.bindings.size then lookup s.values i else .all
def formal (s : Solution) (fn index : Nat) : Demand :=
  ((s.graph.formals[fn]?.bind (·[index]?)).map s.binding).getD .all
def result (s : Solution) (fn : Nat) : Demand :=
  lookup s.values (resultId s.graph fn)
def call (s : Solution) (id : Nat) : Demand :=
  (s.graph.calls[id]?.map fun c => lookup s.values (callId s.graph c)).getD .all

theorem covers (s : Solution) {i path tag}
    (req : Requires (constraints s.graph) i path tag) :
    (lookup s.values i).Answers path tag :=
  ObservationPaths.covers s.checked req

/-- Every question at a selected occurrence factors through its chosen
    subtree. This does not assert the existence of a demand, or that
    projecting the subtree eagerly is safe. -/
theorem single_covers (s : Solution) {id : Nat} {c : Call} {chosen path tag}
    (atSite : s.graph.calls[id]? = some c)
    (one : (s.call id).single? = some chosen)
    (req : Requires (constraints s.graph) (callId s.graph c) path tag) :
    ∃ suffix, path = chosen ++ suffix := by
  simp only [call,atSite,Option.map_some,Option.getD_some] at one
  exact (s.covers req).single_covers one

theorem open_result_whole (s : Solution) {fn : Nat} (idx : fn < s.graph.formals.size)
    (h : ObservationFlow.openResult s.graph fn) : (s.result fn).whole := by
  have mem : (resultId s.graph fn,ObservationFlow.Demand.all) ∈ (constraints s.graph).seeds :=
    Array.mem_append.mpr (.inr (Array.mem_filterMap.mpr ⟨fn,Array.mem_range.mpr idx,
      by simp only [h,ite_true]⟩))
  exact (s.covers (.seed mem (Demand.answers_whole rfl [] false))).root

theorem call_below_result (s : Solution) {id : Nat} {c : Call}
    (atSite : s.graph.calls[id]? = some c) :
    (s.call id).below (s.result c.callee) := by
  have mem : Arc.mk (callId s.graph c) (resultId s.graph c.callee) .copy ∈
      (constraints s.graph).arcs :=
    Array.mem_append.mpr (.inr (Array.mem_map.mpr ⟨c,Array.mem_of_getElem? atSite,rfl⟩))
  rw [call,atSite]
  exact edge_closed s.checked mem

end Solution
end Sinter.Perceus.ObservationPaths
