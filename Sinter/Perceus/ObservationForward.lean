-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationFlow
import Sinter.Core.BidirFlow

/-! # Forward facts for interprocedural observations

Reverse exactly the identity edges. Constructor and PAP slice IDs in
this table denote lexical graph bindings. They identify a definition,
never a dynamic object or an arena row in another analysis. Different
definitions join to Top. Scalar literals agree by value. -/
set_option autoImplicit false
namespace Sinter.Perceus.ObservationFlow
open Sinter.Core ObservationGraph

namespace Forward
open Bidir

private def source (id : Nat) (r : AnfRhs) : Reach :=
  match r with
  | .atom (.var _) | .directCall .. => none
  | .atom (.scalar n) => some (literal n)
  | .ctorBox t _ | .returnFields t _ | .reuseCtor _ t _ =>
    if id < 2^32 then some (.KnownCtor t id.toUInt32) else some .Top
  | .mkPap f ar _ =>
    if id < 2^32 && f < 2^32 && ar < 256 then
      some (.KnownPap f.toUInt32 ar.toUInt8 id.toUInt32)
    else some .Top
  | _ => some .Top

private def literals (args : Array Arg) (params : Array Nat)
    (v : Array (Nat × Reach)) : Array (Nat × Reach) := Id.run do
  let mut out := v
  for a in args, i in params do
    if let .literal n := a then out := out.push (i,some (literal n))
  return out

def seeds (g : Graph) : Array (Nat × Reach) := Id.run do
  let mut v := #[]
  for h : i in [:g.bindings.size] do
    let b := g.bindings[i]
    let fact := match b.kind with
      | .letVal r => source i r
      | .param _ => if g.dynamicCalls || g.exposed[b.owner]?.getD true then some .Top else none
      | .join .. => none
      | _ => some .Top
    if fact.isSome then v := v.push (i,fact)
  for (owner,a) in g.returns do
    if let .literal n := a then v := v.push (resultId g owner,some (literal n))
  for c in g.calls do
    if let some ps := g.formals[c.callee]? then v := literals c.args ps v
  for j in g.jumps do
    if let some jp := g.joins[j.target]? then v := literals j.args jp.params v
  return v

def arcs (g : Graph) : Array Arc :=
  (constraints g).arcs.filterMap fun a =>
    match a.pull with
    | .copy => some ⟨a.dst,a.src,.copy⟩
    | _ => none

abbrev Facts := Array Reach
def fact (v : Facts) (i : Nat) : Reach := v[i]?.getD (some .Top)

private instance (a b : Reach) : Decidable (agreement.le a b) :=
  inferInstanceAs (Decidable (a = none ∨ b = some .Top ∨ a = b))

private def closed (size : Nat) (roots : Array (Nat × Reach)) (edges : Array Arc) (v : Facts) : Bool :=
  v.size == size &&
  roots.all (fun (i,d) => i < v.size && decide (agreement.le d (fact v i))) &&
  edges.all (fun e => e.src < v.size && e.dst < v.size &&
    decide (agreement.le (fact v e.src) (fact v e.dst)))

def check (g : Graph) : Facts → Bool :=
  closed (g.bindings.size + g.formals.size) (seeds g) (arcs g)

inductive Reaches (g : Graph) : Nat → FwdFact → Prop where
  | seed {i f} : (i,some f) ∈ seeds g → Reaches g i f
  | step {e f} : e ∈ arcs g → Reaches g e.src f → Reaches g e.dst f

theorem covers {g : Graph} {v : Facts} (ok : check g v)
    {i : Nat} {f : FwdFact} (path : Reaches g i f) :
    fact v i = some f ∨ fact v i = some .Top := by
  simp only [check,closed,Bool.and_eq_true,Array.all_eq_true,decide_eq_true_eq] at ok
  induction path with
  | seed mem =>
    obtain ⟨k,hk,eq⟩ := Array.mem_iff_getElem.mp mem
    have sat := ok.1.2 k hk
    rw [eq] at sat
    exact agreement.sound sat.2 (Or.inl rfl)
  | step mem _ ih =>
    obtain ⟨k,hk,eq⟩ := Array.mem_iff_getElem.mp mem
    have sat := ok.2 k hk
    rw [eq] at sat
    exact agreement.sound sat.2 ih

structure Table (g : Graph) where
  values : Facts
  checked : check g values = true

namespace Table
variable {g : Graph}

def binding (t : Table g) (id : Nat) : Reach :=
  if id < g.bindings.size then fact t.values id else some .Top

def formal (t : Table g) (fn idx : Nat) : Reach :=
  ((g.formals[fn]?.bind (·[idx]?)).map t.binding).getD (some .Top)

def result (t : Table g) (fn : Nat) : Reach := fact t.values (resultId g fn)

/-- Keep a literal actual distinct from what all callers agree upon. -/
def actual (t : Table g) (call idx : Nat) : Reach :=
  match g.calls[call]?.bind (·.args[idx]?) with
  | some (.literal n) => some (literal n)
  | some (.value id) => t.binding id
  | _ => some .Top

/-- Disagreement through any two paths, including paths across recursive
    components and joins, forces the conservative answer. -/
theorem conflict (t : Table g) {i : Nat} {a b : FwdFact}
    (ha : Reaches g i a) (hb : Reaches g i b) (ne : a ≠ b) :
    fact t.values i = some .Top := by
  rcases covers t.checked ha with h | h
  · rcases covers t.checked hb with k | k
    · exact (ne (Option.some.inj (h.symm.trans k))).elim
    · exact k
  · exact h

end Table
end Forward

/-- Optional second direction. A forward fact never weakens a backward
    demand. Deleting an alternative requires a separate validity proof. -/
def Solution.forward? (s : Solution) : Option (Forward.Table s.graph) := do
  let g := s.graph
  let size := g.bindings.size + g.formals.size
  let edges := Forward.arcs g
  let roots := Forward.seeds g
  let v ← worklist size Bidir.agreement.height edges roots none Bidir.merge (fun _ d => d)
  if h : Forward.closed size roots edges v then some ⟨v,h⟩ else none

end Sinter.Perceus.ObservationFlow
