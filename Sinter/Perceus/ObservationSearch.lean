/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf

/-!
Search alternative implementations of one observation at a common boundary.
The producer of proposals owns legality and chooses what constitutes a complete
replacement. Compare the same region each time, including additional workers,
adapters and any originals still needed. Keep the unchanged region as choice 0.
-/

set_option autoImplicit false
namespace Sinter.Perceus.ObservationSearch

/-- Static mode counts syntactic sites across *all* arms. Words are known
payload transfers, pressure and area the maximum and sum of free ANF names
at node entries. These are proxies. A complete set of profile hints can
instead supply counters from a common workload, including physical costs. -/
structure Cost where
  alloc : Nat := 0
  words : Nat := 0
  calls : Nat := 0
  branches : Nat := 0
  rc : Nat := 0
  code : Nat := 0
  pressure : Nat := 0
  area : Nat := 0
  instructions : Nat := 0
  spills : Nat := 0
  peakBytes : Nat := 0
  compile : Nat := 0
  deriving Repr, BEq, Inhabited

def Cost.combine (a b : Cost) : Cost :=
  ⟨a.alloc + b.alloc, a.words + b.words, a.calls + b.calls, a.branches + b.branches,
   a.rc + b.rc, a.code + b.code, max a.pressure b.pressure, a.area + b.area,
   a.instructions + b.instructions, a.spills + b.spills, max a.peakBytes b.peakBytes,
   a.compile + b.compile⟩

/-- Strict Pareto order independent of policy and prospective credit. -/
def Cost.dominates (a b : Cost) : Bool :=
  a != b && a.alloc <= b.alloc && a.words <= b.words && a.calls <= b.calls &&
  a.branches <= b.branches && a.rc <= b.rc && a.code <= b.code &&
  a.pressure <= b.pressure && a.area <= b.area && a.instructions <= b.instructions &&
  a.spills <= b.spills && a.peakBytes <= b.peakBytes && a.compile <= b.compile

def Cost.score (w a : Cost) : Nat :=
  w.alloc * a.alloc + w.words * a.words + w.calls * a.calls +
  w.branches * a.branches + w.rc * a.rc + w.code * a.code +
  w.pressure * a.pressure + w.area * a.area + w.instructions * a.instructions +
  w.spills * a.spills + w.peakBytes * a.peakBytes + w.compile * a.compile

private def freeCount (s : VarBits) : Nat :=
  let n := s.low.foldl (fun n b => if b then n + 1 else n) 0
  let n := s.words.cells.foldl (fun n w => n + w.toBitVec.cpop.toNat) n
  s.words.far.foldl (fun n _ w => n + w.toBitVec.cpop.toNat) n

private def site (info : LiveInfo) (c : Cost := {}) : Cost :=
  let n := freeCount info.free
  { c with code := 1, pressure := n, area := n }

/-- Count explicit allocations. The dynamic fallback for failed reuse,
copy-on-write misses and variable array lengths require profile data. -/
private def rhsCost : AnfRhs → Cost
  | .ctorBox _ xs | .mkArray xs | .mkPap _ _ xs | .papData _ _ _ xs =>
    {alloc := 1, words := xs.length}
  | .arrayReserve .. | .arrayReplicate .. => {alloc := 1}
  | .reuseCtor _ _ xs | .returnFields _ xs => {words := xs.length}
  | .arrayGet .. | .arrayLen .. | .projField .. | .readResult .. |
    .arrayPushCow .. | .arraySetCow .. => {words := 1}
  | .arraySwapCow .. => {words := 4}
  | .directCall .. | .runtimeCall .. | .applyN .. => {calls := 1}
  | .dispatch .. => {calls := 1, branches := 1}
  | .atom .. | .prim .. => {}

mutual
private def bodyCost (e : AnfExp) (i : LiveInfo) : Cost :=
  match e with
  | .ret .. | .jmp .. => site i
  | .tailCall .. => site i {calls := 1}
  | .letVal _ r b _ => (site i (rhsCost r)).combine (bodyCost b i.first)
  | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b =>
    (site i {rc := 1}).combine (bodyCost b i.first)
  | .ifScalar _ l r =>
    (site i {branches := 1}).combine ((bodyCost l i.first).combine (bodyCost r i.second))
  | .jp _ _ l r =>
    (site i).combine ((bodyCost l i.first).combine (bodyCost r i.second))
  | .cases _ arms d =>
    let c := (site i {branches := 1}).combine (armsCost arms i.first)
    match d with
    | some b => c.combine (bodyCost b i.second)
    | none => c
private def armsCost : List AnfAlt → LiveInfo → Cost
  | [], _ => {}
  | .mk _ _ _ b :: bs, i => (bodyCost b i.first).combine (armsCost bs i.rest)
end

def measure (ds : List AnfFunDecl) : Cost :=
  ds.foldl (fun acc d => acc.combine (bodyCost d.body (LiveInfo.build d.body))) {}

structure Policy where
  weights : Cost :=
    {alloc := 8, words := 1, calls := 4, branches := 2, rc := 2,
     code := 1, pressure := 2, instructions := 1, spills := 4}
  limit : Nat := 32
  probes : Nat := 2
  opportunityWeight : Nat := 0
  baselineHint : Option Cost := none
  deriving Repr, Inhabited

def Policy.balanced : Policy := {}
def Policy.speed : Policy := {weights :=
  {alloc := 16, words := 1, calls := 6,
   branches := 2, rc := 4, pressure := 2, instructions := 1, spills := 6}}
def Policy.size : Policy := {weights := {code := 1}}

/-- Use a proof-carrying item type to restrict installation to certified
rewrites. Rejection records upstream failures for diagnostics. Credit is a
prediction of downstream opportunity, in units chosen by the caller. -/
structure Draft (α : Type) where
  item : α
  rows : List AnfFunDecl
  rejected : Option String := none
  credit : Nat := 0
  hint : Option Cost := none

structure Report where
  id : Nat
  rejected : Option String := none
  cost : Option Cost := none
  credit : Nat := 0
  score : Option Int := none
  dominatedBy : Option Nat := none
  selected : Bool := false
  probing : Bool := false
  deriving Repr, Inhabited

structure Decision (α : Type) where
  pick : Option α
  frontier : List α
  explore : List α
  trace : List Report
  baseline : Cost
  profiled : Bool
  truncated : Bool

variable {α : Type}

def Draft.costFor (d : Draft α) (profiled : Bool) : Cost :=
  if profiled then d.hint.getD {} else measure d.rows

def Policy.rank (p : Policy) (c : Cost) (credit : Nat) : Int :=
  (p.weights.score c : Int) - (p.opportunityWeight * credit : Nat)

private structure Trial (α : Type) where
  id : Nat
  draft : Draft α
  cost : Cost
  score : Int

private def admit (p : Policy) (profiled : Bool) (i : Nat) :
    List (Draft α) → List (Trial α)
  | [] => []
  | d :: ds =>
    let rest := admit p profiled (i+1) ds
    if d.rejected.isSome then rest else
    let c := d.costFor profiled
    ⟨i, d, c, p.rank c d.credit⟩ :: rest

-- Strictly monotone in every coordinate. A primary objective can ignore
-- some costs, e.g. speed ignores code size. In such ties ensure that a
-- dominated draft cannot win just because it was encountered first.
private def tieBreak (c : Cost) : Nat :=
  c.alloc + c.words + c.calls + c.branches + c.rc + c.code +
  c.pressure + c.area + c.instructions + c.spills + c.peakBytes + c.compile

private def prefer (x : Trial α) : Option (Trial α) → Bool
  | none => true
  | some y => x.score < y.score || (x.score == y.score && tieBreak x.cost <= tieBreak y.cost)

private def choose (base : Int) : List (Trial α) → Option (Trial α)
  | [] => none
  | x :: xs =>
    let y := choose base xs
    if x.score < base && prefer x y then some x else y

private def explain (base : Cost) (ts : List (Trial α)) (winner : Option Nat)
    (d : Draft α × Nat) : Report :=
  let r : Report := {id := d.2, rejected := d.1.rejected, credit := d.1.credit}
  match ts.find? (·.id == d.2) with
  | none => r
  | some t =>
    let witness := if base.dominates t.cost then some 0 else
      (ts.find? (·.cost.dominates t.cost)).map (·.id)
    {r with cost := some t.cost, score := some t.score, dominatedBy := witness,
            selected := winner == some t.id}

/-- Rank every legal trial, including dominated ones when the caller prices
future opportunities. Ties prefer unchanged code. Break ties among improved
drafts by total cost, then prefer earlier trials.
Keep a separate bounded queue of dominated alternatives worth expanding
even with zero opportunity weight. Incomplete profiles fall back as a unit. -/
def select (p : Policy) (baseline : List AnfFunDecl) (drafts : List (Draft α)) : Decision α :=
  let ds := drafts.take p.limit
  let profiled := p.baselineHint.isSome && ds.all (fun d => d.rejected.isSome || d.hint.isSome)
  let base := if profiled then p.baselineHint.getD {} else measure baseline
  let ts := admit p profiled 1 ds
  let winner := choose (p.weights.score base) ts
  let reports := (ds.zipIdx 1).map (explain base ts (winner.map (·.id)))
  let dominated := fun t : Trial α => reports.any (fun r => r.id == t.id && r.dominatedBy.isSome)
  let frontier := ts.filter (fun t => !dominated t)
  let probes := ts.filter (fun t => dominated t && t.draft.credit > 0)
  let queue := (probes.mergeSort (fun a b => a.draft.credit >= b.draft.credit)).take p.probes
  { pick := winner.map (·.draft.item)
    frontier := frontier.map (·.draft.item)
    explore := queue.map (·.draft.item)
    trace := reports.map (fun r => {r with probing := queue.any (·.id == r.id)})
    baseline := base
    profiled, truncated := !(drafts.drop p.limit).isEmpty }

private theorem choose_valid {base : Int} (ts : List (Trial α)) {t : Trial α}
    (h : choose base ts = some t) : t ∈ ts ∧ t.score < base := by
  induction ts with
  | nil => simp [choose] at h
  | cons x xs ih =>
    simp only [choose] at h
    split at h
    · rename_i guard
      cases h
      exact ⟨List.mem_cons_self, (Bool.and_eq_true_iff.mp guard).1 |> of_decide_eq_true⟩
    · exact ⟨List.mem_cons_of_mem _ (ih h).1, (ih h).2⟩

private theorem admit_valid (p : Policy) (profiled : Bool) (i : Nat)
    (ds : List (Draft α)) {t : Trial α} (h : t ∈ admit p profiled i ds) :
    t.draft ∈ ds ∧ t.draft.rejected = none ∧
    t.score = p.rank (t.draft.costFor profiled) t.draft.credit := by
  induction ds generalizing i with
  | nil => simp [admit] at h
  | cons d ds ih =>
    simp only [admit] at h
    split at h
    · exact ⟨List.mem_cons_of_mem _ (ih _ h).1, (ih _ h).2⟩
    · rename_i ok
      rcases List.mem_cons.mp h with h | h
      · subst t
        exact ⟨List.mem_cons_self, by simpa using ok, rfl⟩
      · exact ⟨List.mem_cons_of_mem _ (ih _ h).1, (ih _ h).2⟩

/-- Even unrestricted credit or adversarial measurements cannot select a
rejected or out-of-budget proposal. Semantics stays with the draft producer. -/
theorem select_valid (p : Policy) (baseline : List AnfFunDecl) (ds : List (Draft α))
    {a : α} (h : (select p baseline ds).pick = some a) :
    ∃ d ∈ ds.take p.limit, d.rejected = none ∧ d.item = a := by
  unfold select at h
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  have m := admit_valid _ _ _ _ (choose_valid _ ht).1
  exact ⟨t.draft, m.1, m.2.1, rfl⟩

/-- With opportunity pricing disabled, installing a proposal strictly improves
the supplied objective over the unchanged boundary. Other coordinates can
regress. The conclusion is about the chosen model, independent of timing. -/
theorem select_improves (p : Policy) (baseline : List AnfFunDecl) (ds : List (Draft α))
    (noCredit : p.opportunityWeight = 0)
    {a : α} (h : (select p baseline ds).pick = some a) :
    ∃ d ∈ ds.take p.limit, d.rejected = none ∧ d.item = a ∧
      p.weights.score (d.costFor (select p baseline ds).profiled) <
      p.weights.score (select p baseline ds).baseline := by
  unfold select at h
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨mem, lt⟩ := choose_valid _ ht
  obtain ⟨bounded, legal, eq⟩ := admit_valid _ _ _ _ mem
  refine ⟨t.draft, bounded, legal, rfl, ?_⟩
  rw [eq, Policy.rank, noCredit, Nat.zero_mul, Int.ofNat_zero, Int.sub_zero] at lt
  exact Int.ofNat_lt.mp lt

end Sinter.Perceus.ObservationSearch
