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

/-- A whole leaf covers its entire subtree, including all nested tags. -/
inductive Answers (d : Demand) : Path → Bool → Prop where
  | subtree {p : Path} (q : Path) (tag : Bool) : p ∈ d.paths → Answers d (p ++ q) tag
  | tag {p : Path} : p ∈ d.tags → Answers d p true

theorem answers_whole {d : Demand} (h : d.whole) (p : Path) (t : Bool) : d.Answers p t :=
  .subtree (p := []) p t (by simpa [whole] using h)

private def containsTree (d : Demand) (p : Path) : Bool :=
  d.paths.any fun q => q.isPrefixOf p

theorem answers_iff {d : Demand} {p : Path} {t : Bool} :
    d.Answers p t ↔ (∃ q ∈ d.paths, q <+: p) ∨ (t = true ∧ p ∈ d.tags) := by
  constructor
  · intro h
    cases h with
    | @subtree a q _ mem => exact .inl ⟨a,mem,q,rfl⟩
    | tag mem => exact .inr ⟨rfl,mem⟩
  · rintro (⟨a,mem,q,rfl⟩ | ⟨rfl,mem⟩)
    · exact .subtree q _ mem
    · exact .tag mem

private theorem tree_iff {d : Demand} {p : Path} :
    d.containsTree p ↔ d.Answers p false := by
  simp [containsTree,answers_iff]

theorem Answers.extend {d : Demand} {p q : Path} (h : d.Answers p false)
    (sub : p <+: q) (t : Bool) : d.Answers q t := by
  obtain ⟨a,mem,pre⟩ := (answers_iff.mp h).resolve_right (by simp)
  exact answers_iff.mpr (.inl ⟨a,mem,pre.trans sub⟩)

/-- Exact inclusion, even for raw demands with redundant entries. -/
def below (d e : Demand) : Bool :=
  e.whole || (d.paths.all e.containsTree && d.tags.all fun p => e.containsTree p || e.tags.contains p)

theorem Answers.mono {d e : Demand} {p : Path} {t : Bool} (h : d.Answers p t)
    (ok : d.below e) : e.Answers p t := by
  simp only [below,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,
    List.contains_iff_mem,tree_iff] at ok
  rcases ok with w | ⟨a,b⟩
  · exact answers_whole w p t
  cases h with
  | @subtree p q _ mem => exact (a p mem).extend ⟨q,rfl⟩ t
  | @tag p mem =>
    rcases b p mem with ht | ht
    · exact ht.extend ⟨[],by simp⟩ true
    · exact .tag ht

theorem below_iff {d e : Demand} :
    d.below e ↔ ∀ p t, d.Answers p t → e.Answers p t := by
  refine ⟨fun b _ _ h => h.mono b, ?_⟩
  intro incl
  simp only [below,Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,
    List.contains_iff_mem,tree_iff]
  refine .inr ⟨fun p mem => incl p false (answers_iff.mpr (.inl ⟨p,mem,[],by simp⟩)), ?_⟩
  intro p mem
  have h := incl p true (.tag mem)
  simpa [answers_iff] using h

private def unique : List Path → List Path
  | [] => []
  | x::xs => if xs.contains x then unique xs else x :: unique xs

private theorem unique_mem {p : Path} {xs : List Path} : p ∈ unique xs ↔ p ∈ xs := by
  induction xs with
  | nil => simp [unique]
  | cons a xs ih =>
    rw [unique]
    split
    next h =>
      rw [ih,List.mem_cons]
      exact ⟨.inr,fun u => u.elim (fun eq => eq.symm ▸ List.contains_iff_mem.mp h) id⟩
    next => simp [ih]

private theorem unique_nodup (xs : List Path) : (unique xs).Nodup := by
  induction xs with
  | nil => simp [unique]
  | cons a xs ih =>
    rw [unique]
    split
    next => exact ih
    next h => simp [unique_mem,ih,show a ∉ xs from fun ha => h (List.contains_iff_mem.mpr ha)]

private def order (xs : List Path) : List Path :=
  (unique xs).mergeSort (fun a b => decide (a ≤ b))

private theorem order_mem {p : Path} {xs : List Path} : p ∈ order xs ↔ p ∈ xs := by
  simp only [order,List.mem_mergeSort,unique_mem]

private theorem order_eq {xs ys : List Path} (h : ∀ p, p ∈ order xs ↔ p ∈ order ys) :
    order xs = order ys := by
  have nodup (xs : List Path) : (order xs).Nodup :=
    (List.mergeSort_perm _ _).nodup_iff.mpr (unique_nodup xs)
  have sorted (xs : List Path) : (order xs).Pairwise (· ≤ ·) := by
    have s := List.pairwise_mergeSort (α := Path) (le := fun a b => decide (a ≤ b))
      (by simpa using (fun (a b c : Path) => @List.le_trans Nat _ _ _ _ a b c))
      (by simpa using (@List.le_total Nat _ _)) (unique xs)
    simpa only [order,decide_eq_true_eq] using s
  have perm := (List.perm_ext_iff_of_nodup (nodup xs) (nodup ys)).mpr h
  exact perm.eq_of_pairwise (fun _ _ _ _ => List.le_antisymm) (sorted xs) (sorted ys)

/-- A descendant is redundant only under a whole subtree. An ancestor's
    tag remains independent of all its children. Sort both lists
    to make equivalent snapshots interchangeable. -/
def normalize (d : Demand) : Demand :=
  ⟨order (d.paths.filter fun p => !d.paths.any fun q => q != p && q.isPrefixOf p),
   order (d.tags.filter fun p => !d.containsTree p)⟩

private theorem minimal {d : Demand} {p : Path} :
    p ∈ d.normalize.paths ↔ p ∈ d.paths ∧ ∀ q ∈ d.paths, q <+: p → q = p := by
  simp only [normalize,order_mem,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,
    List.any_eq_true,Bool.and_eq_true,bne_iff_ne,List.isPrefixOf_iff_prefix]
  grind

private theorem ancestor (d : Demand) (p : Path) (h : p ∈ d.paths) :
    ∃ q ∈ d.normalize.paths, q <+: p := by
  by_cases min : ∀ q ∈ d.paths, q <+: p → q = p
  · exact ⟨p,minimal.mpr ⟨h,min⟩,[],by simp⟩
  · simp only [Classical.not_forall] at min
    obtain ⟨q,mem,pre,neq⟩ := min
    have : q.length < p.length := Nat.lt_of_not_le (fun le => neq (pre.eq_of_length_le le))
    obtain ⟨r,hr,rq⟩ := ancestor d q mem
    exact ⟨r,hr,rq.trans pre⟩
termination_by p.length

theorem normalize_answers {d : Demand} {p : Path} {t : Bool} :
    d.normalize.Answers p t ↔ d.Answers p t := by
  rw [answers_iff,answers_iff]
  constructor
  · rintro (⟨q,mem,pre⟩ | ⟨tag,mem⟩)
    · exact .inl ⟨q,(minimal.mp mem).1,pre⟩
    · exact .inr ⟨tag,(List.mem_filter.mp (order_mem.mp mem)).1⟩
  · rintro (⟨q,mem,pre⟩ | ⟨tag,mem⟩)
    · obtain ⟨r,hr,rq⟩ := ancestor d q mem
      exact .inl ⟨r,hr,rq.trans pre⟩
    · by_cases c : d.containsTree p
      · obtain ⟨q,h,pre⟩ := (answers_iff.mp (tree_iff.mp c)).resolve_right (by simp)
        obtain ⟨r,hr,rq⟩ := ancestor d q h
        exact .inl ⟨r,hr,rq.trans pre⟩
      · exact .inr ⟨tag,order_mem.mpr (List.mem_filter.mpr ⟨mem,by simp [c]⟩)⟩

private theorem minimal_semantic {d : Demand} {p : Path} :
    p ∈ d.normalize.paths ↔ d.Answers p false ∧ ∀ q, d.Answers q false → q <+: p → q = p := by
  rw [minimal]
  simp only [answers_iff,Bool.false_eq_true,false_and,or_false]
  constructor
  · rintro ⟨mem,min⟩
    refine ⟨⟨p,mem,[],by simp⟩,?_⟩
    rintro q ⟨r,hr,rq⟩ pre
    have eq := min r hr (rq.trans pre)
    subst r
    exact pre.eq_of_length_le rq.length_le
  · rintro ⟨⟨q,h,pre⟩,min⟩
    have eq := min q ⟨q,h,[],by simp⟩ pre
    exact ⟨eq ▸ h, fun a ha => min a ⟨a,ha,[],by simp⟩⟩

private theorem tag_semantic {d : Demand} {p : Path} :
    p ∈ d.normalize.tags ↔ d.Answers p true ∧ ¬d.Answers p false := by
  simp only [normalize,order_mem,List.mem_filter,Bool.not_eq_true',← Bool.not_eq_true,
    tree_iff,answers_iff,true_and,Bool.false_eq_true,false_and,or_false]
  grind

theorem normalize_eq_iff {d e : Demand} :
    d.normalize = e.normalize ↔ ∀ p t, d.Answers p t ↔ e.Answers p t := by
  constructor
  · intro h p t
    rw [← normalize_answers (d := d),← normalize_answers (d := e),h]
  · intro h
    have hp : d.normalize.paths = e.normalize.paths :=
      order_eq fun p => by
        change p ∈ d.normalize.paths ↔ p ∈ e.normalize.paths
        simp only [minimal_semantic,h]
    have ht : d.normalize.tags = e.normalize.tags :=
      order_eq fun p => by
        change p ∈ d.normalize.tags ↔ p ∈ e.normalize.tags
        simp only [tag_semantic,h]
    cases a : d.normalize; cases b : e.normalize
    rw [a,b] at hp ht
    exact congr (congrArg Demand.mk hp) ht

theorem normalize_idempotent (d : Demand) : d.normalize.normalize = d.normalize :=
  normalize_eq_iff.mpr fun _ _ => normalize_answers

/-- Unbounded union, then remove redundant questions before charging
    either budget. Overflows never truncate a demanded suffix. -/
def join (d e : Demand) : Demand :=
  normalize ⟨d.paths ++ e.paths, d.tags ++ e.tags⟩

theorem join_answers {d e : Demand} {p : Path} {t : Bool} :
    (d.join e).Answers p t ↔ d.Answers p t ∨ e.Answers p t := by
  rw [join,normalize_answers]
  simp only [answers_iff,List.mem_append]
  constructor
  · rintro (⟨q,mem,pre⟩ | ⟨eq,mem⟩)
    · rcases mem with l | r
      · exact .inl (.inl ⟨q,l,pre⟩)
      · exact .inr (.inl ⟨q,r,pre⟩)
    · grind
  · rintro ((⟨q,h,pre⟩ | ⟨eq,h⟩) | (⟨q,h,pre⟩ | ⟨eq,h⟩))
    · exact .inl ⟨q,.inl h,pre⟩
    · exact .inr ⟨eq,.inl h⟩
    · exact .inl ⟨q,.inr h,pre⟩
    · exact .inr ⟨eq,.inr h⟩

def fits (d : Demand) : Bool :=
  d.paths.length + d.tags.length ≤ width && d.paths.all (·.length ≤ depth) &&
    d.tags.all (·.length ≤ depth)

def merge (d e : Demand) : Demand :=
  let r := d.join e
  if r.fits then r else all

theorem merge_answers {d e : Demand} {p : Path} {t : Bool} :
    (d.merge e).Answers p t ↔ d.Answers p t ∨ e.Answers p t ∨ ¬(d.join e).fits := by
  simp only [merge]
  split
  next h => simp [join_answers,h]
  next h => simp [h,answers_whole (d := all) rfl]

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

/-- A pull represents exactly the edge's concrete questions. In particular
    embedding does not let an ancestor tag become a field demand. -/
theorem pull_iff {op : Pull} {d : Demand} {b : Path} {t : Bool} :
    (Demand.pull op d).Answers b t ↔ ∃ a, Follows op a b ∧ d.Answers a t := by
  refine ⟨fun h => ?_, ?_⟩
  · cases op with
    | copy => exact ⟨b,.copy _,h⟩
    | project i =>
      cases h with
      | @subtree p q t mem =>
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
        exact ⟨r ++ q,.project i _,.subtree q t hr⟩
      | @tag p mem =>
        obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
        exact ⟨r,.project i _,.tag hr⟩
    | embed i =>
      refine ⟨i::b,.embed i b,?_⟩
      simp only [Demand.pull] at h
      split at h
      next w => exact Demand.answers_whole w _ _
      next =>
        have strip_mem {xs : List Path} {p : Path}
            (hp : p ∈ xs.filterMap (Demand.strip i)) : i::p ∈ xs := by
          obtain ⟨r,mem,he⟩ := List.mem_filterMap.mp hp
          cases r with
          | nil => contradiction
          | cons j r =>
            simp only [Demand.strip] at he
            split at he
            next eq => cases he; exact eq.symm ▸ mem
            next => contradiction
        cases h with
        | @subtree p q _ mem => exact .subtree (p := i::p) q _ (strip_mem mem)
        | tag mem => exact .tag (strip_mem mem)
  · rintro ⟨a,f,h⟩
    exact f.answers h

theorem pull_mono {op : Pull} {d e : Demand} (h : d.below e) :
    (Demand.pull op d).below (Demand.pull op e) := by
  apply Demand.below_iff.mpr
  intro p t h₁
  obtain ⟨a,f,ans⟩ := pull_iff.mp h₁
  exact f.answers (ans.mono h)

/-- Check closure in terms of paths, independently of the encoding of
    each slot. This is a local completeness statement. An overestimate
    at one slot must still be propagated along every edge. -/
theorem check_iff {p : Problem} {v : Values} :
    check p v ↔
      (v.size = p.size ∧ ∀ i (h : i < p.seeds.size),
        p.seeds[i].1 < v.size ∧ ∀ a t, (Demand.seed p.seeds[i].2).Answers a t →
          (lookup v p.seeds[i].1).Answers a t) ∧
      ∀ i (h : i < p.arcs.size),
        (p.arcs[i].src < v.size ∧ p.arcs[i].dst < v.size) ∧
        ∀ a b t, Follows p.arcs[i].pull a b → (lookup v p.arcs[i].src).Answers a t →
          (lookup v p.arcs[i].dst).Answers b t := by
  simp only [check, Bool.and_eq_true,beq_iff_eq,Array.all_eq_true,decide_eq_true_eq,
    Demand.below_iff,pull_iff]
  grind

theorem check_congr {p : Problem} {v w : Values} (size : v.size = w.size)
    (same : ∀ i a t, (lookup v i).Answers a t ↔ (lookup w i).Answers a t) :
    check p v = check p w := by
  apply Bool.eq_iff_iff.mpr
  simp only [check_iff,size,same]

theorem check_normalized (p : Problem) (v : Values) :
    check p (v.map Demand.normalize) = check p v := by
  apply check_congr (by simp)
  intro i a t
  simp only [lookup,Array.getElem?_map]
  cases v[i]? <;> simp [Demand.normalize_answers]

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

/-- The worklist already has two sorted, prefix-minimal inputs. Test
    only cross-packet subsumption. Give ties to the right packet, then
    merge the sorted survivors. No sort of the old packet is needed. -/
private def combine (d e : Demand) : Demand :=
  let l := d.paths.filter fun p => !e.containsTree p
  let r := e.paths.filter fun p => !l.any (·.isPrefixOf p)
  let u := d.tags.filter fun p => !e.containsTree p && !e.tags.contains p
  let v := e.tags.filter fun p => !d.containsTree p
  ⟨l.merge r, u.merge v⟩

private theorem combine_covers (d e : Demand) :
    d.below (combine d e) ∧ e.below (combine d e) := by
  let l := d.paths.filter fun p => !e.containsTree p
  have left (p : Path) (mem : p ∈ l) : (combine d e).Answers p false :=
    Demand.answers_iff.mpr (.inl ⟨p,List.mem_merge.mpr (.inl mem),[],by simp⟩)
  have right (p : Path) (mem : p ∈ e.paths) : (combine d e).Answers p false := by
    by_cases h : l.any (·.isPrefixOf p)
    · obtain ⟨q,m,pre⟩ := List.any_eq_true.mp h
      exact (left q m).extend (List.isPrefixOf_iff_prefix.mp pre) _
    · have k : (!l.any (·.isPrefixOf p)) = true := by simp [h]
      exact Demand.answers_iff.mpr (.inl
        ⟨p,List.mem_merge.mpr (.inr (List.mem_filter.mpr ⟨mem,k⟩)),[],by simp⟩)
  have treesE (p : Path) (h : e.containsTree p) (t : Bool) : (combine d e).Answers p t := by
    obtain ⟨q,m,pre⟩ := List.any_eq_true.mp h
    exact (right q m).extend (List.isPrefixOf_iff_prefix.mp pre) _
  have treesD (p : Path) (mem : p ∈ d.paths) : (combine d e).Answers p false := by
    by_cases h : e.containsTree p
    · exact treesE p h _
    · exact left p (List.mem_filter.mpr ⟨mem,by simp [h]⟩)
  have tagE (p : Path) (mem : p ∈ e.tags) : (combine d e).Answers p true := by
    by_cases h : d.containsTree p
    · obtain ⟨q,m,pre⟩ := List.any_eq_true.mp h
      exact (treesD q m).extend (List.isPrefixOf_iff_prefix.mp pre) _
    · exact .tag (List.mem_merge.mpr (.inr (List.mem_filter.mpr ⟨mem,by simp [h]⟩)))
  constructor <;> apply Demand.below_iff.mpr <;> intro p t h <;> cases h with
  | @subtree a q _ m =>
    first | exact (treesD a m).extend ⟨q,rfl⟩ _ | exact (right a m).extend ⟨q,rfl⟩ _
  | @tag p m =>
    first
    | exact tagE p m
    | by_cases hp : e.containsTree p
      · exact treesE p hp _
      by_cases ht : p ∈ e.tags
      · exact tagE p ht
      exact .tag (List.mem_merge.mpr (.inl (List.mem_filter.mpr ⟨m,by simp [hp,ht]⟩)))

private def put (p : Path) : List Path → List Path
  | [] => [p]
  | x::xs => if p ≤ x then p::x::xs else x::put p xs

private theorem put_mem {p q : Path} {xs : List Path} :
    q ∈ put p xs ↔ q = p ∨ q ∈ xs := by
  induction xs with
  | nil => simp [put]
  | cons x xs ih =>
    rw [put]
    split <;> simp only [List.mem_cons,ih] <;> grind

/-- A single incoming question which survived the inclusion test has
    no existing ancestor. Insert it directly, pruning its descendants. -/
private def insertNew (d e : Demand) : Demand :=
  match e.paths, e.tags with
  | [],[p] => ⟨d.paths,put p d.tags⟩
  | [p],[] => ⟨put p (d.paths.filter fun q => !p.isPrefixOf q),
                d.tags.filter fun q => !p.isPrefixOf q⟩
  | _,_ => combine d e

private theorem insert_covers (d e : Demand) :
    d.below (insertNew d e) ∧ e.below (insertNew d e) := by
  have sufficient (x y : Demand) (a : ∀ p ∈ x.paths, y.Answers p false)
      (b : ∀ p ∈ x.tags, y.Answers p true) : x.below y := by
    apply Demand.below_iff.mpr
    intro p t h
    cases h with
    | @subtree p q _ m => exact (a p m).extend ⟨q,rfl⟩ _
    | @tag p m => exact b p m
  unfold insertNew
  split
  next p hp ht =>
    constructor <;> apply sufficient <;> simp only [Demand.answers_iff,put_mem,hp,ht,
      List.not_mem_nil,List.mem_singleton]
    all_goals grind
  next p hp ht =>
    let r : Demand := ⟨put p (d.paths.filter fun q => !p.isPrefixOf q),
                       d.tags.filter fun q => !p.isPrefixOf q⟩
    have here : r.Answers p false :=
      Demand.answers_iff.mpr (.inl ⟨p,put_mem.mpr (.inl rfl),[],by simp⟩)
    change d.below r ∧ e.below r
    constructor
    · apply sufficient
      · intro q mem
        by_cases h : p.isPrefixOf q
        · exact here.extend (List.isPrefixOf_iff_prefix.mp h) _
        · exact Demand.answers_iff.mpr (.inl ⟨q,put_mem.mpr
            (.inr (List.mem_filter.mpr ⟨mem,by simp [h]⟩)),[],by simp⟩)
      · intro q mem
        by_cases h : p.isPrefixOf q
        · exact here.extend (List.isPrefixOf_iff_prefix.mp h) _
        · exact .tag (List.mem_filter.mpr ⟨mem,by simp [h]⟩)
    · apply sufficient <;> simp [hp,ht,here]
  next => exact combine_covers d e

/-- Worklist values start in normal form. Copy, common prefixing, and
    removing a common first field preserve prefix minimality. Avoid
    rebuilding the destination on an absorbed event or a first write. -/
private def update (old new : Demand) : Demand :=
  if new.below old then old
  else if new.whole then .all
  else if old.dead then (if new.fits then new else .all)
  else
    let r := insertNew old new
    if r.fits then r else .all

theorem update_covers (old new : Demand) :
    old.below (update old new) ∧ new.below (update old new) := by
  simp only [Demand.below_iff]
  unfold update
  split
  next h => exact ⟨fun _ _ a => a, fun _ _ a => a.mono h⟩
  split
  next => simp [Demand.answers_whole (d := .all) rfl]
  split
  next dead =>
    have none (a : Path) (t : Bool) : ¬old.Answers a t := by
      simp [Demand.dead] at dead
      simp [Demand.answers_iff,dead.1,dead.2]
    split
    next => simp [none]
    next => simp [Demand.answers_whole (d := .all) rfl]
  next =>
    dsimp only
    split
    next => simpa only [Demand.below_iff] using insert_covers old new
    next => simp [Demand.answers_whole (d := .all) rfl]

/-- Inserting an ancestor can free several slots. Width alone no longer
    bounds the chain height. Keep the existing work budget and on fuel
    exhaustion replay an all-whole solution. Malformed edges still fail. -/
def solveBounded? (p : Problem) (height : Nat) : Option {v : Values // check p v} :=
  let seeds := p.seeds.map fun (i,d) => (i,Demand.seed d)
  let v := match worklist p.size height p.arcs seeds {} update Demand.pull with
    | some v => v
    | none => Array.replicate p.size Demand.all
  if h : check p v then some ⟨v,h⟩ else none

def solveProblem? (p : Problem) : Option {v : Values // check p v} :=
  solveBounded? p (Demand.width + 1)

theorem check_top (p : Problem) :
    check p (Array.replicate p.size Demand.all) ↔
      (∀ i (h : i < p.seeds.size), p.seeds[i].1 < p.size) ∧
      ∀ i (h : i < p.arcs.size), p.arcs[i].src < p.size ∧ p.arcs[i].dst < p.size := by
  have top (i : Nat) : lookup (Array.replicate p.size Demand.all) i = Demand.all := by
    simp only [lookup,Array.getElem?_replicate]
    split <;> rfl
  simp [check_iff,top,Demand.answers_whole (d := .all) rfl]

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
