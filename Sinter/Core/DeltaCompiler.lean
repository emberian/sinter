/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.OmniTower
import Sinter.Refine.BitSet
import Std.Data.HashMap.Basic

/-!
# Exact edit lifting and selective compilation

The strategy laws compare dependent pairs of endpoints and runs, as in
Rideau, Appendix DeltaLens. The concrete leg below records actual slab
writes. A fresh build computes the final image independently of that log.
-/
set_option autoImplicit false
open Trjitt.SkewSpan
namespace Sinter.Core.Omni

variable {A B C : Comp}

abbrev RunFrom (B : Comp) (x : B.State) := Σ y, B.Run x y

structure Realization (L : Leg B A) (x : B.State) {a : A.State} (f : A.Run (L.at_ x) a) where
  dest : B.State
  path : B.Run x dest
  endpoint : L.at_ dest = a
  projects : castEnd endpoint (L.run path) = f

abbrev Strategy (L : Leg B A) :=
  ∀ (x : B.State) {a : A.State} (f : A.Run (L.at_ x) a), Realization L x f

variable {L : Leg B A}
def chosen (lift : Strategy L) (x : B.State) {a} (f : A.Run (L.at_ x) a) : RunFrom B x :=
  ⟨(lift x f).dest, (lift x f).path⟩

def castStart {x y z : A.State} (e : x = y) (f : A.Run y z) : A.Run x z :=
  e.symm ▸ f

def successive (lift : Strategy L) (x : B.State) {a b} (f : A.Run (L.at_ x) a) (g : A.Run a b) :
    RunFrom B x :=
  let first := lift x f
  let second := lift first.dest (castStart first.endpoint g)
  ⟨second.dest, B.seq first.path second.path⟩

def PreservesComposition (lift : Strategy L) :=
  ∀ x {a b} (f : A.Run (L.at_ x) a) (g : A.Run a b),
    chosen lift x (A.seq f g) = successive lift x f g

/-- On a skew implementation we lift along the specified leg. The
strategy has no license to change the endpoint by adding slack. -/
structure DeltaLens (L : Leg B A) where
  realize : Strategy L
  identity : ∀ x, chosen realize x (A.stay _) = ⟨x, B.stay x⟩
  composition : PreservesComposition realize

theorem DeltaLens.strong (lens : DeltaLens L) : StrongRealizability L :=
  fun x _ f => let p := lens.realize x f; ⟨p.dest, p.path, p.endpoint, p.projects⟩

end Sinter.Core.Omni

namespace Sinter.Core.Delta
open Sinter.Core.Omni Sinter.Refine

abbrev SymId := UInt32
abbrev CamSummary64 := UInt64
@[inline] def hit (lhs summary : UInt64) := (lhs &&& summary) == lhs

/-! ## The cone. Index the existing packed words directly. The register
interface of BitSet uses UInt16, which would alias large symbol IDs. -/

def wordsFor (n : Nat) := (n + 63) / 64
private def lane (i : Nat) : Fin 64 := ⟨i % 64, Nat.mod_lt _ (by decide)⟩
variable {n : Nat}

@[inline] def marked (b : BitSet n) (i : Nat) :=
  if hi : i / 64 < n then BitSet.test (b.word _ hi) (lane i) else false

@[inline] private def mark (b : BitSet n) (i : Nat) (hi : i / 64 < n) :=
  b.put _ hi (b.word _ hi ||| Word.mask (lane i))

private theorem marked_mark (b : BitSet n) (i j : Nat) (hi : i / 64 < n) :
    marked (mark b i hi) j = true ↔ i = j ∨ marked b j = true := by
  unfold marked mark
  split
  · rw [BitSet.word_put]
    split
    · rename_i eq
      rw [BitSet.test_eq, BitSet.test_eq, ← Word.bor_eq, Word.Portable.bit_bor _ _ (lane j).isLt,
        Word.bit_mask, Bool.or_eq_true, decide_eq_true_eq]
      simp only [lane]
      rw [or_comm]
      exact or_congr ⟨by omega, by intro e; rw [e]⟩ (by simp only [BitSet.word, eq])
    · rename_i ne
      simp [show i ≠ j by omega]
  · simp [show i ≠ j by omega]

/-- Build the public bitset and its sparse iterator in one descending pass. -/
structure Cone (n : Nat) where
  bits : BitSet n
  work : List Nat
  exactBits : ∀ i, marked bits i = true ↔ i ∈ work

private def blank (n : Nat) : Cone n :=
  ⟨.empty n, [], by
    intro i
    simp only [marked, List.not_mem_nil, iff_false]
    split
    · rw [BitSet.test_eq, BitSet.word, BitSet.empty]
      simp only [Array.getElem_replicate, show (0 : UInt64).toNat = 0 by rfl, Word.zero_bit]
      exact Bool.false_ne_true
    · exact Bool.false_ne_true⟩

@[inline] private def Cone.push (c : Cone n) (i : Nat) (hi : i / 64 < n) : Cone n :=
  ⟨mark c.bits i hi, i :: c.work, by
    intro j; rw [marked_mark, c.exactBits, List.mem_cons, eq_comm (a := i)]⟩

private def scan (lhs : UInt64) (s : Array UInt64) :
    (k : Nat) → k ≤ s.size → Cone (wordsFor s.size) → Cone (wordsFor s.size)
  | 0, _, c => c
  | k+1, hk, c =>
    let next := if hit lhs s[k] then c.push k (by unfold wordsFor; omega) else c
    scan lhs s k (Nat.le_of_lt hk) next

def localize (lhsMask : UInt64) (summaries : Array UInt64) :=
  scan lhsMask summaries summaries.size (Nat.le_refl _) (blank _)

def dirtyDecls (lhsMask : UInt64) (summaries : Array UInt64) : BitSet (wordsFor summaries.size) :=
  (localize lhsMask summaries).bits

private theorem scan_eq (m : UInt64) (s : Array UInt64) (k : Nat) (hk : k ≤ s.size)
    (c : Cone (wordsFor s.size)) :
    (scan m s k hk c).work =
      ((List.range k).filter (fun i => s[i]?.any (hit m))) ++ c.work := by
  induction k generalizing c with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan, ih, List.range_succ, List.filter_append, List.append_assoc]
    have h : k < s.size := hk
    by_cases yes : hit m s[k] = true <;> simp [h, yes, Cone.push]

theorem work_eq (m : UInt64) (s : Array UInt64) :
    (localize m s).work = (List.range s.size).filter (fun i => s[i]?.any (hit m)) := by
  simp [localize, scan_eq, blank]

theorem work_iff (m : UInt64) (s : Array UInt64) (i : Nat) :
    i ∈ (localize m s).work ↔ ∃ hi : i < s.size, hit m s[i] = true := by
  rw [work_eq, List.mem_filter, List.mem_range]
  by_cases hi : i < s.size <;> simp [hi]

theorem dirtyDecls_iff (m : UInt64) (s : Array UInt64) (i : Nat) :
    marked (dirtyDecls m s) i = true ↔ ∃ hi : i < s.size, hit m s[i] = true :=
  ((localize m s).exactBits i).trans (work_iff m s i)

/-! ## A small stack compiler. The high bits stand for MUL and ADD.
A rule whose required features are present enables multiply-add fusion.
The key includes the entire term and resolved mode. Hashes and masks alone
never justify reusing a block. -/

inductive Expr where
  | input (lane : Fin 62)
  | lit (value : UInt64)
  | add (x y : Expr)
  | mul (x y : Expr)
  deriving DecidableEq, Hashable, Repr, Inhabited

def summary : Expr → CamSummary64
  | .input i => 1 <<< i.val.toUInt64
  | .lit _ => 0
  | .add x y => 0x8000000000000000 ||| summary x ||| summary y
  | .mul x y => 0x4000000000000000 ||| summary x ||| summary y

abbrev Inputs := Fin 62 → UInt64

def eval (ρ : Inputs) : Expr → UInt64
  | .input i => ρ i
  | .lit v => v
  | .add x y => eval ρ x + eval ρ y
  | .mul x y => eval ρ x * eval ρ y

inductive Instr where
  | load (i : Fin 62)
  | push (v : UInt64)
  | add | mul | madd
  deriving DecidableEq, Repr

abbrev Code := List Instr
abbrev Stack := List UInt64
def execute (ρ : Inputs) : Code → Stack → Stack
  | [], s => s
  | .load i :: k, s => execute ρ k (ρ i :: s)
  | .push v :: k, s => execute ρ k (v :: s)
  | .add :: k, y :: x :: s => execute ρ k ((x + y) :: s)
  | .mul :: k, y :: x :: s => execute ρ k ((x * y) :: s)
  | .madd :: k, z :: y :: x :: s => execute ρ k ((x * y + z) :: s)
  | _, _ => []

def emit (fuse : Bool) : Expr → Code → Code
  | .input i, k => .load i :: k
  | .lit v, k => .push v :: k
  | .add (.mul x y) z, k =>
    emit fuse x (emit fuse y (if fuse then emit fuse z (.madd :: k) else .mul :: emit fuse z (.add :: k)))
  | .add x y, k => emit fuse x (emit fuse y (.add :: k))
  | .mul x y, k => emit fuse x (emit fuse y (.mul :: k))

theorem emit_correct (ρ : Inputs) (fuse : Bool) (e : Expr) (k : Code) (s : Stack) :
    execute ρ (emit fuse e k) s = execute ρ k (eval ρ e :: s) := by
  induction e, k using emit.induct fuse generalizing s <;> cases fuse <;>
    simp_all [emit, eval, execute]

abbrev Key := Expr × Bool
def key (rules : List UInt64) (e : Expr) : Key :=
  let features := summary e
  (e, rules.any (fun m => hit m features))

structure Block where
  address : Key
  code : Code
  valid : code = emit address.2 address.1 []
  deriving DecidableEq

abbrev CodeSlab := Array Block
abbrev Store := Std.HashMap Key Block

def build (k : Key) : Block := ⟨k, emit k.2 k.1 [], rfl⟩

def indexSlab (a : CodeSlab) : Store :=
  a.foldl (fun m b => m.insert b.address b) {}

def fetch (pool : Store) (k : Key) : Block :=
  match pool[k]? with
  | some b => if b.address = k then b else build k
  | none => build k

@[simp] theorem fetch_eq (pool : Store) (k : Key) : fetch pool k = build k := by
  unfold fetch
  split
  · rename_i b _
    split
    · rename_i eq
      subst k
      cases b with | mk a c ok => cases ok; rfl
    · rfl
  · rfl

theorem block_correct (ρ : Inputs) (pool : Store) (rules : List UInt64) (e : Expr) (s : Stack) :
    execute ρ (fetch pool (key rules e)).code s = eval ρ e :: s := by
  rw [fetch_eq]
  exact emit_correct ρ _ e [] s

structure Graph where
  decls : Array Expr
  rules : List UInt64 := []

def compile (g : Graph) : CodeSlab := g.decls.map (fun e => build (key g.rules e))

inductive Change where
  | updateDecl (id : SymId) (value : Expr)
  | addRule (lhsMask : UInt64)
  deriving DecidableEq

inductive ΔEdit where
  | updateDecl (id : SymId) (value : Expr)
  | addRule (lhsMask : UInt64)
  | composeEdits (first second : ΔEdit)

def flatten : ΔEdit → List Change
  | .updateDecl id e => [.updateDecl id e]
  | .addRule m => [.addRule m]
  | .composeEdits f g => flatten f ++ flatten g

def edit (g : Graph) : Change → Graph
  | .updateDecl id e => {g with decls := g.decls.setIfInBounds id.toNat e}
  | .addRule m => {g with rules := m :: g.rules}

abbrev Write := Nat × Block
def write (slab : CodeSlab) (w : Write) := slab.setIfInBounds w.1 w.2

/-- A patch records writes in ascending declaration order. The list comes
from the same scan as the public bitset. It never traverses the clean rows. -/
def patch (pool : Store) (g : Graph) (s : Array UInt64) : Change → List Write
  | .updateDecl id e =>
      if id.toNat < g.decls.size then [(id.toNat, fetch pool (key g.rules e))] else []
  | .addRule m =>
      (localize m s).work.filterMap fun i =>
        g.decls[i]?.map fun e => (i, fetch pool (key (m :: g.rules) e))

def refresh (s : Array UInt64) : Change → Array UInt64
  | .updateDecl id e => s.setIfInBounds id.toNat (summary e)
  | .addRule _ => s

theorem refresh_eq (g : Graph) (δ : Change) :
    refresh (g.decls.map summary) δ = (edit g δ).decls.map summary := by
  cases δ <;> simp [refresh, edit, Array.map_setIfInBounds]

abbrev markings (g : Graph) (m : UInt64) := dirtyDecls m (g.decls.map summary)

theorem marked_iff (g : Graph) (m : UInt64) {i : Nat} (hi : i < g.decls.size) :
    marked (markings g m) i = true ↔ hit m (summary g.decls[i]) = true := by
  rw [markings, dirtyDecls_iff]
  exact ⟨fun ⟨_, h⟩ => by simpa using h, fun h => ⟨by simpa, by simpa using h⟩⟩

theorem patch_rule_mem (pool : Store) (g : Graph) (m : UInt64) {i : Nat} (hi : i < g.decls.size)
    (b : Block) :
    (i, b) ∈ patch pool g (g.decls.map summary) (.addRule m) ↔
    marked (markings g m) i = true ∧ b = build (key (m :: g.rules) g.decls[i]) := by
  rw [patch, List.mem_filterMap, markings, dirtyDecls, (localize _ _).exactBits]
  constructor
  · rintro ⟨j, w, eq⟩
    cases h : g.decls[j]? with
    | none => simp [h] at eq
    | some e =>
      simp only [h, Option.map_some, fetch_eq, Option.some.injEq, Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      rw [Array.getElem?_eq_getElem hi] at h
      cases h
      exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨i, w, by simp [hi]⟩

@[simp] theorem replay_size (ws : List Write) (a : CodeSlab) : (ws.foldl write a).size = a.size := by
  induction ws generalizing a <;> simp [*, write]

theorem replay_idle (ws : List Write) (a : CodeSlab) (i : Nat) (skip : ∀ b, (i, b) ∉ ws) :
    (ws.foldl write a)[i]? = a[i]? := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨j, b⟩ := w
    have ne : j ≠ i := by rintro rfl; exact skip b (by simp)
    rw [List.foldl_cons, ih _ (fun c h => skip c (List.mem_cons_of_mem _ h))]
    simp [write, ne]

private theorem replay_row (ws : List Write) (a : CodeSlab) (i : Nat) (hi : i < a.size)
    (target : Block) (ok : ∀ b, (i, b) ∈ ws → b = target)
    (present : a[i]? = some target ∨ (i, target) ∈ ws) :
    (ws.foldl write a)[i]? = some target := by
  induction ws generalizing a with
  | nil => simpa using present
  | cons w ws ih =>
    obtain ⟨j, b⟩ := w
    rw [List.foldl_cons]
    apply ih _ (by simpa [write]) (fun c hc => ok c (List.mem_cons_of_mem _ hc))
    by_cases e : j = i
    · subst j
      have hb := ok b (by simp)
      simp [write, hi, hb]
    · simpa [write, Array.getElem?_setIfInBounds, e, Ne.symm e] using present

theorem patch_correct (pool : Store) (g : Graph) (δ : Change) :
    (patch pool g (g.decls.map summary) δ).foldl write (compile g) = compile (edit g δ) := by
  cases δ with
  | updateDecl id e =>
    by_cases bound : id.toNat < g.decls.size
    · simp [patch, bound, write, compile, edit, Array.map_setIfInBounds]
    · simp [patch, bound, compile, edit, Array.setIfInBounds_eq_of_size_le (Nat.le_of_not_lt bound)]
  | addRule m =>
    apply Array.ext_getElem?
    intro i
    by_cases hi : i < g.decls.size
    · rw [show (compile (edit g (.addRule m)))[i]? =
        some (build (key (m :: g.rules) g.decls[i])) by simp [compile, edit, hi]]
      apply replay_row _ _ _ (by simpa [compile])
      · exact fun b hb => ((patch_rule_mem pool g m hi b).mp hb).2
      · by_cases markI : marked (markings g m) i = true
        · exact Or.inr ((patch_rule_mem pool g m hi _).mpr ⟨markI, rfl⟩)
        · have miss := mt (marked_iff g m hi).mpr markI
          left; simp [compile, key, hi, Bool.eq_false_iff.mpr miss]
    · rw [Array.getElem?_eq_none (by simpa [compile] using Nat.le_of_not_lt hi),
          Array.getElem?_eq_none (by simpa [compile, edit] using Nat.le_of_not_lt hi)]

/-- The invariant is erased at runtime. Each operation accepts a valid
arbitrary snapshot, including one obtained from a previous stream. -/
structure Snapshot where
  graph : Graph
  summaries : Array UInt64
  slab : CodeSlab
  masks : summaries = graph.decls.map summary
  current : slab = compile graph

def fresh (g : Graph) : Snapshot := ⟨g, g.decls.map summary, compile g, rfl, rfl⟩

theorem Snapshot.canonical (s : Snapshot) : s = fresh s.graph := by
  rcases s with ⟨g, _, _, rfl, rfl⟩; rfl

-- Inspect the old graph before consuming either array. Keeping a borrowed
-- copy alive through the updates would force two full array copies.
def applyChange (pool : Store) (s : Snapshot) (δ : Change) : Snapshot :=
  let ws := patch pool s.graph s.summaries δ
  ⟨edit s.graph δ, refresh s.summaries δ, ws.foldl write s.slab,
    by rw [s.masks, refresh_eq], by unfold ws; rw [s.masks, s.current, patch_correct]⟩

def stream (pool : Store) (s : Snapshot) (ds : List Change) := ds.foldl (applyChange pool) s

theorem stream_graph (pool : Store) (s : Snapshot) (ds : List Change) :
    (stream pool s ds).graph = ds.foldl edit s.graph := by
  induction ds generalizing s with
  | nil => rfl
  | cons δ ds ih => exact ih (applyChange pool s δ)

theorem stream_fresh (pool : Store) (s : Snapshot) (ds : List Change) :
    stream pool s ds = fresh (ds.foldl edit s.graph) :=
  (stream pool s ds).canonical.trans (congrArg fresh (stream_graph pool s ds))

def applyEdit (pool : Store) (s : Snapshot) (δ : ΔEdit) := stream pool s (flatten δ)

theorem stream_edits (pool : Store) (s : Snapshot) (ds : List ΔEdit) :
    ds.foldl (applyEdit pool) s = stream pool s (ds.flatMap flatten) := by
  induction ds generalizing s with
  | nil => rfl
  | cons δ ds ih => rw [List.foldl_cons, ih]; simp [applyEdit, stream, List.foldl_append]

/-- Every cached row still implements the current source term. -/
theorem Snapshot.correct (s : Snapshot) (i : Nat) (hi : i < s.graph.decls.size)
    (ρ : Inputs) (stack : Stack) :
    ∃ b, s.slab[i]? = some b ∧ execute ρ b.code stack = eval ρ s.graph.decls[i] :: stack := by
  rw [s.current, compile, Array.getElem?_map, Array.getElem?_eq_getElem hi]
  exact ⟨_, rfl, emit_correct ρ _ _ [] stack⟩

/-! ## Bridge runs. Many different logs can yield the same slab. The
composition law must identify the actual logs, including overwritten rows. -/

def action {X D : Type} (step : X → D → X) : Comp where
  State := X
  Run x y := {ds : List D // ds.foldl step x = y}
  stay _ := ⟨[], rfl⟩
  seq p q := ⟨p.val ++ q.val, by rw [List.foldl_append, p.property, q.property]⟩
  stay_seq _ := rfl
  seq_stay p := Subtype.ext (List.append_nil p.val)
  assoc _ _ _ := Subtype.ext (List.append_assoc ..)

abbrev edits := action edit
abbrev writes := action write

def runs : Comp where
  State := Snapshot
  Run s t := edits.Run s.graph t.graph × writes.Run s.slab t.slab
  stay s := (edits.stay s.graph, writes.stay s.slab)
  seq p q := (edits.seq p.1 q.1, writes.seq p.2 q.2)
  stay_seq _ := rfl
  seq_stay _ := Prod.ext (edits.seq_stay _) (writes.seq_stay _)
  assoc _ _ _ := Prod.ext (edits.assoc ..) (writes.assoc ..)

def bridge : Skew edits writes where
  B := runs
  up := ⟨Snapshot.graph, Prod.fst, fun _ => rfl, fun _ _ => rfl⟩
  down := ⟨Snapshot.slab, Prod.snd, fun _ => rfl, fun _ _ => rfl⟩
  RealizePt := Snapshot
  ObservePt := Snapshot
  realizeAt := id
  observeAt := id

def liveLog (pool : Store) (s : Snapshot) : List Change → List Write
  | [] => []
  | δ :: ds => patch pool s.graph s.summaries δ ++ liveLog pool (applyChange pool s δ) ds

/-- Independent reference enumeration, with neither a store nor a
summary array. Recompute the features directly from each source AST. -/
def referenceWrites (g : Graph) : Change → List Write
  | .updateDecl id e =>
      if id.toNat < g.decls.size then [(id.toNat, build (key g.rules e))] else []
  | .addRule m =>
      ((List.range g.decls.size).filter (fun i => g.decls[i]?.any (fun e => hit m (summary e)))).filterMap
        fun i => g.decls[i]?.map fun e => (i, build (key (m :: g.rules) e))

theorem patch_exact (pool : Store) (g : Graph) (δ : Change) :
    patch pool g (g.decls.map summary) δ = referenceWrites g δ := by
  cases δ <;> simp [patch, referenceWrites, work_eq, Option.any_map]

/-- Batch provenance is independent of the final image, which is
computed by a single map over the edited graph. -/
def audit (g : Graph) : List Change → List Write
  | [] => []
  | δ :: ds => referenceWrites g δ ++ audit (edit g δ) ds

theorem log_eq (pool : Store) (s : Snapshot) (ds : List Change) :
    liveLog pool s ds = audit s.graph ds := by
  induction ds generalizing s with
  | nil => rfl
  | cons δ ds ih =>
    rw [liveLog, audit, ih, s.masks]
    rw [patch_exact]; rfl

theorem replay_live (pool : Store) (s : Snapshot) (ds : List Change) :
    (liveLog pool s ds).foldl write s.slab = (stream pool s ds).slab := by
  induction ds generalizing s with
  | nil => rfl
  | cons δ ds ih => rw [liveLog, List.foldl_append]; exact ih (applyChange pool s δ)

theorem log_append (pool : Store) (s : Snapshot) (f g : List Change) :
    liveLog pool s (f ++ g) = liveLog pool s f ++ liveLog pool (stream pool s f) g := by
  induction f generalizing s with
  | nil => rfl
  | cons δ f ih =>
    rw [List.cons_append, liveLog, ih, liveLog, List.append_assoc]
    rfl

def streamedRun (pool : Store) (s : Snapshot) (ds : List Change) : RunFrom runs s :=
  ⟨stream pool s ds, ⟨ds, (stream_graph pool s ds).symm⟩,
    ⟨liveLog pool s ds, replay_live pool s ds⟩⟩

def batchRun (s : Snapshot) (ds : List Change) : RunFrom runs s :=
  ⟨fresh (ds.foldl edit s.graph), ⟨ds, rfl⟩, ⟨audit s.graph ds, by
    rw [← log_eq {} s ds, replay_live, stream_fresh]⟩⟩

private theorem run_ext {s : Snapshot} {p q : RunFrom runs s}
    (a : p.2.1.val = q.2.1.val) (c : p.2.2.val = q.2.2.val) : p = q := by
  rcases p with ⟨x, ⟨f, hf⟩, ⟨w, hw⟩⟩
  rcases q with ⟨y, ⟨g, hg⟩, ⟨v, hv⟩⟩
  change f = g at a
  change w = v at c
  subst g v
  have e : x = y := x.canonical.trans ((congrArg fresh (hf.symm.trans hg)).trans y.canonical.symm)
  cases e; rfl

theorem stream_batch_run (pool : Store) (s : Snapshot) (ds : List Change) :
    streamedRun pool s ds = batchRun s ds :=
  run_ext rfl (log_eq pool s ds)

/-- Every request also meets the skew realization interface with no slack. -/
theorem compiler_realizes : bridge.Realizes (Sinter.Towers.NoSlack edits) := by
  intro s z f
  have run : ∃ p : runs.Run s (fresh z), p.1 = f := by
    rcases f with ⟨ds, rfl⟩
    exact ⟨(batchRun s ds).2, rfl⟩
  obtain ⟨p, eq⟩ := run
  exact ⟨fresh z, p, edits.stay _, .stay _, eq.trans (edits.seq_stay f).symm⟩

def strategy (pool : Store) : Strategy bridge.up := fun s {a} f =>
  ⟨(streamedRun pool s f.val).1, (streamedRun pool s f.val).2,
    (stream_graph pool s f.val).trans f.property, by
      have keep {x y z : edits.State} (e : y = z) (p : edits.Run x y) :
          (castEnd (A := edits) e p).val = p.val := by cases e; rfl
      exact Subtype.ext (keep _ _)⟩

theorem strategy_comp (pool : Store) : PreservesComposition (strategy pool) := by
  intro s a b f g
  have keep {x y z : edits.State} (e : x = y) (p : edits.Run y z) :
      (castStart (A := edits) e p).val = p.val := by cases e; rfl
  let first := strategy pool s f
  let rest := castStart (A := edits) first.endpoint g
  have er : rest.val = g.val := keep _ _
  apply run_ext
  · change f.val ++ g.val = f.val ++ rest.val
    rw [er]
  · change liveLog pool s (f.val ++ g.val) =
      liveLog pool s f.val ++ liveLog pool (stream pool s f.val) rest.val
    rw [er]; exact log_append pool s f.val g.val

def compilerLens (pool : Store) : DeltaLens bridge.up where
  realize := strategy pool
  identity _ := rfl
  composition := strategy_comp pool

def request (s : Snapshot) (ds : List Change) : edits.Run s.graph (ds.foldl edit s.graph) :=
  ⟨ds, rfl⟩

/-- Submit each request separately, composing the returned bridge runs.
The next request starts at the previous response, even for nested edits. -/
def submit (pool : Store) (s : Snapshot) : List ΔEdit → RunFrom runs s
  | [] => ⟨s, runs.stay s⟩
  | δ :: ds =>
    let p := chosen (compilerLens pool).realize s (request s (flatten δ))
    let q := submit pool p.1 ds
    ⟨q.1, runs.seq p.2 q.2⟩

theorem submit_eq (pool : Store) (s : Snapshot) (ds : List ΔEdit) :
    submit pool s ds = streamedRun pool s (ds.flatMap flatten) := by
  induction ds generalizing s with
  | nil => rfl
  | cons δ ds ih =>
    rw [submit, List.flatMap_cons]
    dsimp only
    erw [ih]
    apply run_ext
    · rfl
    exact (log_append pool s (flatten δ) (ds.flatMap flatten)).symm

/-- All three laws for the executable strategy, plus independent batch
agreement on the full dependent pair and the user-facing stream of trees. -/
theorem deltaCompiler_is_deltaLens (pool : Store) (s : Snapshot) (ds : List ΔEdit) :
    let es := ds.flatMap flatten
    let lens := compilerLens pool
    StrongRealizability bridge.up ∧
    chosen lens.realize s (edits.stay _) = ⟨s, runs.stay s⟩ ∧
    PreservesComposition lens.realize ∧
    submit pool s ds = chosen lens.realize s (request s es) ∧
    chosen lens.realize s (request s es) = batchRun s es ∧
    ds.foldl (applyEdit pool) s = fresh (es.foldl edit s.graph) ∧
    (ds.foldl (applyEdit pool) s).slab = compile (es.foldl edit s.graph) := by
  intro es lens
  have eq := (stream_edits pool s ds).trans (stream_fresh pool s es)
  exact ⟨lens.strong, lens.identity s, lens.composition, submit_eq pool s ds,
    stream_batch_run pool s es, eq, congrArg Snapshot.slab eq⟩

/-! ## Selective observation of actual slab writes

A component runs a log of blocks. Its abstract observer sees the content
addresses in order. A cold component issues no writes, even if re-emitting
an identical block would happen to preserve the final array. -/
namespace Rows
open Sinter.Towers

abbrev cell := action (fun (_ : Option Block) (b : Block) => some b)
abbrev addresses := action (fun (_ : Option Key) (k : Key) => some k)

private theorem project (bs : List Block) (s : Option Block) :
    (bs.map Block.address).foldl (fun _ b => some b) (s.map Block.address) =
      (bs.foldl (fun _ b => some b) s).map Block.address := by
  induction bs generalizing s with
  | nil => rfl
  | cons b _ ih => exact ih (some b)

def row : Skew addresses cell where
  B := cell
  up := {
    at_ := Option.map Block.address
    run f := ⟨f.val.map Block.address, (project _ _).trans (congrArg (Option.map _) f.property)⟩
    run_stay _ := rfl
    run_seq _ _ := Subtype.ext List.map_append }
  down := (identity cell).down
  RealizePt := cell.State
  ObservePt := cell.State
  realizeAt := id
  observeAt := id

def bank (n : Nat) := parallelSkew (fun _ : Fin n => row)

def column (i : Nat) (ws : List Write) :=
  ws.filterMap fun w => if w.1 = i then some w.2 else none

theorem replay_column (a : CodeSlab) (i : Nat) (hi : i < a.size) (ws : List Write) :
    (column i ws).foldl (fun _ b => some b) a[i]? = (ws.foldl write a)[i]? := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, ← ih (write a w) (by simpa [write])]
    by_cases e : w.1 = i <;> simp [column, write, e, hi]

def cells (g : Graph) (m : UInt64) (pool : Store) :
    (bank g.decls.size).B.Run
      (fun i => (compile g)[i.val]?) (fun i => (compile (edit g (.addRule m)))[i.val]?) :=
  fun i => ⟨column i.val (patch pool g (g.decls.map summary) (.addRule m)), by
    rw [replay_column _ _ (by simp [compile]), patch_correct]⟩

theorem idle (g : Graph) (m : UInt64) (pool : Store) (i : Fin g.decls.size)
    (clean : marked (markings g m) i.val = false) :
    (cells g m pool i).val = [] ∧
      (compile (edit g (.addRule m)))[i.val]? = (compile g)[i.val]? := by
  have skip (b : Block) : (i.val, b) ∉ patch pool g (g.decls.map summary) (.addRule m) :=
    fun h => Bool.false_ne_true (clean.symm.trans ((patch_rule_mem pool g m i.isLt b).mp h).1)
  constructor
  · apply List.filterMap_eq_nil_iff.mpr
    rintro ⟨j, b⟩ hb
    exact ite_eq_right (fun e : j = i.val => skip b (e ▸ hb))
  · rw [← patch_correct pool g (.addRule m)]
    exact replay_idle _ _ _ skip

theorem selective (g : Graph) (m : UInt64) (pool : Store) :
    let n := g.decls.size
    let z := fun i : Fin n => (compile (edit g (.addRule m)))[i.val]?
    ∃ (z' : Fin n → cell.State) (k : ∀ i, cell.Run (z i) (z' i)),
      ∀ i : Fin n, ComponentFlushed row (NoSlack cell) ((compile g)[i.val]?) (z := z i)
        (cells g m pool i) (marked (markings g m) i.val) (z' i) (k i) := by
  intro n z
  exact selectiveObserve (I := fun _ => row) (S := fun _ => NoSlack cell)
    (fun i : Fin n => marked (markings g m) i.val)
    (fun _ _ => identity_observes cell) (fun i => (compile g)[i.val]?) (z := z)
    ((bank n).down.run (cells g m pool))

end Rows
end Sinter.Core.Delta
