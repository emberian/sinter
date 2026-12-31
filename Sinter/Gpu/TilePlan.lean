-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Ui.PixelObservation
import Sinter.Core.ObservationDispatch

/-!
# Choosing an implementation for repeated queries on one tile

Compare scanning the hit stream per client with selecting once into a
shared array. Each strategy invokes the same client steps on the same
ordered hits. Count the input visits, array pushes and array visits
that differ between the strategies. These are logical operations.
Device scheduling, capacity growth and timing need separate models.

The dispatcher consumes existing counts with proofs tying them to the
batch. Computing a missing histogram would be additional work.
-/
set_option autoImplicit false

namespace Sinter.Gpu.TilePlan
open AtomicBins Sinter.Core.Omni Sinter.Core.Observation

variable {n : Nat} {α σ β : Type} {E : EffectSig}

structure Client (n : Nat) (α σ : Type) where
  step : Step n α σ
  initial : σ

structure Task (n : Nat) (α σ : Type) where
  hits : Hits n α
  tile : Fin n
  clients : List (Client n α σ)

/-- Logical answers in request order, including repeated requests. -/
def Task.answers (q : Task n α σ) : List σ :=
  q.clients.map fun c => (bin q.hits q.tile).foldl c.step c.initial

structure Work where
  source : Nat
  writes : Nat
  replay : Nat
  deriving DecidableEq, Repr

def Work.total (w : Work) : Nat := w.source + w.writes + w.replay

structure Run (σ : Type) where
  values : List σ
  work : Work
  deriving DecidableEq, Repr

/-- Increment the counter in the same step that visits an element. -/
private def tick (step : σ → β → σ) (state : σ × Nat) (x : β) : σ × Nat :=
  (step state.1 x, state.2 + 1)

private theorem visits (step : σ → β → σ) (xs : List β) (z : σ) (k : Nat) :
    xs.foldl (tick step) (z,k) = (xs.foldl step z, k + xs.length) := by
  induction xs generalizing z k with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, tick, ih, List.foldl_cons, List.length_cons]
    simp [Nat.add_assoc, Nat.add_comm 1]

def scan (q : Task n α σ) : Run σ :=
  let runs := q.clients.map fun c =>
    q.hits.foldl (tick (selectStep q.tile c.step)) (c.initial,0)
  ⟨runs.map Prod.fst, ⟨(runs.map Prod.snd).sum,0,0⟩⟩

/-- Each matching hit is pushed once. The final array size counts these
    writes exactly because selection starts empty and never removes a hit. -/
def collect (xs : Hits n α) (t : Fin n) : Array (Fin n × α) × Nat :=
  xs.foldl (tick (selectStep t Array.push)) (#[],0)

private theorem ordered (xs : Hits n α) (t : Fin n) (a : Array (Fin n × α)) :
    (xs.foldl (selectStep t Array.push) a).toList = a.toList ++ bin xs t := by
  induction xs generalizing a with
  | nil => simp [bin]
  | cons h hs ih =>
    rw [List.foldl_cons, ih]
    by_cases tag : h.1 = t <;> simp [bin, selectStep, tag, List.append_assoc]

theorem collect_spec (xs : Hits n α) (t : Fin n) :
    (collect xs t).1.toList = bin xs t ∧ (collect xs t).2 = xs.length := by
  simp [collect, visits, ordered]

/-- The one selection is outside the client loop. The loop visits
    only the compact array, in the same order for every client. -/
def share (q : Task n α σ) : Run σ :=
  let selected := collect q.hits q.tile
  let runs := q.clients.map fun c =>
    selected.1.foldl (tick c.step) (c.initial,0)
  ⟨runs.map Prod.fst, ⟨selected.2,selected.1.size,(runs.map Prod.snd).sum⟩⟩

def scanWork (total clients : Nat) : Work := ⟨clients * total,0,0⟩
def shareWork (total selected clients : Nat) : Work := ⟨total,selected,clients * selected⟩

theorem scan_spec (q : Task n α σ) :
    scan q = ⟨q.answers, scanWork q.hits.length q.clients.length⟩ := by
  simp [scan, Task.answers, bin_fold, direct, scanWork, visits, Function.comp_def,
    List.map_const', List.sum_replicate_nat]

theorem share_spec (q : Task n α σ) :
    share q = ⟨q.answers, shareWork q.hits.length (bin q.hits q.tile).length q.clients.length⟩ := by
  obtain ⟨entries, tests⟩ := collect_spec q.hits q.tile
  have size := congrArg List.length entries
  rw [Array.length_toList] at size
  simp only [share, ← Array.foldl_toList]
  simp [Task.answers, shareWork, entries, tests, size,
    visits, Function.comp_def, List.map_const', List.sum_replicate_nat]

/-- Executable strategies omit the counters. -/
def scanValues (q : Task n α σ) : List σ :=
  q.clients.map fun c => direct q.hits q.tile c.step c.initial

def shareValues (q : Task n α σ) : List σ :=
  let selected := q.hits.foldl (selectStep q.tile Array.push) #[]
  q.clients.map fun c => selected.foldl c.step c.initial

theorem scan_values (q : Task n α σ) : scanValues q = (scan q).values := by
  simp [scan, scanValues, visits, direct, Function.comp_def]

theorem share_values (q : Task n α σ) : shareValues q = (share q).values := by
  simp only [shareValues, share, collect, visits, ← Array.foldl_toList]
  simp [Function.comp_def]

/-- A histogram and batch sizes supplied by earlier work. The proofs
    erase. Selection does not inspect the stream to recover these counts. -/
structure Batch (n : Nat) (α σ : Type) where
  task : Task n α σ
  total : Nat
  selected : Nat
  requests : Nat
  size_eq : task.hits.length = total
  selected_eq : (bin task.hits task.tile).length = selected
  requests_eq : task.clients.length = requests

namespace Batch

variable (b : Batch n α σ)

/-- Capacity is a budget in stored hits, independent of byte layout.
    Ties use the direct path, which needs no temporary bin. -/
def useShared (capacity : Nat) : Bool :=
  decide (b.selected ≤ capacity ∧
    (shareWork b.total b.selected b.requests).total < (scanWork b.total b.requests).total)

def run (capacity : Nat) : Run σ :=
  if b.useShared capacity then share b.task else scan b.task

def execute (capacity : Nat) : List σ :=
  if b.useShared capacity then shareValues b.task else scanValues b.task

theorem execute_eq (capacity : Nat) : b.execute capacity = (b.run capacity).values := by
  unfold execute run
  split
  · exact share_values _
  · exact scan_values _

theorem scan_eq : scan b.task = ⟨b.task.answers, scanWork b.total b.requests⟩ := by
  rw [scan_spec,b.size_eq,b.requests_eq]

theorem share_eq : share b.task = ⟨b.task.answers, shareWork b.total b.selected b.requests⟩ := by
  rw [share_spec,b.size_eq,b.selected_eq,b.requests_eq]

theorem result (capacity : Nat) : (b.run capacity).values = b.task.answers := by
  unfold run
  rw [b.scan_eq,b.share_eq]
  split <;> rfl

theorem shared_iff (capacity : Nat) :
    b.useShared capacity = true ↔
      b.selected ≤ capacity ∧ b.total + b.selected + b.requests * b.selected < b.requests * b.total := by
  rw [useShared, decide_eq_true_eq]
  simp [shareWork,scanWork,Work.total]

/-- The chosen implementation fits the logical buffer and performs
    no more counted work than either feasible alternative. -/
theorem optimal (capacity : Nat) :
    (b.run capacity).work.writes ≤ capacity ∧
    (b.run capacity).work.total ≤ (scan b.task).work.total ∧
    ((share b.task).work.writes ≤ capacity →
      (b.run capacity).work.total ≤ (share b.task).work.total) := by
  unfold run
  rw [b.scan_eq,b.share_eq]
  split <;> rename_i h <;> rw [b.shared_iff] at h <;>
    simp [scanWork,shareWork,Work.total] <;> omega

def source (b : Batch n α σ) : OmniTree E (Task n α σ) := .ret b.task

private def strategy (exec : Task n α σ → List σ) (law : ∀ q, exec q = q.answers) :
    Plan (source (E := E)) (@Task.answers n α σ) where
  Input := Task n α σ
  project := Batch.task
  run q := .ret (exec q)
  correct q := Answers.pure (law q.task).symm

/-- Dispatch before running a strategy. Only the chosen implementation
    and the task survive selection. -/
def plan (capacity : Nat) : Plan (source (E := E)) (@Task.answers n α σ) :=
  Plan.select (fun b => b.useShared capacity)
    (strategy shareValues (fun q => by rw [share_values,share_spec]))
    (strategy scanValues (fun q => by rw [scan_values,scan_spec]))

theorem plan_run (capacity : Nat) :
    let p := plan (E := E) (n := n) (α := α) (σ := σ) capacity
    p.run (p.project b) = .ret (b.execute capacity) := by
  simp only [plan, Plan.select, strategy, execute]
  split <;> rfl

theorem single (capacity : Nat) (one : b.requests = 1) :
    b.useShared capacity = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [b.shared_iff,one,Nat.one_mul,Nat.one_mul] at h
  omega

theorem dense (capacity : Nat) (all : b.selected = b.total) :
    b.useShared capacity = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  rw [b.shared_iff,all] at h
  omega


/-- The scratch budget can arrive after counts have been discarded.
    Keep the smallest capacity that selects sharing, or none when
    sharing cannot win. This is information for the selector only.
    Either implementation still requires its task. -/
def threshold : Option Nat :=
  if (shareWork b.total b.selected b.requests).total < (scanWork b.total b.requests).total
  then some b.selected else none

def route (limit : Option Nat) (capacity : Nat) : Bool :=
  limit.any (· ≤ capacity)

theorem route_eq (capacity : Nat) :
    route b.threshold capacity = b.useShared capacity := by
  unfold threshold route useShared
  split <;> simp_all

private theorem distinctRoutes {x y : Option Nat} (h : ∀ c, route x c = route y c) :
    x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some n =>
      have := h n
      simp [route] at this
  | some m =>
    cases y with
    | none =>
      have := h m
      simp [route] at this
    | some n =>
      have l := h m
      have r := h n
      simp [route] at l r
      exact congrArg some (Nat.le_antisymm r l)

/-- An exact summary of all future routing decisions. Any other
    correct selector must separate unequal thresholds. No minimal
    byte-size or time claim follows from this characterization. -/
theorem threshold_iff (other : Batch n α σ) :
    b.threshold = other.threshold ↔ ∀ c, b.useShared c = other.useShared c := by
  simp only [← route_eq]
  exact ⟨fun h _ => by rw [h],distinctRoutes⟩

def policy : Deferred (fun _ : Batch n α σ => ()) (fun _ => Nat)
    (fun x c => x.useShared c) (Option Nat) where
  save := threshold
  read _ := route
  correct x c := x.route_eq c

/-- A delayed implementation has to reconstruct the branch as well
    as its payload using only the task and the selection threshold. -/
def dispatch (capacity : Nat) :
    Plan.Dispatch (fun x : Batch n α σ => (x.threshold,x.task))
      (fun x => x.useShared capacity)
      (strategy (E := E) shareValues (fun q => by rw [share_values,share_spec]))
      (strategy scanValues (fun q => by rw [scan_values,scan_spec])) :=
  .ofBranches (fun k => route k.1 capacity)
    (fun k _ => k.2) (fun k _ => k.2)
    (fun x => x.route_eq capacity) (fun _ _ => rfl) (fun _ _ => rfl)

theorem delayed_eq (capacity : Nat) :
    let p := (dispatch (E := E) (n := n) (α := α) (σ := σ) capacity).delayed
    p.run (p.project b) = .ret (b.execute capacity) :=
  ((dispatch (E := E) capacity).run_eq b).trans (b.plan_run capacity)

end Batch

/-! Specialize the planner to actual pixel requests on one tile. Chrome
    bypasses binning in the compositor, so these clients are below it. -/
open Sinter.Ui.Compositor

structure Pixel (f : Frame) (t : Fin f.tiles) where
  x : Nat
  y : Nat
  insideX : x < f.width.toNat
  insideY : y < f.height.toNat
  below : f.chromeHeight.toNat ≤ y
  tile : y / 16 * f.cols + x / 16 = t.val

variable {f : Frame} {t : Fin f.tiles}

def Pixel.client (p : Pixel f t) : Client f.tiles Entry (BitVec 32) :=
  ⟨f.shade (BitVec.ofNat 32 p.x) (BitVec.ofNat 32 p.y), f.background.toBitVec⟩

/-- Reuse the clipped hit count and tile histogram. No fresh count pass
    is hidden in the input projection. -/
structure Pixels (f : Frame) (t : Fin f.tiles) where
  queries : List (Pixel f t)
  total : Nat
  occupancy : UInt32
  total_eq : f.totalClippedTileHits = total
  occupancy_eq : f.tileCounts t = occupancy

def Pixels.batch (ps : Pixels f t) (v : Valid f) : Batch f.tiles Entry (BitVec 32) where
  task := ⟨f.hits,t,ps.queries.map Pixel.client⟩
  total := ps.total
  selected := ps.occupancy.toNat
  requests := ps.queries.length
  size_eq := (hits_length f).trans ps.total_eq
  selected_eq := by
    rw [← ps.occupancy_eq]
    exact (count_exact (hits_fit v) t).symm
  requests_eq := List.length_map _

def Pixels.render (ps : Pixels f t) (v : Valid f) (capacity : Nat) : List (Option UInt32) :=
  ((ps.batch v).execute capacity).map fun color => some (UInt32.ofBitVec color)

theorem Pixels.render_eq (ps : Pixels f t) (v : Valid f) (capacity : Nat)
    {co : List (Fin f.tiles)} (order : co.Perm (List.finRange f.tiles)) :
    ps.render v capacity = ps.queries.map fun p => f.finePixel co p.x p.y := by
  rw [render, Batch.execute_eq, Batch.result]
  simp only [batch, Task.answers, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro p _
  rw [Sinter.Ui.Compositor.direct_pixel v order]
  simp [Frame.directPixel,p.insideX,p.insideY,Nat.not_lt.mpr p.below,p.tile,t.isLt,
    Pixel.client,bin_fold]

end Sinter.Gpu.TilePlan
