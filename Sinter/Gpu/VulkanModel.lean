-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Gpu.SpirvAtomics
import Sinter.Ir.Sem

/-!
# Coherent mappings, one queue, one timeline

The host API retains a list of access footprints, not shader code. A Kernel
supplies deterministic effects as a function of the signal, operation ordinal,
descriptor reads and destination. The only data fed to a kernel are snapshots of
its declared reads. All effects are confined to declared writes. One dispatch is
a transaction at this boundary. Internal synchronization is a shader obligation.

Each queue operation creates versions of physical bytes. A cached reader skips
unpublished versions. A serial reader sees the newest write unconditionally.
The proof compares all observations and the resulting memory, including bytes
that are still private to an outstanding submission.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Sinter.Gpu.VulkanModel
open Sinter.Gpu.VulkanHostApi
open Sinter.Ir

abbrev Address := Nat × Nat
abbrev Memory := Address → UInt8

/-- All aliases of a memory object index one backing allocation. -/
def arenaMemory (arenas : Nat → ArenaView) : Memory :=
  fun p => if h : p.2 < (arenas p.1).bytes.size then (arenas p.1).bytes[p.2] else 0

abbrev Bytes := Nat → UInt8
abbrev Inbox := List (Span × Bytes)

def SpanIndex (s : Span) (j : Nat) : Address := (s.memory, s.lo + j)

def Hits (s : Span) (p : Address) : Prop := s.memory = p.1 ∧ s.contains p.2

instance (s : Span) (p : Address) : Decidable (Hits s p) := by
  unfold Hits Span.contains
  infer_instance

def byteOf (x : UInt32) (i : Nat) : UInt8 :=
  (x >>> UInt32.ofNat (8 * (i % 4))).toUInt8

def wordAt (b : Bytes) (i : Nat) : UInt32 :=
  (b i).toUInt32 ||| ((b (i+1)).toUInt32 <<< 8) |||
  ((b (i+2)).toUInt32 <<< 16) ||| ((b (i+3)).toUInt32 <<< 24)

def upload (s : Span) (data : List UInt32) (old : Memory) : Memory := fun p =>
  if Hits s p then
    let j := p.2 - s.lo
    byteOf (data[j/4]?.getD 0) j
  else old p

inductive Domain where
  | HostDomain | TransferDomain | ComputeShaderDomain | IndirectDomain
  deriving DecidableEq, Repr

def domain : VkPipelineStageFlags2 → Domain
  | .host => .HostDomain
  | .transfer => .TransferDomain
  | .drawIndirect => .IndirectDomain
  | .computeShader | .allCommands => .ComputeShaderDomain

/-- A version resides in its producer domain until published. A release
retains its paired destination stages and access mask. -/
structure Line where
  source : Touch
  scopes : Cache := []
  data : Address → Option UInt8

def Line.publish (l : Line) (b : VkBufferMemoryBarrier2) : Line :=
  { l with scopes := release l.source l.scopes b }

def Line.dirty (l : Line) (d : Domain) (p : Address) : Bool :=
  domain l.source.stage == d && (l.data p).isSome &&
    byteState l.source l.scopes p.2 == .dirty

def Line.visible (l : Line) (d : Domain) (y : Touch) (p : Address) : Bool :=
  domain y.stage == d && byteState y l.scopes p.2 == .visible

/-- Overlay versions, newest first. A missing byte leaves its predecessor intact. -/
def latest (base : Memory) (p : Address) : List Line → UInt8
  | [] => base p
  | l :: ls =>
    if Hits l.source.span p ∧ l.source.access.writes = true then
      (l.data p).getD (latest base p ls)
    else latest base p ls

def cached (base : Memory) (y : Touch) (p : Address) : List Line → UInt8
  | [] => base p
  | l :: ls =>
    if Hits l.source.span p ∧ l.source.access.writes = true ∧
        l.visible (domain y.stage) y p = true then
      (l.data p).getD (cached base y p ls)
    else cached base y p ls

inductive Mode where
  | scoped | serial

def observe (mode : Mode) (base : Memory) (log : List Line) (y : Touch) : Bytes :=
  fun j => if j < y.span.size then
    match mode with
    | .scoped => cached base y (SpanIndex y.span j) log
    | .serial => latest base (SpanIndex y.span j) log
  else 0

def snapshot (mode : Mode) (base : Memory) (log : List Line) (xs : List Touch) : Inbox :=
  (xs.filter fun y => !y.access.writes).map fun y => (y.span, observe mode base log y)

/-- Read-only snapshots are passed in binding order. A storage effect can
leave padding unchanged. Atomic bindings operate on complete aligned words,
with one modular fetch-add per specified increment. -/
structure Kernel where
  store : UInt64 → Nat → Inbox → Span → Nat → Option UInt8
  increment : UInt64 → Nat → Inbox → Span → Nat → Option UInt32

structure Queue where
  log : List Line := []
  staging : Bytes := fun _ => 0
  reads : List Inbox := []
  pc : Nat := 0

/-- Membership queries for per-domain cache sets. Multiple versions of the
same physical address may coexist until their producing operations retire. -/
def Queue.dirty (q : Queue) (d : Domain) (p : Address) : Bool :=
  q.log.any fun l => l.dirty d p

def Queue.visible (q : Queue) (d : Domain) (y : Touch) (p : Address) : Bool :=
  decide (Hits y.span p) && q.log.any (fun l => (l.data p).isSome && l.visible d y p)

def inputFor (reads : Inbox) (s : Span) : Bytes :=
  fun j => ((reads.find? fun pair => decide (pair.1 = s)).map (fun pair => pair.2 j)).getD 0

def produce (k : Kernel) (signal : UInt64) (q : Queue) (reads : Inbox) (x : Touch)
    (j : Nat) : Option UInt8 :=
  match x.access with
  | .transferWrite => some (q.staging j)
  | .shaderStorageWrite => k.store signal q.pc reads x.span j
  | .shaderAtomicWrite => do
    let off := j / 4 * 4
    guard (x.span.lo % 4 = 0 ∧ off + 4 ≤ x.span.size)
    let n ← k.increment signal q.pc reads x.span off
    let old := wordAt (inputFor reads x.span) off
    return byteOf (SpirvAtomics.Binary.iAdd.eval old n) j
  | _ => none

def issue (k : Kernel) (signal : UInt64) (q : Queue) (xs : List Touch) (reads : Inbox) : Queue :=
  let fresh := xs.map fun x => Line.mk x [] fun p =>
    if Hits x.span p then produce k signal q reads x (p.2 - x.span.lo) else none
  let staging := match xs with
    | [x] => if x.access == .transferRead then inputFor reads x.span else q.staging
    | _ => q.staging
  ⟨fresh ++ q.log, staging, reads :: q.reads, q.pc + 1⟩

def barrier (q : Queue) (b : VkBufferMemoryBarrier2) : Queue :=
  { q with log := q.log.map (·.publish b) }

def execute (mode : Mode) (k : Kernel) (signal : UInt64) (base : Memory) :
    Queue → List Op → Queue
  | q, [] => q
  | q, .barrier b :: ops => execute mode k signal base (barrier q b) ops
  | q, .use xs :: ops =>
    let reads := snapshot mode base q.log xs
    execute mode k signal base (issue k signal q xs reads) ops

/-! ## Forward simulation of a command buffer -/

def Agrees (a b : Memory) (xs : List Touch) : Prop :=
  ∀ x ∈ xs, ∀ p, Hits x.span p → a p = b p

def Ready (ls : List Line) (ops : List Op) : Prop :=
  ∀ l ∈ ls, (∀ b ∈ l.scopes, b.releases l.source = true) ∧
    checkAfter l.source l.scopes ops = true

private theorem published {l : Line} {y : Touch} {p : Address}
    (origin : ∀ b ∈ l.scopes, b.releases l.source = true)
    (allowed : (!l.source.conflicts y || l.scopes.any (fun b => b.acquires l.source y)) = true)
    (hx : Hits l.source.span p) (hy : Hits y.span p) (wr : l.source.access.writes = true) :
    l.visible (domain y.stage) y p = true := by
  have conf : l.source.conflicts y = true := by
    simp only [Touch.conflicts, wr, Bool.true_or, Bool.true_and, Span.overlaps, decide_eq_true_eq]
    unfold Hits Span.contains Span.hi at hx hy
    unfold Span.hi
    omega
  simp only [conf, Bool.not_true, Bool.false_or, List.any_eq_true] at allowed
  obtain ⟨b, hb, acq⟩ := allowed
  have rel := origin b hb
  simp only [VkBufferMemoryBarrier2.releases, decide_eq_true_eq] at rel
  simp only [VkBufferMemoryBarrier2.acquires, decide_eq_true_eq] at acq
  have inside : b.span.contains p.2 := by
    unfold Hits Span.contains at hx hy
    unfold Span.contains
    omega
  have vis : byteState y l.scopes p.2 = .visible := by
    unfold byteState
    apply ite_eq_left
    exact List.any_eq_true.mpr ⟨b, List.mem_filter.mpr
      ⟨hb, decide_eq_true ⟨rel.2.1.trans (hx.1.trans hy.1.symm), inside⟩⟩,
      decide_eq_true ⟨acq.1, acq.2.1 wr⟩⟩
  simp [Line.visible, vis]

#trjitt_verify_axioms published

private theorem byte_exact {ls : List Line} {ops : List Op} {xs : List Touch}
    (ready : Ready ls (.use xs :: ops)) {y : Touch} (hy : y ∈ xs) {p : Address}
    (hit : Hits y.span p) {a b : Memory} (same : a p = b p) :
    cached a y p ls = latest b p ls := by
  induction ls with
  | nil => exact same
  | cons l ls ih =>
    have rest := ih (fun z hz => ready z (.tail _ hz))
    obtain ⟨origin, after⟩ := ready l (.head _)
    have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp after).1 y hy
    by_cases h : Hits l.source.span p ∧ l.source.access.writes = true
    · have vis := published origin ok h.1 hit h.2
      simp [cached, latest, h.1, h.2, vis, rest]
    · simp only [cached, latest, ite_eq_right h, rest]
      rw [ite_eq_right (fun bad => h ⟨bad.1, bad.2.1⟩)]

#trjitt_verify_axioms byte_exact

private theorem snapshot_exact {ls : List Line} {ops : List Op} {xs : List Touch}
    (ready : Ready ls (.use xs :: ops)) {a b : Memory} (same : Agrees a b xs) :
    snapshot .scoped a ls xs = snapshot .serial b ls xs := by
  unfold snapshot
  apply List.map_inj_left.mpr
  intro y mem
  have hy := (List.mem_filter.mp mem).1
  have h : observe .scoped a ls y = observe .serial b ls y := by
    funext j
    unfold observe
    split
    · have hit : Hits y.span (SpanIndex y.span j) := by
        simp [Hits, SpanIndex, Span.contains, Span.hi, *]
      exact byte_exact ready hy hit (same _ hy _ hit)
    · rfl
  rw [h]

#trjitt_verify_axioms snapshot_exact

private theorem barrier_ready {ls : List Line} {b : VkBufferMemoryBarrier2} {ops : List Op}
    (r : Ready ls (.barrier b :: ops)) : Ready (ls.map (·.publish b)) ops := by
  intro l hl
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hl
  obtain ⟨origin, after⟩ := r z hz
  refine ⟨?_, after⟩
  intro c hc
  simp only [Line.publish, release] at hc ⊢
  split at hc
  · rcases List.mem_cons.mp hc with rfl | h
    · assumption
    · exact origin _ h
  · exact origin _ hc

#trjitt_verify_axioms barrier_ready

private theorem issue_ready {q : Queue} {xs : List Touch} {ops : List Op}
    (r : Ready q.log (.use xs :: ops)) (valid : checkSync2 (.use xs :: ops) = true)
    (k : Kernel) (signal : UInt64) (reads : Inbox) : Ready (issue k signal q xs reads).log ops := by
  intro l hl
  rcases List.mem_append.mp hl with new | old
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp new
    exact ⟨fun _ h => False.elim (List.not_mem_nil h),
      List.all_eq_true.mp (Bool.and_eq_true_iff.mp valid).1 x hx⟩
  · obtain ⟨origin, after⟩ := r l old
    exact ⟨origin, (Bool.and_eq_true_iff.mp after).2⟩

#trjitt_verify_axioms issue_ready

theorem command_buffer_exact (k : Kernel) (signal : UInt64) (ops : List Op)
    (a b : Memory) (valid : checkSync2 ops = true) (same : Agrees a b (ops.flatMap Op.leases)) :
    execute .scoped k signal a {} ops = execute .serial k signal b {} ops := by
  suffices ∀ q : Queue, Ready q.log ops →
      execute .scoped k signal a q ops = execute .serial k signal b q ops from
    this {} (by simp [Ready])
  induction ops with
  | nil => intros; rfl
  | cons op ops ih =>
    intro q ready
    cases op with
    | barrier br =>
      exact ih (Bool.and_eq_true_iff.mp valid).2 same _ (barrier_ready ready)
    | use xs =>
      simp only [List.flatMap_cons, Op.leases] at same
      have h : Agrees a b xs := fun x hx => same x (List.mem_append_left _ hx)
      rw [execute, execute, snapshot_exact ready h]
      exact ih (Bool.and_eq_true_iff.mp valid).2
        (fun x hx => same x (List.mem_append_right _ hx)) _ (issue_ready ready valid _ _ _)

#trjitt_verify_axioms command_buffer_exact

/-! ## Timeline and mapping transitions -/

structure Device where
  /-- Serial contents including outstanding output. -/
  current : Memory
  /-- Coherent host cache, also the bytes published to a new submission. -/
  mapped : Memory
  /-- Signal required to acquire this byte. -/
  due : Address → UInt64
  observations : List (UInt64 × List Inbox) := []

def initial (arenas : Nat → ArenaView) : Device :=
  ⟨arenaMemory arenas, arenaMemory arenas, fun _ => 0, []⟩

def hostWrite (d : Device) (s : Span) (data : List UInt32) : Device :=
  { d with
    current := upload s data d.current
    mapped := upload s data d.mapped
    due := fun p => if Hits s p then 0 else d.due p }

/-- Waiting acquires exactly the eligible bytes. The host API's retire action
supplies the completed signal. A smaller wait cannot expose a later write. -/
def acquireThrough (d : Device) (v : UInt64) : Device :=
  { d with mapped := fun p => if d.due p ≤ v then d.current p else d.mapped p }

/-- An explicit host wait can block. Retirement in the API supplies evidence
that the signal has actually been observed. -/
def vkWaitSemaphores (sem : TimelineSemaphore) (d : Device) (v : UInt64) : Option Device :=
  if sem.wait v then some (acquireThrough d v) else none

theorem wait_exact (sem : TimelineSemaphore) (d : Device) (v : UInt64)
    (reached : v ≤ sem.counter) (p : Address) :
    (vkWaitSemaphores sem d v).map (fun out => out.mapped p) =
      some (if d.due p ≤ v then d.current p else d.mapped p) := by
  simp [vkWaitSemaphores, TimelineSemaphore.wait, reached, acquireThrough]

#trjitt_verify_axioms wait_exact

theorem initial_alias (arenas : Nat → ArenaView) (view : View) (j : Nat)
    (ok : view.span.lo + j < (arenas view.span.memory).bytes.size) :
    (initial arenas).mapped (SpanIndex view.span j) =
      (arenas view.span.memory).bytes[view.span.lo + j] := by
  simp [initial, arenaMemory, SpanIndex, ok]

#trjitt_verify_axioms initial_alias

theorem upload_byte (old : Memory) (s : Span) (words : List UInt32)
    (j : Nat) (inside : j < s.size) (present : j / 4 < words.length) :
    upload s words old (SpanIndex s j) = byteOf words[j/4] j := by
  have hit : Hits s (SpanIndex s j) := by simp [Hits, SpanIndex, Span.contains, Span.hi, inside]
  rw [upload, ite_eq_left hit]
  simp [SpanIndex, List.getElem?_eq_getElem present]

#trjitt_verify_axioms upload_byte

def overwritten (ops : List Op) (p : Address) : Bool :=
  (ops.flatMap Op.leases).any fun x => x.access.writes && decide (Hits x.span p)

/-- The device finishes its work in queue order. Until its signal is acquired,
a written byte has a dirty device version and a separate host observation.
The reservation covers the entire output descriptor, including padding. -/
def submit (mode : Mode) (k : Kernel) (d : Device) (v : UInt64) (ops : List Op) : Device :=
  let base := match mode with
    | .scoped => d.mapped
    | .serial => d.current
  let q := execute mode k v base {} ops
  { d with
    current := fun p => if overwritten ops p then latest d.current p q.log else d.current p
    due := fun p => if overwritten ops p then v else d.due p
    observations := (v, q.reads.reverse) :: d.observations }

def transition (mode : Mode) (k : Kernel) (h : Host) (d : Device) : Action → Device
  | .vkQueueSubmit2 id _ v => submit mode k d v (h.buffers id).ops
  | .hostWriteMappedBuffer view words => hostWrite d view.span words
  | .retire v => acquireThrough d v
  | .command _ _ | .vkResetCommandBuffer _ => d

/-- One host transition per action. There is no second synchronization pass. -/
def timeline (mode : Mode) (k : Kernel) (s : Host) (d : Device) :
    List Action → Option (Host × Device)
  | [] => some (s,d)
  | a :: rest => do
    let t ← step s a
    timeline mode k t (transition mode k s d a) rest

def accesses (h : Host) : Action → List Touch
  | .vkQueueSubmit2 id _ _ => (h.buffers id).ops.flatMap Op.leases
  | .hostWriteMappedBuffer v _ => [⟨v.span,.host,.hostWrite⟩]
  | _ => []

def Conflict (x y : Touch) (p : Address) : Prop :=
  Hits x.span p ∧ Hits y.span p ∧ (x.access.writes = true ∨ y.access.writes = true)

def Ordered (x y : Touch) (p : Address) (middle : List Op) : Prop :=
  ∃ b, .barrier b ∈ middle ∧ Hits b.span p ∧
    stageCovers b.srcStageMask x.stage ∧ stageCovers b.dstStageMask y.stage ∧
    (x.access.writes = true → accessCovers b.srcAccessMask x.access ∧
      accessCovers b.dstAccessMask y.access)

/-- An unordered pair is a race even if the two values happen to coincide.
Touches of one shader transaction are its footprint, not independent threads. -/
inductive Race (h : Host) : Action → Prop where
  | live {a : Action} {x y : Touch} {p : Address} {q : QueueSubmission}
      (new : x ∈ accesses h a) (old : q ∈ h.history) (pending : h.sem.counter < q.signalVal)
      (lease : y ∈ q.leases) (conflict : Conflict x y p) : Race h a
  | localPair {id : Nat} {w v : UInt64} {pre mid tail : List Op} {xs ys : List Touch}
      {x y : Touch} {p : Address}
      (split : (h.buffers id).ops = pre ++ .use xs :: (mid ++ .use ys :: tail))
      (first : x ∈ xs) (second : y ∈ ys) (conflict : Conflict x y p)
      (missing : ¬Ordered x y p mid) : Race h (.vkQueueSubmit2 id w v)

structure Invariant (h : Host) (d : Device) : Prop where
  visible : ∀ p, d.due p ≤ h.sem.counter → d.mapped p = d.current p
  pending : ∀ p, h.sem.counter < d.due p → ∃ q ∈ h.history, q.signalVal = d.due p ∧
    ∃ y ∈ q.leases, y.access.writes = true ∧ Hits y.span p

def Readable (h : Host) (p : Address) : Prop :=
  ∀ q ∈ h.history, ∀ x ∈ q.leases, x.access.writes = true → Hits x.span p →
    q.signalVal ≤ h.sem.counter

theorem Invariant.readback {h : Host} {d : Device} (inv : Invariant h d)
    (p : Address) (clear : Readable h p) : d.mapped p = d.current p := by
  apply inv.visible p
  apply Classical.byContradiction
  intro live
  obtain ⟨q, hq, eq, y, hy, wr, hit⟩ := inv.pending p (UInt64.not_le.mp live)
  exact live (eq ▸ clear q hq y hy wr hit)

#trjitt_verify_axioms Invariant.readback

variable {s t : Host} {a : Action} {d : Device}

private theorem free_of_safe (safe : a.Safe s t) {x y : Touch} {p : Address}
    {q : QueueSubmission} (hx : x ∈ accesses s a) (hq : q ∈ s.history) (hy : y ∈ q.leases)
    (c : Conflict x y p) : q.signalVal ≤ s.sem.counter := by
  obtain ⟨⟨mx, ix⟩, ⟨my, iy⟩, wr⟩ := c
  have mem := mx.trans my.symm
  cases a with
  | vkQueueSubmit2 id w v =>
    exact (safe.2.2.2.2 q hq).2 x hx y hy mem p.2 ix iy wr
  | hostWriteMappedBuffer view data =>
    have eq : x = ⟨view.span,.host,.hostWrite⟩ := List.mem_singleton.mp hx
    subst x
    exact safe q hq y hy mem p.2 ix iy
  | _ => contradiction

#trjitt_verify_axioms free_of_safe

theorem step_drf (ok : step s a = some t) (safe : a.Safe s t) : ¬ Race s a := by
  intro race
  cases race with
  | live new old pending lease conflict =>
    exact (UInt64.not_lt.mpr (free_of_safe safe new old lease conflict)) pending
  | @localPair id w v pre mid tail xs ys x y p split first second conflict missing =>
    obtain ⟨⟨mx, ix⟩, ⟨my, iy⟩, wr⟩ := conflict
    have hf := (vkPipeline_sync2_hazard_free_sound (id := id) (w := w) (v := v) ok).1
    obtain ⟨b, hb, mem, hit, src, dst, masks⟩ :=
      hf pre mid tail xs ys split x first y second (mx.trans my.symm) p.2 ix iy wr
    exact missing ⟨b, hb, ⟨mem.trans mx, hit⟩, src, dst,
      fun write => ⟨(masks write).1, (masks write).2.1⟩⟩

#trjitt_verify_axioms step_drf

private theorem submit_valid {id : Nat} {w v : UInt64} (ok : vkQueueSubmit2 s id w v = some t) :
    checkSync2 (s.buffers id).ops = true := by
  unfold vkQueueSubmit2 at ok
  dsimp only at ok
  split at ok
  · rename_i h
    exact (Bool.and_eq_true_iff.mp h).2
  · contradiction

#trjitt_verify_axioms submit_valid

theorem step_exact (k : Kernel) (inv : Invariant s d) (ok : step s a = some t)
    (safe : a.Safe s t) :
    transition .scoped k s d a = transition .serial k s d a := by
  cases a with
  | vkQueueSubmit2 id w v =>
    have same : Agrees d.mapped d.current ((s.buffers id).ops.flatMap Op.leases) := by
      intro x hx p hit
      apply inv.readback p
      intro q hq y hy wr hyit
      exact free_of_safe safe hx hq hy ⟨hit, hyit, .inr wr⟩
    have eq := command_buffer_exact k v _ _ _
      (submit_valid (s := s) (id := id) (w := w) (v := v) ok) same
    simp only [transition, submit, eq]
  | _ => rfl

#trjitt_verify_axioms step_exact

private theorem Invariant.carry (inv : Invariant s d) (keep : Retains s t)
    (eq : t.sem.counter = s.sem.counter) : Invariant t d := by
  constructor
  · rw [eq]
    exact inv.visible
  · intro p live
    obtain ⟨q, hq, rest⟩ := inv.pending p (UInt64.lt_of_le_of_lt keep.monotone live)
    exact ⟨q, (keep.keep q hq).1, rest⟩

#trjitt_verify_axioms Invariant.carry

private theorem Invariant.after_submit (inv : Invariant s d) (k : Kernel)
    (ops : List Op) (id : Nat) (v : UInt64) (lt : s.sem.counter < v)
    (mem : QueueSubmission.mk id v (ops.flatMap Op.leases) ∈ s.history) :
    Invariant s (submit .scoped k d v ops) := by
  constructor
  · intro p done
    simp only [submit] at done ⊢
    split at done
    · exact False.elim ((UInt64.not_le.mpr lt) done)
    · rename_i no
      rw [ite_eq_right no]
      exact inv.visible p done
  · intro p live
    simp only [submit] at live ⊢
    split at live
    · rename_i wrote
      rw [ite_eq_left wrote]
      obtain ⟨x, hx, h⟩ := List.any_eq_true.mp wrote
      have parts := Bool.and_eq_true_iff.mp h
      exact ⟨_, mem, rfl, x, hx, parts.1, of_decide_eq_true parts.2⟩
    · rename_i no
      rw [ite_eq_right no]
      exact inv.pending p live

#trjitt_verify_axioms Invariant.after_submit

private theorem Invariant.after_upload (inv : Invariant s d) (view : Span) (data : List UInt32) :
    Invariant s (hostWrite d view data) := by
  constructor
  · intro p done
    simp only [hostWrite, upload] at done ⊢
    split
    · rfl
    · rename_i no
      rw [ite_eq_right no] at done
      exact inv.visible p done
  · intro p live
    simp only [hostWrite] at live ⊢
    split at live
    · exact False.elim (Nat.not_lt_zero s.sem.counter.toNat live)
    · rename_i no
      rw [ite_eq_right no]
      exact inv.pending p live

#trjitt_verify_axioms Invariant.after_upload

theorem preserve (k : Kernel) (inv : Invariant s d) (ok : step s a = some t)
    (safe : a.Safe s t) (keep : Retains s t) :
    Invariant t (transition .scoped k s d a) := by
  cases a with
  | retire v =>
    constructor
    · intro p done
      change d.due p ≤ t.sem.counter at done
      rw [safe.2.1] at done
      exact ite_eq_left done
    · intro p live
      obtain ⟨q, hq, rest⟩ := inv.pending p (UInt64.lt_of_le_of_lt keep.monotone live)
      exact ⟨q, (keep.keep q hq).1, rest⟩
  | vkQueueSubmit2 id w v =>
    have eq : t.sem.counter = s.sem.counter := by
      simp only [step, vkQueueSubmit2] at ok
      split at ok <;> cases ok
      rfl
    exact (inv.carry keep eq).after_submit k _ id v (eq.symm ▸ safe.2.2.1) safe.2.2.2.1
  | hostWriteMappedBuffer view data =>
    have eq : t.sem.counter = s.sem.counter := by
      simp only [step, hostWriteMappedBuffer] at ok
      split at ok <;> cases ok
      rfl
    exact (inv.carry keep eq).after_upload view.span data
  | command id cmd =>
    apply inv.carry keep
    simp only [step] at ok
    split at ok
    · obtain ⟨cb, _, rfl⟩ := Option.map_eq_some_iff.mp ok
      rfl
    · contradiction
  | vkResetCommandBuffer id =>
    apply inv.carry keep
    simp only [step, vkResetCommandBuffer] at ok
    split at ok <;> cases ok
    rfl

#trjitt_verify_axioms preserve

/-! ## Origin of same-dispatch accesses

Copies and indirect fetches have singleton use events. Each larger event must
come from one checked descriptor snapshot. In particular, distinct binding
keys with a writer never share a physical byte, even in a single use.
-/

def Transaction (xs : List Touch) : Prop :=
  xs.length ≤ 1 ∨ ∃ c ds push grid, checkDispatchContract c ds push grid = true ∧
    xs = dispatchTouches c ds ∧
    ∀ r ∈ c.bindings, ∀ u ∈ c.bindings, r.key ≠ u.key →
      (r.accessMode ≠ .read ∨ u.accessMode ≠ .read) →
      ∀ x y, r.lookup ds = some x → u.lookup ds = some y →
        x.view.span.overlaps y.view.span = false

def Recorded (ops : List Op) : Prop :=
  ∀ xs, .use xs ∈ ops → Transaction xs

def RecordingInvariant (h : Host) : Prop := ∀ id, Recorded (h.buffers id).ops

private theorem recorded_dispatch {cb out : CommandBuffer} (g : Grid) (args : Option View)
    (before : Recorded cb.ops)
    (ok : record cb (match args with
      | none => .vkCmdDispatch g
      | some v => .vkCmdDispatchIndirect v g) = some out) : Recorded out.ops := by
  obtain ⟨_, _, c, _, abi, eq⟩ := record_dispatch_checked g args ok
  obtain ⟨_, _, _, _, _, apart, _⟩ := checkDispatchContract_spatial_bounds_sound abi
  intro xs mem
  rw [eq] at mem
  rcases List.mem_append.mp mem with early | last
  · rcases List.mem_append.mp early with old | indirect
    · exact before _ old
    · cases args <;> simp at indirect
      subst xs
      exact .inl (Nat.le_refl 1)
  · simp at last
    subst xs
    exact .inr ⟨_, _, _, _, abi, rfl, apart⟩

#trjitt_verify_axioms recorded_dispatch

private theorem recorded_command {cb out : CommandBuffer} {cmd : Command}
    (before : Recorded cb.ops) (ok : record cb cmd = some out) : Recorded out.ops := by
  cases cmd with
  | vkCmdDispatch g => exact recorded_dispatch g none before ok
  | vkCmdDispatchIndirect v g => exact recorded_dispatch g (some v) before ok
  | vkBeginCommandBuffer once =>
    simp only [record] at ok
    split at ok <;> cases ok
    all_goals simp [Recorded]
  | vkCmdCopyBuffer src dst =>
    simp [record, guard] at ok
    repeat' (split at ok <;> try contradiction)
    cases ok
    intro xs h
    rcases List.mem_append.mp h with old | fresh
    · exact before _ old
    · simp at fresh
      rcases fresh with rfl | rfl <;> exact .inl (Nat.le_refl 1)
  | vkCmdPipelineBarrier2 b =>
    simp [record, guard] at ok
    repeat' (split at ok <;> try contradiction)
    cases ok
    intro xs h
    apply before
    simpa using h
  | vkCmdPushConstants p =>
    cases h : cb.pipeline <;> simp [record, guard, h] at ok
    all_goals
      repeat' (split at ok <;> try contradiction)
      cases ok
      exact before
  | _ =>
    simp [record, guard] at ok
    repeat' (split at ok <;> try contradiction)
    cases ok
    exact before

#trjitt_verify_axioms recorded_command

private theorem RecordingInvariant.put {id : Nat} {cb : CommandBuffer}
    (h : RecordingInvariant s) (valid : Recorded cb.ops) : RecordingInvariant (s.put id cb) := by
  intro k
  simp only [Host.put]
  split
  · exact valid
  · exact h k

#trjitt_verify_axioms RecordingInvariant.put

theorem recording_preserved (h : RecordingInvariant s) (ok : step s a = some t) :
    RecordingInvariant t := by
  cases a with
  | command id cmd =>
    simp only [step] at ok
    split at ok
    · obtain ⟨cb, done, rfl⟩ := Option.map_eq_some_iff.mp ok
      exact h.put (recorded_command (h id) done)
    · contradiction
  | vkQueueSubmit2 id w v =>
    simp only [step, vkQueueSubmit2] at ok
    split at ok <;> cases ok
    exact h.put (id := id) (cb := { s.buffers id with state := .pending s.sem.id v }) (h id)
  | hostWriteMappedBuffer view data =>
    simp only [step, hostWriteMappedBuffer] at ok
    split at ok <;> cases ok
    exact h
  | vkResetCommandBuffer id =>
    simp only [step, vkResetCommandBuffer] at ok
    split at ok <;> cases ok
    exact h.put (by simp [Recorded])
  | retire v =>
    simp only [step, retire] at ok
    split at ok <;> cases ok
    intro k
    simp only [CommandBuffer.complete]
    repeat' split
    all_goals exact h k

#trjitt_verify_axioms recording_preserved

/-- Every prefix has a race-free next action, identical device effects and
correct readback for every acquired physical byte. -/
inductive DRF (k : Kernel) : Host → Device → List Action → Prop where
  | nil {s : Host} {d : Device} (inv : Invariant s d) (valid : RecordingInvariant s) : DRF k s d []
  | cons {s t : Host} {a : Action} {d : Device} {rest : List Action} (inv : Invariant s d) (done : step s a = some t)
      (valid : RecordingInvariant s) (noRace : ¬ Race s a)
      (exactBytes : transition .scoped k s d a = transition .serial k s d a)
      (tail : DRF k t (transition .scoped k s d a) rest) : DRF k s d (a :: rest)

theorem simulate_frames (k : Kernel) {actions : List Action}
    (frames : SafeFrames s actions t) (inv : Invariant s d) (valid : RecordingInvariant s) :
    DRF k s d actions ∧ ∃ out, timeline .scoped k s d actions = some (t,out) ∧
      timeline .serial k s d actions = some (t,out) ∧ Invariant t out := by
  induction frames generalizing d with
  | nil => exact ⟨.nil inv valid, d, rfl, rfl, inv⟩
  | @cons s u t a rest _ done keep allowed _ ih =>
    have eq := step_exact k inv done allowed
    obtain ⟨tail, out, left, right, post⟩ := ih (preserve k inv done allowed keep) (recording_preserved valid done)
    refine ⟨.cons inv done valid (step_drf done allowed) eq tail, out, ?_, ?_, post⟩
    · rw [timeline, done]
      exact left
    · rw [eq] at right
      rw [timeline, done]
      exact right

#trjitt_verify_axioms simulate_frames

/-- Any accepted host trace, any initial arena contents and any deterministic
shader contract implementation. Both executions agree on every input snapshot,
every output byte and every timeline acquisition, even with partial retirement. -/
theorem validated_timeline_drf_and_deterministic_visibility
    (k : Kernel) (arenas : Nat → ArenaView) {actions : List Action} {final : Host}
    (accepted : run {} actions = some final) :
    DRF k {} (initial arenas) actions ∧
    ∃ out, timeline .scoped k {} (initial arenas) actions = some (final,out) ∧
      timeline .serial k {} (initial arenas) actions = some (final,out) ∧
      (∀ p, Readable final p → out.mapped p = out.current p) ∧
      (∀ p, out.due p ≤ final.sem.counter → out.mapped p = out.current p) := by
  have init : Invariant {} (initial arenas) := by
    constructor
    · intros; rfl
    · intro p h
      exact False.elim ((UInt64.not_lt.mpr (UInt64.le_refl 0)) h)
  obtain ⟨drf, out, a, b, post⟩ :=
    simulate_frames k (timeline_cpu_gpu_frame_aliasing_free accepted) init (by simp [RecordingInvariant, Recorded])
  exact ⟨drf, out, a, b, post.readback, post.visible⟩

#trjitt_verify_axioms validated_timeline_drf_and_deterministic_visibility

/-! ## Concrete programs and broken synchronization -/

namespace Litmus

def arena : ArenaView :=
  ⟨0x1000, 15, 16, ByteArray.mk (Array.replicate 32 0)⟩

def view (offset : Nat) : View :=
  ⟨⟨0,0,16,[.storage,.mappedCoherent,.transferSrc,.transferDst]⟩,offset,4⟩

def plusThree : Kernel where
  store _ _ _ _ _ := some 42
  increment _ _ _ _ _ := some 3

def transferToAtomic : VkBufferMemoryBarrier2 :=
  ⟨(view 4).span,[.transfer],[.transferWrite],[.computeShader,.transfer],
    [.shaderStorageRead,.shaderStorageWrite,.transferRead]⟩

def atomicToConsumer : VkBufferMemoryBarrier2 :=
  ⟨(view 4).span,[.computeShader],[.shaderStorageWrite],[.computeShader,.transfer],
    [.shaderStorageRead,.shaderStorageWrite,.transferRead]⟩

def atomicShader : ShaderInterfaceContract :=
  { bindings := [VulkanHostApi.Sinter.storage 0 .atomicIAdd 4 0], pushConstantBytes := 0 }

def pipeline (b : VkBufferMemoryBarrier2) : List Action :=
  [.hostWriteMappedBuffer (view 0) [0x1020fffe]] ++
  VulkanHostApi.Sinter.commands
    [.vkBeginCommandBuffer false, .vkCmdCopyBuffer (view 0) (view 4),
     .vkCmdPipelineBarrier2 b, .vkCmdBindPipeline atomicShader,
     .vkCmdBindDescriptorSet 0 [⟨0,0,.storageBuffer,view 4⟩],
     .vkCmdDispatch ⟨1,1,1⟩, .vkCmdPipelineBarrier2 atomicToConsumer,
     .vkCmdDispatch ⟨1,1,1⟩, .vkCmdPipelineBarrier2 atomicToConsumer,
     .vkCmdCopyBuffer (view 4) (view 8), .vkEndCommandBuffer] ++
  [.vkQueueSubmit2 0 0 2, .retire 2]

def result (as : List Action) : Option UInt32 :=
  (timeline .scoped plusThree {} (initial (fun _ => arena)) as).map fun pair =>
    wordAt (fun j => pair.2.mapped (0,j)) 8

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem upload_two_dispatches_readback :
    arena.wf = true ∧ VulkanHostApi.Sinter.accepted (pipeline transferToAtomic) = true ∧
    result (pipeline transferToAtomic) = some 0x10210004 := by decide

#trjitt_verify_axioms upload_two_dispatches_readback

def write (off : Nat) : Touch := ⟨(view off).span,.computeShader,.shaderStorageWrite⟩
def fetch (off : Nat) : Touch := ⟨(view off).span,.transfer,.transferRead⟩

def readAfter (b : VkBufferMemoryBarrier2) : List Op :=
  [.use [write 4], .barrier b, .use [fetch 4]]

def observed (mode : Mode) (ops : List Op) : UInt8 :=
  let q := execute mode plusThree 2 (fun _ => 0) {} ops
  q.staging 0

def noRelease := { atomicToConsumer with srcAccessMask := [] }
def noAcquire := { atomicToConsumer with dstAccessMask := [] }

theorem publication_visible :
    checkSync2 (readAfter atomicToConsumer) = true ∧
    observed .scoped (readAfter atomicToConsumer) = 42 ∧
    observed .serial (readAfter atomicToConsumer) = 42 := by decide

/-- #tooth A release with no matching acquire leaves the byte available.
Without release it is still dirty. Both executions read the old zero. -/
theorem tooth_release_acquire :
    checkSync2 (readAfter noRelease) = false ∧ checkSync2 (readAfter noAcquire) = false ∧
    byteState (fetch 4) (release (write 4) [] noRelease) 4 = .dirty ∧
    byteState (fetch 4) (release (write 4) [] noAcquire) 4 = .available ∧
    observed .scoped (readAfter noRelease) = 0 ∧ observed .serial (readAfter noRelease) = 42 ∧
    observed .scoped (readAfter noAcquire) = 0 ∧ observed .serial (readAfter noAcquire) = 42 ∧
    VulkanHostApi.Sinter.accepted (pipeline { transferToAtomic with srcAccessMask := [] }) = false ∧
    VulkanHostApi.Sinter.accepted (pipeline { transferToAtomic with dstAccessMask := [] }) = false := by
  decide

#trjitt_verify_axioms publication_visible
#trjitt_verify_axioms tooth_release_acquire

def indirectRead : Touch := ⟨⟨0,4,12⟩,.drawIndirect,.indirectCommandRead⟩

def publishIndirect : VkBufferMemoryBarrier2 :=
  ⟨(view 4).span,[.computeShader],[.shaderStorageWrite],[.drawIndirect],[.indirectCommandRead]⟩

/-- #tooth Publishing to the transfer stage alone cannot update indirect
argument reads. Releasing to the indirect stage makes exactly the bytes
written in the argument header visible. -/
theorem tooth_indirect_domain :
    let q := execute .scoped plusThree 1 (fun _ => 0) {} [.use [write 4]]
    let good := barrier q publishIndirect
    let bad := barrier q atomicToConsumer
    q.dirty .ComputeShaderDomain (0,4) = true ∧
    good.dirty .ComputeShaderDomain (0,4) = false ∧
    good.visible .IndirectDomain indirectRead (0,4) = true ∧
    good.visible .IndirectDomain indirectRead (0,8) = false ∧
    bad.visible .IndirectDomain indirectRead (0,4) = false ∧
    observe .scoped (fun _ => 0) good.log indirectRead 0 = 42 ∧
    observe .scoped (fun _ => 0) bad.log indirectRead 0 = 0 ∧
    checkSync2 [.use [write 4],.barrier publishIndirect,.use [indirectRead]] = true ∧
    checkSync2 [.use [write 4],.barrier atomicToConsumer,.use [indirectRead]] = false := by decide

#trjitt_verify_axioms tooth_indirect_domain

def bufferWith (ops : List Op) : Host :=
  { buffers := fun _ => { state := .executable, ops := ops } }

/-- #tooth Two views of the same buffer intersect in a single physical byte. -/
theorem tooth_alias_race :
    let h := bufferWith [.use [write 4],.use [fetch 7]]
    Race h (.vkQueueSubmit2 0 0 1) ∧ (vkQueueSubmit2 h 0 0 1).isNone = true ∧
    (vkQueueSubmit2 (bufferWith [.use [write 4],.use [fetch 8]]) 0 0 1).isSome = true := by
  refine ⟨.localPair (pre := []) (mid := []) (tail := []) (xs := [write 4]) (ys := [fetch 7])
    (p := (0,7)) rfl (.head _) (.head _) ?_ ?_, by decide, by decide⟩
  · exact ⟨by decide, by decide, .inl rfl⟩
  · simp [Ordered]

#trjitt_verify_axioms tooth_alias_race

def pendingWriter : Host :=
  { sem := ⟨0,1⟩, history := [⟨0,2,[write 4]⟩],
    buffers := fun _ => { state := .pending 0 2, ops := [.use [write 4]] } }

/-- #tooth The counter 1 wait succeeds but does not retire signal 2. -/
theorem tooth_stale_timeline :
    let d := submit .scoped plusThree (initial fun _ => arena) 2 [.use [write 4]]
    pendingWriter.sem.wait (2-1) = true ∧
    (vkWaitSemaphores pendingWriter.sem d (2-1)).map (fun out => out.mapped (0,4)) = some 0 ∧
    (vkWaitSemaphores pendingWriter.sem d 2).isNone = true ∧
    (vkWaitSemaphores ⟨0,2⟩ d 2).map (fun out => out.mapped (0,4)) = some 42 ∧
    Race pendingWriter (.hostWriteMappedBuffer (view 4) [7]) ∧
    (hostWriteMappedBuffer pendingWriter (view 4) [7]).isNone = true := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, by decide⟩
  exact .live (q := ⟨0,2,[write 4]⟩) (p := (0,4)) (.head _) (.head _) (by decide)
    (.head _) ⟨by decide, by decide, .inl rfl⟩

#trjitt_verify_axioms tooth_stale_timeline

end Litmus

end Sinter.Gpu.VulkanModel
