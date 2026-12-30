/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Memory.Imm
import ZellicX86.Spec.Machine

/-! Sewell et al., x86-TSO. Normal write-back memory, successful scalar
requests. Address translation and faults are upstream of this interpreter.
A lock is acquired and released within one indivisible RMW transition.
The history presentation below timestamps enqueue and propagation separately. -/
set_option autoImplicit false
namespace Sinter.Memory

abbrev StoreBuffer := List (UInt64 × ByteArray)

structure TsoMachine where
  mem : UInt64 → UInt8 := fun _ => 0
  buffer : Nat → StoreBuffer := fun _ => []
  lock : Option Nat := none

namespace TsoMachine
open ZellicX86

def overlay (m : UInt64 → UInt8) (entry : UInt64 × ByteArray) : UInt64 → UInt8 :=
  fun a => (entry.2.data[(a - entry.1).toNat]?).getD (m a)

/-- Oldest first. Applying the newest matching write last implements
forwarding even for a load straddling several buffered stores. -/
def readMem (s : TsoMachine) (t : Nat) : UInt64 → UInt8 :=
  (s.buffer t).foldl overlay s.mem

def setBuffer (s : TsoMachine) (t : Nat) (q : StoreBuffer) : TsoMachine :=
  { s with buffer := fun u => if u = t then q else s.buffer u }

def enqueue (s : TsoMachine) (t : Nat) (a : UInt64) (v : ByteArray) : TsoMachine :=
  s.setBuffer t (s.buffer t ++ [(a,v)])

def drain (s : TsoMachine) (t : Nat) : TsoMachine :=
  if s.lock == none || s.lock == some t then
    match s.buffer t with
    | [] => s
    | w :: ws => { s.setBuffer t ws with mem := overlay s.mem w }
  else s

def mfence (s : TsoMachine) (t : Nat) : TsoMachine :=
  if s.lock == none || s.lock == some t then
    { s.setBuffer t [] with mem := s.readMem t }
  else s

theorem drain_forward (s : TsoMachine) (t : Nat) :
    (s.drain t).readMem t = s.readMem t := by
  unfold drain
  split
  · split <;> simp_all [readMem,setBuffer]
  · rfl

theorem full_drain (s : TsoMachine) (t : Nat) (free : s.lock = none) :
    (s.mfence t).mem = s.readMem t ∧ (s.mfence t).buffer t = [] := by
  simp [mfence,free,setBuffer]

def bytes {w : Nat} (v : BitVec w) : ByteArray :=
  ⟨((toBytesLE v (w / 8)).map fun b => b.toNat.toUInt8).toArray⟩

def load (s : TsoMachine) (t : Nat) (m : MemRef) (w : Nat) : BitVec w :=
  ofBytesLE w ((List.range (w / 8)).map fun i =>
    BitVec.ofNat 8 (s.readMem t (m.addr.toNat.toUInt64 + i.toUInt64)).toNat)

def lockedRmw (s : TsoMachine) (t : Nat) (m : MemRef) (w : Nat)
    (f : BitVec w → BitVec w) : BitVec w × TsoMachine :=
  let held := { s.mfence t with lock := some t }
  let old := held.load t m w
  (old,{ held with mem := overlay held.mem (m.addr.toNat.toUInt64,bytes (f old)),lock := none })

/-- The memory requests are ZellicX86.Op, not environment Request
constructors. Keep the local register state polymorphic and thread the
actual Req suspension through each continuation. -/
def handle {σ : Type} (other : σ → (op : Op) → Req (op.Ret × σ))
    (s : TsoMachine) (t : Nat) (cpu : σ) (op : Op) :
    Req (Option (op.Ret × σ × TsoMachine)) :=
  if s.lock != none && s.lock != some t then .pure none else
  match op with
  | .load m w _ | .gatherLoad m w => .pure (some (s.load t m w,cpu,s))
  | .store m _ v => .pure (some ((),cpu,s.enqueue t m.addr.toNat.toUInt64 (bytes v)))
  | .rmw m w f =>
    let (old,s') := s.lockedRmw t m w f
    .pure (some (old,cpu,s'))
  | .fence .full | .fence .serializing => .pure (some ((),cpu,s.mfence t))
  | .fence _ => .pure (some ((),cpu,s))
  | .choose w => do return some (← Req.request (.undefined w),cpu,s)
  | .pick n => do return some (← Req.request (.pick n),cpu,s)
  | .tsc => do return some (← Req.request .tsc,cpu,s)
  | .loadSel .. | .storeSel .. => .pure none
  | o => do
    let (v,c) ← other cpu o
    return some (v,c,s)

def run {α σ : Type} (other : σ → (op : Op) → Req (op.Ret × σ))
    (t : Nat) (s : TsoMachine) (cpu : σ) : Prog α → Req (Option (α × σ × TsoMachine))
  | .pure v => .pure (some (v,cpu,s))
  | .op op k => do
    let some (v,c,s') ← handle other s t cpu op | return none
    run other t s' c (k v)

theorem run_store {σ} (other : σ → (op : Op) → Req (op.Ret × σ))
    (s : TsoMachine) (t : Nat) (cpu : σ) (m : MemRef) (w : Nat)
    (v : BitVec w) (free : s.lock = none) :
    run other t s cpu (Prog.write m w v) =
      .pure (some ((),cpu,s.enqueue t m.addr.toNat.toUInt64 (bytes v))) := by
  rw [Prog.write,run.eq_def]
  simp [handle,free]
  rfl

theorem run_read {σ} (other : σ → (op : Op) → Req (op.Ret × σ))
    (s : TsoMachine) (t : Nat) (cpu : σ) (m : MemRef) (w : Nat)
    (free : s.lock = none) :
    run other t s cpu (Prog.read m w) = .pure (some (s.load t m w,cpu,s)) := by
  rw [Prog.read,run.eq_def]
  simp [handle,free]
  rfl

theorem run_mfence {σ} (other : σ → (op : Op) → Req (op.Ret × σ))
    (s : TsoMachine) (t : Nat) (cpu : σ) (free : s.lock = none) :
    run other t s cpu (Prog.fenceOp .full) = .pure (some ((),cpu,s.mfence t)) := by
  rw [Prog.fenceOp,run.eq_def]
  simp [handle,free]
  rfl

theorem run_locked {σ} (other : σ → (op : Op) → Req (op.Ret × σ))
    (s : TsoMachine) (t : Nat) (cpu : σ) (m : MemRef) (w : Nat)
    (f : BitVec w → BitVec w) (free : s.lock = none) :
    run other t s cpu (Prog.lockedRmw m w f) =
      .pure (some ((s.lockedRmw t m w f).1,cpu,(s.lockedRmw t m w f).2)) := by
  rw [Prog.lockedRmw,run.eq_def]
  simp [handle,free]
  rfl

end TsoMachine

variable {E : Type}
namespace ImmExec
variable (g : ImmExec E)
def locked : ESet E := g.Rex ∪ g.Wex
def full : ESet E := fun i => g.SC i ∨ g.locked i ∨ (g.W i ∧ (g.ev i).mode = .SeqCst)
/-- Non-SC source fences are zero-byte issue markers. An SC store
includes the trailing MFENCE or is implemented using XCHG. -/
def po_tso : Rel E := fun i j => g.po i j ∧
  (¬g.W i ∨ g.W j ∨ g.full i ∨ g.full j ∨ ∃ f, g.po i f ∧ g.full f ∧ g.po f j)
def tsoStep : Rel E := g.po_tso ∪ g.rfe ∪ g.fr ∪ g.co
end ImmExec

structure TsoConsistent (g : ImmExec E) : Prop where
  wf : g.WF
  internal : g.Internal
  atomic : g.Atomic
  globalOrder : Acyclic g.tsoStep

namespace Tso
open ImmExec

inductive Code where
  | mov | movMfence | xchg | lockCmpxchg | lockXadd | mfence | erased
  deriving DecidableEq, Repr
def lower (e : Event) (exchange : Bool := false) : Code :=
  match e.kind with
  | .read => .mov
  | .write => if e.mode == .SeqCst then (if exchange then .xchg else .movMfence) else .mov
  | .FenceSeqCst => .mfence
  | _ => .erased

def lowerRmw (cas : Bool) : Code := if cas then .lockCmpxchg else .lockXadd

variable {g : ImmExec E} {i j : E}

/-- Full-order points of the mapped instruction stream, including the
compound MOV + MFENCE lowering. Locked pairs use a single machine
instruction with adjacent read and write events. -/
def Code.orders : Code → Prop
  | .mov | .erased => False
  | _ => True

theorem lower_full (exchange cas : Bool) (i : E) (g : ImmExec E) :
    g.full i ↔ (lower (g.ev i) exchange).orders ∨
      (g.locked i ∧ (lowerRmw cas).orders) := by
  have lock : (lowerRmw cas).orders := by cases cas <;> trivial
  simp only [full,SC,W,isK,lock,and_true]
  generalize g.ev i = e
  cases e with
  | mk t k m a w v =>
    cases k <;> cases exchange <;> simp [lower,Code.orders]
    all_goals cases m <;> simp [or_comm]

theorem readFirst (r : g.R i) (p : g.po i j) : g.po_tso i j :=
  ⟨p,.inl (fun w => by unfold R W isK at *; simp_all)⟩

theorem imm_to_x86 (h : TsoConsistent g) : ImmConsistent g := by
  let o := g.tsoStep ⁺ʳ
  have step {x y} (p : g.po_tso x y) : o x y := .single (.inl (.inl (.inl p)))
  have lock {x y} (w : g.Wex x) (p : g.po x y) : o x y :=
    step ⟨p,.inr (.inr (.inl (.inr (.inl (.inr w)))))⟩
  have ordered : g.Ordered o := by
    refine ⟨h.wf,h.internal,h.atomic,fun _ _ _ => Relation.TransGen.trans,h.globalOrder,
      ?_,fun _ _ e => .single (.inr e),fun _ _ a p => step (readFirst a.1 p),
      fun _ _ p l => step ⟨p,.inr (.inl l.1)⟩,
      fun _ _ _ r p _ q => step (readFirst r (po_post p q)),
      fun _ _ _ p _ q w => step ⟨po_pre p q,.inr (.inl w)⟩,
      fun _ _ w f _ => lock w (h.internal.rfi_po h.wf f),
      fun _ _ _ w p _ q => lock w (po_post p q),
      fun _ _ s p => step ⟨p,.inr (.inr (.inl (.inl s)))⟩,
      fun _ _ p s => step ⟨p,.inr (.inr (.inr (.inl (.inl s))))⟩⟩
    intro x y e
    rcases e with (f|f)|f
    · exact .single (.inl (.inl (.inr f)))
    · exact .single (.inl (.inr f.1))
    · exact .single (.inr f.1)
  exact ordered.strengthen fun _ _ r p _ => step (readFirst r p)

end Tso

namespace TsoMachine
open ImmExec

/-- At a read, the eligible stores are the propagated writes and this
core's own earlier stores. In FIFO order any pending store is newer than
all propagated stores. Hence choosing the last eligible write for each
byte implements the same override rule as readMem. -/
def visible (g : ImmExec E) (time : E → Nat) (w r : E) : Prop :=
  time w < g.sn r ∨ g.po w r

/-- Complete timed histories of the store-buffer machine. sn is issue,
time is dequeue (issue itself for nonstores). A locked operation occupies
two adjacent slots. Silent drains are represented by their dequeue time.
An unfinished finite prefix can be recorded with final silent drains. -/
structure Timeline (g : ImmExec E) (barrier : ESet E := g.full) where
  time : E → Nat
  issue : ∀ i, g.sn i ≤ time i
  immediate : ∀ i, ¬g.W i → time i = g.sn i
  distinct : ∀ i j, time i = time j → i = j
  fifo : ∀ ⦃i j⦄, g.W i → g.po i j → g.W j → time i < time j
  emptyBefore : ∀ ⦃i f⦄, g.W i → g.po i f → barrier f → time i < time f
  emptyAfter : ∀ ⦃f j⦄, barrier f → g.po f j → time f < g.sn j
  lockStep : ∀ ⦃r w⦄, g.rmw r w → time w = time r + 1
  propagate : ∀ c i, g.Write c i → g.mo c i = time i

structure Trace (g : ImmExec E) extends Timeline g where
  labels : g.WF
  forward : ∀ c r, g.Read c r → visible g time (g.src c r) r ∧
    ∀ w, g.Write c w → visible g time w r → time w ≤ time (g.src c r)

namespace Trace
variable {g : ImmExec E} (tr : Trace g) {i j k : E} {c : Cell}
include tr

theorem readTime (r : g.R j) : tr.time j = g.sn j :=
  tr.immediate j (fun w => by unfold R W isK at *; simp_all)

theorem poTime (e : g.po_tso i j) : tr.time i < tr.time j := by
  obtain ⟨p,e⟩ := e
  by_cases w : g.W i
  · rcases e with bad|v|f|f|⟨a,l,f,r⟩
    · exact False.elim (bad w)
    · exact tr.fifo w p v
    · exact Nat.lt_of_lt_of_le (tr.emptyAfter f p) (tr.issue j)
    · exact tr.emptyBefore w p f
    · exact Nat.lt_trans (tr.emptyBefore w l f) (Nat.lt_of_lt_of_le (tr.emptyAfter f r) (tr.issue j))
  · rw [tr.immediate i w]
    exact Nat.lt_of_lt_of_le p.2 (tr.issue j)

theorem coTime (e : g.coAt c i j) : tr.time i < tr.time j := by
  rw [← tr.propagate c i e.1,← tr.propagate c j e.2.1]
  exact e.2.2

theorem frTime (e : g.frAt c i j) : tr.time i < tr.time j := by
  obtain ⟨w,⟨r,rfl⟩,co⟩ := e
  have v := tr.coTime co
  rw [tr.readTime r.1]
  rcases Nat.lt_trichotomy (g.sn i) (tr.time j) with l|l|l
  · exact l
  · obtain rfl := tr.distinct i j ((tr.readTime r.1).trans l)
    have a := r.1
    have b := co.2.1.1
    unfold W isK at b; unfold R isK at a
    simp_all
  · exact False.elim (Nat.not_le_of_lt v ((tr.forward c i r).2 _ co.2.1 (.inl l)))

theorem global : Acyclic g.tsoStep := by
  apply acyclic_of_rank tr.time
  intro x y e
  rcases e with ((p|⟨⟨c,⟨r,rfl⟩⟩,s⟩)|⟨c,f⟩)|⟨c,v⟩
  · exact tr.poTime p
  · rw [tr.readTime r.1]
    exact (tr.forward c y r).1.elim id (fun p => False.elim (s p.1))
  · exact tr.frTime f
  · exact tr.coTime v

theorem atomic : g.Atomic := by
  rintro r w pair c ⟨x,⟨f,_⟩,⟨v,_⟩⟩
  have a := tr.frTime f
  have b := tr.coTime v
  have t := tr.lockStep pair
  omega

/-- Lexicographic byte timestamp. A read follows the write it saw.
Only reads of the same version need the issue-number tie breaker. -/
noncomputable def stamp (c : Cell) (x : E) : Nat := by
  classical
  exact if g.W x then 2 * tr.time x else 2 * tr.time (g.src c x) + 1

theorem readStamp (r : g.Read c i) : tr.stamp c i = 2 * tr.time (g.src c i) + 1 := by
  have n : ¬g.W i := fun w => by have a := r.1; unfold W isK at w; unfold R isK at a; simp_all
  simp [stamp,n]

theorem writeStamp (w : g.Write c i) : tr.stamp c i = 2 * tr.time i := by
  simp [stamp,w.1]

theorem locTime (p : g.localOrder c i j) :
    tr.stamp c i < tr.stamp c j ∨ (tr.stamp c i = tr.stamp c j ∧ g.sn i < g.sn j) := by
  rcases p with ⟨p,(a|a),(b|b)⟩|((⟨w,⟨r,rfl⟩,v⟩|v)|⟨r,rfl⟩)
  · rw [tr.readStamp a,tr.readStamp b]
    have q := (tr.forward c i a).1
    have t : visible g tr.time (g.src c i) j := by
      rcases q with l|l
      · exact .inl (Nat.lt_trans l p.2)
      · exact .inr (po_trans l p)
    have u := (tr.forward c j b).2 _ (tr.labels.reads c i a).1 t
    have d := p.2
    omega
  · rw [tr.readStamp a,tr.writeStamp b]
    have u : tr.time (g.src c i) < tr.time j := by
      rcases (tr.forward c i a).1 with l|l
      · exact Nat.lt_trans l (Nat.lt_of_lt_of_le p.2 (tr.issue j))
      · exact tr.fifo (tr.labels.reads c i a).1.1 (po_trans l p) b.1
    omega
  · rw [tr.writeStamp a,tr.readStamp b]
    have u := (tr.forward c j b).2 _ a (.inr p)
    omega
  · rw [tr.writeStamp a,tr.writeStamp b]
    have u := tr.fifo a.1 p b.1
    omega
  · rw [tr.readStamp r,tr.writeStamp v.2.1]
    have u := tr.coTime v
    omega
  · rw [tr.writeStamp v.1,tr.writeStamp v.2.1]
    have u := tr.coTime v
    omega
  · rw [tr.readStamp r,tr.writeStamp (tr.labels.reads c j r).1]
    omega

theorem internal : g.Internal := by
  intro c x cycle
  have path {a b} (p : ((g.localOrder c) ⁺ʳ) a b) :
      tr.stamp c a < tr.stamp c b ∨ (tr.stamp c a = tr.stamp c b ∧ g.sn a < g.sn b) := by
    induction p with
    | single e => exact tr.locTime e
    | tail _ e ih =>
      have q := tr.locTime e
      omega
  have bad := path cycle
  omega

theorem consistent : TsoConsistent g := ⟨tr.labels,tr.internal,tr.atomic,tr.global⟩
theorem compiled : ImmConsistent g := Tso.imm_to_x86 tr.consistent

end Trace

/-! ### Recovering the graph from store-buffer snapshots

Record the issuer and propagation times and the actual packet of each
store. Both logs below are newest first. They describe a cut just before
a load, including a locked load after draining. Replay writes the shared
log to memory and places only the pending log in the reader's FIFO.
No reads-from value agreement or maximality is assumed here. -/

abbrev Packet := UInt64 × ByteArray
def packetByte (p : Packet) (c : Cell) := p.2.data[(c.toUInt64 - p.1).toNat]?
def hits (e : Event) (c : Cell) : Bool :=
  decide (e.addr ≤ c ∧ c < e.addr + e.byteWidth)

def replay (pack : E → Packet) (log : List E) (init : UInt64 → UInt8) :=
  (log.reverse.map pack).foldl overlay init

def snapshot (pack : E → Packet) (shared pending : List E) (init : UInt64 → UInt8)
    (reader : Nat) : TsoMachine :=
  { mem := replay pack shared init
    buffer := fun t => if t = reader then pending.reverse.map pack else [] }

theorem snapshot_read (pack : E → Packet) (shared pending : List E) (init : UInt64 → UInt8)
    (reader : Nat) : (snapshot pack shared pending init reader).readMem reader =
      replay pack (pending ++ shared) init := by
  simp [readMem,snapshot,replay,List.foldl_append]

structure Replay (g : ImmExec E) (barrier : ESet E := g.full) extends Timeline g barrier where
  shape : g.Shape
  pack : E → Packet
  init : UInt64 → UInt8
  shared : E → List E
  pending : E → List E
  bytes : ∀ c r, g.Read c r → ∀ w, g.W w →
    packetByte (pack w) c = if hits (g.ev w) c then some ((g.ev w).byte c) else none
  drained : ∀ r w, w ∈ shared r ↔ g.W w ∧ time w < g.sn r
  queued : ∀ r w, w ∈ pending r ↔ g.W w ∧ g.po w r ∧ g.sn r ≤ time w
  chronological : ∀ r, (pending r ++ shared r).Pairwise (fun i j => time j < time i)
  tag : ∀ c r, g.Read c r →
    (pending r ++ shared r).find? (fun w => hits (g.ev w) c) = some (g.src c r)
  result : ∀ c r, g.Read c r →
    (snapshot pack (shared r) (pending r) init (g.ev r).tid).readMem
      (g.ev r).tid c.toUInt64 = (g.ev r).byte c

namespace Replay

/-- Recover the label-based timeline from a hardware log. Only the two
drain rules depend on the placement of physical barriers. -/
def project {g : ImmExec E} {barrier : ESet E} (s : Replay g barrier)
    (covers : ∀ i, g.full i → barrier i) : Replay g where
  toTimeline := ⟨s.time,s.issue,s.immediate,s.distinct,s.fifo,
    fun _ _ w p f => s.emptyBefore w p (covers _ f),
    fun _ _ f p => s.emptyAfter (covers _ f) p,s.lockStep,s.propagate⟩
  shape := s.shape
  pack := s.pack
  init := s.init
  shared := s.shared
  pending := s.pending
  bytes := s.bytes
  drained := s.drained
  queued := s.queued
  chronological := s.chronological
  tag := s.tag
  result := s.result

variable {g : ImmExec E} (s : Replay g)
include s

theorem scan {c : Cell} {r w : E} (hr : g.Read c r) (log : List E)
    (writes : ∀ i ∈ log, g.W i)
    (sorted : log.Pairwise (fun i j => s.time j < s.time i))
    (tag : log.find? (fun i => hits (g.ev i) c) = some w) :
    w ∈ log ∧ g.Write c w ∧ replay s.pack log s.init c.toUInt64 = (g.ev w).byte c ∧
    ∀ i ∈ log, g.Write c i → s.time i ≤ s.time w := by
  induction log with
  | nil => simp at tag
  | cons x xs ih =>
    have wx := writes x (by simp)
    have byte := s.bytes c r hr x wx
    obtain ⟨ord,tail⟩ := List.pairwise_cons.mp sorted
    have unroll : replay s.pack (x :: xs) s.init c.toUInt64 =
        (packetByte (s.pack x) c).getD (replay s.pack xs s.init c.toUInt64) := by
      simp [replay,List.foldl_append,overlay,packetByte]
    rw [unroll,byte]
    by_cases e : hits (g.ev x) c = true
    · simp [List.find?,e] at tag
      subst w
      refine ⟨by simp,⟨wx,by simpa [hits,Event.covers] using e⟩,by simp [e],?_⟩
      intro i m _
      rcases List.mem_cons.mp m with rfl|m
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (ord _ m)
    · simp [List.find?,e] at tag
      obtain ⟨a,b,d,f⟩ := ih (fun i m => writes i (by simp [m])) tail tag
      refine ⟨by simp [a],b,by simp [e,d],?_⟩
      intro i m v
      rcases List.mem_cons.mp m with rfl|m
      · exact False.elim (e (by simpa [hits,Event.covers] using v.2))
      · exact f i m v

theorem cut (r w : E) :
    w ∈ s.pending r ++ s.shared r ↔ g.W w ∧ visible g s.time w r := by
  rw [List.mem_append,s.queued,s.drained]
  unfold visible
  constructor
  · rintro (⟨a,b,_⟩|⟨a,b⟩)
    · exact ⟨a,.inr b⟩
    · exact ⟨a,.inl b⟩
  · rintro ⟨w',p|q⟩
    · exact .inr ⟨w',p⟩
    · rcases Nat.lt_or_ge (s.time w) (g.sn r) with l|l
      · exact .inr ⟨w',l⟩
      · exact .inl ⟨w',q,l⟩

def trace : Trace g := by
  have read (c r) (hr : g.Read c r) :=
    s.scan hr _ (fun i m => ((s.cut r i).mp m).1) (s.chronological r) (s.tag c r hr)
  refine ⟨s.toTimeline,⟨s.shape,?_⟩,?_⟩
  · intro c r hr
    obtain ⟨_,w,e,_⟩ := read c r hr
    have b := s.result c r hr
    rw [snapshot_read] at b
    exact ⟨w,e.symm.trans b⟩
  · intro c r hr
    obtain ⟨m,_,_,f⟩ := read c r hr
    exact ⟨((s.cut _ _).mp m).2,fun w a b => f w ((s.cut _ _).mpr ⟨a.1,b⟩) a⟩

theorem consistent : TsoConsistent g := s.trace.consistent
end Replay
end TsoMachine

/-- #tooth Both cross reads may run before either background drain. -/
theorem sb_allowed :
    let s := ({} : TsoMachine)
    let t := (s.enqueue 0 0 ⟨#[1]⟩).enqueue 1 8 ⟨#[1]⟩
    t.readMem 0 8 = 0 ∧ t.readMem 1 0 = 0 ∧ t.readMem 0 0 = 1 ∧
      ((t.drain 0).drain 1).mem 0 = 1 ∧ ((t.drain 0).drain 1).mem 8 = 1 := by
  decide +kernel

/-- #tooth If each load saw the initial write, both from-read edges
would close the cycle. This rules out every timing of the drains. -/
theorem sb_mfence_impossible {g : ImmExec E} (tr : TsoMachine.Trace g)
    {x y a b f k : E} (p : g.po x f) (q : g.po f a) (r : g.po y k) (s : g.po k b)
    (mf : g.SC f) (mk : g.SC k) (zeroA : g.fr a y) (zeroB : g.fr b x) : False := by
  have fenced {i j t} (u : g.po i t) (v : g.po t j) (m : g.SC t) : g.tsoStep i j :=
    .inl (.inl (.inl ⟨ImmExec.po_trans u v,.inr (.inr (.inr (.inr ⟨t,u,.inl m,v⟩)))⟩))
  exact tr.global.square (fenced p q mf) (.inl (.inr zeroA)) (fenced r s mk) (.inl (.inr zeroB))

/-- Value-level SB exclusion. On each tested byte the only possible
sources are the initial zero and the other core's store of one. -/
theorem fenced_zero_impossible {g : ImmExec E} (tr : TsoMachine.Trace g)
    {x y a b f k initX initY : E} {cx cy : Cell}
    (p : g.po x f) (q : g.po f a) (r : g.po y k) (s : g.po k b)
    (mf : g.SC f) (mk : g.SC k)
    (wx : g.coAt cx initX x) (wy : g.coAt cy initY y)
    (xs : ∀ w, g.Write cx w → w = initX ∨ w = x)
    (ys : ∀ w, g.Write cy w → w = initY ∨ w = y)
    (ra : g.Read cy a) (rb : g.Read cx b)
    (oneX : (g.ev x).byte cx = 1) (oneY : (g.ev y).byte cy = 1)
    (zeroA : (g.ev a).byte cy = 0) (zeroB : (g.ev b).byte cx = 0) : False := by
  have fr {c u v w} (co : g.coAt c u v) (sources : ∀ z, g.Write c z → z = u ∨ z = v)
      (read : g.Read c w) (one : (g.ev v).byte c = 1) (zero : (g.ev w).byte c = 0) :
      g.fr w v := by
    obtain ⟨write,value⟩ := tr.labels.reads c w read
    rcases sources _ write with e|e
    · exact ⟨c,u,⟨read,e⟩,co⟩
    · rw [e,one,zero] at value
      contradiction
  exact sb_mfence_impossible tr p q r s mf mk (fr wy ys ra oneY zeroA) (fr wx xs rb oneX zeroB)

end Sinter.Memory
