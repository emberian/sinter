-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Memory.WeakChaseLev
import Sinter.Runtime.Allocator
import Sinter.Gpu.VulkanModel
import Sinter.Ui.ComputeRaster

/-!
# Publication at runtime and device boundaries

The decoded SSA checks pin the instructions used by the protocol lemmas.
The lemmas describe successful paths. Their rf premises select the actual
packet, list, lock generation or epoch, even when bit patterns repeat.
-/

set_option autoImplicit false
namespace Sinter.Memory.Protocol
open Sinter.Runtime Sinter.Ir

namespace Audit

inductive Sync where
  | load (o : MemOrder) (arena : UInt16) (offset : UInt32)
  | store (o : MemOrder) (arena : UInt16) (offset : UInt32)
  | cas (o : MemOrder) (arena : UInt16) (offset : UInt32)
  | rmw (op : AtomicRmwOp) (o : MemOrder) (arena : UInt16) (offset : UInt32)
  | fence (o : MemOrder)
  deriving DecidableEq, Repr

def sync : SinterSlot → Option Sync
  | .atomicLoad64 _ _ o v _ _ d => some (.load o v d)
  | .atomicStore64 _ o v _ _ _ d => some (.store o v d)
  | .atomicCas64 _ _ o v _ _ _ _ d => some (.cas o v d)
  | .atomicRmw64 op _ _ o v _ _ _ d => some (.rmw op o v d)
  | .atomicFence _ o _ => some (.fence o)
  | _ => none

def ops (idx : UInt16) := (allocatorRuntime[idx.toNat]?.bind fun f =>
  f.decodeAllSlots).map (List.filterMap sync)

set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

theorem mailbox :
    ops procTransferIdx = some [.load .acquire 2 64, .load .acquire 0 offBumpPtr,
      .cas .acqRel 2 64, .rmw .xchg64 .acqRel 2 64] := by decide +kernel

theorem lists :
    ops procFreeShellIdx = some [.load .acquire 0 offMarks, .load .acquire 0 offMarks,
      .load .acquire 0 offXthreadFree, .cas .acqRel 0 offXthreadFree,
      .load .acquire 0 offRemote, .cas .acqRel 0 offRemote] ∧
    ops procDrainRemoteIdx = some [.load .acquire 0 offRemote, .rmw .xchg64 .acqRel 0 offRemote,
      .rmw .xchg64 .acqRel 0 offXthreadFree] ∧
    ops procLocalFreeIdx = some [.load .acquire 0 offMarks, .rmw .and64 .acqRel 0 offMarks] :=
  by decide +kernel

theorem spans :
    ops procTakeSpanIdx = some [.load .acquire 0 offFreeSegPool, .cas .acqRel 0 offFreeSegPool,
      .load .acquire 0 offBumpPtr, .cas .acqRel 0 offBumpPtr, .cas .acqRel 0 offFirst] ∧
    ops procPoolIdx = some [.load .acquire 0 offFreeSegPool, .cas .acqRel 0 offFreeSegPool] ∧
    ops procReturnPoolIdx = some [.store .release 0 offFreeSegPool] := by decide +kernel

theorem tracing :
    ops procPromoteSharedIdx = some [.store .release 0 0] ∧
    ops procSatbLogIdx = some [.load .acquire 0 offGcPhase, .load .acquire 0 offBumpPtr,
      .load .acquire 0 0, .rmw .or64 .acqRel 0 offMarks, .load .acquire 0 offParticipants] ∧
    ops procShadeIdx = some [.load .acquire 0 offBumpPtr, .load .acquire 0 0,
      .rmw .or64 .acqRel 0 offMarks] ∧
    ops procBarrierIdx = some [.load .acquire 0 offGcPhase, .load .acquire 0 0,
      .store .release 0 0] := by decide +kernel

/-- Keep the ordinary layout loads in this regression check. The bump
pointer has the same displacement as the header, so require both loads. -/
def markReads (idx : UInt16) : Option (List (Bool × UInt32)) := do
  let f ← allocatorRuntime[idx.toNat]?
  let slots ← f.decodeAllSlots
  return slots.filterMap fun op => match op with
    | .atomicLoad64 _ _ .acquire 0 _ _ 0 => some (true,0)
    | .sliceLoad .w64 true _ 0 _ _ d =>
      if d == offPayload || d == offShift then some (false,d) else none
    | _ => none

theorem marker_layout_order :
    let expected := some [(true,0),(true,0),(false,offPayload),(false,offShift)]
    markReads procSatbLogIdx = expected ∧ markReads procShadeIdx = expected := by decide +kernel

theorem handshake :
    ops procTickIdx = some [.load .acquire 0 offGcSeq, .load .acquire 0 offEpoch,
      .load .acquire 0 offGcPhase, .load .acquire 0 offGcSeq, .load .acquire 0 offParticipants,
      .rmw .and64 .acqRel 0 offMarks, .rmw .or64 .acqRel 0 offAck,
      .load .acquire 0 offBumpPtr, .load .acquire 0 offBumpPtr, .load .acquire 0 offGcSeq,
      .store .release 0 offGcSeq, .store .release 0 offParticipants, .store .release 0 offAck,
      .store .release 0 offGcPhase, .store .release 0 offEpoch, .store .release 0 offGcSeq] ∧
    ops 9 = some [.load .acquire 0 offGcPhase] ∧ ops 10 = some [.load .acquire 0 offGcPhase] ∧
    ops 11 = some [.load .acquire 0 offGcPhase] := by decide +kernel

end Audit

variable {E : Type} {g : Graph E} {a b c d r w x y : E} {l : Loc} {old new : Nat}

structure Update (g : Graph E) (l : Loc) (r w : E) (old new : Nat) : Prop where
  read : g.atOp r .acq l old
  write : g.atOp w .rel l new
  pair : g.rmw r w

theorem release_acquire (before : g.po a b) (rel : (g.ev b).kind = .rel)
    (rf : g.rf b c) (acq : (g.ev c).kind = .acq) (after : g.po c d) : g.hb a d :=
  before.hb.trans ((Graph.sw.hb ⟨rel,acq,.inl rf.2⟩).trans after.hb)

def inbox (dst : Nat) := Loc.word 2 (64 + 8 * dst)

/-- A field can be arbitrarily deep in the transferred graph. The receiving
exchange supplies the actual pointer, independent of the earlier probe. -/
theorem channel_transfer_hb_payload_safe (ok : WeakExec g) {dst ptr addr : Nat}
    (send : Update g (inbox dst) a b 0 ptr) (nonempty : ptr ≠ 0)
    (recv : Update g (inbox dst) c d old 0) (packet : g.rf b c)
    (init : g.atOp x .plainW (.word 0 addr) (g.ev x).val) (before : g.po x a)
    (use : g.atOp y .plainR (.word 0 addr) (g.ev y).val) (after : g.po d y) :
    old = ptr ∧ old ≠ 0 ∧ g.hb x y ∧ ¬ g.co (g.src y) x := by
  have value := (ok.source c packet.1).2.2.1
  rw [packet.2,send.write.2.2,recv.read.2.2] at value
  have hb := release_acquire (before.trans (ok.pair _ _ send.pair).1)
    send.write.1 packet recv.read.1 ((ok.pair _ _ recv.pair).1.trans after)
  exact ⟨value.symm,value ▸ nonempty,hb,ok.noStale hb (init.2.1.trans use.2.1.symm)
    (by rw [use.1]; rfl)⟩

/-- One successful push or vote per link. The incoming endpoint is a
release write, the outgoing one the last release in the same batch. -/
inductive Batch (g : Graph E) (l : Loc) (first : E) : E → Prop where
  | head {v} : g.atOp first .rel l v → Batch g l first first
  | next {prev rd wr i j} : Batch g l first prev → Update g l rd wr i j →
      g.rf prev rd → Batch g l first wr

theorem Batch.finish (ok : WeakExec g) (batch : Batch g l a b) (init : g.po x a) :
    g.hb x b ∧ (g.ev b).kind = .rel := by
  induction batch with
  | head h => exact ⟨init.hb,h.1⟩
  | next _ op rf ih =>
    have sw : g.sw _ _ := ⟨ih.2,op.read.1,.inl rf.2⟩
    exact ⟨ih.1.trans (sw.hb.trans (ok.pair _ _ op.pair).1.hb),op.write.1⟩

/-- Applies separately to the segment notification and the payload link.
Every older link is also visible through intervening successful CASes. -/
theorem remote_free_drain_hb (ok : WeakExec g) (push : Update g l a b old new)
    (link : g.po x a) (batch : Batch g l b c)
    (exchange : Update g l r w (g.ev c).val 0) (take : g.rf c r) (follow : g.po w y) :
    g.hb x y := by
  obtain ⟨pre,rel⟩ := batch.finish ok (link.trans (ok.pair _ _ push.pair).1)
  have sw : g.sw c r := ⟨rel,exchange.read.1,.inl take.2⟩
  exact pre.trans (sw.hb.trans ((ok.pair _ _ exchange.pair).1.trans follow).hb)

/-- The return releases the whole extent. Reads on a failed lock attempt
are insufficient. The successful CAS acquires the generation it replaces. -/
theorem word_lease_handoff_hb (ok : WeakExec g)
    (release : g.atOp b .rel (.word 0 offFreeSegPool.toNat) old)
    (lock : Update g (.word 0 offFreeSegPool.toNat) r w old 1)
    (given : g.rf b r) (flush : g.po x b) (refill : g.po w y) :
    g.hb x y :=
  release_acquire flush release.1 given lock.read.1 ((ok.pair _ _ lock.pair).1.trans refill)

/-- Once ownership is exclusive, the new owner's first read sees the
handed-off word. Later reformatting must follow that read. -/
theorem exclusive_word (ok : WeakExec g) (hb : g.hb x y)
    (write : g.atOp x .plainW l new) (read : g.atOp y .plainR l old)
    (exclusive : ∀ z, g.co x z → g.hb y z) : g.src y = x ∧ old = new := by
  have rd : (g.ev y).kind.read = true := by rw [read.1]; rfl
  obtain ⟨wr,loc,value,_⟩ := ok.source y rd
  have same := write.2.1.trans read.2.1.symm
  have source : g.src y = x := by
    apply Classical.byContradiction
    intro ne
    rcases ok.co_total wr (show (g.ev x).kind.write = true by rw [write.1]; rfl)
      (loc.trans same.symm) ne with early | late
    · exact ok.noStale hb same rd early
    · have := ok.readBefore (exclusive _ late) loc.symm rd wr
      have := (ok.source y rd).2.2.2
      omega
  rw [source,write.2.2,read.2.2] at value
  exact ⟨source,value.symm⟩

open IncineratorFastInline in
/-- The private lease is consumed by CTZ and clear-lowest-set-bit. Use
either a local po edge or a handoff (e.g. acquisition of the voter batch)
for hb. Only the shared mark bitmap needs the concurrent AND/OR path. -/
theorem lease_pop (ok : WeakExec g) (hb : g.hb x y) (seg : Nat) (mask : UInt64)
    (write : g.atOp x .plainW (.word 0 (seg + offLease.toNat)) mask.toNat)
    (read : g.atOp y .plainR (.word 0 (seg + offLease.toNat)) old)
    (exclusive : ∀ z, g.co x z → g.hb y z) (live : mask ≠ 0) :
    let seen := old.toUInt64
    let bit := ctz64 seen
    bit < 64 ∧ testBit mask bit = true ∧ testBit (seen &&& (seen - 1)) bit = false ∧
      ∀ j, j ≠ bit → j < 64 → testBit (seen &&& (seen - 1)) j = testBit mask j := by
  rw [(exclusive_word ok hb write read exclusive).2]
  simp only [Nat.toUInt64,UInt64.ofNat_toNat]
  exact ⟨ctz_bound live,blsr_clears_ctz_and_preserves_others mask live⟩

/-- A vote orders the preceding private log and lease flush before the
last voter reads them. No unsynchronized traversal of another row. -/
theorem satb_ack_hb (ok : WeakExec g) (vote : Update g (.word 0 offAck.toNat) r w old new)
    (save : g.po x r) (voters : Batch g (.word 0 offAck.toNat) w b) (scan : g.po b y) :
    g.hb x y :=
  (voters.finish ok (save.trans (ok.pair _ _ vote.pair).1)).1.trans scan.hb

/-- Acquiring the new epoch prevents a subsequent fast-path phase probe
from seeing a pre-transition value. An acquire in isolation has no such
freshness guarantee. -/
theorem satb_phase_cut (ok : WeakExec g)
    (phase : g.atOp a .rel (.word 0 offGcPhase.toNat) new)
    (epoch : g.atOp b .rel (.word 0 offEpoch.toNat) old) (post : g.po a b)
    (resume : g.atOp c .acq (.word 0 offEpoch.toNat) old) (seen : g.rf b c)
    (probe : g.atOp d .acq (.word 0 offGcPhase.toNat) (g.ev d).val) (program : g.po c d) :
    g.hb a d ∧ ¬ g.co (g.src d) a := by
  have h := release_acquire post epoch.1 seen resume.1 program
  exact ⟨h,ok.noStale h (phase.2.1.trans probe.2.1.symm) (by rw [probe.1]; rfl)⟩

theorem promotion_hb_layout (init : g.po x b)
    (publish : g.atOp b .rel (.word 0 old) new)
    (sample : g.atOp c .acq (.word 0 old) new) (seen : g.rf b c) (layout : g.po c y) :
    g.hb x y := release_acquire init publish.1 seen sample.1 layout

open Sinter.Gpu.VulkanHostApi Sinter.Gpu.VulkanModel

namespace DeviceBridge

/-- System synchronization for a coherent mapping and one queue batch.
On return require a dependency to HOST_READ in addition to completion.
Device availability alone does not perform a device-to-host transfer. -/
inductive Node (E : Type) where
  | cpu (e : E)
  | shader (touch : Touch)
  | available | hostDomain | signal

def HostScope (ops : List Op) (t : Touch) (p : Address) :=
  ∃ pre xs mid post bar, ops = pre ++ .use xs :: (mid ++ .barrier bar :: post) ∧
    t ∈ xs ∧ Hits t.span p ∧ t.access.writes = true ∧
    bar.valid = true ∧ bar.releases t = true ∧ Hits bar.span p ∧
    stageCovers bar.dstStageMask .host ∧ accessCovers bar.dstAccessMask .hostRead

theorem HostScope.written {ops : List Op} {t : Touch} {p : Address} (h : HostScope ops t p) :
    overwritten ops p = true := by
  obtain ⟨pre,xs,mid,post,bar,rfl,live,hit,wr,_⟩ := h
  apply List.any_eq_true.mpr
  refine ⟨t,List.mem_flatMap.mpr ⟨.use xs,List.mem_append_right _ (.head _),live⟩,?_⟩
  simp [wr,hit]

inductive Edge (g : Graph E) (submitEvent waitEvent : E) (ops : List Op) (p : Address)
    (sem : TimelineSemaphore) (v : UInt64) : Node E → Node E → Prop where
  | cpu {i j} : g.hb i j → Edge g submitEvent waitEvent ops p sem v (.cpu i) (.cpu j)
  | submit {t} : t ∈ ops.flatMap Op.leases → Edge g submitEvent waitEvent ops p sem v
      (.cpu submitEvent) (.shader t)
  | release {t} : HostScope ops t p →
      Edge g submitEvent waitEvent ops p sem v (.shader t) .available
  | domain : Edge g submitEvent waitEvent ops p sem v .available .hostDomain
  | signal : Edge g submitEvent waitEvent ops p sem v .hostDomain .signal
  | wait : v ≤ sem.counter → Edge g submitEvent waitEvent ops p sem v .signal (.cpu waitEvent)

def actions (input : View) (data : List UInt32) (cmds : List Command) (v : UInt64) :=
  Action.hostWriteMappedBuffer input data :: (Sinter.Gpu.VulkanHostApi.Sinter.commands cmds ++
    [.vkQueueSubmit2 0 0 v,.retire v])

private theorem recordCommands (mode : Mode) (k : Kernel) (d : Device) (cmds : List Command)
    (tail : List Action) (h ready : Host)
    (recOk : run h (Sinter.Gpu.VulkanHostApi.Sinter.commands cmds) = some ready) :
    timeline mode k h d (Sinter.Gpu.VulkanHostApi.Sinter.commands cmds ++ tail) =
      timeline mode k ready d tail := by
  induction cmds generalizing h with
  | nil => cases recOk; rfl
  | cons cmd rest ih =>
    obtain ⟨s,done,more⟩ := Option.bind_eq_some_iff.mp recOk
    simp only [Sinter.Gpu.VulkanHostApi.Sinter.commands,List.map_cons,List.cons_append,
      timeline,done,Option.bind_some,transition]
    exact ih s more

structure Submission (input : View) (data : List UInt32) (cmds : List Command)
    (v : UInt64) (ready final : Host) : Prop where
  recorded : ∃ loaded, hostWriteMappedBuffer {} input data = some loaded ∧
    run loaded (Sinter.Gpu.VulkanHostApi.Sinter.commands cmds) = some ready
  completed : ∃ pending, vkQueueSubmit2 ready 0 0 v = some pending ∧ retire pending v = some final

private theorem executeBatch {input : View} {data : List UInt32} {cmds : List Command}
    {v : UInt64} {ready final : Host} (h : Submission input data cmds v ready final)
    (k : Kernel) (mode : Mode) (d : Device) :
    timeline mode k {} d (actions input data cmds v) = some (final,
      acquireThrough (submit mode k (hostWrite d input.span data) v (ready.buffers 0).ops) v) := by
  obtain ⟨loaded,up,recOk⟩ := h.recorded
  obtain ⟨pending,send,done⟩ := h.completed
  rw [actions,timeline,show step {} (.hostWriteMappedBuffer input data) = some loaded from up]
  change timeline mode k loaded (hostWrite d input.span data)
    (Sinter.Gpu.VulkanHostApi.Sinter.commands cmds ++ [.vkQueueSubmit2 0 0 v,.retire v]) = _
  rw [recordCommands _ _ _ _ _ _ _ recOk]
  rw [timeline,step,send]
  change timeline mode k pending (submit mode k (hostWrite d input.span data) v (ready.buffers 0).ops)
    [.retire v] = _
  rw [timeline,step,done]; rfl

theorem Submission.accepted {input : View} {data : List UInt32} {cmds : List Command}
    {v : UInt64} {ready final : Host} (h : Submission input data cmds v ready final) :
    run {} (actions input data cmds v) = some final := by
  obtain ⟨loaded,up,recOk⟩ := h.recorded
  obtain ⟨pending,send,done⟩ := h.completed
  rw [actions,run,show step {} (.hostWriteMappedBuffer input data) = some loaded from up,
    Option.bind_some]
  clear h up
  induction cmds generalizing loaded with
  | nil =>
    cases recOk
    simp only [Sinter.Gpu.VulkanHostApi.Sinter.commands,List.map_nil,List.nil_append,
      run,step,send,done,Option.bind_some]
  | cons cmd rest ih =>
    obtain ⟨s,ok,more⟩ := Option.bind_eq_some_iff.mp recOk
    simp only [Sinter.Gpu.VulkanHostApi.Sinter.commands,List.map_cons,List.cons_append,run,ok,Option.bind_some]
    exact ih s more

/-- The upload bytes are the initial shader snapshot. Equality of the
complete queues includes *every* later shader input after intervening
writes. Readback at a covered byte returns the last device version. -/
theorem cpu_gpu_queueSubmit_timeline_hb (ok : WeakExec g) (arenas : Nat → ArenaView)
    (k : Kernel) {input : View} {data : List UInt32} {cmds : List Command}
    {v : UInt64} {ready final : Host} (h : Submission input data cmds v ready final)
    {j : Nat} (inside : j < input.span.size) (present : j / 4 < data.length)
    (init : g.atOp x .plainW (.word input.span.memory (input.span.lo+j))
      (byteOf data[j/4] j).toNat) (pre : g.po x a)
    (p : Address) (output : View) (mapped : output.valid .mappedCoherent = true)
    (hit : Hits output.span p) (read : g.atOp y .plainR (.word p.1 p.2) (g.ev y).val)
    (submitCall : g.atOp a .api .control v.toNat) (waitCall : g.atOp b .api .control v.toNat)
    (calls : g.po a b) (post : g.po b y) :
    let ops := (ready.buffers 0).ops
    let loaded := hostWrite (initial arenas) input.span data
    let sent := submit .scoped k loaded v ops
    let cross := Path (Edge g a b ops p final.sem v)
    DRF k {} (initial arenas) (actions input data cmds v) ∧
    (loaded.mapped (SpanIndex input.span j)).toNat = (g.ev x).val ∧
    execute .scoped k v loaded.mapped {} ops = execute .serial k v loaded.current {} ops ∧
    (∀ t ∈ ops.flatMap Op.leases, cross (.cpu x) (.shader t)) ∧
    (∀ t, HostScope ops t p → cross (.shader t) (.cpu y)) ∧
    timeline .scoped k {} (initial arenas) (actions input data cmds v) =
      some (final,acquireThrough sent v) ∧
    (∀ t, HostScope ops t p →
      (vkWaitSemaphores final.sem sent v).map (fun out => out.mapped p) = some (sent.current p) ∧
      ((g.ev (g.src y)).val = ((acquireThrough sent v).mapped p).toNat →
        (g.ev y).val = (sent.current p).toNat)) := by
  intro ops loaded sent cross
  obtain ⟨pending,send,done⟩ := h.completed
  have reached : v ≤ final.sem.counter := by
    unfold retire at done
    split at done
    · cases done; exact UInt64.le_refl _
    · contradiction
  have valid : checkSync2 ops = true := by
    unfold vkQueueSubmit2 at send
    dsimp only at send
    split at send
    · rename_i e; exact (Bool.and_eq_true_iff.mp e).2
    · contradiction
  refine ⟨(validated_timeline_drf_and_deterministic_visibility k arenas h.accepted).1, ?_,
    command_buffer_exact k v ops _ _ valid (fun _ _ _ _ => rfl), ?_, ?_,
    executeBatch h k .scoped _, ?_⟩
  · exact (congrArg UInt8.toNat (upload_byte (initial arenas).mapped input.span data j inside present)).trans
      init.2.2.symm
  · exact fun t m => .join (.one (.cpu pre.hb)) (.one (.submit m))
  · exact fun t scope => .join (.one (.release scope)) (.join (.one .domain)
      (.join (.one .signal) (.join (.one (.wait reached)) (.one (.cpu post.hb)))))
  · intro t scope
    have written := scope.written
    have due : sent.due p = v := by simp only [sent,submit,written,ite_true]
    constructor
    · rw [wait_exact _ _ _ reached,due,ite_eq_left (UInt64.le_refl _)]
    · intro binding
      have src := ok.source y (by rw [read.1]; rfl)
      rw [← src.2.2.1,binding,acquireThrough]
      simp only [due,UInt64.le_refl,ite_true]

open Sinter.Ui.Compositor
open Sinter.Gpu.VulkanHostApi.Sinter (rasterSet)

/-- Recover the concrete submission from the recorder. No independent
assumption about descriptor layouts, successful recording, or completion. -/
theorem compositor_submission {f : Frame} (v : Valid f) :
    ∃ ready final, Submission f.nodes f.upload f.cmds 1 ready final ∧
      (ready.buffers 0).ops = f.ops := by
  obtain ⟨ready,pending,final,recOk,ops,send,done⟩ := recorded v
  exact ⟨ready,final,⟨⟨_,uploaded v,recOk⟩,⟨pending,send,done⟩⟩,ops⟩

def tapeRead (f : Frame) : Touch := ⟨f.input.span,.computeShader,.shaderStorageRead⟩
def pixelWrite (f : Frame) : Touch := ⟨f.output.span,.computeShader,.shaderStorageWrite⟩

theorem pixel_host_scope {f : Frame} (v : Valid f) {p : Address} (hit : Hits f.output.span p) :
    HostScope f.ops (pixelWrite f) p := by
  refine ⟨[.use (dispatchTouches f.alloc (rasterSet f.input f.bins f.counter)),
    .barrier f.publish], dispatchTouches f.fine (rasterSet f.input f.bins f.output),
    [], [], f.readback, rfl, ?_, hit, rfl, (barrier_valid v).2, ?_, hit, ?_, ?_⟩
  · exact .tail _ (.tail _ (.head _))
  · simp [Frame.readback, pixelWrite, VkBufferMemoryBarrier2.releases, stageCovers, accessCovers]
  · exact Or.inl (.head _)
  · exact Or.inl (.head _)

/-- The actual compact two-dispatch recording, from a byte in the
uploaded tape to a byte in the coherent pixel output. The first 256
bytes contain the zero allocator and padding. The CPU source binding
is the same read-from obligation as in cpu_gpu_queueSubmit_timeline_hb. -/
theorem computeRaster_timeline_hb (ok : WeakExec g) (arenas : Nat → ArenaView)
    (k : Kernel) {f : Frame} (valid : Valid f) {j : Nat} (inside : j < 32 * f.tape.size)
    (init : g.atOp x .plainW (.word f.input.span.memory (f.input.span.lo+j))
      (byteOf (f.upload[(256+j)/4]?.getD 0) j).toNat) (pre : g.po x a)
    (p : Address) (hit : Hits f.output.span p)
    (read : g.atOp y .plainR (.word p.1 p.2) (g.ev y).val)
    (submitCall : g.atOp a .api .control 1) (waitCall : g.atOp b .api .control 1)
    (calls : g.po a b) (post : g.po b y) :
    let loaded := hostWrite (initial arenas) f.nodes.span f.upload
    let sent := submit .scoped k loaded 1 f.ops
    DRF k {} (initial arenas) f.submit ∧ HazardFree f.ops ∧
    (loaded.mapped (SpanIndex f.input.span j)).toNat = (g.ev x).val ∧
    execute .scoped k 1 loaded.mapped {} f.ops = execute .serial k 1 loaded.current {} f.ops ∧
    ∃ final,
      timeline .scoped k {} (initial arenas) f.submit =
        some (final, acquireThrough sent 1) ∧
      Path (Edge g a b f.ops p final.sem 1) (.cpu x) (.shader (tapeRead f)) ∧
      Path (Edge g a b f.ops p final.sem 1) (.shader (pixelWrite f)) (.cpu y) ∧
      (vkWaitSemaphores final.sem sent 1).map (fun out => out.mapped p) = some (sent.current p) ∧
      ((g.ev (g.src y)).val = ((acquireThrough sent 1).mapped p).toNat →
        (g.ev y).val = (sent.current p).toNat) := by
  obtain ⟨ready,final,submission,ops⟩ := compositor_submission valid
  have bounds : 256+j < f.nodes.span.size := by
    change 256+j < 256 + max 4 (32 * f.tape.size)
    omega
  have present : (256+j)/4 < f.upload.length := by
    change 256+j < f.nodes.range at bounds
    rw [upload_size] at bounds
    omega
  have uploadedByte : g.atOp x .plainW
      (.word f.nodes.span.memory (f.nodes.span.lo+(256+j)))
      (byteOf f.upload[(256+j)/4] (256+j)).toNat := by
    have same : (256+j)%4 = j%4 := by omega
    simp only [List.getElem?_eq_getElem present, Option.getD_some, byteOf, Frame.nodes,
      View.span, Frame.input, Frame.scene, Nat.zero_add, same] at init ⊢
    exact init
  have h := cpu_gpu_queueSubmit_timeline_hb ok arenas k submission bounds present
    uploadedByte pre p f.output (output_mapped valid) hit read submitCall waitCall calls post
  dsimp only at h
  rw [ops] at h
  obtain ⟨drf,snapshot,exec,forward,backward,runOk,waitOk⟩ := h
  have scope := pixel_host_scope valid hit
  have lease : tapeRead f ∈ f.ops.flatMap Op.leases := .head _
  refine ⟨drf,checkSync2_sound (synchronized valid),?_,exec,final,runOk,
    forward _ lease,backward _ scope,waitOk _ scope⟩
  simpa only [SpanIndex, Frame.input, Frame.nodes, Frame.scene, View.span, Nat.zero_add] using snapshot

/-- Includes the output release and timeline completion. -/
theorem computeRaster_tape_drf (arenas : Nat → ArenaView) (k : Kernel)
    {f : Sinter.Ui.Compositor.Frame} (valid : Sinter.Ui.Compositor.Valid f) :
    DRF k {} (initial arenas) f.submit ∧
    ∃ final out, timeline .scoped k {} (initial arenas) f.submit = some (final,out) ∧
      timeline .serial k {} (initial arenas) f.submit = some (final,out) := by
  obtain ⟨_,final,h,_⟩ := Sinter.Ui.Compositor.compositor_sound valid
  obtain ⟨drf,out,left,right,_⟩ := validated_timeline_drf_and_deterministic_visibility k arenas h
  exact ⟨drf,final,out,left,right⟩

end DeviceBridge
export DeviceBridge (cpu_gpu_queueSubmit_timeline_hb computeRaster_timeline_hb)
end Sinter.Memory.Protocol
