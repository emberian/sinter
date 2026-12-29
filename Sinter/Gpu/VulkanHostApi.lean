/- SPDX-License-Identifier: AGPL-3.0-only -/
import Trjitt.AxiomGate

/-!
# Vulkan 1.3/1.4 compute submissions

Executable validation for one compute/transfer queue, immutable descriptor snapshots,
resettable primary command buffers, coherent mappings and one completion timeline.
All memory coordinates are resolved to device-memory object and absolute byte offset.
Two buffer views into one allocation can therefore conflict even at different bindings.

A shader contract is an upper bound supplied by the shader proof. For indirect dispatch
the argument producer must also establish the supplied grid bound. The host checks the
argument fetch itself. A dispatch may share bytes across read-only bindings. Ordering
within a single binding belongs to the shader. The worklist result isolates its RMW obligation.

This is a sufficient synchronization discipline. It requires a direct dependency covering
each conflicting intersection, permits execution-only WAR dependencies, and excludes
concurrent mutable use across submissions. Completed submissions are acquired before
reuse. Host uploads are published at submit.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Sinter.Gpu.VulkanHostApi

structure Span where
  memory : Nat
  lo : Nat
  size : Nat
  deriving DecidableEq, Repr

def Span.hi (s : Span) := s.lo + s.size

def Span.contains (s : Span) (atByte : Nat) : Prop := s.lo ≤ atByte ∧ atByte < s.hi

def Span.overlaps (a b : Span) : Bool :=
  decide (a.memory = b.memory ∧ a.lo < b.hi ∧ b.lo < a.hi ∧ 0 < a.size ∧ 0 < b.size)

inductive Usage where
  | storage | uniform | indirect | transferSrc | transferDst | mappedCoherent
  deriving DecidableEq, Repr

/-- The allocation window of a buffer, resolved by the resource manager. -/
structure VkBuffer where
  memory : Nat
  allocOff : Nat
  allocSize : Nat
  usageFlags : List Usage
  deriving Repr

structure View where
  buffer : VkBuffer
  offset : Nat
  range : Nat
  deriving Repr

def View.span (v : View) : Span := ⟨v.buffer.memory, v.buffer.allocOff + v.offset, v.range⟩

def View.valid (v : View) (usage : Usage) : Bool :=
  decide (usage ∈ v.buffer.usageFlags ∧ 0 < v.range ∧ v.offset + v.range ≤ v.buffer.allocSize ∧
    v.buffer.allocOff + v.buffer.allocSize < 2^64)

inductive VkPipelineStageFlags2 where
  | host | transfer | computeShader | drawIndirect | allCommands
  deriving DecidableEq, Repr

inductive VkAccessFlags2 where
  | hostWrite | hostRead | transferWrite | transferRead
  | shaderStorageRead | shaderStorageWrite | shaderAtomicRead | shaderAtomicWrite
  | indirectCommandRead | uniformRead
  deriving DecidableEq, Repr

def VkAccessFlags2.writes : VkAccessFlags2 → Bool
  | .hostWrite | .transferWrite | .shaderStorageWrite | .shaderAtomicWrite => true
  | _ => false

structure Touch where
  span : Span
  stage : VkPipelineStageFlags2
  access : VkAccessFlags2
  deriving Repr

def Touch.conflicts (a b : Touch) : Bool :=
  (a.access.writes || b.access.writes) && a.span.overlaps b.span

/-! ## Descriptor and push-constant ABI -/

inductive DescriptorType where
  | storageBuffer | uniformBuffer
  deriving DecidableEq, Repr

inductive AccessMode where
  | read | write | readWrite | atomicIAdd
  deriving DecidableEq, Repr

/-- A pushed element count imposes a second bound independent of the launch grid. -/
structure PushExtent where
  index : Nat
  elementBytes : Nat
  deriving Repr

structure BindingRequirement where
  set : Nat
  binding : Nat
  descriptorType : DescriptorType
  accessMode : AccessMode
  minFixedBytes : Nat
  bytesPerWorkgroupX : Nat
  bytesPerWorkgroupY : Nat
  bytesPerWorkgroupZ : Nat := 0
  extent : Option PushExtent := none
  deriving Repr

structure Descriptor where
  set : Nat
  binding : Nat
  descriptorType : DescriptorType
  view : View
  deriving Repr

structure Grid where
  gx : Nat
  gy : Nat
  gz : Nat
  deriving Repr

structure WordLimit where
  index : Nat
  lower : Nat
  upper : Nat
  deriving Repr

structure ShaderInterfaceContract where
  bindings : List BindingRequirement
  pushConstantBytes : Nat
  gridLimit : Grid := ⟨65535, 65535, 65535⟩
  wordLimits : List WordLimit := []
  deriving Repr

/-- Compute-stage byte ranges initialized in the current pipeline layout. -/
structure PushWrite where
  offset : Nat
  words : List UInt32
  deriving Repr

def PushWrite.valid (p : PushWrite) (bytes : Nat) : Bool :=
  decide (p.offset % 4 = 0 ∧ 0 < p.words.length ∧ p.offset + p.words.length * 4 ≤ bytes)

def PushWrite.covers (p : PushWrite) (i : Nat) : Bool :=
  decide (p.offset ≤ i ∧ i < p.offset + p.words.length * 4)

/-- Push writes are newest first. Later writes can replace just one word. -/
def readWord (push : List PushWrite) (index : Nat) : Option UInt32 :=
  push.findSome? fun p =>
    if p.offset % 4 = 0 ∧ p.offset ≤ 4 * index then p.words[index - p.offset / 4]? else none

def WordLimit.check (limit : WordLimit) (push : List PushWrite) : Bool :=
  match readWord push limit.index with
  | none => false
  | some w => decide (limit.lower ≤ w.toNat ∧ w.toNat ≤ limit.upper)

def PushExtent.fits (e : PushExtent) (push : List PushWrite) (bytes : Nat) : Bool :=
  match readWord push e.index with
  | none => false
  | some w => decide (e.elementBytes * w.toNat ≤ bytes)

def BindingRequirement.key (r : BindingRequirement) := (r.set, r.binding)

def BindingRequirement.lookup (r : BindingRequirement) (ds : List Descriptor) :=
  ds.find? fun d => decide (d.set = r.set ∧ d.binding = r.binding)

def BindingRequirement.footprint (r : BindingRequirement) (g : Grid) : Nat :=
  r.minFixedBytes + g.gx * r.bytesPerWorkgroupX + g.gy * r.bytesPerWorkgroupY +
    g.gz * r.bytesPerWorkgroupZ

def BindingRequirement.usage (r : BindingRequirement) : Usage :=
  match r.descriptorType with
  | .storageBuffer => .storage
  | .uniformBuffer => .uniform

def BindingRequirement.check (r : BindingRequirement) (ds : List Descriptor) (g : Grid)
    (push : List PushWrite) : Bool :=
  match r.lookup ds with
  | none => false
  | some d =>
    d.view.valid r.usage &&
    decide (d.descriptorType = r.descriptorType ∧
      (r.descriptorType = .uniformBuffer → r.accessMode = .read) ∧
      r.footprint g ≤ d.view.range) &&
    r.extent.all (fun e => e.fits push d.view.range)

/-- Compare the physical ranges of distinct bindings, including aliased buffers
and bindings with the same number in different sets. Only two reads may overlap. -/
def BindingRequirement.compatible (r s : BindingRequirement) (ds : List Descriptor) : Bool :=
  if r.key ≠ s.key ∧ (r.accessMode ≠ .read ∨ s.accessMode ≠ .read) then
    match r.lookup ds, s.lookup ds with
    | some a, some b => !a.view.span.overlaps b.view.span
    | _, _ => false
  else true

def checkDispatchContract (c : ShaderInterfaceContract) (ds : List Descriptor)
    (push : List PushWrite) (g : Grid) : Bool :=
  decide (g.gx ≤ 65535 ∧ g.gy ≤ 65535 ∧ g.gz ≤ 65535 ∧
    g.gx ≤ c.gridLimit.gx ∧ g.gy ≤ c.gridLimit.gy ∧ g.gz ≤ c.gridLimit.gz ∧
    c.pushConstantBytes ≤ 128 ∧ c.pushConstantBytes % 4 = 0) &&
  push.all (fun p => p.valid c.pushConstantBytes) &&
  c.wordLimits.all (fun l => l.check push) &&
  (List.range c.pushConstantBytes).all (fun i => push.any (·.covers i)) &&
  decide (c.bindings.map BindingRequirement.key).Nodup &&
  c.bindings.all (fun r => r.check ds g push) &&
  c.bindings.all (fun r => c.bindings.all (fun s => r.compatible s ds))

def BindingRequirement.accesses (r : BindingRequirement) : List VkAccessFlags2 :=
  match r.descriptorType, r.accessMode with
  | .uniformBuffer, _ => [.uniformRead]
  | _, .read => [.shaderStorageRead]
  | _, .write => [.shaderStorageWrite]
  | _, .readWrite => [.shaderStorageRead, .shaderStorageWrite]
  | _, .atomicIAdd => [.shaderAtomicRead, .shaderAtomicWrite]

/-- Lease the entire descriptor range, including any unused padding. -/
def dispatchTouches (c : ShaderInterfaceContract) (ds : List Descriptor) : List Touch :=
  c.bindings.flatMap fun r =>
    match r.lookup ds with
    | none => []
    | some d => r.accesses.map fun a => ⟨d.view.span, .computeShader, a⟩

/-! ## Synchronization2

Keep a separate cache record for each originating access. A matching release adds
only its range, retaining the paired destination scopes. No later access can borrow
the stage from one barrier and the access mask from another.
-/

structure VkBufferMemoryBarrier2 where
  span : Span
  srcStageMask : List VkPipelineStageFlags2
  srcAccessMask : List VkAccessFlags2
  dstStageMask : List VkPipelineStageFlags2
  dstAccessMask : List VkAccessFlags2
  deriving Repr

def stageCovers (mask : List VkPipelineStageFlags2) (s : VkPipelineStageFlags2) : Prop :=
  s ∈ mask ∨ (.allCommands ∈ mask ∧ s ≠ .host)

instance (m : List VkPipelineStageFlags2) (s : VkPipelineStageFlags2) :
    Decidable (stageCovers m s) := by unfold stageCovers; infer_instance

/-- Each access bit needs a supporting stage in its own scope. ALL_COMMANDS
covers every modeled device stage and excludes HOST. -/
def stageSupportsAccess (stage : VkPipelineStageFlags2) (access : VkAccessFlags2) : Bool :=
  let required := match access with
    | .hostRead | .hostWrite => VkPipelineStageFlags2.host
    | .transferRead | .transferWrite => .transfer
    | .indirectCommandRead => .drawIndirect
    | .shaderStorageRead | .shaderStorageWrite | .shaderAtomicRead | .shaderAtomicWrite
    | .uniformRead => .computeShader
  decide (stageCovers [stage] required)

def VkBufferMemoryBarrier2.valid (b : VkBufferMemoryBarrier2) : Bool :=
  decide (0 < b.span.size ∧ b.span.hi < 2^64) &&
  b.srcAccessMask.all (fun a => b.srcStageMask.any (stageSupportsAccess · a)) &&
  b.dstAccessMask.all (fun a => b.dstStageMask.any (stageSupportsAccess · a))

/-- Atomic tags refine storage accesses. The corresponding storage mask also
covers each atomic access, so a host can use the ordinary storage bits. -/
def accessCovers (mask : List VkAccessFlags2) (a : VkAccessFlags2) : Prop :=
  a ∈ mask ∨ (a = .shaderAtomicRead ∧ .shaderStorageRead ∈ mask) ∨
    (a = .shaderAtomicWrite ∧ .shaderStorageWrite ∈ mask)

instance (m : List VkAccessFlags2) (a : VkAccessFlags2) :
    Decidable (accessCovers m a) := by unfold accessCovers; infer_instance

/-- Read sources need only an execution dependency to order a subsequent write. -/
def VkBufferMemoryBarrier2.releases (b : VkBufferMemoryBarrier2) (x : Touch) : Bool :=
  decide (stageCovers b.srcStageMask x.stage ∧ b.span.memory = x.span.memory ∧
    (x.access.writes = true → accessCovers b.srcAccessMask x.access))

def VkBufferMemoryBarrier2.acquires (b : VkBufferMemoryBarrier2) (x y : Touch) : Bool :=
  decide (stageCovers b.dstStageMask y.stage ∧
    (x.access.writes = true → accessCovers b.dstAccessMask y.access) ∧
    b.span.lo ≤ max x.span.lo y.span.lo ∧ min x.span.hi y.span.hi ≤ b.span.hi)

abbrev Cache := List VkBufferMemoryBarrier2

def release (x : Touch) (cache : Cache) (b : VkBufferMemoryBarrier2) : Cache :=
  if b.releases x then b :: cache else cache

inductive CacheState where
  | dirty | available | visible
  deriving DecidableEq, Repr

/-- Query an originating write's cache for visibility to a prospective destination. -/
def byteState (y : Touch) (cache : Cache) (i : Nat) : CacheState :=
  let available := cache.filter fun b =>
    decide (b.span.memory = y.span.memory ∧ b.span.lo ≤ i ∧ i < b.span.hi)
  if available.any fun b => decide (stageCovers b.dstStageMask y.stage ∧ accessCovers b.dstAccessMask y.access)
  then .visible else if available.isEmpty then .dirty else .available

inductive Op where
  | use (touches : List Touch)
  | barrier (b : VkBufferMemoryBarrier2)
  deriving Repr

def Op.leases : Op → List Touch
  | .use xs => xs
  | .barrier _ => []

def checkAfter (x : Touch) (cache : Cache) : List Op → Bool
  | [] => true
  | .barrier b :: tail => checkAfter x (release x cache b) tail
  | .use ys :: tail =>
    ys.all (fun y => !x.conflicts y || cache.any (fun b => b.acquires x y)) &&
    checkAfter x cache tail

def checkSync2 : List Op → Bool
  | [] => true
  | .barrier b :: tail => b.valid && checkSync2 tail
  | .use xs :: tail => xs.all (fun x => checkAfter x [] tail) && checkSync2 tail

/-! ## Recording, submission and completion -/

inductive CmdBufState where
  | initial | recording | executable
  | pending (waitSemId : Nat) (signalVal : UInt64)
  | invalid
  deriving DecidableEq, Repr

structure CommandBuffer where
  state : CmdBufState := .initial
  oneTime : Bool := false
  pipeline : Option ShaderInterfaceContract := none
  bound : List Descriptor := []
  push : List PushWrite := []
  ops : List Op := []
  deriving Repr

inductive Command where
  | vkBeginCommandBuffer (oneTime : Bool := false)
  | vkCmdBindPipeline (shader : ShaderInterfaceContract)
  | vkCmdBindDescriptorSet (set : Nat) (ds : List Descriptor)
  | vkCmdPushConstants (p : PushWrite)
  | vkCmdPipelineBarrier2 (b : VkBufferMemoryBarrier2)
  | vkCmdDispatch (g : Grid)
  | vkCmdDispatchIndirect (args : View) (gridBound : Grid)
  | vkCmdCopyBuffer (src dst : View)
  | vkEndCommandBuffer
  deriving Repr

def dispatch (cb : CommandBuffer) (g : Grid) : Option CommandBuffer := do
  let shader ← cb.pipeline
  guard (checkDispatchContract shader cb.bound cb.push g)
  return { cb with ops := cb.ops ++ [.use (dispatchTouches shader cb.bound)] }

/-- Pipeline switches require a fresh descriptor snapshot and push initialization.
Indirect argument reads and copy reads are separate operations so even same-command
overlap with a destination write must pass synchronization. -/
def record (cb : CommandBuffer) : Command → Option CommandBuffer
  | .vkBeginCommandBuffer oneTime =>
    match cb.state with
    | .initial | .executable | .invalid => some { state := .recording, oneTime }
    | _ => none
  | cmd => do
    guard (cb.state = .recording)
    match cmd with
    | .vkCmdBindPipeline c => return { cb with pipeline := some c, bound := [], push := [] }
    | .vkCmdBindDescriptorSet set ds =>
      guard (ds.all fun d => decide (d.set = set))
      guard (ds.map Descriptor.binding).Nodup
      return { cb with bound := ds ++ cb.bound.filter (fun d => decide (d.set ≠ set)) }
    | .vkCmdPushConstants p =>
      let c ← cb.pipeline
      guard (p.valid c.pushConstantBytes)
      return { cb with push := p :: cb.push }
    | .vkCmdPipelineBarrier2 b =>
      guard b.valid
      return { cb with ops := cb.ops ++ [.barrier b] }
    | .vkCmdDispatch g => dispatch cb g
    | .vkCmdDispatchIndirect args g =>
      guard (args.valid .indirect && decide (args.range = 12 ∧ args.offset % 4 = 0))
      let readArgs : Touch := ⟨args.span, .drawIndirect, .indirectCommandRead⟩
      dispatch { cb with ops := cb.ops ++ [.use [readArgs]] } g
    | .vkCmdCopyBuffer src dst =>
      guard (src.valid .transferSrc && dst.valid .transferDst && decide (src.range = dst.range))
      guard (!src.span.overlaps dst.span)
      return { cb with ops := cb.ops ++ [.use [⟨src.span, .transfer, .transferRead⟩],
                                        .use [⟨dst.span, .transfer, .transferWrite⟩]] }
    | .vkEndCommandBuffer =>
      guard (checkSync2 cb.ops)
      return { cb with state := .executable }
    | .vkBeginCommandBuffer _ => none

structure TimelineSemaphore where
  id : Nat := 0
  counter : UInt64 := 0
  deriving Repr

def TimelineSemaphore.wait (sem : TimelineSemaphore) (value : UInt64) : Bool :=
  decide (value ≤ sem.counter)

structure QueueSubmission where
  id : Nat
  signalVal : UInt64
  leases : List Touch
  deriving Repr

structure Host where
  sem : TimelineSemaphore := {}
  buffers : Nat → CommandBuffer := fun _ => {}
  /-- Newest first. Retained after retirement for reasoning about old frames. -/
  history : List QueueSubmission := []
  uploads : List (Span × List UInt32) := []

def Host.put (s : Host) (id : Nat) (cb : CommandBuffer) : Host :=
  { s with buffers := fun k => if k = id then cb else s.buffers k }

def Host.idle (s : Host) (id : Nat) : Bool :=
  s.history.all fun q => s.sem.wait q.signalVal || decide (q.id ≠ id)

def Host.free (s : Host) (xs : List Touch) : Bool :=
  s.history.all fun q => s.sem.wait q.signalVal ||
    xs.all (fun x => q.leases.all (fun y => !x.conflicts y))

def Host.canSubmit (s : Host) (id : Nat) (waitVal signalVal : UInt64) : Bool :=
  let cb := s.buffers id
  decide (cb.state = .executable) && s.sem.wait waitVal &&
  decide (s.sem.counter < signalVal) && s.history.all (fun q => decide (q.signalVal < signalVal)) &&
  s.idle id && s.free (cb.ops.flatMap Op.leases) && checkSync2 cb.ops

def vkQueueSubmit2 (s : Host) (id : Nat) (waitVal signalVal : UInt64) : Option Host :=
  let cb := s.buffers id
  if s.canSubmit id waitVal signalVal then
    let q := QueueSubmission.mk id signalVal (cb.ops.flatMap Op.leases)
    let pending := { cb with state := CmdBufState.pending s.sem.id signalVal }
    some { s.put id pending with history := q :: s.history }
  else none

def CommandBuffer.complete (cb : CommandBuffer) (semId : Nat) (value : UInt64) : CommandBuffer :=
  match cb.state with
  | .pending sid v =>
    if sid = semId ∧ v ≤ value then
      { cb with state := if cb.oneTime then .invalid else .executable }
    else cb
  | _ => cb

/-- A completion notification for an actual signal on this queue. May retire a prefix
of several submissions at once. A host cannot manufacture an unscheduled signal. -/
def retire (s : Host) (v : UInt64) : Option Host :=
  if s.sem.counter < v ∧ s.history.any (fun q => decide (q.signalVal = v)) = true then
    some { s with
      sem := { s.sem with counter := v },
      buffers := fun k => (s.buffers k).complete s.sem.id v }
  else none

def hostWriteMappedBuffer (s : Host) (v : View) (data : List UInt32) : Option Host :=
  if v.valid .mappedCoherent && decide (v.range = data.length * 4) &&
      s.free [⟨v.span, .host, .hostWrite⟩] then
    some { s with uploads := (v.span, data) :: s.uploads }
  else none

def CmdBufState.isPending : CmdBufState → Bool
  | .pending _ _ => true
  | _ => false

def vkResetCommandBuffer (s : Host) (id : Nat) : Option Host :=
  let cb := s.buffers id
  if !cb.state.isPending && s.idle id &&
      s.free ((cb.ops.flatMap Op.leases).map (fun x => { x with access := .hostWrite })) then
    some (s.put id {})
  else none

inductive Action where
  | command (id : Nat) (cmd : Command)
  | vkQueueSubmit2 (id : Nat) (waitVal signalVal : UInt64)
  | retire (v : UInt64)
  | hostWriteMappedBuffer (v : View) (data : List UInt32)
  | vkResetCommandBuffer (id : Nat)
  deriving Repr

def step (s : Host) : Action → Option Host
  | .command id cmd =>
    if s.idle id && !(s.buffers id).state.isPending then
      (record (s.buffers id) cmd).map (s.put id)
    else none
  | .vkQueueSubmit2 id w v => vkQueueSubmit2 s id w v
  | .retire v => retire s v
  | .hostWriteMappedBuffer v data => hostWriteMappedBuffer s v data
  | .vkResetCommandBuffer id => vkResetCommandBuffer s id

def run (s : Host) : List Action → Option Host
  | [] => some s
  | a :: rest => (step s a).bind (fun next => run next rest)

/-! ## Sinter frame and executable counterexamples -/

namespace Sinter

def storage (binding : Nat) (mode : AccessMode) (fixed stride : Nat) : BindingRequirement :=
  ⟨0, binding, .storageBuffer, mode, fixed, stride, 0, 0, none⟩

/-- One group scans a two-word header and 128 counts into 128 offsets. -/
def sinter_tile_bin_scan : ShaderInterfaceContract :=
  { bindings := [storage 0 .read 520 0, storage 1 .write 0 512]
    pushConstantBytes := 0
    gridLimit := ⟨1, 1, 1⟩ }

def rasterOutput : BindingRequirement :=
  { storage 1 .write 0 256 with extent := some ⟨0, 4⟩ }

/-- Bound numCmds by both the tape capacity and the strict eight-word uint32
index limit. The framebuffer must hold numPixels and 64 RGBA pixels per group. -/
def fineRasterFor (maxCmds : Nat) : ShaderInterfaceContract :=
  { bindings := [storage 0 .read (maxCmds * 32) 0, rasterOutput]
    pushConstantBytes := 24
    gridLimit := ⟨65535, 1, 1⟩
    wordLimits := [⟨1, 1, 0xFFFFFFFF⟩, ⟨5, 0, min maxCmds (2^29 - 1)⟩] }

def sinter_tile_fine_raster := fineRasterFor 1

def slot (n : Nat) : View := ⟨⟨0, 0, 96, [.storage, .mappedCoherent]⟩, (n % 3) * 32, 32⟩
def counts : View := ⟨⟨1, 0, 520, [.storage, .mappedCoherent]⟩, 0, 520⟩
def offsets : View := ⟨⟨2, 0, 512, [.storage, .indirect, .transferSrc]⟩, 0, 512⟩
def pixels : View := ⟨⟨3, 0, 512, [.storage, .transferDst]⟩, 0, 512⟩
def drawCmd32 : List UInt32 := [1, 0, 2, 16, 6, 0xFF00AA44, 0, 0]
def constants : PushWrite := ⟨0, [96, 16, 2, 0xFF112233, 0xFF000000, 1]⟩
def pair (src dst : View) : List Descriptor :=
  [⟨0, 0, .storageBuffer, src⟩, ⟨0, 1, .storageBuffer, dst⟩]

def publishOffsets : VkBufferMemoryBarrier2 :=
  ⟨offsets.span, [.computeShader], [.shaderStorageWrite], [.computeShader], [.shaderStorageRead]⟩

def scan : List Command :=
  [.vkBeginCommandBuffer false, .vkCmdBindPipeline sinter_tile_bin_scan,
   .vkCmdBindDescriptorSet 0 (pair counts offsets), .vkCmdDispatch ⟨1,1,1⟩]

def raster (input : View) (push : List Command) (gx : Nat) : List Command :=
  [.vkCmdBindPipeline sinter_tile_fine_raster, .vkCmdBindDescriptorSet 0 (pair input pixels)] ++
  push ++ [.vkCmdDispatch ⟨gx,1,1⟩, .vkEndCommandBuffer]

def commands (cmds : List Command) : List Action := cmds.map (.command 0 ·)

def recordFrame : List Action :=
  commands (scan ++ [.vkCmdPipelineBarrier2 publishOffsets] ++
    raster (slot 0) [.vkCmdPushConstants constants] 2)

def submitFrame : List Action :=
  [.hostWriteMappedBuffer counts (0 :: 512 :: List.replicate 128 1),
   .hostWriteMappedBuffer (slot 0) drawCmd32] ++ recordFrame ++ [.vkQueueSubmit2 0 0 1]

def frame : List Action :=
  submitFrame ++ [.hostWriteMappedBuffer (slot 1) drawCmd32, .retire 1,
    .vkResetCommandBuffer 0, .hostWriteMappedBuffer (slot 3) drawCmd32]

/-- The fine raster shader reads the tape, independently of the scan. Use a second
consumer of the same ABI with its input bound to the offsets to test a real RAW edge. -/
def dependent (b : VkBufferMemoryBarrier2) : List Action :=
  commands (scan ++ [.vkCmdPipelineBarrier2 b] ++
    raster offsets [.vkCmdPushConstants constants] 2)

def indirect (stage : VkPipelineStageFlags2) : List Action :=
  let b := { publishOffsets with dstStageMask := [stage], dstAccessMask := [.indirectCommandRead] }
  commands (scan ++ [.vkCmdPipelineBarrier2 b, .vkCmdBindPipeline sinter_tile_fine_raster,
    .vkCmdBindDescriptorSet 0 (pair (slot 0) pixels), .vkCmdPushConstants constants,
    .vkCmdDispatchIndirect { offsets with range := 12 } ⟨2,1,1⟩, .vkEndCommandBuffer])

def accepted (actions : List Action) : Bool := (run {} actions).isSome

end Sinter
open Sinter

section Examples
set_option maxRecDepth 4096

theorem sampleSinterVulkan2PassFrame_ok :
    (run {} submitFrame).map (fun s => (s.buffers 0).state) = some (.pending 0 1) ∧
    (run {} frame).map (fun s => (s.sem.counter, (s.buffers 0).state, s.uploads.length)) =
      some (1, .initial, 4) ∧
    accepted (dependent publishOffsets) = true ∧ accepted (indirect .drawIndirect) = true := by
  decide

#trjitt_verify_axioms sampleSinterVulkan2PassFrame_ok

/-- #tooth An identical tape and framebuffer fail before submission. Even one
shared byte across different buffer windows conflicts with an atomic write. -/
theorem tooth_intra_dispatch_alias_refused :
    let tape : View := ⟨⟨3, 511, 32, [.storage]⟩, 0, 32⟩
    let check := fun mode =>
      checkDispatchContract
        { bindings := [storage 0 mode 32 0, storage 1 .read 512 0], pushConstantBytes := 0 }
        (pair tape pixels) [] ⟨1,1,1⟩
    checkDispatchContract sinter_tile_fine_raster (pair pixels pixels) [constants] ⟨2,1,1⟩ = false ∧
    accepted (commands ([.vkBeginCommandBuffer false] ++
      raster pixels [.vkCmdPushConstants constants] 2) ++ [.vkQueueSubmit2 0 0 1]) = false ∧
    check .atomicIAdd = false ∧ check .readWrite = false ∧ check .read = true := by decide

/-- #tooth Extra unsupported bits invalidate either scope even when the required
RAW bits are present. HOST must be named explicitly alongside ALL_COMMANDS. -/
theorem tooth_invalid_stage_access_refused :
    let src := { publishOffsets with srcAccessMask := [.shaderStorageWrite, .transferWrite] }
    let dst := { publishOffsets with dstAccessMask := [.shaderStorageRead, .indirectCommandRead] }
    let host : VkBufferMemoryBarrier2 :=
      ⟨offsets.span, [.allCommands], [.hostWrite], [.allCommands], [.hostRead]⟩
    let barrier := fun b => accepted (commands
      [.vkBeginCommandBuffer false, .vkCmdPipelineBarrier2 b, .vkEndCommandBuffer])
    accepted (dependent src) = false ∧ accepted (dependent dst) = false ∧
    barrier host = false ∧ checkSync2 [.barrier host] = false ∧
    barrier { host with srcStageMask := [.host], dstStageMask := [.host] } = true ∧
    accepted (dependent { src with
      srcStageMask := [.transfer, .computeShader]
      dstStageMask := [.allCommands]
      dstAccessMask := dst.dstAccessMask }) = true := by decide

/-- #tooth Neither an overflowing patch nor a short unaligned patch may hide
the aligned value of a push word from the standalone checker. -/
theorem tooth_misaligned_pushwrite_refused :
    let push : List PushWrite := [⟨1, [0,16,2,0,0,1]⟩, ⟨0, [96,0,0,0,0,9999]⟩]
    let check := fun ps =>
      checkDispatchContract sinter_tile_fine_raster (pair (slot 0) pixels) ps ⟨2,1,1⟩
    readWord push 5 = some 9999 ∧ check push = false ∧
    check [⟨1, [96]⟩, constants] = false := by decide

/-- #tooth Exercise the two independent limits at their exact boundaries.
The pixel count is measured against the selected view, even on a smaller launch. -/
theorem tooth_fine_raster_boundary_refused :
    let bytes := 2^29 * 32
    let tape : View := ⟨⟨0, 0, bytes, [.storage]⟩, 0, bytes⟩
    let check := fun n p => checkDispatchContract (fineRasterFor (2^29)) (pair tape pixels)
      [⟨0, [p,16,2,0,0,n]⟩] ⟨1,1,1⟩
    check (2^29 - 1) 128 = true ∧ check (2^29) 128 = false ∧
    check 1 129 = false ∧ check 1 0xFFFFFFFF = false := by decide

#trjitt_verify_axioms tooth_intra_dispatch_alias_refused
#trjitt_verify_axioms tooth_invalid_stage_access_refused
#trjitt_verify_axioms tooth_misaligned_pushwrite_refused
#trjitt_verify_axioms tooth_fine_raster_boundary_refused

/-- #tooth A release alone leaves byte zero available to memory but invisible to the read. -/
theorem availability_without_visibility_refused :
    let b := { publishOffsets with dstAccessMask := [] }
    let x : Touch := ⟨offsets.span, .computeShader, .shaderStorageWrite⟩
    let y : Touch := ⟨offsets.span, .computeShader, .shaderStorageRead⟩
    byteState y [] 0 = .dirty ∧ byteState y (release x [] b) 0 = .available ∧
    byteState y (release x [] publishOffsets) 0 = .visible ∧ accepted (dependent b) = false := by
  decide

/-- #tooth The twelve argument bytes are read at DRAW_INDIRECT. -/
theorem wrong_dst_stage_indirect_dispatch_refused :
    accepted (indirect .computeShader) = false := by decide

/-- #tooth The third group requires bytes beyond the 512-byte descriptor. -/
theorem undersized_descriptor_for_dispatch_gx_refused :
    accepted (commands ([.vkBeginCommandBuffer false] ++
      raster (slot 0) [.vkCmdPushConstants constants] 3)) = false := by decide

/-- #tooth Slot 3 aliases slot 0 in a three-entry ring. -/
theorem cpu_write_in_flight_timeline_buffer_refused :
    accepted (submitFrame ++ [.hostWriteMappedBuffer (slot 3) drawCmd32]) = false := by decide

/-- #tooth Reset cannot discard a pending recording. -/
theorem reset_pending_cmdbuf_before_timeline_refused :
    accepted (submitFrame ++ [.vkResetCommandBuffer 0]) = false := by decide

/-- #tooth Resubmission is legal after completion only with a fresh signal value. -/
theorem non_monotonic_timeline_signal_refused :
    accepted (submitFrame ++ [.retire 1, .vkQueueSubmit2 0 1 1]) = false ∧
    accepted (submitFrame ++ [.retire 1, .vkQueueSubmit2 0 1 2]) = true := by decide

/-- #tooth Five of six words leave numCmds uninitialized. -/
theorem missing_push_constants_refused :
    accepted (commands ([.vkBeginCommandBuffer false] ++ raster (slot 0) [] 2)) = false ∧
    accepted (commands ([.vkBeginCommandBuffer false] ++
      raster (slot 0) [.vkCmdPushConstants ⟨0, constants.words.take 5⟩] 2)) = false := by decide

#trjitt_verify_axioms availability_without_visibility_refused
#trjitt_verify_axioms wrong_dst_stage_indirect_dispatch_refused
#trjitt_verify_axioms undersized_descriptor_for_dispatch_gx_refused
#trjitt_verify_axioms cpu_write_in_flight_timeline_buffer_refused
#trjitt_verify_axioms reset_pending_cmdbuf_before_timeline_refused
#trjitt_verify_axioms non_monotonic_timeline_signal_refused
#trjitt_verify_axioms missing_push_constants_refused

/-- Overwriting the last push word can turn a previously safe tape into an overrun. -/
theorem stale_command_limit_refused :
    accepted (commands ([.vkBeginCommandBuffer false] ++ raster (slot 0)
      [.vkCmdPushConstants constants, .vkCmdPushConstants ⟨20, [2]⟩] 2)) = false ∧
    accepted (commands ([.vkBeginCommandBuffer false] ++ raster (slot 0)
      [.vkCmdPushConstants constants, .vkCmdPushConstants ⟨20, [2]⟩,
       .vkCmdPushConstants ⟨20, [1]⟩] 2)) = true := by decide

#trjitt_verify_axioms stale_command_limit_refused

/-- Copying into a just-read range needs execution order only. A second write
to the same range requires both access scopes over every overlapping byte. -/
theorem transfer_ordering_examples :
    let src : View := { offsets with
      buffer := { offsets.buffer with usageFlags := [.transferSrc, .transferDst] } }
    let dst := pixels
    let third : View := ⟨⟨4, 0, 512, [.transferSrc, .transferDst]⟩, 0, 512⟩
    let copy := fun (b : VkBufferMemoryBarrier2) (toView : View) =>
      accepted (commands [.vkBeginCommandBuffer false, .vkCmdCopyBuffer src dst,
        .vkCmdPipelineBarrier2 b, .vkCmdCopyBuffer third toView, .vkEndCommandBuffer])
    let exec : VkBufferMemoryBarrier2 := ⟨src.span, [.transfer], [], [.transfer], []⟩
    let waw : VkBufferMemoryBarrier2 :=
      ⟨dst.span, [.transfer], [.transferWrite], [.transfer], [.transferWrite]⟩
    copy exec src = true ∧ copy { exec with srcStageMask := [.computeShader] } src = false ∧
    copy waw dst = true ∧ copy { waw with srcAccessMask := [] } dst = false ∧
    copy { waw with span := { dst.span with size := 511 } } dst = false ∧
    copy { waw with dstAccessMask := [] } dst = false := by decide

#trjitt_verify_axioms transfer_ordering_examples

end Examples

/-! ## Spatial soundness and the link to the synchronization footprint -/

def View.inBounds (v : View) (byte : Nat) : Prop :=
  let address := v.span.lo + byte
  v.span.contains address ∧ v.buffer.allocOff ≤ address ∧
    address < v.buffer.allocOff + v.buffer.allocSize ∧ address < 2^64

/-- A local invocation may touch any byte below the declared envelope through its
own group. This allows shared fixed tables, strided payloads, and reads of preceding
groups' data. The conclusion covers push layout, the selected descriptor, the device
allocation, the lease and pairwise separation of conflicting binding ranges. -/
theorem checkDispatchContract_spatial_bounds_sound
    {c : ShaderInterfaceContract} {ds : List Descriptor} {push : List PushWrite} {g : Grid}
    (ok : checkDispatchContract c ds push g = true) :
    g.gx ≤ 65535 ∧
    (∀ p ∈ push, p.offset % 4 = 0 ∧ 0 < p.words.length ∧
      p.offset + p.words.length * 4 ≤ c.pushConstantBytes) ∧
    (∀ l ∈ c.wordLimits, ∃ w, readWord push l.index = some w ∧
      l.lower ≤ w.toNat ∧ w.toNat ≤ l.upper) ∧
    (∀ i, i < c.pushConstantBytes → ∃ p ∈ push, p.offset ≤ i ∧ i < p.offset + p.words.length * 4) ∧
    (c.bindings.map BindingRequirement.key).Nodup ∧
    (∀ r ∈ c.bindings, ∀ s ∈ c.bindings, r.key ≠ s.key →
      (r.accessMode ≠ .read ∨ s.accessMode ≠ .read) →
      ∀ a b, r.lookup ds = some a → s.lookup ds = some b →
        a.view.span.overlaps b.view.span = false) ∧
    ∀ r ∈ c.bindings, ∃ d ∈ ds,
      r.lookup ds = some d ∧ d.set = r.set ∧ d.binding = r.binding ∧
      d.descriptorType = r.descriptorType ∧ r.usage ∈ d.view.buffer.usageFlags ∧
      r.footprint g ≤ d.view.range ∧
      (∀ e, r.extent = some e → ∃ w, readWord push e.index = some w ∧
        e.elementBytes * w.toNat ≤ d.view.range) ∧
      (∀ a ∈ r.accesses, Touch.mk d.view.span .computeShader a ∈ dispatchTouches c ds) ∧
      ∀ wx wy wz, wx < g.gx → wy < g.gy → wz < g.gz →
      ∀ byte, byte < r.footprint ⟨wx+1, wy+1, wz+1⟩ →
        d.view.inBounds byte := by
  simp only [checkDispatchContract, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨grid, writes⟩, limits⟩, covers⟩, distinct⟩, bindings⟩, pairs⟩ := ok
  refine ⟨grid.1, fun p hp => of_decide_eq_true (writes p hp), ?_, ?_, distinct, ?_, ?_⟩
  · intro l hl
    have valid := limits l hl
    unfold WordLimit.check at valid
    split at valid
    · contradiction
    · rename_i w hw
      exact ⟨w, hw, of_decide_eq_true valid⟩
  · intro i hi
    simpa only [List.any_eq_true, PushWrite.covers, decide_eq_true_eq] using
      covers i (List.mem_range.mpr hi)
  · intro r hr s hs ne wr a b ha hb
    simpa only [BindingRequirement.compatible, ite_eq_left (And.intro ne wr), ha, hb,
      Bool.not_eq_true'] using pairs r hr s hs
  intro r hr
  have checked := bindings r hr
  unfold BindingRequirement.check at checked
  cases h : r.lookup ds with
  | none => simp [h] at checked
  | some d =>
    simp only [h, View.valid, Bool.and_eq_true, decide_eq_true_eq] at checked
    obtain ⟨⟨valid, typeEq, _, rangeOk⟩, extentOk⟩ := checked
    have hk := List.find?_some (p := fun d : Descriptor => decide (d.set = r.set ∧ d.binding = r.binding)) h
    have key := of_decide_eq_true hk
    refine ⟨d, List.mem_of_find?_eq_some h, rfl, key.1, key.2, typeEq, valid.1, rangeOk, ?_, ?_, ?_⟩
    · intro e he
      rw [he] at extentOk
      change e.fits push d.view.range = true at extentOk
      unfold PushExtent.fits at extentOk
      split at extentOk
      · contradiction
      · rename_i w hw
        exact ⟨w, hw, of_decide_eq_true extentOk⟩
    · intro a ha
      refine List.mem_flatMap.mpr ⟨r, hr, ?_⟩
      rw [h]
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
    intro wx wy wz hx hy hz byte hbyte
    have hbound : r.footprint ⟨wx+1, wy+1, wz+1⟩ ≤ r.footprint g :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.le_refl _)
        (Nat.mul_le_mul_right _ hx)) (Nat.mul_le_mul_right _ hy)) (Nat.mul_le_mul_right _ hz)
    have hrange := Nat.lt_of_lt_of_le hbyte (Nat.le_trans hbound rangeOk)
    have hoff := valid.2.2.1
    have hmem := valid.2.2.2
    simp only [View.inBounds, Span.contains, Span.hi, View.span]
    omega

#trjitt_verify_axioms checkDispatchContract_spatial_bounds_sound

/-- Instantiate the envelope with the word arithmetic in sinter_tile_fine_raster.
The tape and framebuffer are disjoint. The strict command index, declared pixel
count and launch bounds hold even for a grid with no active workgroups. -/
theorem fineRaster_addresses {maxCmds : Nat} {ds : List Descriptor}
    {push : List PushWrite} {g : Grid}
    (ok : checkDispatchContract (fineRasterFor maxCmds) ds push g = true) :
    ∃ width numCmds numPixels tape output,
      readWord push 1 = some width ∧ 0 < width.toNat ∧ readWord push 5 = some numCmds ∧
      readWord push 0 = some numPixels ∧
      (storage 0 .read (maxCmds * 32) 0).lookup ds = some tape ∧
      rasterOutput.lookup ds = some output ∧
      tape.view.span.overlaps output.view.span = false ∧
      8 * numCmds.toNat < 2^32 ∧ 32 * numCmds.toNat ≤ tape.view.range ∧
      4 * numPixels.toNat ≤ output.view.range ∧ g.gx * 64 ≤ 2^32 ∧
      ∀ wx wy wz, wx < g.gx → wy < g.gy → wz < g.gz →
        (∀ cmd, cmd < numCmds.toNat → ∀ word, word < 8 →
          cmd * 8 + word < 2^32 ∧
          ∀ b, b < 4 → tape.view.inBounds ((cmd * 8 + word) * 4 + b)) ∧
        (∀ localId, localId < 64 → ∀ b, b < 4 →
          output.view.inBounds ((wx * 64 + localId) * 4 + b)) := by
  obtain ⟨gx, _, limits, _, _, apart, bindings⟩ := checkDispatchContract_spatial_bounds_sound ok
  obtain ⟨width, hw, pos, _⟩ := limits _ (.head _)
  obtain ⟨n, hn, _, bound⟩ := limits _ (.tail _ (.head _))
  obtain ⟨src, _, hs, _, _, _, _, size, _, _, reads⟩ := bindings _ (.head _)
  obtain ⟨dst, _, hd, _, _, _, _, _, extent, _, stores⟩ := bindings _ (.tail _ (.head _))
  obtain ⟨pixels, hp, fits⟩ := extent ⟨0, 4⟩ rfl
  have separate := apart _ (.head _) _ (.tail _ (.head _))
    (by simp [BindingRequirement.key, storage, rasterOutput]) (.inr (by decide)) src dst hs hd
  change n.toNat ≤ min maxCmds (2^29 - 1) at bound
  simp only [BindingRequirement.footprint, storage, Nat.mul_zero, Nat.add_zero] at size
  refine ⟨width, n, pixels, src, dst, hw, pos, hn, hp, hs, hd, separate,
    by omega, by omega, fits, by omega, ?_⟩
  intro wx wy wz hx hy hz
  constructor
  · intro cmd hc word hwrd
    refine ⟨by omega, ?_⟩
    intro b hb
    apply reads wx wy wz hx hy hz
    simp only [BindingRequirement.footprint, storage, Nat.mul_zero]
    omega
  · intro localId hlocal b hb
    apply stores wx wy wz hx hy hz
    simp only [BindingRequirement.footprint, rasterOutput, storage, Nat.mul_zero]
    omega

#trjitt_verify_axioms fineRaster_addresses

/-- Neither direct nor indirect recording can omit an ABI check, omit the
argument fetch, or lease a different set of descriptors from the one checked. -/
theorem record_dispatch_checked {cb out : CommandBuffer} (g : Grid) (args : Option View)
    (ok : record cb (match args with
      | none => .vkCmdDispatch g
      | some v => .vkCmdDispatchIndirect v g) = some out) :
    cb.state = .recording ∧
    (∀ v, args = some v → v.valid .indirect = true ∧ v.range = 12 ∧ v.offset % 4 = 0) ∧
    ∃ c, cb.pipeline = some c ∧ checkDispatchContract c cb.bound cb.push g = true ∧
      out.ops = cb.ops ++ (match args with
        | none => []
        | some v => [.use [⟨v.span, .drawIndirect, .indirectCommandRead⟩]]) ++
        [.use (dispatchTouches c cb.bound)] := by
  cases args <;> cases h : cb.pipeline <;>
    simp [record, dispatch, guard, h] at ok ⊢
  all_goals
    repeat' (split at ok <;> try contradiction)
    cases ok
    repeat' first | assumption | rfl | constructor

#trjitt_verify_axioms record_dispatch_checked

/-! ## Trace soundness -/

def cacheThrough (x : Touch) (cache : Cache) : List Op → Cache
  | [] => cache
  | .barrier b :: rest => cacheThrough x (release x cache b) rest
  | .use _ :: rest => cacheThrough x cache rest

private theorem conflicts_of_byte (x y : Touch) (mem : x.span.memory = y.span.memory)
    (i : Nat) (ix : x.span.contains i) (iy : y.span.contains i)
    (wr : x.access.writes = true ∨ y.access.writes = true) : x.conflicts y = true := by
  simp only [Touch.conflicts, Bool.and_eq_true, Bool.or_eq_true, Span.overlaps, decide_eq_true_eq]
  refine ⟨wr, mem, ?_⟩
  unfold Span.contains Span.hi at ix iy
  unfold Span.hi
  omega

#trjitt_verify_axioms conflicts_of_byte

private theorem cache_origin (x : Touch) (b : VkBufferMemoryBarrier2) (mid : List Op)
    (cache : Cache) (h : b ∈ cacheThrough x cache mid) :
    b ∈ cache ∨ (.barrier b ∈ mid ∧ b.releases x = true) := by
  induction mid generalizing cache with
  | nil => exact .inl h
  | cons op rest ih =>
    cases op with
    | use xs =>
      rcases ih cache h with old | ⟨mem, rel⟩
      · exact .inl old
      · exact .inr ⟨.tail _ mem, rel⟩
    | barrier a =>
      rcases ih (release x cache a) h with old | ⟨mem, rel⟩
      · unfold release at old
        split at old
        · rename_i ha
          rcases List.mem_cons.mp old with rfl | old
          · exact .inr ⟨.head _, ha⟩
          · exact .inl old
        · exact .inl old
      · exact .inr ⟨.tail _ mem, rel⟩

#trjitt_verify_axioms cache_origin

private theorem after_acquire (x y : Touch) (mid tail : List Op) (ys : List Touch)
    (hy : y ∈ ys) (conf : x.conflicts y = true) (cache : Cache)
    (ok : checkAfter x cache (mid ++ .use ys :: tail) = true) :
    ∃ b ∈ cacheThrough x cache mid, b.acquires x y = true := by
  induction mid generalizing cache with
  | nil =>
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 y hy
    simpa [conf, cacheThrough] using h
  | cons op rest ih =>
    cases op with
    | barrier a => exact ih (release x cache a) ok
    | use xs => exact ih cache (Bool.and_eq_true_iff.mp ok).2

#trjitt_verify_axioms after_acquire

private theorem sync_suffix (pre rest : List Op) (h : checkSync2 (pre ++ rest) = true) :
    checkSync2 rest = true := by
  induction pre with
  | nil => exact h
  | cons op _ ih =>
    cases op with
    | barrier _ => exact ih (Bool.and_eq_true_iff.mp h).2
    | use _ => exact ih (Bool.and_eq_true_iff.mp h).2

#trjitt_verify_axioms sync_suffix

/-- For every pair of distinct operations and every shared physical byte, any write
forces an intervening execution dependency. RAW and WAW additionally require both
access masks and actual visibility at that byte. -/
def HazardFree (ops : List Op) : Prop :=
  ∀ pre mid tail xs ys, ops = pre ++ .use xs :: (mid ++ .use ys :: tail) →
  ∀ x ∈ xs, ∀ y ∈ ys, x.span.memory = y.span.memory →
  ∀ i, x.span.contains i → y.span.contains i →
  (x.access.writes = true ∨ y.access.writes = true) →
    ∃ b, .barrier b ∈ mid ∧ b.span.memory = x.span.memory ∧ b.span.contains i ∧
      stageCovers b.srcStageMask x.stage ∧ stageCovers b.dstStageMask y.stage ∧
      (x.access.writes = true → accessCovers b.srcAccessMask x.access ∧ accessCovers b.dstAccessMask y.access ∧
        byteState y (cacheThrough x [] mid) i = .visible)

theorem checkSync2_sound {ops : List Op} (ok : checkSync2 ops = true) : HazardFree ops := by
  intro pre mid tail xs ys eq x hx y hy mem i ix iy wr
  subst ops
  have checks := sync_suffix _ _ ok
  have after := List.all_eq_true.mp (Bool.and_eq_true_iff.mp checks).1 x hx
  have conflict := conflicts_of_byte x y mem i ix iy wr
  obtain ⟨b, hb, acq⟩ := after_acquire x y mid tail ys hy conflict [] after
  obtain ⟨between, rel⟩ := (cache_origin x b mid [] hb).resolve_left (List.not_mem_nil)
  simp only [VkBufferMemoryBarrier2.releases, decide_eq_true_eq] at rel
  simp only [VkBufferMemoryBarrier2.acquires, decide_eq_true_eq] at acq
  have inside : b.span.contains i := by
    unfold Span.contains at *
    omega
  refine ⟨b, between, rel.2.1, inside, rel.1, acq.1, ?_⟩
  intro write
  refine ⟨rel.2.2 write, acq.2.1 write, ?_⟩
  unfold byteState
  apply ite_eq_left
  exact List.any_eq_true.mpr ⟨b, List.mem_filter.mpr ⟨hb, decide_eq_true ⟨rel.2.1.trans mem, inside⟩⟩,
    decide_eq_true ⟨acq.1, acq.2.1 write⟩⟩

#trjitt_verify_axioms checkSync2_sound

theorem vkPipeline_sync2_hazard_free_sound {s t : Host} {id : Nat} {w v : UInt64}
    (ok : vkQueueSubmit2 s id w v = some t) :
    HazardFree (s.buffers id).ops ∧
    (t.buffers id).state = .pending s.sem.id v ∧
    QueueSubmission.mk id v ((s.buffers id).ops.flatMap Op.leases) ∈ t.history := by
  unfold vkQueueSubmit2 at ok
  dsimp only at ok
  split at ok
  · rename_i valid
    cases ok
    unfold Host.canSubmit at valid
    exact ⟨checkSync2_sound (Bool.and_eq_true_iff.mp valid).2, by simp [Host.put], .head _⟩
  · contradiction

#trjitt_verify_axioms vkPipeline_sync2_hazard_free_sound

/-! ## Timeline ownership -/

/-- Two simultaneous copies read one source. Their destinations are adjacent
suballocations. Retiring only the first makes just those first bytes reusable. -/
def Sinter.twoCopies : List Action :=
  let copy := fun (i : Nat) => ([.vkBeginCommandBuffer true,
    .vkCmdCopyBuffer { offsets with range := 256 } { pixels with offset := i*256, range := 256 },
    .vkEndCommandBuffer] : List Command).map (Action.command i ·)
  copy 0 ++ [.vkQueueSubmit2 0 0 1] ++ copy 1 ++ [.vkQueueSubmit2 1 0 2, .retire 1]

theorem twoCopies_partial_retirement :
    (run {} twoCopies).map (fun s => ((s.buffers 0).state, (s.buffers 1).state)) =
      some (.invalid, .pending 0 2) ∧
    accepted (twoCopies ++ [.vkResetCommandBuffer 1]) = false ∧
    accepted (twoCopies ++ [.retire 2, .vkResetCommandBuffer 1]) = true := by decide

#trjitt_verify_axioms twoCopies_partial_retirement

def Host.protects (s : Host) (q : QueueSubmission) : Prop :=
  (s.buffers q.id).state = .pending s.sem.id q.signalVal ∧
  (s.buffers q.id).ops.flatMap Op.leases = q.leases ∧ HazardFree (s.buffers q.id).ops

def Host.Protected (s : Host) : Prop :=
  ∀ q ∈ s.history, s.sem.counter < q.signalVal → s.protects q

/-- Physical disjointness from every unretired lease, including shared readers. -/
def Host.Unleased (s : Host) (span : Span) : Prop :=
  ∀ q ∈ s.history, ∀ y ∈ q.leases, span.memory = y.span.memory →
    ∀ i, span.contains i → y.span.contains i → q.signalVal ≤ s.sem.counter

def Host.Retired (s : Host) (id : Nat) : Prop :=
  ∀ q ∈ s.history, q.id = id → q.signalVal ≤ s.sem.counter

/-- A pending command buffer, including every recorded operation and binding,
remains identical until its own signal is reached. History cannot lose a lease. -/
structure Retains (s t : Host) : Prop where
  sameSemaphore : t.sem.id = s.sem.id
  monotone : s.sem.counter ≤ t.sem.counter
  keep : ∀ q ∈ s.history, q ∈ t.history ∧
    (t.sem.counter < q.signalVal → t.buffers q.id = s.buffers q.id)

def Action.Safe (a : Action) (s t : Host) : Prop :=
  match a with
  | .hostWriteMappedBuffer v _ => s.Unleased v.span
  | .command id _ => s.Retired id
  | .vkResetCommandBuffer id => s.Retired id ∧
      ∀ x ∈ (s.buffers id).ops.flatMap Op.leases, s.Unleased x.span
  | .retire v => s.sem.counter < v ∧ t.sem.counter = v ∧ ∃ q ∈ s.history, q.signalVal = v
  | .vkQueueSubmit2 id w v =>
    s.Retired id ∧ w ≤ s.sem.counter ∧ s.sem.counter < v ∧
    QueueSubmission.mk id v ((s.buffers id).ops.flatMap Op.leases) ∈ t.history ∧
    ∀ q ∈ s.history, q.signalVal < v ∧
      ∀ x ∈ (s.buffers id).ops.flatMap Op.leases, ∀ y ∈ q.leases,
        x.span.memory = y.span.memory → ∀ i, x.span.contains i → y.span.contains i →
        (x.access.writes = true ∨ y.access.writes = true) → q.signalVal ≤ s.sem.counter

private theorem idle_sound {s : Host} {id : Nat} (h : s.idle id = true) : s.Retired id := by
  intro q mem eq
  have ok := List.all_eq_true.mp h q mem
  simpa [TimelineSemaphore.wait, eq] using ok

#trjitt_verify_axioms idle_sound

private theorem free_sound {s : Host} {xs : List Touch} (h : s.free xs = true)
    (q : QueueSubmission) (hq : q ∈ s.history) (x : Touch) (hx : x ∈ xs)
    (y : Touch) (hy : y ∈ q.leases) (mem : x.span.memory = y.span.memory)
    (i : Nat) (ix : x.span.contains i) (iy : y.span.contains i)
    (wr : x.access.writes = true ∨ y.access.writes = true) : q.signalVal ≤ s.sem.counter := by
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp h q hq) with retired | free
  · exact of_decide_eq_true retired
  have clear := List.all_eq_true.mp (List.all_eq_true.mp free x hx) y hy
  simp [conflicts_of_byte x y mem i ix iy wr] at clear

#trjitt_verify_axioms free_sound

private theorem Retains.carry {s t : Host} (keep : Retains s t) (hs : s.Protected)
    (q : QueueSubmission) (mem : q ∈ s.history) (live : t.sem.counter < q.signalVal) :
    t.protects q := by
  unfold Host.protects
  rw [(keep.keep q mem).2 live, keep.sameSemaphore]
  exact hs q mem (UInt64.lt_of_le_of_lt keep.monotone live)

#trjitt_verify_axioms Retains.carry

private theorem put_retains {s : Host} {id : Nat} (idle : s.Retired id) (cb : CommandBuffer) :
    Retains s (s.put id cb) := by
  refine ⟨rfl, UInt64.le_refl _, fun q hq => ⟨hq, ?_⟩⟩
  intro live
  have ne : q.id ≠ id := by
    intro eq
    exact (UInt64.not_lt.mpr (idle q hq eq)) live
  simp [Host.put, ne]

#trjitt_verify_axioms put_retains

private theorem submit_safe {s t : Host} {id : Nat} {w v : UInt64}
    (hs : s.Protected) (ok : vkQueueSubmit2 s id w v = some t) :
    Retains s t ∧ (Action.vkQueueSubmit2 id w v).Safe s t ∧ t.Protected := by
  have sound := vkPipeline_sync2_hazard_free_sound ok
  unfold vkQueueSubmit2 at ok
  dsimp only at ok
  split at ok
  · rename_i valid
    cases ok
    simp only [Host.canSubmit, Bool.and_eq_true, TimelineSemaphore.wait,
      decide_eq_true_eq] at valid
    obtain ⟨⟨⟨⟨⟨⟨_, wait⟩, lt⟩, fresh⟩, idle⟩, free⟩, _⟩ := valid
    have noId := idle_sound idle
    have keep := put_retains noId { s.buffers id with state := .pending s.sem.id v }
    refine ⟨⟨rfl, keep.monotone, fun q hq => ⟨.tail _ hq, (keep.keep q hq).2⟩⟩,
      ⟨noId, wait, lt, sound.2.2, fun q hq =>
        ⟨of_decide_eq_true (List.all_eq_true.mp fresh q hq), free_sound free q hq⟩⟩, ?_⟩
    intro q hq live
    rcases List.mem_cons.mp hq with rfl | mem
    · exact ⟨sound.2.1, by simp [Host.put], by simpa [Host.put] using sound.1⟩
    · exact keep.carry hs q mem live
  · contradiction

#trjitt_verify_axioms submit_safe

private theorem step_safe {s t : Host} {a : Action} (hs : s.Protected) (ok : step s a = some t) :
    Retains s t ∧ a.Safe s t ∧ t.Protected := by
  cases a with
  | vkQueueSubmit2 id w v => exact submit_safe hs ok
  | command id cmd =>
    simp only [step] at ok
    split at ok
    · rename_i guardOk
      obtain ⟨cb, _, rfl⟩ := Option.map_eq_some_iff.mp ok
      have idle := idle_sound (Bool.and_eq_true_iff.mp guardOk).1
      have keep := put_retains idle cb
      exact ⟨keep, idle, keep.carry hs⟩
    · contradiction
  | vkResetCommandBuffer id =>
    simp only [step, vkResetCommandBuffer] at ok
    split at ok
    · rename_i valid
      cases ok
      simp only [Bool.and_eq_true] at valid
      have idle := idle_sound valid.1.2
      have keep := put_retains idle {}
      refine ⟨keep, ⟨idle, ?_⟩, keep.carry hs⟩
      intro x hx q hq y hy mem i ix iy
      exact free_sound valid.2 q hq { x with access := .hostWrite }
        (List.mem_map.mpr ⟨x, hx, rfl⟩) y hy mem i ix iy (.inl rfl)
    · contradiction
  | hostWriteMappedBuffer v data =>
    simp only [step, hostWriteMappedBuffer] at ok
    split at ok
    · rename_i valid
      cases ok
      refine ⟨⟨rfl, UInt64.le_refl _, fun _ h => ⟨h, fun _ => rfl⟩⟩, ?_, hs⟩
      intro q hq y hy mem i ix iy
      exact free_sound (Bool.and_eq_true_iff.mp valid).2 q hq _ (.head _)
        y hy mem i ix iy (.inl rfl)
    · contradiction
  | retire v =>
    simp only [step, retire] at ok
    split at ok
    · rename_i valid
      cases ok
      have keep : Retains s { s with
          sem := { s.sem with counter := v }
          buffers := fun k => (s.buffers k).complete s.sem.id v } := by
        refine ⟨rfl, UInt64.le_of_lt valid.1, fun q mem => ⟨mem, ?_⟩⟩
        intro live
        change v < q.signalVal at live
        have p := (hs q mem (UInt64.lt_trans valid.1 live)).1
        simp [CommandBuffer.complete, p, UInt64.not_le.mpr live]
      refine ⟨keep, ⟨valid.1, rfl, ?_⟩, keep.carry hs⟩
      simpa only [List.any_eq_true, decide_eq_true_eq] using valid.2
    · contradiction

#trjitt_verify_axioms step_safe

/-- Induction over accepted actions. Each intermediate host state and the final
state carry the lease invariant. Every step additionally preserves pending contents
and checks physical bytes against all previously submitted work. -/
inductive SafeFrames : Host → List Action → Host → Prop where
  | nil {s : Host} (safe : s.Protected) : SafeFrames s [] s
  | cons {s t u : Host} {a : Action} {rest : List Action}
      (safe : s.Protected) (executed : step s a = some t) (keep : Retains s t)
      (allowed : a.Safe s t) (later : SafeFrames t rest u) : SafeFrames s (a :: rest) u

theorem timeline_cpu_gpu_frame_aliasing_free {actions : List Action} {final : Host}
    (ok : run {} actions = some final) : SafeFrames {} actions final := by
  suffices ∀ s : Host, s.Protected → run s actions = some final → SafeFrames s actions final from
    this {} (by simp [Host.Protected]) ok
  clear ok
  induction actions with
  | nil =>
    intro s safe eq
    cases eq
    exact .nil safe
  | cons a rest ih =>
    intro s safe eq
    obtain ⟨t, done, next⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨keep, allowed, post⟩ := step_safe safe done
    exact .cons safe done keep allowed (ih t post next)

#trjitt_verify_axioms timeline_cpu_gpu_frame_aliasing_free

theorem SafeFrames.retains {s t : Host} {actions : List Action} (frames : SafeFrames s actions t) :
    Retains s t := by
  induction frames with
  | nil => exact ⟨rfl, UInt64.le_refl _, fun _ h => ⟨h, fun _ => rfl⟩⟩
  | cons _ _ k _ _ ih =>
    refine ⟨ih.sameSemaphore.trans k.sameSemaphore, UInt64.le_trans k.monotone ih.monotone, ?_⟩
    intro q hq
    obtain ⟨mid, eq⟩ := k.keep q hq
    obtain ⟨last, stable⟩ := ih.keep q mid
    exact ⟨last, fun live => (stable live).trans (eq (UInt64.lt_of_le_of_lt ih.monotone live))⟩

#trjitt_verify_axioms SafeFrames.retains

/-- Eliminate the trace invariant over an arbitrary number of intervening calls.
An outstanding submission keeps the exact same command buffer and its byte leases,
even when other command buffers complete. -/
theorem SafeFrames.unretired {s t : Host} {actions : List Action} (frames : SafeFrames s actions t)
    (q : QueueSubmission) (mem : q ∈ s.history) (live : t.sem.counter < q.signalVal) :
    q ∈ t.history ∧ t.buffers q.id = s.buffers q.id ∧ t.protects q ∧
    ∀ v data u, hostWriteMappedBuffer t v data = some u →
      ∀ y ∈ q.leases, v.span.memory = y.span.memory →
        ∀ i, v.span.contains i → ¬y.span.contains i := by
  have safe : t.Protected := by
    clear mem live
    induction frames with
    | nil h => exact h
    | cons _ _ _ _ _ ih => exact ih
  obtain ⟨last, stable⟩ := frames.retains.keep q mem
  refine ⟨last, stable live, safe q last live, ?_⟩
  intro v data u ok y hy same i ix iy
  have allowed := (step_safe (a := .hostWriteMappedBuffer v data) safe ok).2.1
  exact (UInt64.not_le.mpr live) (allowed q last y hy same i ix iy)

#trjitt_verify_axioms SafeFrames.unretired

/-! ## OpAtomicIAdd worklists

One 32-bit counter address in a common atomic scope. Each invocation performs one
fetch-add. The observation is a function of invocation identity, independent of the
order in which invocations appear in the modification order. The counter increments
by the full request even when the writable slice is truncated or empty.
-/

namespace Worklist

variable {n : Nat}

def total (count : Fin n → UInt32) (order : List (Fin n)) : Nat :=
  (order.map (fun i => (count i).toNat)).sum

/-- Check the mathematical sum once, before choosing any serialization. -/
def checkCounter (initCounter : UInt32) (count : Fin n → UInt32) : Bool :=
  decide (initCounter.toNat + total count (List.finRange n) < 2^32)

/-- Each read takes its value from the immediately preceding modification of this
address, or the initial write at the front of the chain. Addition wraps on the device. -/
def RmwChain (count old : Fin n → UInt32) : UInt32 → List (Fin n) → UInt32 → Prop
  | start, [], final => final = start
  | start, i :: rest, final => old i = start ∧ RmwChain count old (start + count i) rest final

def execute (count : Fin n → UInt32) : UInt32 → List (Fin n) → (Fin n → UInt32) × UInt32
  | start, [] => (fun _ => start, start)
  | start, i :: rest =>
    let tail := execute count (start + count i) rest
    (fun j => if j = i then start else tail.1 j, tail.2)

def stop (count old : Fin n → UInt32) (i : Fin n) := (old i).toNat + (count i).toNat

def writes (cap : Nat) (count old : Fin n → UInt32) (i : Fin n) (slot : Nat) : Prop :=
  (old i).toNat ≤ slot ∧ slot < min cap (stop count old i)

def requests : Fin 4 → UInt32 := fun i => [3, 0, 5, 1][i.val]?.getD 0

/-- A zero request, a partially clipped request, then an entirely clipped request. -/
theorem sampleAllocation :
    let co : List (Fin 4) := [0, 1, 2, 3]
    let r := execute requests 2 co
    checkCounter 2 requests = true ∧ co.Perm (List.finRange 4) ∧
    RmwChain requests r.1 2 co r.2 ∧ co.map r.1 = [2, 5, 5, 10] ∧
    r.2 = 11 ∧ min 7 (stop requests r.1 2) = 7 := by
  exact ⟨by decide, List.Perm.refl _, ⟨rfl, rfl, rfl, rfl, rfl⟩, by decide, rfl, rfl⟩

/-- #tooth A cap by itself cannot stop a wrapped counter from issuing slot 0 twice. -/
theorem wrapped_counter_refused :
    let count : Fin 3 → UInt32 := fun i => if i = 1 then 0xFFFFFFFF else 1
    let r := execute count 0 [0,1,2]
    checkCounter 0 count = false ∧ writes 4 count r.1 0 0 ∧ writes 4 count r.1 2 0 := by
  simp only [writes]
  decide

#trjitt_verify_axioms sampleAllocation
#trjitt_verify_axioms wrapped_counter_refused

private theorem execute_chain (count : Fin n → UInt32) (start : UInt32) (co : List (Fin n))
    (distinct : co.Nodup) (old : Fin n → UInt32)
    (agrees : ∀ i ∈ co, old i = (execute count start co).1 i) :
    RmwChain count old start co (execute count start co).2 := by
  induction co generalizing start with
  | nil => rfl
  | cons i rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp distinct
    constructor
    · simpa [execute] using agrees i (.head _)
    · apply ih (start + count i) tail
      intro j hj
      have ne : j ≠ i := fun eq => fresh (eq ▸ hj)
      simpa [execute, ne] using agrees j (.tail _ hj)

#trjitt_verify_axioms execute_chain

/-- Every permutation has a concrete read-from chain, even before checking overflow. -/
theorem every_order_realized (count : Fin n → UInt32) (start : UInt32) {co : List (Fin n)}
    (perm : co.Perm (List.finRange n)) :
    RmwChain count (execute count start co).1 start co (execute count start co).2 :=
  execute_chain count start co (perm.symm.nodup (List.nodup_finRange _)) _ (fun _ _ => rfl)

#trjitt_verify_axioms every_order_realized

end Worklist
open Worklist

/-- Every prefix advances exactly. The issued intervals form a partition of the
unclamped counter range, even for an arbitrary subchain. -/
theorem atomicIAdd_chain_pairwise_disjoint {n : Nat} {count old : Fin n → UInt32}
    {start final : UInt32} {co : List (Fin n)}
    (chain : RmwChain count old start co final)
    (fits : start.toNat + total count co < 2^32) :
    final.toNat = start.toNat + total count co ∧
    (∀ i ∈ co, start.toNat ≤ (old i).toNat ∧ stop count old i ≤ final.toNat) ∧
    (∀ i ∈ co, ∀ j ∈ co, i ≠ j →
      stop count old i ≤ (old j).toNat ∨ stop count old j ≤ (old i).toNat) ∧
    (∀ k, start.toNat ≤ k → k < final.toNat →
      ∃ i ∈ co, (old i).toNat ≤ k ∧ k < stop count old i) := by
  induction co generalizing start with
  | nil =>
    change final = start at chain
    subst final
    simp [total]
  | cons a rest ih =>
    obtain ⟨read, tail⟩ := chain
    have sum : total count (a :: rest) = (count a).toNat + total count rest := rfl
    rw [sum] at fits ⊢
    have add : (start + count a).toNat = start.toNat + (count a).toNat := by
      rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
    have last : stop count old a = (start + count a).toNat := by rw [stop, read, add]
    obtain ⟨exactSum, bounds, apart, cover⟩ := ih tail (by omega)
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | mem
      · rw [read]
        omega
      · have := bounds i mem
        omega
    · intro i hi j hj ne
      rcases List.mem_cons.mp hi with rfl | mi <;> rcases List.mem_cons.mp hj with rfl | mj
      · exact False.elim (ne rfl)
      · exact .inl (Nat.le_trans (Nat.le_of_eq last) (bounds j mj).1)
      · exact .inr (Nat.le_trans (Nat.le_of_eq last) (bounds i mi).1)
      · exact apart i mi j mj ne
    · intro k lo hi
      by_cases early : k < stop count old a
      · exact ⟨a, .head _, by rw [read]; exact lo, early⟩
      · obtain ⟨i, mem, owns⟩ := cover k (by omega) hi
        exact ⟨i, .tail _ mem, owns⟩

#trjitt_verify_axioms atomicIAdd_chain_pairwise_disjoint

/-- For any modification order, every pair of distinct invocations receives
disjoint raw half-open intervals. The clamped writes cover exactly the usable
prefix, with a unique owner for every written slot and an order-independent sum. -/
theorem atomicIAdd_rmw_intervals_pairwise_disjoint_and_exact_sum
    {n : Nat} {count old : Fin n → UInt32} {initCounter final : UInt32}
    {co : List (Fin n)} (cap : Nat) (perm : co.Perm (List.finRange n))
    (chain : RmwChain count old initCounter co final)
    (ok : checkCounter initCounter count = true) :
    final.toNat = initCounter.toNat + total count (List.finRange n) ∧
    (∀ i j, i ≠ j → stop count old i ≤ (old j).toNat ∨ stop count old j ≤ (old i).toNat) ∧
    (∀ i k, writes cap count old i k → initCounter.toNat ≤ k ∧ k < cap) ∧
    (∀ i j k, writes cap count old i k → writes cap count old j k → i = j) ∧
    (∀ k, initCounter.toNat ≤ k → k < min cap final.toNat → ∃ i, writes cap count old i k) := by
  have same : total count co = total count (List.finRange n) :=
    (perm.map (fun i => (count i).toNat)).sum_nat
  have fits : initCounter.toNat + total count co < 2^32 := by
    rw [same]
    exact of_decide_eq_true ok
  obtain ⟨sum, bounds, apart, cover⟩ := atomicIAdd_chain_pairwise_disjoint chain fits
  have mem (i : Fin n) : i ∈ co := perm.mem_iff.mpr (List.mem_finRange i)
  refine ⟨sum.trans (congrArg (initCounter.toNat + ·) same),
    fun i j => apart i (mem i) j (mem j), ?_, ?_, ?_⟩
  · intro i k owns
    have := (bounds i (mem i)).1
    unfold writes at owns
    omega
  · intro i j k a b
    by_cases eq : i = j
    · exact eq
    have := apart i (mem i) j (mem j) eq
    unfold writes at a b
    omega
  · intro k lo hi
    obtain ⟨i, _, h⟩ := cover k lo (by omega)
    exact ⟨i, h.1, by omega⟩

#trjitt_verify_axioms atomicIAdd_rmw_intervals_pairwise_disjoint_and_exact_sum

/-! ## From worklist slots to leased device bytes -/

namespace Worklist

/-- Two storage descriptors, one counter and a worklist of four-byte tile IDs. -/
def shader (cap : Nat) : ShaderInterfaceContract :=
  { bindings := [storage 0 .atomicIAdd 4 0, storage 1 .write (cap * 4) 0]
    pushConstantBytes := 0 }

def checkAllocation {n : Nat} (counter tiles : View) (cap : Nat) (g : Grid)
    (start : UInt32) (count : Fin n → UInt32) : Bool :=
  checkCounter start count &&
  decide (0 < g.gx ∧ 0 < g.gy ∧ 0 < g.gz ∧ counter.span.lo % 4 = 0 ∧ tiles.span.lo % 4 = 0) &&
  checkDispatchContract (shader cap) (pair counter tiles) [] g

/-- Adjacent suballocations are valid. Overwriting the counter or truncating
the last tile by a single byte is refused. -/
theorem worklist_views :
    let counter := { offsets with range := 4 }
    let tiles := { offsets with offset := 4, range := 28 }
    let check := fun v => checkAllocation counter v 7 ⟨1,1,1⟩ 2 requests
    check tiles = true ∧ check { tiles with offset := 0 } = false ∧
    check { tiles with range := 27 } = false ∧
    accepted (commands [.vkBeginCommandBuffer false, .vkCmdBindPipeline (shader 7),
      .vkCmdBindDescriptorSet 0 (pair counter tiles), .vkCmdDispatch ⟨1,1,1⟩,
      .vkCmdPipelineBarrier2 { publishOffsets with
        dstStageMask := [.transfer],
        dstAccessMask := [.transferRead] },
      .vkCmdCopyBuffer counter { pixels with range := 4 }, .vkEndCommandBuffer]) = true := by
  decide

#trjitt_verify_axioms worklist_views

/-- Lift RMW ownership to the physical bytes of a checked dispatch. Every legal
tile store is in bounds, separate from the atomic word, and exclusive across IDs. -/
theorem allocation_bytes_sound {n : Nat} {count old : Fin n → UInt32} {co : List (Fin n)}
    {counter tiles : View} {cap : Nat} {g : Grid} {start final : UInt32}
    (checked : checkAllocation counter tiles cap g start count = true)
    (perm : co.Perm (List.finRange n)) (chain : RmwChain count old start co final) :
    final.toNat = start.toNat + total count (List.finRange n) ∧
    (∀ b, b < 4 → counter.inBounds b) ∧
    (∀ i k, writes cap count old i k → ∀ b, b < 4 →
      tiles.inBounds (k*4 + b) ∧
      (counter.span.memory = tiles.span.memory →
        ¬counter.span.contains (tiles.span.lo + (k*4 + b)))) ∧
    (∀ i j k l, writes cap count old i k → writes cap count old j l →
      ∀ b c, b < 4 → c < 4 →
        tiles.span.lo + (k*4 + b) = tiles.span.lo + (l*4 + c) → i = j) := by
  simp only [checkAllocation, Bool.and_eq_true, decide_eq_true_eq] at checked
  obtain ⟨⟨fits, hx, hy, hz, _⟩, abi⟩ := checked
  obtain ⟨sum, _, bounds, unique, _⟩ :=
    atomicIAdd_rmw_intervals_pairwise_disjoint_and_exact_sum cap perm chain fits
  obtain ⟨_, _, _, _, _, apart, bindings⟩ := checkDispatchContract_spatial_bounds_sound abi
  obtain ⟨a, _, ha, _, _, _, _, _, _, _, atomic⟩ := bindings _ (.head _)
  obtain ⟨d, _, hd, _, _, _, _, _, _, _, store⟩ := bindings _ (.tail _ (.head _))
  have separate := apart _ (.head _) _ (.tail _ (.head _))
    (by simp [BindingRequirement.key, storage]) (.inl (by decide)) a d ha hd
  change some (Descriptor.mk 0 0 .storageBuffer counter) = some a at ha
  change some (Descriptor.mk 0 1 .storageBuffer tiles) = some d at hd
  cases ha
  cases hd
  change counter.span.overlaps tiles.span = false at separate
  refine ⟨sum, fun b hb => atomic 0 0 0 hx hy hz b hb, ?_, ?_⟩
  · intro i k owns b hb
    have lt := (bounds i k owns).2
    have inside : tiles.inBounds (k*4 + b) := by
      apply store 0 0 0 hx hy hz
      simp only [BindingRequirement.footprint, storage, Nat.mul_zero, Nat.add_zero]
      omega
    refine ⟨inside, ?_⟩
    intro mem overlap
    have tile := inside.1
    simp only [Span.overlaps, decide_eq_false_iff_not] at separate
    apply separate
    refine ⟨mem, ?_⟩
    unfold Span.contains Span.hi at overlap tile
    unfold Span.hi
    omega
  · intro i j k l wi wj b c hb hc eq
    have : l = k := by omega
    subst l
    exact unique i j k wi wj

#trjitt_verify_axioms allocation_bytes_sound

end Worklist
end Sinter.Gpu.VulkanHostApi
