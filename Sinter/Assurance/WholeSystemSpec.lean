/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.DischargedStages
import Sinter.Assurance.Pointwise
import Sinter.Assurance.NativeX64Load
import Sinter.Core.DeltaCompiler
import Sinter.Core.IsleTile
import Sinter.Lift
import Sinter.Memory.ArmV8Ifetch
import Sinter.Memory.PerceusDrf
import Sinter.Memory.WeakRuntimeProofs
import Sinter.Runtime.WorkSteal
import Sinter.Runtime.DomainEffects

set_option autoImplicit false
namespace Sinter.Assurance
open Sinter.Ir Sinter.Cert Sinter.Frontend Sinter.Perceus Sinter.Backend Sinter.Object
open CicErasureSim

inductive Source where
  | kernel (env : KEnv)
  | olean (file : ByteArray)
  | imports (files : List ByteArray)
  | binary (slab : ByteArray)

def Source.read (entry : KName) : Source → Option KEnv
  | .kernel env => some env
  | .olean file => (OleanPlugin.decodeOleanToKEnv file).toOption.map OleanLower.prepare
  | .imports files => (OleanPlugin.decodeOleanConeToKEnv files [entry]).toOption.map OleanLower.prepare
  | .binary slab => (decodeKEnvBin slab).toOption

def Source.compile (src : Source) (entry : KName) : Option (AnfModule × AnfModule) := do
  let env ← src.read entry
  (compileKernelToAnf env entry).toOption

/-- A single installation, shared by every invocation. Link offsets are
taken from the public entry of the actual emitted module on each ISA. -/
structure Images where
  xCode : ByteArray
  xWitness : X64.X64ModWitness
  xCfg : Elf64Exe.Launch
  xNames : DebugSym.Symbols
  elf : ByteArray
  aCode : ByteArray
  aWitness : Arm64.Arm64ModWitness
  aCfg : Elf64Exe.Launch
  aNames : DebugSym.Symbols
  mach : ByteArray

/-- Both writers use the same native code and witness. The CLI supplies
the heap convention, source map and runtime prefix for its debug file. -/
inductive ElfFormat where
  | symbols
  | debug (heap : Bool) (sources : DebugSym.Sources) (runtime : Nat)

def ElfFormat.write (fmt : ElfFormat) (cfg : Elf64Exe.Launch) (code : ByteArray)
    (xs : DebugSym.Symbols) (m : SinterModule) (wit : X64.X64ModWitness) :=
  match fmt with
  | .symbols => Elf64Exe.writeWithSymbols cfg code xs
  | .debug heap sources runtime => Elf64Exe.writeWithDebug cfg code xs m wit heap sources runtime

structure Built (m : SinterModule) (b : Images) (fmt : ElfFormat := .symbols) : Prop where
  x : X64.emitModuleX64 m = some (b.xCode,b.xWitness)
  xEntry : b.xCfg.entry = b.xWitness.funcs[m.entryFunc.toNat]!.entryOff
  elf : fmt.write b.xCfg b.xCode b.xNames m b.xWitness = some b.elf
  a : Arm64.emitModuleArm64 m = some (b.aCode,b.aWitness)
  aEntry : b.aCfg.entry = b.aWitness.funcs[m.entryFunc.toNat]!.entryOff
  mach : NativePorts.Darwin.executable b.aCfg b.aCode b.aNames = some b.mach

/-- Run both emitters and both executable writers once. A successful
result carries the equations consumed by the trace theorem. -/
private def packageImages (m : SinterModule)
    (xCfg : X64.X64ModWitness → Option Elf64Exe.Launch)
    (aCfg : Arm64.Arm64ModWitness → Option Elf64Exe.Launch)
    (names : X64.X64ModWitness → Nat → DebugSym.Symbols) (aNames : DebugSym.Symbols)
    (fmt : ElfFormat) : Option {b // Built m b fmt} :=
  match hx : X64.emitModuleX64 m, ha : Arm64.emitModuleArm64 m with
  | some (x,wx), some (a,wa) => do
    let xLaunch ← xCfg wx
    let aLaunch ← aCfg wa
    let xc := {xLaunch with entry := wx.funcs[m.entryFunc.toNat]!.entryOff}
    let ac := {aLaunch with entry := wa.funcs[m.entryFunc.toNat]!.entryOff}
    let xNames := names wx x.size
    match he : fmt.write xc x xNames m wx,
          hm : NativePorts.Darwin.executable ac a aNames with
    | some elf, some mach =>
      some ⟨⟨x,wx,xc,xNames,elf,a,wa,ac,aNames,mach⟩,hx,rfl,he,ha,rfl,hm⟩
    | _, _ => none
  | _, _ => none

def buildImages (m : SinterModule) (xCfg aCfg : Elf64Exe.Launch)
    (xNames aNames : DebugSym.Symbols) : Option {b // Built m b} :=
  packageImages m (fun _ => some xCfg) (fun _ => some aCfg) (fun _ _ => xNames) aNames .symbols

/-- Compute the procedure names from the emitted offsets as in the
freestanding Linux CLI, retaining the final file for every invocation. -/
def buildDebugImages (m : SinterModule) (xCfg aCfg : Elf64Exe.Launch)
    (aNames : DebugSym.Symbols) (heap : Bool) (sources : DebugSym.Sources := {}) (runtime := 0) :
    Option {b // Built m b (.debug heap sources runtime)} :=
  packageImages m (fun _ => some xCfg) (fun _ => some aCfg)
    (fun w => DebugSym.procedures m (w.funcs.map (·.entryOff))) aNames (.debug heap sources runtime)

/-- Resolve the launcher helpers in the same target-specific offset
table used by the body. No placeholder targets for argument parsing,
release or deferred drops are needed. -/
private def numericLaunch (m : SinterModule) (offsets : Array Nat) : Option Elf64Exe.Launch := do
  let entry := m.entryFunc.toNat
  let f ← m.funcs[entry]?
  let address (name : String) : Option Nat := do
    let i ← m.funcs.findIdx? (·.name == name)
    offsets[i]?
  return ⟨f.arity.toNat,.scalar,← offsets[entry]?,← address "mach_drop_lazy",
    ← address "mach_drain_drops",← address "nat_add_slow",← address "nat_mul_slow",none,false⟩

def buildNumericImages (m : SinterModule) :
    Option {b // Built m b (.debug false {} Runtime.runtimeFuncs.size)} :=
  packageImages m
    (fun w => numericLaunch m (w.funcs.map (·.entryOff)))
    (fun w => numericLaunch m (w.funcs.map (·.entryOff)))
    (fun w => DebugSym.procedures m (w.funcs.map (·.entryOff))) #[]
    (.debug false {} Runtime.runtimeFuncs.size)

theorem Built.mapping {m : SinterModule} {b : Images} {fmt : ElfFormat} (built : Built m b fmt) :
    XMapping b.xCode b.xWitness.funcs[m.entryFunc.toNat]!.entryOff Elf64Exe.base b.elf := by
  cases fmt with
  | symbols => exact .file built.xEntry built.elf
  | debug => exact .debug built.xEntry built.elf

/-- Construct the SysV state from this exact file and the caller's placement.
The writer checks every launch target, including the native entry, so this
does not require a separate instruction pointer bound. -/
theorem Built.loaded {m : SinterModule} {b : Images} {fmt : ElfFormat} (built : Built m b fmt)
    {args : AbiWords} {vs : Arenas} {reserve table sp}
    (placed : Placement.x64 Elf64Exe.base b.elf b.xCode args vs reserve table sp)
    (iso : LogicalRelation.Isolated vs) :
    ∃ s : ZellicX86.State, s.cpu.gpr.rdi = table ∧ s.cpu.gpr.rsp = sp ∧
      XEntry Elf64Exe.base b.elf b.xCode b.xCfg.entry args vs s := by
  have target : b.xCfg.entry ∈ b.xCfg.targets := by simp [Elf64Exe.Launch.targets]
  have bound : xBase + b.xCfg.entry < 2^32 := by
    cases fmt with
    | symbols =>
      have ok := (Elf64Exe.writeWithSymbols_certified built.elf).1
      exact ((Elf64Exe.checkLaunch_sound _ _ _ ok).2.2.2.1 _ target).2
    | debug => exact ((containers.elfDebug built.elf).1.targets _ target).2
  let l : Native.Loader.Layout := ⟨Elf64Exe.base,b.elf,b.xCode,b.xCfg.entry,args,vs,reserve,table,sp⟩
  have mapping := built.mapping
  rw [← built.xEntry] at mapping
  exact ⟨l.state,rfl,rfl,(l.loaded placed mapping iso (Nat.lt_trans bound (by decide))).2⟩

structure Call where
  event : Event
  values : List PureVal
  words : AbiWords
  world : LogicalRelation.World
  /-- Caller-reserved bytes below the entry stack pointer on each target. -/
  xStackBytes : Nat
  aStackBytes : Nat

def Call.valid (env : KEnv) (entry : KName) (p : AnfModule) (c : Call) :=
  CicSemantics env entry c.event ∧ Arguments p.funcs c.event.args c.values ∧
    ScalarArgs c.values c.words c.world

/-- The two loaders may use different descriptor and stack addresses.
Both must be able to place the very same packed arenas. -/
def Call.placed (b : Images) (c : Call) :=
  (∃ table sp, Placement.x64 Elf64Exe.base b.elf b.xCode
    c.words c.world.views c.xStackBytes table sp) ∧
  (∃ table sp, Placement.arm64 NativePorts.Darwin.base b.mach b.aCode
    c.words c.world.views c.aStackBytes table sp)

/-- All intermediate answers, including the final physical word, must
denote the reply to this call. Neither backend gets to pick its own heap. -/
def DeliveredWith (R : ReplyRelation) (p rc : AnfModule) (b : Images) (c : Call) (r : Run) :=
  r.args = c.words ∧ r.initial = c.world ∧
  (∃ v rv h, R p.funcs c.event.reply v ∧
    (∃ k, evalPureModule k p c.values = some v) ∧ Owned rc c.values v rv h ∧
    ClosedRcInv h {owned := [(0,rv)]} ∧ r.decoded rv h) ∧
  r.safe (linked rc) ∧
  let o := r.result.outcome r.final r.log
  evalModule r.fuel (linked rc) c.words c.world.views = some o ∧
  evalModule r.fuel (optimized rc) c.words c.world.views = some o ∧
  XExecution Elf64Exe.base b.elf b.xCode b.xCfg.entry c.words c.world.views o ∧
  AExecution NativePorts.Darwin.base b.mach b.aCode b.aCfg.entry c.words c.world.views o

abbrev Delivered := DeliveredWith Represents

/-- Ordered trace refinement. Retains duplicate calls and the exact
number of replies, even when two calls share all arguments. -/
inductive Replay {α β : Type} (rel : α → β → Prop) : List α → List β → Prop where
  | nil : Replay rel [] []
  | cons {x y xs ys} : rel x y → Replay rel xs ys → Replay rel (x::xs) (y::ys)

theorem replay_map {α β : Type} {rel : α → β → Prop} {xs : List α}
    (f : ∀ x ∈ xs, ∃ y, rel x y) : ∃ ys, Replay rel xs ys := by
  induction xs with
  | nil => exact ⟨[],.nil⟩
  | cons x xs ih =>
    obtain ⟨y,hy⟩ := f x (.head _)
    obtain ⟨ys,hys⟩ := ih fun z hz => f z (.tail _ hz)
    exact ⟨_,.cons hy hys⟩

def ElfFormat.layout (fmt : ElfFormat) (m : SinterModule) (b : Images) : Prop :=
  match fmt with
  | .symbols => ElfLayout (b.elf.extract 0 (Elf64Exe.codeOff+b.xCode.size)) b.xCode b.xCfg
  | .debug heap sources runtime =>
    ElfDebugLayout b.elf b.xCode b.xCfg b.xNames m b.xWitness heap sources runtime

def ElfFormat.sections : ElfFormat → Nat
  | .symbols => 5
  | .debug .. => 10

structure Installation (m : SinterModule) (b : Images) (fmt : ElfFormat := .symbols) : Prop where
  wf : checkModuleWf m = true
  xChecked : checkNativeModuleX64 m b.xCode b.xWitness = true
  armChecked : checkNativeModuleArm64 m b.aCode b.aWitness = true
  xLayout : fmt.layout m b
  names : ElfSymbols b.elf (b.xNames.size+1) fmt.sections
  aLayout : MachLayout b.mach

theorem Built.install {m : SinterModule} {b : Images} {fmt : ElfFormat}
    (built : Built m b fmt) (wf : checkModuleWf m = true) : Installation m b fmt := by
  have elf : fmt.layout m b ∧ ElfSymbols b.elf (b.xNames.size+1) fmt.sections := by
    cases fmt with
    | symbols => exact containers.elf built.elf
    | debug => exact containers.elfDebug built.elf
  exact ⟨wf,X64.emitModuleX64_sound built.x,Arm64.emitModuleArm64_sound built.a,
    elf.1,elf.2,containers.darwin built.mach⟩

theorem Source.compiled {src : Source} {env : KEnv} {entry : KName} {p rc : AnfModule}
    (read : src.read entry = some env) (compile : src.compile entry = some (p,rc)) :
    compileKernelToAnf env entry = .ok (p,rc) := by
  rw [Source.compile,read] at compile
  change (compileKernelToAnf env entry).toOption = some (p,rc) at compile
  have compiled : compileKernelToAnf env entry = .ok (p,rc) := by
    cases h : compileKernelToAnf env entry <;> rw [h] at compile
    · cases compile
    · exact congrArg Except.ok (Option.some.inj compile)
  exact compiled

/-- The observable part of a delivery through optimized SSA, independent
of the two machine simulations. -/
structure ExecutedWith (R : ReplyRelation) (p rc : AnfModule) (c : Call) (r : Run) : Prop where
  args : r.args = c.words
  world : r.initial = c.world
  reply : ∃ v rv h, R p.funcs c.event.reply v ∧
    (∃ k, evalPureModule k p c.values = some v) ∧ Owned rc c.values v rv h ∧
    ClosedRcInv h {owned := [(0,rv)]} ∧ r.decoded rv h
  safe : r.safe (linked rc)
  before : r.exec (linked rc)
  after : r.exec (optimized rc)

abbrev Executed := ExecutedWith Represents

theorem Executed.of_safe {R : ReplyRelation} {p rc : AnfModule} {c : Call} {r : Run} {v rv h k}
    (rep : R p.funcs c.event.reply v)
    (run : evalPureModule k p c.values = some v)
    (owned : Owned rc c.values v rv h)
    (args : r.args = c.words) (world : r.initial = c.world)
    (safe : r.safe (linked rc)) (decoded : r.decoded rv h) :
    ExecutedWith R p rc c r := by
  have raw := Run.exec_of_safe safe
  exact ⟨args,world,⟨v,rv,h,rep,⟨k,run⟩,owned,owned.exactCounts.ownership,decoded⟩,safe,raw,
    (middle_equivalence Runtime.runtimeFuncs.size (linked rc) _ _ _).1 _ raw⟩

theorem Executed.deliver {R : ReplyRelation} {p rc : AnfModule} {b : Images} {fmt : ElfFormat} {c : Call} {r : Run}
    (run : ExecutedWith R p rc c r) (built : Built (optimized rc) b fmt)
    (wf : checkModuleWf (optimized rc) = true)
    (isolated : LogicalRelation.Isolated c.world.views) (placed : c.placed b)
    (x86 : X64UniversalIsaSound) (arm : Arm64UniversalIsaSound) :
    DeliveredWith R p rc b c r := by
  obtain ⟨args,world,reply,safe,raw,after⟩ := run
  unfold Run.exec at raw after
  rw [args,world] at raw after
  obtain ⟨px,pa⟩ := placed
  obtain ⟨sx,_,ex⟩ := x86.simulate wf built.x built.mapping isolated px after
  obtain ⟨sa,_,ea⟩ := arm.simulate wf built.a (.file built.aEntry built.mach) isolated pa after
  exact ⟨args,world,reply,safe,raw,after,
    by rw [built.xEntry]; exact ⟨sx,ex⟩,
    by rw [built.aEntry]; exact ⟨sa,ea⟩⟩

/-- The backends cannot select new heaps, budgets or replies. -/
theorem Replay.deliver {R : ReplyRelation} {p rc : AnfModule} {b : Images} {fmt : ElfFormat}
    {calls : List Call} {runs : List Run}
    (trace : Replay (ExecutedWith R p rc) calls runs) (built : Built (optimized rc) b fmt)
    (wf : checkModuleWf (optimized rc) = true)
    (isolated : ∀ c ∈ calls, LogicalRelation.Isolated c.world.views)
    (placed : ∀ c ∈ calls, c.placed b)
    (x86 : X64UniversalIsaSound) (arm : Arm64UniversalIsaSound) :
    Replay (DeliveredWith R p rc b) calls runs := by
  induction trace with
  | nil => exact .nil
  | cons h _ ih =>
    exact .cons (Executed.deliver h built wf (isolated _ (.head _)) (placed _ (.head _)) x86 arm)
      (ih (fun c hc => isolated c (.tail _ hc)) (fun c hc => placed c (.tail _ hc)))

theorem Erasure.Realized.execute {R : ReplyRelation} {env entry p rc}
    (source : Erasure.EventsWith R env entry p rc)
    (rcSafe : PerceusRcHeapSound) (lower : AnfToSsaLoweringSound)
    (heap : AllocatorRuntimeHeapSound) (abi : ScalarABI p) (capacity : TableFits rc)
    (calls : List Call) (valid : ∀ c ∈ calls, c.valid env entry p)
    (ranges : ∀ c ∈ calls, Lowering.ScalarSteps rc c.values) :
    checkModuleWf (optimized rc) = true ∧ ∃ runs, Replay (ExecutedWith R p rc) calls runs := by
  obtain ⟨scope,rfl,erase⟩ := source
  have wf : PureWf p := ⟨scope,abi⟩
  obtain ⟨check,simulate⟩ := lowering_and_heap_iff.mp ⟨lower,heap⟩
  refine ⟨(middleEnd.preserve Runtime.runtimeFuncs.size (check p wf capacity)).1,replay_map ?_⟩
  intro c hc
  obtain ⟨event,input,packed⟩ := valid c hc
  obtain ⟨v,rep,k,pureRun⟩ := erase _ _ event input
  obtain ⟨rv,h,own⟩ := rcSafe.insert scope abi.resultSources pureRun
  obtain ⟨bound,stable⟩ := own.stable
  obtain ⟨r,args,world,safe,dec⟩ := simulate wf capacity (ranges c hc)
    (stable bound (Nat.le_refl _)) packed
  exact ⟨r,Executed.of_safe rep pureRun own args world safe dec⟩

/-- Six explicit, still-open proofs. The linked table must fit once
per installation, as must the user signatures. Narrow operations and
physical placement depend on the call. -/
theorem apex_olean_to_dual_silicon_whole_system_sound
    (front : FrontendCicErasureSound) (rcSafe : PerceusRcHeapSound)
    (lower : AnfToSsaLoweringSound) (heap : AllocatorRuntimeHeapSound)
    (x86 : X64UniversalIsaSound) (arm : Arm64UniversalIsaSound)
    {src : Source} {env : KEnv} {entry : KName} {p rc : AnfModule} {b : Images}
    (read : src.read entry = some env) (cone : ConePure env entry)
    {fmt : ElfFormat} (compile : src.compile entry = some (p,rc)) (built : Built (optimized rc) b fmt)
    (abi : ScalarABI p) (capacity : TableFits rc)
    (calls : List Call) (valid : ∀ c ∈ calls, c.valid env entry p)
    (ranges : ∀ c ∈ calls, Lowering.ScalarSteps rc c.values)
    (placed : ∀ c ∈ calls, c.placed b) :
    Installation (optimized rc) b fmt ∧
      ∃ runs, Replay (DeliveredWith ReturnedValue p rc b) calls runs := by
  have entryProof := front.erase cone (Source.compiled read compile)
  obtain ⟨wf,runs,trace⟩ := Erasure.Realized.execute entryProof rcSafe lower heap abi capacity
    calls valid ranges
  refine ⟨built.install wf,runs,trace.deliver built wf ?_ placed x86 arm⟩
  intro c hc
  obtain ⟨_,_,im,_⟩ := (valid c hc).2.2.packed
  exact im.valid.spatial

/-! ## Reflected kernel admission and the streaming compiler -/

def inspectDecl : KDecl → Bool
  | .axiomDecl .. | .opaqueDecl .. | .defn _ _ _ _ (some _) => false
  | _ => true

def checkCone (env : KEnv) (entry : KName) : Bool :=
  (match env.findDecl? entry with
    | some (.defn n _ _ _ none) => n == entry
    | _ => false) &&
  env.decls.all inspectDecl && decide (env.decls.flatMap declaredNames).Nodup && checkRules env

private theorem transparent_iff (d : KDecl) : inspectDecl d = true ↔ Transparent d := by
  cases d with
  | defn _ _ _ _ ext => cases ext <;> simp [inspectDecl,Transparent]
  | _ => simp [inspectDecl,Transparent]

theorem checkCone_sound {env entry} (h : checkCone env entry = true) : ConePure env entry := by
  simp only [checkCone,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨entryOk,ds⟩,names⟩,rules⟩ := h
  refine ⟨?_,fun d hd => (transparent_iff d).mp (ds d hd),names,checkRules_sound rules⟩
  split at entryOk
  next n ps ty body decl =>
    obtain rfl := beq_iff_eq.mp entryOk
    exact ⟨ps,ty,body,decl⟩
  · contradiction

open Core.Delta
abbrev DeltaEdit := Core.Delta.ΔEdit

structure StreamSound (pool : Store) (s : Snapshot) (ds : List DeltaEdit) : Prop where
  run : submit pool s ds = batchRun s (ds.flatMap flatten)
  log : liveLog pool s (ds.flatMap flatten) = audit s.graph (ds.flatMap flatten)
  state : ds.foldl (applyEdit pool) s = fresh ((ds.flatMap flatten).foldl edit s.graph)
  executeRow : ∀ i (hi : i < ((ds.flatMap flatten).foldl edit s.graph).decls.size) ρ stack,
    ∃ b, (ds.foldl (applyEdit pool) s).slab[i]? = some b ∧
      execute ρ b.code stack = eval ρ ((ds.flatMap flatten).foldl edit s.graph).decls[i] :: stack

theorem streamSound (pool : Store) (s : Snapshot) (ds : List DeltaEdit) :
    StreamSound pool s ds := by
  obtain ⟨_,_,_,p,q,st,_⟩ := deltaCompiler_is_deltaLens pool s ds
  refine ⟨p.trans q,log_eq ..,st,?_⟩
  rw [st]
  exact (fresh _).correct

/-- The exported cone and the Delta expression graph are distinct input
languages. Every prefix gets its own reference log and executable image. -/
theorem apex_streaming_delta_daemon_and_reflection_sound (pool : Store) (s : Snapshot)
    (ds : List DeltaEdit) (env : KEnv) (entry : KName) :
    (∀ n, StreamSound pool s (ds.take n)) ∧ StreamSound pool s ds ∧
    (checkCone env entry = true → ConePure env entry ∧
      ∀ r ∈ env.csimpRules, ∀ fuel args levels,
        evalCicApp fuel (baseEnv env) r.srcConst args levels =
        evalCicApp fuel (baseEnv env) r.targetConst args levels) := by
  refine ⟨fun _ => streamSound ..,streamSound ..,fun ok => ?_⟩
  have pureCone := checkCone_sound ok
  exact ⟨pureCone,fun r hr => (pureCone.rewrites r hr).2⟩

/-! ## Publication over an arbitrary sequence of observation points -/

structure SpliceTurn (E : Type) where
  edit : DeltaEdit
  slot : Nat
  fetch : Memory.FetchExec E
  patch : E
  resume : E
  /-- The version table of the patcher, indexed by write identity. -/
  installed : E → Option Core.Delta.Block

variable {E : Type}

def nextSnapshot (pool : Store) (s : Snapshot) (ts : List (SpliceTurn E)) :=
  (ts.map SpliceTurn.edit).foldl (applyEdit pool) s

/-- A publication links an actual write from the delta log to a single
instruction replacement. Each turn may have its own final writer. -/
structure Published (pool : Store) (s : Snapshot) (t : SpliceTurn E) : Prop where
  valid : Memory.IfetchConsistent t.fetch
  sync : Nonempty (t.fetch.HotSplice t.patch t.resume)
  last : ∀ w, t.fetch.g.W w → (t.fetch.g.ev w).addr = t.fetch.pc t.resume →
    w = t.patch ∨ t.fetch.g.co w t.patch
  mapped : t.fetch.pc t.resume = 4*t.slot
  update : ∃ b, (t.slot,b) ∈ liveLog pool s (flatten t.edit) ∧
    t.installed t.patch = some b ∧ (applyEdit pool s t.edit).slab[t.slot]? = some b

def FreshFetch (a : Memory.FetchExec E) (patch target : E) :=
  a.irf patch target ∧ ∀ old, a.g.co old patch → ¬ a.irf old target

def Resumed (pool : Store) (s : Snapshot) (t : SpliceTurn E) :=
  let current := applyEdit pool s t.edit
  FreshFetch t.fetch t.patch t.resume ∧
    ∃ b e, (t.fetch.fromCode t.resume).bind t.installed = some b ∧
      current.graph.decls[t.slot]? = some e ∧
      ∀ ρ stack, execute ρ b.code stack = eval ρ e :: stack

theorem published_resumes {pool : Store} {s : Snapshot} {t : SpliceTurn E}
    (h : Published pool s t) : Resumed pool s t := by
  obtain ⟨sync⟩ := h.sync
  have fetch := Memory.hotSplice_fetches_patch h.valid sync h.last
  obtain ⟨b,_,installed,row⟩ := h.update
  rw [Snapshot.current,Core.Delta.compile,Array.getElem?_map] at row
  obtain ⟨e,lookup,rfl⟩ := Option.map_eq_some_iff.mp row
  refine ⟨⟨fetch,fun _ old => Memory.hotSplice_ifetch_coherent h.valid sync old⟩,
    build (Core.Delta.key (applyEdit pool s t.edit).graph.rules e),e,
    ?_,lookup,fun ρ stack => emit_correct ρ _ e [] stack⟩
  rw [show t.fetch.fromCode t.resume = some t.patch from fetch]
  exact installed

def observeProgram (pool : Store) (s : Snapshot) : List (SpliceTurn E) →
    Core.Omni.OmniTree Core.Omni.ObservePtE Snapshot
  | [] => .ret s
  | t::ts => .vis t.slot fun _ => observeProgram pool (applyEdit pool s t.edit) ts

theorem observe_exec (pool : Store) (s : Snapshot) (ts : List (SpliceTurn E)) :
    Core.Omni.Exec Core.Omni.observe (observeProgram pool s ts) ()
      (nextSnapshot pool s ts) () ⟨ts.map (fun t => .observe t.slot),0⟩ := by
  induction ts generalizing s with
  | nil => exact .ret ..
  | cons t ts ih =>
    exact Core.Omni.Exec.vis (e := t.slot) (a := ()) (v := ())
      (k := fun _ => observeProgram pool (applyEdit pool s t.edit) ts)
      (g := ⟨[.observe t.slot],0⟩) ⟨rfl,rfl⟩ (ih (applyEdit pool s t.edit))

namespace Concurrent
open Sinter.Memory Sinter.Memory.Protocol Sinter.Runtime
open Sinter.Memory.Protocol.ChaseLev

def Dependencies (g : ImmExec E) :=
  ∀ ⦃x y⦄, g.R x → g.po x y → g.W y →
    g.ctrl x y ∨ g.data x y ∨ g.addr x y ∨ (∃ f, g.po x f ∧ g.F f ∧ g.po f y)

/-- Target consistency implies source consistency in the compilation
direction used by the memory libraries. -/
inductive Hardware (g : ImmExec E) : Prop where
  | tso : TsoMachine.Replay g → Hardware g
  | arm : ArmV8Consistent g → Arm.Compiled g → Dependencies g → Hardware g

theorem Hardware.imm {g : ImmExec E} (h : Hardware g) : ImmConsistent g := by
  cases h with
  | tso replay => exact Tso.imm_to_x86 replay.consistent
  | arm ok compile deps => exact Arm.imm_to_arm ok compile deps

/-- Coordinates of the same communication in the runtime protocol
and the hardware graph. No happens-before fact is assumed. -/
structure MatchEvents {D : Type} (p : Protocol.Graph D) (g : ImmExec E) (f : D → E) : Prop where
  order : ∀ {x y}, p.po x y → g.po (f x) (f y)
  release : ∀ {x}, (p.ev x).kind = .rel → g.L (f x)
  acquire : ∀ {x}, (p.ev x).kind = .acq → g.A (f x)
  reads : ∀ {x y}, p.rf x y → g.rf (f x) (f y)

def Promotion (o : MemOrder) :=
  ∀ {D : Type} (p : Protocol.Graph D), WeakExec p →
    ∀ (x b c y : D) (ptr header : Nat), p.po x b →
      p.atOp b (if o == .release then .rel else .wr) (.word 0 ptr) header →
      p.atOp c .acq (.word 0 ptr) header → p.rf b c → p.po c y → p.hb x y

theorem promotion : Promotion .release :=
  fun _ _ _ _ _ _ _ _ init pub sample rf after => promotion_hb_layout init pub sample rf after

variable {D : Type} {p : Protocol.Graph D} {g : ImmExec E}

theorem handoff (hw : Hardware g) {f : D → E} (matchEv : MatchEvents p g f)
    (ok : WeakExec p) {x a b c d y : D} {dest ptr old addr : Nat}
    (send : Update p (inbox dest) a b 0 ptr) (nz : ptr ≠ 0)
    (recv : Update p (inbox dest) c d old 0) (rf : p.rf b c)
    (init : p.atOp x .plainW (.word 0 addr) (p.ev x).val) (before : p.po x a)
    (use : p.atOp y .plainR (.word 0 addr) (p.ev y).val) (after : p.po d y) :
    old = ptr ∧ p.hb x y ∧ ¬p.co (p.src y) x ∧ g.hb (f x) (f y) := by
  obtain ⟨eq,_,hb,fresh⟩ :=
    channel_transfer_hb_payload_safe ok send nz recv rf init before use after
  obtain ⟨_,read⟩ := matchEv.reads rf
  have sw := ImmExec.direct_sw hw.imm.wf (matchEv.release send.write.1)
    (matchEv.acquire recv.read.1) read
  have left := matchEv.order (before.trans (ok.pair _ _ send.pair).1)
  have right := matchEv.order ((ok.pair _ _ recv.pair).1.trans after)
  exact ⟨eq,hb,fresh,ImmExec.hb_trans (ImmExec.hb_po left)
    (ImmExec.hb_trans (.single (.inr sw)) (ImmExec.hb_po right))⟩

open DeviceBridge Sinter.Gpu.VulkanModel Sinter.Gpu.VulkanHostApi

/-- Results of a submission, for arbitrary programs, byte offsets and timeline values. -/
def TimelineSafe (p : Protocol.Graph D) :=
  ∀ (arenas : Nat → ArenaView) (k : Kernel) {input : View} {data : List UInt32}
    {cmds : List Command} {v : UInt64} {ready final : Host},
    Submission input data cmds v ready final →
    ∀ {j : Nat} {x a b y : D}, j < input.span.size → ∀ hj : j / 4 < data.length,
    p.atOp x .plainW (.word input.span.memory (input.span.lo+j)) (byteOf data[j/4] j).toNat →
    p.po x a → ∀ addr (output : View), output.valid .mappedCoherent = true →
    Hits output.span addr → p.atOp y .plainR (.word addr.1 addr.2) (p.ev y).val →
    p.atOp a .api .control v.toNat → p.atOp b .api .control v.toNat → p.po a b → p.po b y →
    let ops := (ready.buffers 0).ops
    let sent := Gpu.VulkanModel.submit .scoped k (hostWrite (initial arenas) input.span data) v ops
    let cross := Protocol.Path (Edge p a b ops addr final.sem v)
    DRF k {} (initial arenas) (actions input data cmds v) ∧
    (∀ t ∈ ops.flatMap Gpu.VulkanHostApi.Op.leases, cross (.cpu x) (.shader t)) ∧
    (∀ t, HostScope ops t addr → cross (.shader t) (.cpu y) ∧
      (vkWaitSemaphores final.sem sent v).map (fun out => out.mapped addr) = some (sent.current addr))

theorem timelineSafe (ok : WeakExec p) : TimelineSafe p := by
  intro arenas k input data cmds v ready final h j x a b y inside haveByte init pre addr
    output mapped hit read push wait order post
  obtain ⟨drf,_,_,publish,back,_,see⟩ := cpu_gpu_queueSubmit_timeline_hb ok arenas k h
    inside haveByte init pre addr output mapped hit read push wait order post
  exact ⟨drf,publish,fun t scope => ⟨back t scope,(see t scope).1⟩⟩

structure RuntimeSafe (p : Protocol.Graph D) (g : ImmExec E) (f : D → E) : Prop where
  source : ImmConsistent g
  raceFree : Memory.Perceus.Discipline g → ∀ c i j, ¬Race g c i j
  unique : ∀ {n k a b c}, Deque p n → Claim p n k a c → Claim p n k b c → a = b
  payload : ∀ {n k t gate u slot r w d off}, Deque p n →
    Steal p n k t gate u slot r w → OrderedThief p gate →
    p.atOp d .plainR (.field (p.ev slot).val off) (p.ev d).val → p.po w d →
    (∀ j check i pub, Put p n .rel j (p.ev slot).val check i pub →
      ∃ x v, InitPayload p x i (p.ev slot).val off v) →
    ∃ x v, InitPayload p x (p.src slot) (p.ev slot).val off v ∧ p.hb x d ∧ ¬p.co (p.src d) x
  channel : ∀ {x a b c d y dest ptr old addr}, Update p (inbox dest) a b 0 ptr → ptr ≠ 0 →
    Update p (inbox dest) c d old 0 → p.rf b c →
    p.atOp x .plainW (.word 0 addr) (p.ev x).val → p.po x a →
    p.atOp y .plainR (.word 0 addr) (p.ev y).val → p.po d y →
    old = ptr ∧ p.hb x y ∧ ¬p.co (p.src y) x ∧ g.hb (f x) (f y)
  device : TimelineSafe p

end Concurrent

open Concurrent Sinter.Memory Sinter.Runtime

theorem apex_multicore_weak_memory_and_hot_splice_sound
    {D : Type} {p : Protocol.Graph D} {g : ImmExec E} {f : D → E}
    (hw : Hardware g) (ok : Protocol.WeakExec p) (mapping : MatchEvents p g f)
    (actions : List WorkSteal.Action) (ops : List DomainOp)
    (pool : Store) (s : Snapshot) {I : Type} (ts : List (SpliceTurn I))
    (installed : ∀ pre t rest, ts = pre ++ t :: rest → Published pool (nextSnapshot pool s pre) t) :
    RuntimeSafe p g f ∧
    (let q := WorkSteal.run actions
     (q.claimed ++ WorkSteal.liveDequeSlice q).Perm q.issued) ∧
    (∀ u v : DomainPool, u.ledger.Safe → domainRun u ops = .ok v → v.ledger.Safe ∧ DisjointOwned v) ∧
    (∃ o, Protocol.Audit.ops procPromoteSharedIdx = some [.store o 0 0] ∧ Promotion o) ∧
    StreamSound pool s (ts.map SpliceTurn.edit) ∧
    Core.Omni.Exec Core.Omni.observe (observeProgram pool s ts) ()
      (nextSnapshot pool s ts) () ⟨ts.map (fun t => .observe t.slot),0⟩ ∧
    ∀ pre t rest, ts = pre ++ t :: rest → Resumed pool (nextSnapshot pool s pre) t := by
  exact ⟨⟨hw.imm,fun d => (perceus_drf hw.imm d).1,
    fun q left right => Protocol.ChaseLev.weakChaseLev_no_double_claim ok q left right rfl,
    fun q h ord field consume init =>
      Protocol.ChaseLev.weakChaseLev_payload_initialized ok q h ord field consume init,
    handoff hw mapping ok,timelineSafe ok⟩,WorkSteal.chaseLev_no_dup_no_loss actions,
    fun _ _ safe run => domainRun_preserves_disjoint_owned safe run,
    ⟨.release,Protocol.Audit.tracing.1,promotion⟩,streamSound ..,observe_exec ..,
    fun pre t rest eq => published_resumes (installed pre t rest eq)⟩

/-! ## Inversion at the actual CLI region boundary -/

namespace Codec
open Core.Isle

/-- Only the constructors used by the CLI's lift have decidable keys.
Reject saved expressions and register substitutions, which would change
the meaning of a seemingly identical assignment. -/
inductive Key where
  | assign (dst : VReg) (e : Core.Expr)
  | effect (op : SinterSlot)
  | seq (l r : Key)
  | branch (c : VReg) (l r : Key) (outs : Array VReg)
  deriving DecidableEq

def Key.region : Key → Core.SRegion
  | .assign dst e => Core.Isle.assign dst e
  | .effect op => .effect op
  | .seq l r => .seq l.region r.region
  | .branch c l r outs => .branch c l.region r.region outs

def key : Core.SRegion → Option Key
  | .step (.set ⟨dst,e,.compute⟩) => some (.assign dst e)
  | .effect op => some (.effect op)
  | .seq l r => do return .seq (← key l) (← key r)
  | .branch c l r outs => do return .branch c (← key l) (← key r) outs
  | _ => none

theorem reify {r : Core.SRegion} {k : Key} (h : key r = some k) : k.region = r := by
  induction r using key.induct generalizing k <;>
    simp only [key,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,Option.some.injEq] at h
  case case1 => cases h; rfl
  case case2 => cases h; rfl
  case case3 ih₁ ih₂ =>
    obtain ⟨_,a,_,b,rfl⟩ := h
    rw [Key.region,ih₁ a,ih₂ b]
  case case4 ih₁ ih₂ =>
    obtain ⟨_,a,_,b,rfl⟩ := h
    rw [Key.region,ih₁ a,ih₂ b]
  all_goals contradiction

def lookup (r : Core.SRegion) : Option Core.Isle.Op := do
  let k ← key r
  catalogue.find? fun op => decide ((Lift.region op.dag).bind key = some k)

theorem lookup_region {r op} (h : lookup r = some op) : Lift.region op.dag = some r := by
  obtain ⟨k,read,found⟩ := Option.bind_eq_some_iff.mp h
  have foundKey := List.find?_some found
  have ok : (Lift.region op.dag).bind key = some k := of_decide_eq_true foundKey
  obtain ⟨s,hs,ks⟩ := Option.bind_eq_some_iff.mp ok
  exact hs.trans (congrArg some ((reify ks).symm.trans (reify read)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem catalogue_complete (op : Core.Isle.Op) : (Lift.region op.dag).bind lookup = some op := by
  cases op <;> first | rfl | rename_i x; cases x <;> rfl

abbrev Window := List UInt8
def decode (a : Arch) (bs : Window) := (inverse a bs catalogue).bind Lift.region
def encode (a : Arch) (r : Core.SRegion) := (lookup r).bind fun op => Core.Isle.compile a op.dag

open Core.Native in
def Execution (bs : Window) (d : ExprDAG) : Arch → Prop
  | .x64 => ∃ (op : Core.Isle.Op) (xs : Bytes), d = op.dag ∧ bs = bytesX xs ∧
      ∀ s : ZellicX86.State, AtX s xs → s.cpu.rflags.tf = false → s.cpu.rflags.ac = false →
        xPre s op → ∀ o : ZellicX86.Oracle, Quiet o → ∀ i, ∃ t j,
          ZellicX86.run Cfg.X.prof o (xSteps op) s i = (.running t,[],j) ∧ xPost s t op ∧
            ∀ m, result m d (inputX s op) = observationX s t op
  | .arm64 => ∃ (op : Core.Isle.Op) (xs : Core.Native.Words), d = op.dag ∧ bs = bytesA xs ∧
      ∀ s : ArmState, AtA s xs → aPre s op →
        aPost s (runA s xs) op ∧ ∀ m, result m d (lensA s) = observationA s (runA s xs) op

def Meaning (a : Arch) (bs : Window) (r : Core.SRegion) :=
  ∃ op : Core.Isle.Op, Lift.region op.dag = some r ∧ Correct a op bs ∧
    Execution bs op.dag a ∧ ∀ m s, s.trap = none → result m op.dag s = op.value s

theorem window (a : Arch) (bs : Window) (r : Core.SRegion) :
    (decode a bs = some r ↔ encode a r = some bs) ∧
    (decode a bs = some r → Meaning a bs r) := by
  have forward (ok : decode a bs = some r) : encode a r = some bs ∧ Meaning a bs r := by
    obtain ⟨dag,inv,ir⟩ := Option.bind_eq_some_iff.mp ok
    have bytes := inverse_compile inv
    obtain ⟨op,rfl,isa,value⟩ := compile_sound bytes
    have h := catalogue_complete op
    rw [ir,Option.bind_some] at h
    refine ⟨by rw [encode,h]; exact bytes,op,ir,isa,?_,value⟩
    cases a with
    | x64 => exact liftX64_process inv
    | arm64 => exact liftArm64_steps inv
  refine ⟨⟨fun h => (forward h).1,fun h => ?_⟩,fun h => (forward h).2⟩
  obtain ⟨op,found,bytes⟩ := Option.bind_eq_some_iff.mp h
  rw [decode,roundtrip bytes,Option.bind_some,lookup_region found]

end Codec

open Codec in
/-- Arbitrarily many independently delimited instruction windows.
A rejected suffix fails the entire round trip. Keep the per-window
ISA preconditions and postconditions in the result. -/
theorem apex_bidirectional_megaghidra_codec_sound (a : Core.Isle.Arch)
    (bytes : List Window) (regions : List Core.SRegion) :
    (bytes.mapM (decode a) = some regions ↔ regions.mapM (Codec.encode a) = some bytes) ∧
    (bytes.mapM (decode a) = some regions → Replay (Meaning a) bytes regions) := by
  induction bytes generalizing regions with
  | nil => cases regions <;> simp [List.mapM_cons,Option.bind_eq_some_iff] <;> exact .nil
  | cons b bs ih =>
    cases regions with
    | nil => simp [List.mapM_cons,Option.bind_eq_some_iff]
    | cons r rs =>
      simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,pure,
        Option.some.injEq,List.cons.injEq]
      obtain ⟨eq,meaning⟩ := window a b r
      obtain ⟨tailEq,more⟩ := ih rs
      constructor
      · constructor
        · rintro ⟨_,x,_,y,rfl,rfl⟩
          exact ⟨_,eq.mp x,_,tailEq.mp y,rfl,rfl⟩
        · rintro ⟨_,x,_,y,rfl,rfl⟩
          exact ⟨_,eq.mpr x,_,tailEq.mpr y,rfl,rfl⟩
      · rintro ⟨_,x,_,y,rfl,rfl⟩
        exact .cons (meaning x) (more y)

end Sinter.Assurance
