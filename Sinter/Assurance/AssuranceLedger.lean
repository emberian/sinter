/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.AllocatorRefinement
import Sinter.Assurance.AnfSsaUniversalSim
import Sinter.Assurance.Arm64UniversalSim
import Sinter.Assurance.VerifiedFrontend
import Sinter.Assurance.WholeSystemSpec
import Sinter.Assurance.X64UniversalSim
import Sinter.Cert.OpenWorldLink
import Sinter.Cert.SinterDecide
import Sinter.Daemon.LiveDeltaServer
import Sinter.Memory.WeakMemoryTest
import Sinter.Memory.WeakProtocolsTest
import Sinter.Perceus.TmcWitness

/-! The table is built by Lean name resolution and instance search in the
imported environment. Add an import above to register a new discharge.
A proof for one program never closes a universal class. -/
set_option autoImplicit false
namespace Sinter.Assurance
namespace AssuranceLedger

inductive Status where
  | OpenStageA
  | DischargedStageB
  deriving Repr, DecidableEq, BEq

structure StageStatus where
  contract : Lean.Name
  status : Status
  declaration : Lean.Name
  moduleName : Lean.Name
  deriving Repr

open Lean Elab in
local elab "stage% " id:ident : term => do
  let n ← realizeGlobalConstNoOverloadWithInfo id
  let env ← getEnv
  let proof ← if isClass env n then
    let inst ← Meta.synthInstance? (mkConst n)
    pure (inst.bind fun e => e.getAppFn.constName?)
  else
    let .thmInfo _ ← getConstInfo n | throwError "expected a contract or theorem"
    pure (some n)
  let decl := proof.getD n
  let some idx := env.getModuleIdxFor? decl | throwError "expected an imported declaration"
  let kind := if proof.isSome then ``Status.DischargedStageB else ``Status.OpenStageA
  return mkApp4 (mkConst ``StageStatus.mk) (toExpr n) (mkConst kind)
    (toExpr decl) (toExpr env.header.moduleNames[idx.toNat]!)

def entries : Array StageStatus := #[
  stage% FrontendCicErasureSound,
  stage% PerceusRcHeapSound,
  stage% AnfToSsaLoweringSound,
  stage% AllocatorRuntimeHeapSound,
  stage% MiddleEndRegionSound,
  stage% X64UniversalIsaSound,
  stage% Arm64UniversalIsaSound,
  stage% ContainerLoaderSound,
  stage% apex_streaming_delta_daemon_and_reflection_sound,
  stage% apex_multicore_weak_memory_and_hot_splice_sound,
  stage% apex_bidirectional_megaghidra_codec_sound]

def remaining := entries.filter (·.status == .OpenStageA)

/-- Theorems that describe the scope of a stage. A boundary example
can refute a stronger statement with fewer premises. Neither list
supplies an instance or changes the discharge status. -/
structure Evidence where
  results : Array Lean.Name
  boundaries : Array Lean.Name
  deriving Repr

def evidence (contract : Lean.Name) : Evidence :=
  if contract == ``FrontendCicErasureSound then
    ⟨#[``production_int, ``production_data, ``int_negative], #[``tooth_int_cases_heap_tag]⟩
  else if contract == ``PerceusRcHeapSound then
    ⟨#[``Sinter.Perceus.Production.module_sound, ``Sinter.Perceus.Production.compile_budget,
       ``Sinter.Perceus.Production.cutoff_repaired],
     #[``Sinter.Perceus.Production.tooth_shadow, ``Sinter.Perceus.Production.tooth_fixed_budget]⟩
  else if contract == ``AnfToSsaLoweringSound then
    ⟨#[``Sinter.Perceus.AnfSsa.dispatch_join, ``Sinter.Perceus.AnfSsa.pap_run,
       ``Sinter.Perceus.AnfSsa.reuse_run, ``Sinter.Perceus.AnfSsa.tmc_run],
     #[``Sinter.Perceus.AnfSsa.tooth_rc_overflow]⟩
  else if contract == ``AllocatorRuntimeHeapSound then
    ⟨#[``Allocator.alloc_refines, ``Allocator.retain_release, ``Allocator.Example.last_slot],
     #[``Allocator.capacity_trap, ``Allocator.Example.no_slot]⟩
  else if contract == ``X64UniversalIsaSound then
    ⟨#[``emitModuleX64_multifunc_simulates_zellic, ``Cycle.cyclic_simulates,
       ``Example.selected_returns, ``Example.sixth_returns, ``Example.eight_returns,
       ``Example.compare_returns, ``Example.byte_returns, ``Example.word_returns,
       ``Example.second_view_entry],
     #[``Example.stack_mutation, ``Example.mutations]⟩
  else if contract == ``Arm64UniversalIsaSound then
    ⟨#[``loop_simulates_arm, ``count_simulates_arm, ``Compare.body,
       ``Examples.selected_returns, ``Examples.sixth_returns, ``Examples.eight_returns,
       ``Examples.compare_returns, ``Examples.all_comparisons, ``Examples.byte_returns, ``Examples.word_returns,
       ``Examples.second_view_returns, ``Examples.masked_widths, ``Examples.vector_transfer,
       ``Examples.indexed_heap_word, ``Examples.retain_paths],
     #[``Sinter.Cert.IsaSimulation.ArmLimit.no_return]⟩
  else if contract == ``apex_streaming_delta_daemon_and_reflection_sound then
    ⟨#[``Sinter.Daemon.liveDaemon_batch_equiv, ``Sinter.Cert.sinter_decide_sound,
       ``Sinter.Cert.sinter_decide_anf], #[]⟩
  else ⟨#[], #[]⟩

/-- The conditional theorem is the consumer of the open rows. Do not
count it again as an independent proof obligation. -/
def dualSilicon : StageStatus :=
  let row := stage% apex_olean_to_dual_silicon_whole_system_sound
  {row with status := if remaining.isEmpty then .DischargedStageB else .OpenStageA}

open Sinter.Ir Sinter.Frontend Sinter.Perceus Sinter.Cert Sinter.Backend Sinter.Object
open RcSound

/-- Mutation tests are kernel theorems with explicit positive controls. -/
local macro "#tooth " id:ident " : " t:term " := " prf:term : command =>
  `(theorem $id : $t := $prf)

set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

#tooth byte_change :
    ∃ a, compileMachKEnvToCertifiedNative apexSlab apexEntry = .ok a ∧
      0 < a.x64Code.size ∧ checkNativeModuleX64 a.ir a.x64Code a.x64Witness = true ∧
      checkNativeModuleX64 a.ir (flipFirst a.x64Code) a.x64Witness = false ∧
      X64.emitModuleX64 a.ir ≠ some (flipFirst a.x64Code,a.x64Witness) := by
  obtain ⟨a,built,live,good,bad⟩ := tooth_apex_x64_byte_refused
  refine ⟨a,built,live,good,bad,fun emitted => ?_⟩
  have positive := X64.emitModuleX64_sound emitted
  rw [bad] at positive
  cases positive

namespace Rewrite
open CicErasureSim.Examples

/-- Keep source, target, rule and equality type. Remove just the proof. -/
def forged : KEnv := { multi with decls := multi.decls.map fun
  | .thm name levels ty _ => .axiomDecl name levels ty
  | d => d }

#tooth axiom_rewrite :
    checkCone multi mainName = true ∧ ConePure multi mainName ∧
    checkCone forged mainName = false ∧ ¬ ConePure forged mainName := by
  have good : checkCone multi mainName = true := by decide +kernel
  refine ⟨good,checkCone_sound good,by decide +kernel,fun h => ?_⟩
  exact h.declarations (.axiomDecl proofName [u] theoremTy) (by decide +kernel)

end Rewrite

namespace Publication
open Sinter.Memory Sinter.Memory.Protocol Sinter.Memory.Protocol.Tests

/-- In the protocol alphabet .wr is an atomic write without release.
The reader acquires precisely the zero header and still sees old layout. -/
def relaxed : Protocol.Graph (Fin 5) :=
  { header false with ev := fun i =>
    if i = 2 then { ((header false).ev i) with kind := .wr } else (header false).ev i }

#tooth relaxed_promotion :
    Audit.ops Runtime.procPromoteSharedIdx = some [.store .release 0 0] ∧
      Concurrent.Promotion .release ∧ ¬ Concurrent.Promotion .relaxed := by
  have valid : Valid relaxed Fin.val (fun i => if (relaxed.ev i).tid = 0 then
      i.val + 8 else i.val) := by check_table
  refine ⟨Audit.tracing.1,Concurrent.promotion,fun h => ?_⟩
  have hb := h relaxed valid.weak 1 2 3 4 33792 0
    ⟨rfl,by decide⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl,rfl⟩ ⟨rfl,rfl⟩ ⟨rfl,by decide⟩
  have bad := (valid.bound hb).2
  exact (by decide : ¬(9 < 4)) bad

open Memory.Litmus in
#tooth missing_isb :
    FreshFetch (splice 0) 1 10 ∧ IfetchConsistent (splice 3) ∧ ¬ FreshFetch (splice 3) 1 10 := by
  refine ⟨⟨fresh_splice.2.1,fun _ old => hotSplice_ifetch_coherent fresh_splice.1 synchronized old⟩,
    stale_without_isb.1,fun h => ?_⟩
  exact h.2 0 ⟨0,⟨rfl,by constructor <;> decide⟩,⟨rfl,by constructor <;> decide⟩,by decide⟩
    stale_without_isb.2

end Publication

open Core.Delta Memory.Litmus

def start : Snapshot := fresh ⟨#[.input 0,.input 1],[]⟩

def turn (e : Core.Delta.Expr) : SpliceTurn Ins :=
  ⟨.updateDecl 0 e,0,splice 0,1,10,fun i => if i = 1 then some (build (Core.Delta.key [] e)) else none⟩

def first := turn (.add (.input 0) (.lit 3))
def second := turn (.mul (.input 0) (.lit 7))

private theorem lastPatch : ∀ w, (splice 0).g.W w → ((splice 0).g.ev w).addr = (splice 0).pc 10 →
    w = 1 ∨ (splice 0).g.co w 1 := by
  have cases' : ∀ w, (splice 0).g.W w → ((splice 0).g.ev w).addr = (splice 0).pc 10 →
      w = 1 ∨ w = 0 := by unfold Memory.ImmExec.W Memory.ImmExec.isK; decide +kernel
  intro w wr pc
  rcases cases' w wr pc with h|rfl
  · exact .inl h
  · exact .inr ⟨0,⟨rfl,by constructor <;> decide⟩,⟨rfl,by constructor <;> decide⟩,by decide⟩

private theorem publish (s : Snapshot) (e : Core.Delta.Expr)
    (existsRow : 0 < s.graph.decls.size) (rules : s.graph.rules = []) :
    Published {} s (turn e) := by
  refine ⟨fresh_splice.1,⟨synchronized⟩,lastPatch,rfl,build (Core.Delta.key [] e),?_,rfl,?_⟩
  · simp [turn,liveLog,flatten,patch,existsRow,rules]
  · rw [Snapshot.current]
    simp [applyEdit,turn,stream_graph,flatten,edit,Core.Delta.compile,
      Array.getElem?_setIfInBounds_self,rules,existsRow]

theorem two_publications :
    Resumed {} start first ∧ Resumed {} (applyEdit {} start first.edit) second ∧
    StreamSound {} start [first.edit,second.edit] ∧
    Core.Omni.Exec Core.Omni.observe (observeProgram {} start [first,second]) ()
      (nextSnapshot {} start [first,second]) () ⟨[.observe 0,.observe 0],0⟩ := by
  exact ⟨published_resumes (publish start _ (by decide) rfl),
    published_resumes (publish _ _ (by decide +kernel) rfl),streamSound ..,observe_exec ..⟩

def windows : List Codec.Window := [[0xa8,1,0x75,4],[0x4c,0x8b,0x64,0xf3,24]]

#tooth trailing_byte :
    (windows.mapM (Codec.decode .x64)).isSome = true ∧
    (Codec.decode .x64 [0x4c,0x8b,0x64,0xf3,24,0]).isNone = true := by decide +kernel

theorem codec_trace :
    ∃ rs : List Core.SRegion, rs.mapM (Codec.encode .x64) = some windows ∧ Replay (Codec.Meaning .x64) windows rs := by
  obtain ⟨rs,h⟩ := Option.isSome_iff_exists.mp trailing_byte.1
  have c := apex_bidirectional_megaghidra_codec_sound .x64 windows rs
  exact ⟨rs,c.1.mp h,c.2 h⟩

/-! ## Constructive boundary witnesses -/

open LogicalRelation.Example in
theorem scalar_input (x : UInt64) (hx : x.toNat < 2^63) :
    PackedArgs [.scalar x] [tagScalar x] localHeap := by
  refine ⟨fun _ => 128,⟨borrow_ok.1,?_,?_⟩,?ar⟩
  · intro i j live
    exact False.elim (live (by simp [encodeArgs,encodeVal,RcHeap.getCell]))
  · intro i n pl h
    simp [encodeArgs,encodeVal,RcHeap.getCell] at h
  case ar => exact ⟨.inl ⟨.inl hx,rfl⟩,trivial⟩

def twiceCall (x : UInt64) : Call :=
  ⟨⟨[.core (.scalar x)],.core (.scalar (x+x))⟩,[.scalar x],[tagScalar x],
    LogicalRelation.Example.localHeap⟩

open Functional.Twice in
theorem two_calls (p : AnfModule) :
    ConePure env name ∧ (compileKernelToAnf env name).toOption.isSome = true ∧
    ∀ c ∈ [twiceCall 7,twiceCall 19], c.valid env name p := by
  refine ⟨checkCone_sound (by decide +kernel),by decide +kernel,?_⟩
  intro c hc
  rcases List.mem_cons.mp hc with rfl|hc
  · exact ⟨.kernel (fuel := 32) (us := []) (xs := [.scalar 7])
        (fn := ((CicErasureSim.decode env (.const name [])).toOption.getD ⟨.erased,[]⟩)) rfl rfl rfl,
      .cons (.core (.scalar _)) .nil,scalar_input _ (by decide)⟩
  · obtain rfl := List.mem_singleton.mp hc
    exact ⟨.kernel (fuel := 32) (us := []) (xs := [.scalar 19])
        (fn := ((CicErasureSim.decode env (.const name [])).toOption.getD ⟨.erased,[]⟩)) rfl rfl rfl,
      .cons (.core (.scalar _)) .nil,scalar_input _ (by decide)⟩

/-- Check the real RC pass on a boxed update including a reuse hit.
The linked recursive list worker also executes on physical arena bytes. -/
theorem runtime_executions :
    PureWf pureRbModule ∧
    (∃ xs v r h bound, evalPureModule 32 pureRbModule xs = some v ∧
      (∀ k ≥ bound, evalRcModule k (perceusCompileModule pureRbModule) xs = .ok (r,h)) ∧
      ValRel h r v ∧ Exact h r ∧
      ∃ h48, evalRcModule 48 (perceusCompileModule pureRbModule) xs = .ok (.ptr 0,h48) ∧ h48.reuseHits = 1) ∧
    checkModuleWf (linked (perceusCompileModule Tmc.mapSucc)) = true ∧ Tmc.mapWitness = true := by
  obtain ⟨checked,eval,rc⟩ := rbInsert_ok
  obtain ⟨r,h,bound,stable,value,counts⟩ := RcSound.sound checked eval
  refine ⟨?_,⟨_,_,r,h,bound,eval,stable,value,counts,_,rc,rfl⟩,
    Tmc.mapSsa_wf,tmc_list_map_constant_stack_witness⟩
  · simp [PureWf,pureRbModule,pureRbInsertDecl]
    decide +kernel

/-- One concrete call through the premises of both lowering and physical
heap safety. This argument takes the nonzero branch of a two-way split. -/
def choose : AnfModule :=
  ⟨[{name := "choose",params := [(0,.owned)], body :=
    .ifScalar (.var 0) (.ret (.var 0)) (.ret (.scalar 99))}],0⟩

open LogicalRelation.Example in
theorem linked_call :
    PureWf choose ∧ evalPureModule 8 choose [.scalar 7] = some (.scalar 7) ∧
    PackedArgs [.scalar 7] [tagScalar 7] localHeap ∧
    (∃ h, evalRcModule 16 (perceusCompileModule choose) [.scalar 7] = .ok (.scalar 7,h)) ∧
    ∃ r : Run, r.args = [tagScalar 7] ∧ r.initial = localHeap ∧
      r.result = .answer (tagScalar 7) ∧ r.exec (linked (perceusCompileModule choose)) := by
  refine ⟨?_,rfl,scalar_input _ (by decide),⟨{},rfl⟩,?run⟩
  · simp [PureWf,choose]
    decide +kernel
  case run =>
    let m := linked (perceusCompileModule choose)
    have ok : (match evalModule 24 m [tagScalar 7] localHeap.views with
      | some (.returned v _ _) => v == tagScalar 7
      | _ => false) = true := by unfold m; decide +kernel
    cases h : evalModule 24 m [tagScalar 7] localHeap.views with
    | none => rw [h] at ok; cases ok
    | some o =>
      rw [h] at ok
      cases o with
      | returned v mem log =>
        obtain rfl := beq_iff_eq.mp (show (v == tagScalar 7) = true from ok)
        exact ⟨⟨_,_,24,mem,log,.answer _⟩,rfl,rfl,rfl,h⟩
      | _ => cases ok

/-- Four ObservePts, a masked store, and an inter-procedure tail jump.
The optimized run has to return the same value and memory within 48 steps. -/
def loopOutput (o : StepOutcome) : Bool :=
  match o with
  | .returned v mem snaps => v == 1060 && Ir.Slab.baReadU64LE mem[0]!.bytes 24 == 60 &&
      snaps.length == 4
  | _ => false

theorem multiblock :
    ∃ o, evalModule 48 sampleTailLoopModule [3] #[sampleArena0] = some o ∧
      evalModule 48 (checkedMiddleEnd sampleTailLoopModule) [3] #[sampleArena0] = some o ∧
      loopOutput o = true ∧
      (∃ x wx, X64.emitModuleX64 sampleTailLoopModule = some (x,wx) ∧
        checkNativeModuleX64 sampleTailLoopModule x wx = true) ∧
      ∃ a wa, Arm64.emitModuleArm64 sampleTailLoopModule = some (a,wa) ∧
        checkNativeModuleArm64 sampleTailLoopModule a wa = true := by
  have run := sampleTailLoopModule_eval
  have hx := sampleTailLoop_x64_certified
  have ha := sampleTailLoop_arm64_certified
  cases h : evalModule 48 sampleTailLoopModule [3] #[sampleArena0] with
  | none => rw [h] at run; cases run
  | some o =>
    rw [h] at run
    refine ⟨o,rfl,((middleEnd.preserve 0 sampleTailLoopModule_wf).2 _ _ o).1 _ h,?_,?_,?_⟩
    · cases o <;> exact run
    · cases he : X64.emitModuleX64 sampleTailLoopModule with
      | none => rw [he] at hx; cases hx
      | some pair =>
        obtain ⟨x,wx⟩ := pair
        exact ⟨_,_,rfl,X64.emitModuleX64_sound he⟩
    · cases he : Arm64.emitModuleArm64 sampleTailLoopModule with
      | none => rw [he] at ha; cases ha
      | some pair =>
        obtain ⟨a,wa⟩ := pair
        exact ⟨_,_,rfl,Arm64.emitModuleArm64_sound he⟩

/-- A producer of the actual file-backed premise. This fixture exercises
packaging only. Stand-in launch slots are never called by this SSA loop. -/
def loopImages :=
  let cfg : Elf64Exe.Launch := ⟨1,.scalar,0,0,0,0,0,none⟩
  buildImages sampleTailLoopModule cfg cfg #[] #[]

/-- The same multi-block run can be submitted to both universal classes
without a CLI wrapper or an argument-count side condition. -/
theorem raw_mappings :
    ∃ x wx a wa o, checkModuleWf sampleTailLoopModule = true ∧
      X64.emitModuleX64 sampleTailLoopModule = some (x,wx) ∧
      Arm64.emitModuleArm64 sampleTailLoopModule = some (a,wa) ∧
      XMapping x wx.funcs[sampleTailLoopModule.entryFunc.toNat]!.entryOff xBase x ∧
      AMapping a wa.funcs[sampleTailLoopModule.entryFunc.toNat]!.entryOff aBase a ∧
      LogicalRelation.Isolated #[sampleArena0] ∧
      evalModule 48 sampleTailLoopModule [3] #[sampleArena0] = some o ∧ loopOutput o = true := by
  obtain ⟨o,run,_,out,⟨x,wx,hx,_⟩,a,wa,ha,_⟩ := multiblock
  refine ⟨x,wx,a,wa,o,sampleTailLoopModule_wf,hx,ha,.raw,.raw,?_,run,out⟩
  intro i v h
  obtain ⟨lt,rfl⟩ := Array.getElem?_eq_some_iff.mp h
  have hi : i = 0 := by simpa using lt
  subst i
  refine ⟨sampleArena0_wf,by change sampleArena0.basePtr.toNat + sampleArena0.bytes.size ≤ 2^64; decide +kernel,?_⟩
  intro j u h ne
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp h
  exact False.elim (ne (by simpa [eq_comm] using lt))

open Elf64Exe in
theorem static_image :
    let launch : Launch := ⟨1,.scalar,0,4,4,4,4,none⟩
    let code := ByteArray.mk #[0x48,0x89,0xf0,0xc3,0xc3]
    ∃ img, writeStandaloneElf64Exe launch code = some img ∧ ElfLayout img code launch := by
  intro launch code
  have live : (writeStandaloneElf64Exe launch code).isSome = true := by
    unfold launch code
    decide +kernel
  obtain ⟨img,ok⟩ := Option.isSome_iff_exists.mp live
  exact ⟨img,ok,(containers.static ok).1⟩

/-- The dynamic loaders parse two real exports on both architectures. -/
theorem host_images :
    ElfAudit Elf64Host.sampleHostSo ∧ DarwinAudit MachO64Host.sampleHostDylib := by
  exact ⟨elfAuditOfCheck _ _ Elf64Host.sampleHostSo_standalone_valid,
    darwinAuditOfCheck _ _ _ MachO64Host.sampleHostDylib_standalone_valid⟩

/-- Exercise both the unbounded source rules and the nested argument ABI.
All limbs are retained, including high bits past the machine word. -/
theorem value_domain (n : Nat) (i : Int) (s : String) (ds : List AnfFunDecl) :
    Runtime.BigNat.toNat (Runtime.BigNat.digits n) = n ∧
    MathEval {} [.nat n] (.app (.app (.const (.mkStr2 "Nat" "mul") []) (.bvar 0)) (.bvar 0))
      (.nat (n*n)) ∧
    ∃ xs, Arguments ds [.nat n,.int i,.array [.string s,.nat n]] xs := by
  exact ⟨Runtime.BigNat.toNat_digits n,.mul (.var rfl) (.var rfl),_,
    .cons (.nat n) (.cons (.int i) (.cons (.array
      (.cons (.string s) (.cons (.nat n) .nil))) .nil))⟩

open IsaSimulation.ArmLimit in
/-- The concrete counterexample to inferring execution from an emitter
certificate alone. Keeping this visible prevents closing the Arm row
on the strength of byte replay. -/
theorem exclusive_boundary :
    (∃ w, Arm64.emitModuleArm64 fetchAdd = some (image,w) ∧ checkNativeModuleArm64 fetchAdd image w = true) ∧
    evalModule 8 fetchAdd [0,3] #[zeros] = some (.returned 0 #[zeros.writeMasked .w64 0 0 3] []) ∧
    ∀ n, ¬ (read_err (_root_.run n entry) = .None ∧ read_pc (_root_.run n entry) = 0x100) :=
  ⟨emitted,source_returns.2.1,no_return⟩

open Runtime.WorkSteal in
theorem thieves :
    let q := Runtime.WorkSteal.run [.push 7,.push 9,.readTop,.thiefCAS 0 7,.thiefCAS 0 7,.pop]
    q.claimed = [7,9] ∧ (q.claimed ++ liveDequeSlice q).Perm q.issued :=
  ⟨rfl,chaseLev_no_dup_no_loss _⟩

theorem hardware :
    Memory.ImmConsistent sb.graph ∧ Memory.ImmConsistent (mp false).graph ∧
    (∀ c i j, ¬Memory.Race frozen.graph c i j) :=
  ⟨(Concurrent.Hardware.tso SBuffer.replaySB).imm,mp_imm,
    (Memory.perceus_drf frozen_trace.compiled frozen_discipline).1⟩

open Memory.Protocol Memory.Protocol.Tests in
theorem protocols :
    runtime.hb 1 6 ∧ ChaseLev.Claim (message true) 2 1 12 5 ∧ Concurrent.TimelineSafe GPU.cpu :=
  ⟨runtime_handoffs.2.1,initialized_steal.2.2.1,Concurrent.timelineSafe GPU.coherent_round_trip.1⟩

open OleanPlugin in
theorem raw_olean :
    (Source.olean OleanTestBuilder.samplePluginOleanV4).read sampleName = some sampleLeanPlugin ∧
    ConePure sampleLeanPlugin sampleName ∧
    verifyResult (buildLeanDynlibFromOlean OleanTestBuilder.samplePluginOleanV4 sampleName) = true :=
  ⟨by rw [Source.read,samplePluginOleanV4_decodes_eq_sampleLeanPlugin]; decide +kernel,checkCone_sound (by decide +kernel),
    samplePluginOleanV4_compiles_certified⟩

namespace Exchange
open Sinter.Memory Sinter.Memory.Protocol Sinter.Memory.Protocol.Tests

/-- A message-passing run with a relaxed flag. Both graphs use the very
same ordinals for the two writers, reader and initialization. -/
def graphMP : Protocol.Graph (Fin 5) := Tests.graph [
  row .wr (.word 0 0) 0 2 0, row .wr (.word 0 0) 42 0 1,
  row .wr (.word 0 8) 1 0 1, row .rd (.word 0 8) 1 1 1 2,
  row .rd (.word 0 0) 0 1 0 0]

theorem execution : WeakExec graphMP := by
  apply Valid.weak (i := Fin.val) (j := fun i => if (graphMP.ev i).tid = 0 then i.val+6 else i.val)
  check_table

theorem relation : Concurrent.MatchEvents graphMP (mp false).graph id := by
  constructor
  · unfold Protocol.Graph.po ImmExec.po ImmExec.same
    decide +kernel
  · intro i eq
    have impossible : ∀ i, (graphMP.ev i).kind ≠ .rel := by decide +kernel
    exact False.elim (impossible i eq)
  · intro i eq
    have impossible : ∀ i, (graphMP.ev i).kind ≠ .acq := by decide +kernel
    exact False.elim (impossible i eq)
  · have read : ∀ i j, graphMP.rf i j →
        (mp false).graph.rfAt ((mp false).ev j).addr i j := by
      unfold Protocol.Graph.rf ImmExec.rfAt ImmExec.Read ImmExec.R ImmExec.isK Memory.Event.covers
      decide +kernel
    exact fun {i j} rf => ⟨_,read i j rf⟩

theorem arm : Concurrent.Hardware (mp false).graph := by
  refine .arm mp_allowed (compiled_relaxed _ (by decide +kernel) (by decide +kernel)) ?_
  intro x y a p b
  have no : ∀ i j, (mp false).rd i → (mp false).before i j → ¬(mp false).st j := by decide +kernel
  exact False.elim (no x y a p b)

def actions : List Runtime.WorkSteal.Action := [.push 7,.push 9,.readTop,.thiefCAS 0 7,.pop]

theorem combined :
    Concurrent.RuntimeSafe graphMP (mp false).graph id ∧
    (∃ v, Runtime.domainRun Runtime.samplePool Runtime.sampleDomainOps = .ok v ∧ Runtime.DisjointOwned v) ∧
    Resumed {} (applyEdit {} start first.edit) second := by
  have installed : ∀ pre t rest, [first,second] = pre ++ t :: rest →
      Published {} (nextSnapshot {} start pre) t := by
    intro pre t rest eq
    cases pre with
    | nil =>
      cases eq
      exact publish start _ (by decide) rfl
    | cons x xs =>
      cases xs with
      | nil =>
        cases eq
        exact publish (applyEdit {} start first.edit) _ (by decide +kernel) rfl
      | cons y ys =>
        simp at eq
  obtain ⟨runtimeSafe,_,domains,_,_,_,rows⟩ :=
    apex_multicore_weak_memory_and_hot_splice_sound arm execution relation actions
      Runtime.sampleDomainOps {} start [first,second] installed
  refine ⟨runtimeSafe,?_,rows [first] second [] rfl⟩
  have ok := Runtime.sampleDomainOps_eval
  cases run : Runtime.domainRun Runtime.samplePool Runtime.sampleDomainOps with
  | error err => rw [run] at ok; cases ok
  | ok p => exact ⟨p,rfl,(domains _ _ (Runtime.domainInit_safe ..) run).2⟩

end Exchange

end AssuranceLedger
end Sinter.Assurance
