/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.AllocatorRefinement
import Sinter.Assurance.AnfSsaUniversalSim
import Sinter.Assurance.Arm64InferTest
import Sinter.Assurance.Arm64LinkTest
import Sinter.Assurance.Arm64PlacedLoop
import Sinter.Assurance.Arm64UniversalSim
import Sinter.Assurance.CaptureDispatch
import Sinter.Assurance.ClosureExtension
import Sinter.Assurance.ClosureLinkTest
import Sinter.Assurance.ClosureRelocateTest
import Sinter.Assurance.FlatProjection
import Sinter.Assurance.FlatReserve
import Sinter.Assurance.FlatRows
import Sinter.Assurance.FrontendArithmetic
import Sinter.Assurance.FrontendCases
import Sinter.Assurance.FrontendClosure
import Sinter.Assurance.FrontendErased
import Sinter.Assurance.FrontendLiterals
import Sinter.Assurance.FrontendPayloads
import Sinter.Assurance.FrontendPrograms
import Sinter.Assurance.FrontendRecursor
import Sinter.Assurance.FrontendScope
import Sinter.Assurance.FrontendString
import Sinter.Assurance.GraphIdentity
import Sinter.Assurance.GraphLiteral
import Sinter.Assurance.GraphReplay
import Sinter.Assurance.LinkedOwnership
import Sinter.Assurance.LoweringBoundary
import Sinter.Assurance.LoweringCallsSource
import Sinter.Assurance.LoweringControl
import Sinter.Assurance.LoweringEncoding
import Sinter.Assurance.LoweringHeap
import Sinter.Assurance.LoweringScope
import Sinter.Assurance.LoweringWitness
import Sinter.Assurance.LoweringWorkers
import Sinter.Assurance.NativeCalls
import Sinter.Assurance.NativePlacement
import Sinter.Assurance.NativeWitness
import Sinter.Assurance.NativeX64GraphTest
import Sinter.Assurance.NativeX64LinkTest
import Sinter.Assurance.NativeX64StackTest
import Sinter.Assurance.NativeX64Witness
import Sinter.Assurance.OleanArithmetic
import Sinter.Assurance.OleanCallback
import Sinter.Assurance.OpenCallback
import Sinter.Assurance.OpenCapture
import Sinter.Assurance.OpenProjection
import Sinter.Assurance.OwnershipBoundary
import Sinter.Assurance.OwnershipFlat
import Sinter.Assurance.OwnershipPatterns
import Sinter.Assurance.OwnershipWitness
import Sinter.Assurance.OwnershipWorkers
import Sinter.Assurance.PhysicalCow
import Sinter.Assurance.PhysicalDrain
import Sinter.Assurance.PhysicalFailure
import Sinter.Assurance.PhysicalPressure
import Sinter.Assurance.PhysicalReserve
import Sinter.Assurance.PhysicalTrace
import Sinter.Assurance.RealPapWorld
import Sinter.Assurance.RelocationExamples
import Sinter.Assurance.ScalarFlowExamples
import Sinter.Assurance.ScalarLoopExamples
import Sinter.Assurance.ScalarNative
import Sinter.Assurance.ScalarStages
import Sinter.Assurance.ShadowReset
import Sinter.Assurance.StageDomains
import Sinter.Assurance.VerifiedFrontend
import Sinter.Assurance.ThinSource
import Sinter.Assurance.WholeSystemSpec
import Sinter.Assurance.WorkerResultsTest
import Sinter.Assurance.X64UniversalSim
import Sinter.Cert.OpenWorldMany
import Sinter.Cert.ThinMask
import Sinter.Cert.RelocationLink
import Sinter.Object.ThinLink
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

open Erasure in
#tooth recursive_join :
    (∃ p rc, compileKernelToAnf digitsEnv digitsName = .ok (p,rc) ∧ PureWf p ∧
      evalPureModule 128 p [.scalar 4] = some (.scalar 10123)) ∧
    ¬ (∀ {env name p rc}, ConePure env name →
      compileKernelToAnf env name = .ok (p,rc) → Nonrecursive.wf p) := by
  obtain ⟨_,p,rc,compiled,run,wf,_⟩ := tooth_recursive_join
  exact ⟨⟨p,rc,compiled,wf,run⟩,join_obstruction⟩

open Erasure in
#tooth erased_telescope :
    CicSemantics ignoreType ignoreName ⟨[],.core (.nat 42)⟩ ∧
    CicSemantics ignoreType ignoreName ⟨[],.nat 42⟩ ∧ ¬ UnmaskedSimulation := by
  obtain ⟨_,_,kernel,math,_⟩ := tooth_erased_arity
  exact ⟨kernel,math,arity_obstruction⟩

#tooth procedure_table :
    TableFits ReturnRoot.rc ∧ ¬ TableFits (perceusCompileModule (manyReturns 65536)) ∧
    ¬ (∀ p, PureWf p → checkModuleWf (linked (perceusCompileModule p)) = true) := by
  refine ⟨TableFits.of_wf ReturnRoot.wf,?_,lowering_capacity_obstruction⟩
  rw [TableFits,overflow_sentinel 65536 (by decide)]
  simp

open Placement in
#tooth native_placement :
    (∃ vs : Arenas, LogicalRelation.Isolated vs ∧ 0 < vs.size ∧
      x64 xBase ⟨#[0xc3]⟩ ⟨#[0xc3]⟩ [1,2,3,4,5,6] vs 4096 4128 0x11ff8 ∧
      arm64 aBase ⟨#[0xc0,3,0x5f,0xd6]⟩ ⟨#[0xc0,3,0x5f,0xd6]⟩ [1,2,3,4,5,6,7,8]
        vs 4096 4128 0x20000) ∧
    ¬ UnplacedX64 ∧ ¬ UnplacedArm64 :=
  ⟨⟨_,separated_calls.1,by decide,separated_calls.2⟩,x64_collision,arm64_collision⟩

open Lowering Scalar.Checks in
#tooth scalar_guard :
    let n := 0x8000000000000000
    ∀ k ≥ 12, returnedWord (evalModule k (image (guardProgram n)) [] #[]) = some (tagScalar 42) ∧
      returnedWord (evalModule k (image (guardProgram (Scalar.payload n))) [] #[]) =
        some (tagScalar 7) := by
  obtain ⟨good,bad⟩ := tooth_guard.2.2.2 #[]
  exact fun _ le => ⟨eval_stable good le,eval_stable bad le⟩

open Erasure Erasure.Production in
#tooth signed_range :
    let lo : Int := -(2^61)
    let hi : Int := 2^61
    CicSemantics signedEnv root ⟨[.int lo,.int 0],.int (lo+0)⟩ ∧
    ¬ MathEval signedEnv [.int 1,.int (hi-1)]
      (op2 "Int" "add" (.bvar 1) (.bvar 0)) (.int hi) ∧
    ¬ UnboundedSimulation := by
  intro lo hi
  have low : Erasure.Fits lo := by unfold Erasure.Fits lo; decide
  have zero : Erasure.Fits 0 := by unfold Erasure.Fits; decide
  exact ⟨(signed lo 0 low zero (by simpa using low) (.cons (.int _) (.cons (.int _) .nil))).1,
    fun ev => (Int.lt_irrefl hi) (sum_fits ev).2,signed_obstruction⟩

/-- Check the parameter of a worker even when the entry does not call it. -/
def worker (rep : SlotRep) : AnfModule :=
  ⟨[{name := "main",params := [],body := .ret (.scalar 0)},
    {name := "worker",params := [(3,.owned)],body := .ret (.var 3),
     signature := {slots := [(3,rep,false)]}}],0⟩

open Lowering in
#tooth scalar_abi :
    PureWf (single (.ret (.scalar 0))) ∧ checkModuleWf (image (single (.ret (.scalar 0)))) = true ∧
    ScalarABI (worker .tagged63) ∧ ¬ ScalarABI (worker .v128) ∧ ¬ ScalarABI (worker (.rawWord 64)) ∧
    PureScope vector ∧ ¬ PureWf vector ∧
    ¬ (∀ p, PureScope p → TableFits (perceusCompileModule p) → checkModuleWf (image p) = true) := by
  have shape : Simple {name := "main",params := [],body := .ret (.scalar 0)} := .constant _
  have grammar := simple_stages (p := single (.ret (.scalar 0))) (by decide)
    (fun d hd => (List.mem_singleton.mp hd).symm ▸ shape)
  obtain ⟨scope,_,size,bound,_,bad⟩ := tooth_vector
  refine ⟨grammar.1,?_,rfl,by unfold ScalarABI; decide,by unfold ScalarABI; decide,scope,
    fun wf => Bool.noConfusion (show false = true from wf.2),?_⟩
  · rw [image,linked_wf_suffix]; witness_refl
  · intro accept
    have pos : 0 < (image vector).funcs.size := by rw [size]; omega
    exact Bool.noConfusion ((accept _ scope ⟨pos,bound⟩).symm.trans bad)

open Lowering in
#tooth tagged_intermediate :
    TaggedSteps (perceusCompileModule (addition 0x7ffffffffffffffe 1)) [] ∧
    PureWf carry ∧ TableFits (perceusCompileModule carry) ∧
    ¬ TaggedSteps (perceusCompileModule carry) [] ∧
    ¬ (∀ {p xs v h k args w}, PureWf p → TableFits (perceusCompileModule p) →
       evalRcModule k (perceusCompileModule p) xs = .ok (v,h) → PackedArgs xs args w →
       ∃ r : Run, r.args = args ∧ r.initial = w ∧ r.exec (image p)) := by
  obtain ⟨wf,ok,_,run,pack,bad⟩ := tooth_carry
  have cap := TableFits.of_wf ok
  refine ⟨addition_range _ _ (by decide),wf,cap,carry_out_of_range,?_⟩
  intro lower
  obtain ⟨r,eq,_,exec⟩ := lower wf cap run pack
  exact bad r eq exec

open HeapSim HeapSim.Boundary in
#tooth formatted_limit :
    PackedArgs [] [] ready ∧ Allocator.limit ready.heap = ready.heap.byteLen ∧
    PackedImage [] [] blank ∧ ¬ PackedArgs [] [] blank ∧ ¬ UnformattedHeap := by
  have ok := Lowering.packed_nil ready_ok.1 ready_ok.2
  exact ⟨ok,packed_limit ok,HeapSim.Boundary.packed,unformatted,missing_limit⟩

open HeapSim HeapSim.Pressure Allocator.Example in
#tooth retry_edge :
    let w := Boundary.pair (Allocator.Example.compact false) work
    PackedArgs [] [] w ∧
    ∃ log, let r : Run := ⟨[37,0],w,256,w.views,log,.outOfMemory⟩
           r.exec code ∧ r.safe code ∧ (∀ v h, r.decoded v h) ∧ ¬ r.safeWith code staleEdge := by
  intro w
  have ok : LogicalRelation.HeapOK w := Boundary.pair_ok (n := 11) rfl (by decide +kernel)
  have limit : HeapLimit w := by unfold HeapLimit w; decide +kernel
  have empty : Allocator.exhausted w.heap work 0 true := by unfold Allocator.exhausted w; decide +kernel
  exact ⟨Lowering.packed_nil ok limit,safe_failure ok limit rfl 37 empty⟩

open OwnershipBoundary in
#tooth scoped_names :
    (∃ r h, Owned (perceusCompileModule (freshenModule hidden)) fieldArgs (.scalar 7) r h) ∧
    ¬ (∀ {p xs v k}, LexicalScope p → evalPureModule k p xs = some v →
      ∃ r h, Owned (perceusCompileModule p) xs v r h) ∧
    ¬ (∀ {p xs v k}, LexicalScope p → (∀ d ∈ p.funcs, NoShadowDecl d = true) →
      evalPureModule k p xs = some v → ∃ r h, Owned (perceusCompileModule p) xs v r h) :=
  ⟨tooth_domains.2.2.2.2.2,hidden_owner_obstruction,repeated_label_obstruction⟩

open Lowering in
#tooth scalar_results :
    PureWf (Lowering.Literal.source 42) ∧ checkModuleWf (image (Lowering.Literal.source 42)) = true ∧
    ¬ PureWf Boundary.snapshot ∧
    ¬ (∀ p, SignatureOnly p → TableFits (perceusCompileModule p) → checkModuleWf (image p) = true) :=
  ⟨(Lowering.Literal.valid 42).1,(Lowering.Literal.valid 42).2.2.2.2,Boundary.tooth_snapshot.2.1,Boundary.wf_obstruction⟩

def evidence (contract : Lean.Name) : Evidence :=
  if contract == ``FrontendCicErasureSound then
    ⟨#[``Erasure.Realized.returns, ``Observed.apply, ``Observed.calls, ``Observed.field,
       ``Observed.nat, ``ReturnedValue.project_calls, ``Erasure.Fold.stages, ``Erasure.Fold.event,
       ``Erasure.Fold.evaluate, ``Erasure.Cases.Program.realized,
       ``Erasure.Cases.Program.natOwnership, ``Erasure.Cases.pred_stages,
       ``Erasure.Cases.opt_stages, ``Erasure.Cases.square_stages, ``Erasure.Cases.pack_stages,
       ``Erasure.Closure.Program.returns, ``Erasure.Production.Capture.stages,
       ``Erasure.Production.Capture.invoke, ``Erasure.Closure.Inlined.realized,
       ``Erasure.Production.Capture.local_stages, ``ClosureLink.Arrow.apply,
       ``ClosureLink.Arrow.transport, ``ClosureLink.Equivalent.arrow,
       ``ClosureLink.simplify_agreement, ``ClosureLink.Iterate.linked,
       ``ClosureLink.Iterate.compiled, ``ClosureLink.Iterate.open_call,
       ``Project.recognizes_sound, ``Project.Package.event,
       ``Arithmetic.Package.realized, ``Arithmetic.Package.evaluate, ``Arithmetic.Package.trace,
       ``Arithmetic.Dictionary.precedence, ``ClosureLink.Export.apply,
       ``ClosureLink.Export.invoke, ``ClosureLink.Separate.reusable,
       ``ClosureLink.Separate.nested, ``ThinProjection.sourceCost_sound,
       ``ThinProjection.FromSource.event,
       ``erasure_iff, ``Erasure.Production.typeId_compiles,
       ``Erasure.Production.typeId_realized, ``Erasure.Production.typeId_event,
       ``Erasure.NaturalProgram.realized, ``Erasure.NaturalProgram.stages,
       ``Erasure.Production.calc_stages, ``Erasure.Production.str_compiles,
       ``Erasure.Production.str_realized, ``Erasure.Production.str_owned,
       ``Project.realized,
       ``Erasure.invoke_mask_prefix, ``Erasure.masked_core, ``Erasure.Production.sum_fits,
       ``frontend_hygiene, ``frontend_owned, ``frontend_control_owned, ``Literal.natural, ``Literal.utf8,
       ``production_int, ``production_data, ``int_negative,
       ``Erasure.lexical, ``Erasure.hygienic, ``Erasure.distinct, ``Erasure.parameters, ``Erasure.entry_of_run, ``Erasure.scoped_iff,
       ``Erasure.fresh_arity, ``Erasure.Renames.rhs_scope, ``Erasure.Renames.body_scope,
       ``Erasure.Renames.arms_scope, ``Erasure.fresh_scope, ``Erasure.freshen_wf,
       ``Erasure.runtime_frame, ``Erasure.kernel_spine, ``Erasure.nat_rep, ``Erasure.nat_unique,
       ``Erasure.Binary.eval, ``Erasure.Emits.source, ``Erasure.Emits.scope, ``Erasure.Emits.simulate,
       ``Invoke.mask_length, ``Erasure.dependent_mask, ``Erasure.invoke_body, ``Erasure.argument_length, ``Erasure.argument_reads,
       ``Erasure.math_spine, ``Erasure.workers_wf, ``Erasure.production_math,
       ``Erasure.append_argument, ``Erasure.read_argument, ``Erasure.replace_argument,
       ``Erasure.Production.programs, ``Erasure.Production.pack_some, ``Erasure.Production.cases_some,
       ``Erasure.Production.cases_none, ``Erasure.Production.utf8_size,
       ``Erasure.Production.array_push, ``Erasure.Payload.rep, ``Erasure.Payloads.args,
       ``Erasure.array_read, ``Erasure.array_write, ``Erasure.Production.utf8,
       ``Erasure.Production.push, ``Erasure.Production.compute, ``Erasure.Production.signed,
       ``Erasure.Production.nat_cases, ``Erasure.Production.recursor],
     #[``Arithmetic.Dictionary.tooth_override, ``ClosureLink.Extension.after_append,
       ``ClosureLink.Separate.stale_target,
       ``Erasure.Production.Capture.reference_obstruction, ``ClosureLink.Iterate.rejects_once,
       ``Erasure.Production.rawMath_obstruction, ``Erasure.Production.dense_obstruction,
       ``recursive_join, ``erased_telescope, ``signed_range,
       ``tooth_int_cases_heap_tag,
       ``Erasure.tooth_recursive_join, ``Erasure.join_obstruction, ``Erasure.tooth_erased_arity, ``Erasure.arity_obstruction,
       ``Erasure.Production.tooth_signed_overflow, ``Erasure.Production.signed_obstruction,
       ``tooth_closure_proof_slot]⟩
  else if contract == ``PerceusRcHeapSound then
    ⟨#[``Sinter.Perceus.RcSound.flatPlan, ``Sinter.Perceus.RcSound.retainRows,
       ``Sinter.Perceus.RcSound.retainFlat, ``Sinter.Perceus.RcSound.flatSound,
       ``Sinter.Perceus.Production.Pending.linear, ``Ownership.Rebuild.rewrite,
       ``Ownership.Pattern.structured, ``Ownership.insert_patterns,
       ``OwnershipPatterns.map_owned, ``OwnershipPatterns.stage_owned,
       ``OwnershipPatterns.build_owned, ``OwnershipPatterns.join_owned,
       ``OwnershipWorkers.snapshot_owned, ``OwnershipWorkers.transfer,
       ``OwnershipWorkers.lanes_transfer, ``OwnershipWorkers.tagged_transfer,
       ``OwnershipWorkers.nullary_transfer, ``OwnershipWorkers.producer_protocol,
       ``OwnershipWorkers.project_owned, ``OwnershipWorkers.adapter_owned,
       ``OwnershipWorkers.distributed_owned, ``OwnershipWorkers.alias_owned,
       ``Sinter.Perceus.Structured.constructed_result,
       ``Sinter.Perceus.Structured.prepare_contify_calls,
       ``OwnershipBoundary.split_return,
       ``OwnershipFlat.transform_owned, ``OwnershipFlat.edit_owned,
       ``OwnershipFlat.pairs_owned, ``OwnershipFlat.repeat_owned, ``Project.accepted,
       ``Sinter.Perceus.Production.Op.touch, ``Sinter.Perceus.Production.Flow.live,
       ``Sinter.Perceus.Production.Flow.linear, ``Sinter.Perceus.Production.Scoped.freshen,
       ``Sinter.Perceus.Production.Scoped.check, ``Sinter.Perceus.Production.covered_sound, ``Owned.of_run,
       ``owned_of_sound, ``Lowering.Simple.check, ``Lowering.simple_stages, ``ReturnRoot.stages,
       ``Sinter.Perceus.RcSound.sound, ``Sinter.Perceus.RcSound.simulation,
       ``Sinter.Perceus.freshenModule_noShadow,
       ``freshen_control_owned, ``control_owned, ``OwnershipExample.structured, ``OwnershipExample.three_paths,
       ``Sinter.Perceus.Production.fold_lt, ``Sinter.Perceus.Production.scan_more,
       ``Sinter.Perceus.Production.arms_more, ``Sinter.Perceus.Production.Ready.join,
       ``Sinter.Perceus.Production.Ready.reindex, ``Sinter.Perceus.Production.Ready.of_perm,
       ``Sinter.Perceus.Production.retained_sub, ``Sinter.Perceus.Production.head_eq,
       ``Sinter.Perceus.Production.head_supply, ``Sinter.Perceus.Production.splitFields,
       ``Sinter.Perceus.Production.letCore, ``Sinter.Perceus.Production.arity_find,
       ``OwnershipExample.pair,
       ``OwnershipExample.two_loans, ``Sinter.Perceus.Production.loanStep,
       ``Sinter.Perceus.Production.Plan.loanCredits, ``Sinter.Perceus.Production.Plan.loanDups,
       ``Sinter.Perceus.Production.Plan.arrangeLoan,
       ``Sinter.Perceus.Production.freshen_control, ``Sinter.Perceus.Production.structured_sound,
       ``Sinter.Perceus.Production.Structured.check, ``Sinter.Perceus.Production.Control.linear,
       ``Sinter.Perceus.Production.Loan.linear, ``Sinter.Perceus.Production.Branches.linear,
       ``Sinter.Perceus.Production.Arm.linear, ``Sinter.Perceus.Production.Ready.new,
       ``Sinter.Perceus.Production.Ready.advance, ``Sinter.Perceus.Production.Ready.bind,
       ``Sinter.Perceus.Production.Ready.sub, ``Sinter.Perceus.Production.Ready.extend,
       ``Sinter.Perceus.Production.Tracks.empty, ``Sinter.Perceus.Production.Tracks.push,
       ``Sinter.Perceus.Production.Tracks.captures_perm, ``Sinter.Perceus.Production.additions,
       ``Sinter.Perceus.Production.supply, ``Sinter.Perceus.Production.join_step,
       ``Sinter.Perceus.Production.jump_step, ``Sinter.Perceus.Production.modes_mem,
       ``Sinter.Perceus.Production.modes_transfer, ``Sinter.Perceus.Production.direct_step,
       ``Sinter.Perceus.Production.tail_step, ``Sinter.Perceus.Production.terminal_ok,
       ``Sinter.Perceus.Production.project_step, ``Sinter.Perceus.Production.return_loan,
       ``Sinter.Perceus.Production.retain_fields, ``Sinter.Perceus.Production.base_perm,
       ``Sinter.Perceus.Production.loan_ok, ``Sinter.Perceus.Production.reset_ok,
       ``Sinter.Perceus.Production.rebuild_step, ``Sinter.Perceus.Production.cancel_step,
       ``Sinter.Perceus.Production.DefaultArm.structured, ``Sinter.Perceus.Production.table_sound,
       ``Sinter.Perceus.Production.marks, ``Sinter.Perceus.Production.formalNames,
       ``Sinter.Perceus.Production.retStep, ``Sinter.Perceus.Production.letStep,
       ``Sinter.Perceus.Production.emitted, ``Sinter.Perceus.Production.Op.check,
       ``Sinter.Perceus.Production.Op.live, ``Sinter.Perceus.Production.peek,
       ``Sinter.Perceus.Production.Plan.arrange, ``Sinter.Perceus.Production.Plan.credits,
       ``Sinter.Perceus.Production.Plan.singleCount, ``Sinter.Perceus.Production.Plan.drops,
       ``Sinter.Perceus.Production.Plan.dups, ``Sinter.Perceus.Production.Plan.transfer,
       ``freshen_owned, ``insert_owned, ``owned_of_checked, ``Sinter.Perceus.RcSound.evalRcModule_prefix,
       ``Sinter.Perceus.Production.Flow.elab, ``Sinter.Perceus.Production.freshen_sound,
       ``Sinter.Perceus.Production.module_sound, ``Sinter.Perceus.Production.compile_budget,
       ``Sinter.Perceus.Production.cutoff_repaired, ``ScalarABI.single, ``ScalarABI.resultSources,
       ``Ownership.Program.structured, ``Ownership.insert, ``Ownership.insert_scalar,
       ``OwnershipBoundary.freshen_insert, ``OwnershipBoundary.insert_remaining,
       ``OwnershipBoundary.unique, ``OwnershipBoundary.no_fault, ``OwnershipBoundary.owned_iff,
       ``OwnershipBoundary.reserve_owned],
     #[``OwnershipPatterns.tooth_cancel, ``OwnershipWorkers.tooth_duplicate_lane,
       ``OwnershipBoundary.tooth_guarded, ``OwnershipFlat.tooth_flat_faults,
       ``Sinter.Perceus.Production.DefaultArm.tooth_nonconstructor, ``OwnershipExample.tooth_capture_order,
       ``Literal.tooth_literals, ``Sinter.Perceus.Production.tooth_shadow,
       ``Sinter.Perceus.Production.tooth_fixed_budget, ``scoped_names, ``OwnershipBoundary.tooth_domains,
       ``OwnershipBoundary.tooth_hidden_owner, ``OwnershipBoundary.hidden_owner_obstruction,
       ``OwnershipBoundary.tooth_repeated_label, ``OwnershipBoundary.repeated_label_obstruction,
       ``OwnershipBoundary.tooth_result_lane, ``OwnershipBoundary.result_lane_obstruction,
       ``OwnershipBoundary.tooth_declared_shape, ``OwnershipBoundary.tooth_low,
       ``OwnershipBoundary.tooth_reserve, ``OwnershipBoundary.tooth_reserve_borrow,
       ``OwnershipBoundary.tooth_reserve_malformed]⟩
  else if contract == ``AnfToSsaLoweringSound then
    ⟨#[``Lowering.Calls.Returns.call, ``Lowering.Calls.Graph.simulate,
       ``Lowering.Calls.Source.graph, ``Lowering.Calls.Source.lower,
       ``Lowering.Calls.shared_runs, ``Lowering.ScalarFlow.Generate.verify_sound,
       ``Lowering.ScalarFlow.Generate.uniform_sound,
       ``Lowering.ScalarFlow.Generate.Combine.verified,
       ``Lowering.ScalarFlow.Generate.Mask.verified,
       ``Lowering.ScalarFlow.Loop.verify_sound, ``Lowering.ScalarFlow.Loop.stride_sound,
       ``Lowering.ScalarFlow.Loop.boundedFold_sound,
       ``Lowering.ScalarFlow.Loop.Examples.verified_checksum, ``RealPap.checked,
       ``RealPap.trace, ``RealPap.caller, ``RealPap.installedArrow, ``RealPap.invokeReturned,
       ``RealPap.callbackAppended, ``RealPap.distinguish,
       ``Lowering.Domain.no_process, ``Lowering.Domain.process_rejected,
       ``Lowering.target_header, ``Lowering.nullary_target,
       ``Lowering.wf_routed_remaining, ``Lowering.tableFits_no_apply,
       ``Lowering.routed_stages, ``Lowering.routed_wf, ``Lowering.Routed.branch_stages,
       ``Lowering.ScalarFlow.Update.step, ``Lowering.ScalarFlow.Plan.source,
       ``Lowering.ScalarFlow.Plan.machine, ``Lowering.ScalarFlow.Entry.simulate,
       ``Lowering.ScalarFlow.Transfer.verified,
       ``Lowering.ScalarFlow.Transfer.in_table, ``Lowering.ScalarFlow.Product.verified,
       ``Lowering.ScalarFlow.Product.entry_iff,
       ``Sinter.Core.NatLoopUnswitch.papWord_steps,
       ``Sinter.Core.NatLoopUnswitch.Plan.hotLayout_papBoxed, ``Project.wf,
       ``Run.entered, ``TableFits.of_wf, ``Sinter.Perceus.AnfSsa.table_layout, ``Lowering.Simple.check,
       ``Lowering.suffix_at, ``Lowering.signature_only, ``Lowering.Domain.nested, ``Lowering.Domain.join_count,
       ``Lowering.Domain.header_count, ``Lowering.Domain.no_return_fields, ``Lowering.Worker.wf,
       ``Lowering.workers_domain, ``Lowering.wf_remaining, ``Lowering.workers_wf, ``Lowering.workers_stages,
       ``Lowering.simple_stages, ``Lowering.addition_range, ``Lowering.Count.physical, ``ReturnRoot.stages,
       ``Lowering.Count.pure_wf, ``Lowering.Between.bind, ``Lowering.Walk.append, ``Lowering.InRange.step,
       ``Lowering.InRange.ret, ``Lowering.InRange.drop, ``Lowering.InRange.bind, ``Lowering.Segment.run,
       ``Lowering.Simulation.walk, ``Lowering.Between.ret, ``Lowering.Between.dropScalar,
       ``Lowering.Between.resume, ``Lowering.simple_decl, ``Lowering.simple_wf, ``Lowering.same_outcome,
       ``Lowering.packed_nil,
       ``linked_layout, ``linked_wf_suffix, ``linked_entry, ``linked_capacity,
       ``Lowering.published, ``Lowering.linked_at, ``Lowering.release_wf, ``Lowering.suffix,
       ``Lowering.simple_single, ``Lowering.simple_table, ``Lowering.decompose, ``Lowering.module_path,
       ``Lowering.Simulation.lower, ``Lowering.Between.simulation, ``Lowering.Between.primitive,
       ``Lowering.Between.call, ``Lowering.Between.tail, ``Lowering.Between.jump,
       ``Lowering.Between.allocate, ``Lowering.Between.reuse, ``Lowering.Between.project,
       ``Lowering.Between.retain, ``Lowering.Between.invoke, ``Lowering.Between.saturate,
       ``Lowering.array_size, ``Lowering.Between.arrayLen, ``Lowering.follow_segment,
       ``Lowering.Count.wf, ``Lowering.Count.lower, ``Lowering.Count.terminates, ``Lowering.Count.executes,
       ``ReturnRoot.wf, ``ReturnRoot.lower, ``Sinter.Perceus.AnfSsa.dispatch_join, ``Sinter.Perceus.AnfSsa.pap_run,
       ``Sinter.Perceus.AnfSsa.reuse_run, ``Sinter.Perceus.AnfSsa.tmc_run,
       ``SafeSteps.remaining, ``Run.replay, ``Run.physical_iff, ``lowering_and_heap_iff,
       ``Lowering.Taggable.guard, ``Lowering.Along.bindLiteral, ``Lowering.Boundary.let_guard_iff,
       ``Lowering.Literal.steps_iff, ``Lowering.Literal.scalar_iff,
       ``Lowering.single_wf, ``Lowering.encoded_tag_iff, ``Lowering.Literal.valid,
       ``Lowering.Literal.safe, ``Lowering.Literal.decoded_iff, ``Lowering.Literal.physical_iff],
     #[``Lowering.Calls.tooth_shared,
       ``RealPap.rejected, ``Lowering.ScalarFlow.Loop.Examples.no_result,
       ``Lowering.Domain.tooth_process,
       ``procedure_table, ``scalar_abi, ``scalar_guard, ``tagged_intermediate, ``Lowering.carry_out_of_range,
       ``tooth_table_capacity, ``overflow_sentinel, ``lowering_capacity_obstruction,
       ``Lowering.tooth_vector, ``Lowering.bounded_wf_obstruction, ``Lowering.tooth_guard,
       ``Lowering.tooth_carry, ``Lowering.checked_execution_obstruction,
       ``scalar_results, ``Lowering.Domain.tooth_join, ``Lowering.Domain.tooth_header,
       ``Lowering.Domain.tooth_read, ``Lowering.Domain.tooth_packet,
       ``Lowering.Domain.tooth_dispatch, ``Lowering.Domain.tooth_runtime_arity, ``Lowering.Domain.tooth_flat_field,
       ``Lowering.Boundary.tooth_snapshot, ``Lowering.Boundary.wf_obstruction,
       ``Lowering.Boundary.tooth_bound_guard, ``Lowering.Boundary.lower_obstruction,
       ``Lowering.Boundary.bound_guard_excluded,
       ``Sinter.Perceus.AnfSsa.tooth_shadow_register, ``Sinter.Perceus.AnfSsa.tooth_rc_overflow]⟩
  else if contract == ``AllocatorRuntimeHeapSound then
    ⟨#[``Allocator.outlined_code, ``Allocator.outlined_scalar, ``Lowering.ScalarSteps.returned,
       ``HeapSim.Projection.well_formed, ``HeapSim.Projection.owned,
       ``HeapSim.Projection.materialized, ``HeapSim.Projection.queued,
       ``HeapSim.Projection.outcome, ``HeapSim.Projection.stages, ``HeapSim.Projection.heap,
       ``HeapSim.BodyFrame.raw, ``HeapSim.Flat.allocate, ``HeapSim.Flat.layout,
       ``HeapSim.Flat.execute, ``HeapSim.Flat.run, ``HeapSim.Flat.stages,
       ``HeapSim.Flat.literal_read, ``HeapSim.Flat.materialize,
       ``HeapSim.Flat.Rows.read, ``HeapSim.Flat.Rows.fallback, ``Project.safe,
       ``Project.physical, ``Project.execute,
       ``SafeSteps.run, ``ReturnRoot.lower_image, ``ReturnRoot.stages, ``Lowering.Count.heap,
       ``Lowering.Count.physical, ``HeapSim.limit_iff, ``HeapSim.packed_limit, ``HeapSim.Boundary.pair_ok,
       ``HeapSim.Boundary.ready_ok, ``HeapSim.Boundary.reserve_range, ``HeapSim.Pressure.safe_failure,
       ``Run.exec_of_safe, ``ReturnRoot.lower, ``Allocator.alloc_refines,
       ``Allocator.retain_release, ``Allocator.Example.last_slot,
       ``Preserved.refl, ``Preserved.trans, ``HeapSim.Shape.refl, ``HeapSim.Shape.trans,
       ``HeapSim.Shape.write, ``HeapSim.Shape.replace, ``HeapSim.arena_update,
       ``HeapSim.capacity, ``HeapSim.unmasked, ``HeapSim.Same.trans, ``HeapSim.Same.read,
       ``HeapSim.byte_get, ``HeapSim.Same.byte, ``HeapSim.byteAt, ``HeapSim.read_byte,
       ``HeapSim.stored_of_reads, ``HeapSim.Same.stored, ``HeapSim.Covers.bounds,
       ``HeapSim.encoded_frame, ``HeapSim.BodyFrame.buffer, ``HeapSim.BodyFrame.words,
       ``HeapSim.encoded_length, ``HeapSim.BodyFrame.payload, ``HeapSim.header_read,
       ``HeapSim.header_add, ``HeapSim.separate, ``HeapSim.reframe, ``HeapSim.Intact.refl,
       ``HeapSim.Intact.write, ``HeapSim.Intact.physical, ``HeapSim.recount_physical,
       ``HeapSim.retain, ``HeapSim.release, ``HeapSim.Slot.fresh, ``HeapSim.at_publish,
       ``HeapSim.incoming_publish, ``HeapSim.Slot.one, ``HeapSim.Slot.old_rc,
       ``HeapSim.Slot.heap, ``HeapSim.Slot.physical, ``HeapSim.Fresh.insert,
       ``HeapSim.words_away, ``HeapSim.Slot.write, ``HeapSim.Slot.stored,
       ``HeapSim.installed_eq, ``HeapSim.Fixed.payload, ``HeapSim.install_fixed,
       ``HeapSim.lease_pop, ``HeapSim.lease_refill, ``HeapSim.Issued.alloc,
       ``HeapSim.reuseCtor, ``HeapSim.remove_cell, ``HeapSim.incoming_perm,
       ``HeapSim.remove_rc, ``HeapSim.remove_heap, ``HeapSim.remove_physical,
       ``HeapSim.work_frame, ``HeapSim.enqueue, ``HeapSim.Drain.leaf_path,
       ``HeapSim.Drain.leaf, ``HeapSim.put_size, ``HeapSim.put_frame, ``HeapSim.put_read,
       ``HeapSim.Data.shape, ``HeapSim.Data.store_away, ``HeapSim.Data.away,
       ``HeapSim.Data.prefix_read, ``HeapSim.Data.image, ``HeapSim.Data.word_data,
       ``HeapSim.Data.payload_init, ``HeapSim.Data.allocate, ``HeapSim.Data.unique,
       ``HeapSim.Data.copy, ``SafeSteps.last, ``SafeSteps.rebase, ``SafeSteps.append,
       ``HeapSim.shape_store, ``HeapSim.private_step, ``HeapSim.prefix_sound,
       ``HeapSim.returned_steps, ``HeapSim.eval_steps, ``HeapSim.successful,
       ``HeapSim.invoke_safe, ``HeapSim.Reserve.array_path, ``HeapSim.Reserve.nat_path,
       ``HeapSim.Reserve.bytes_path, ``HeapSim.Reserve.call, ``HeapSim.Reserve.offset,
       ``HeapSim.Reserve.local_store, ``HeapSim.Reserve.initialized,
       ``HeapSim.Reserve.Header.physical, ``HeapSim.Reserve.run, ``HeapSim.Cow.bytes_ext,
       ``HeapSim.Cow.write_back, ``HeapSim.Cow.word_path, ``HeapSim.Cow.byte_path,
       ``HeapSim.Cow.call, ``HeapSim.Cow.same_store, ``HeapSim.Cow.run,
       ``HeapSim.Chain.sound, ``HeapSim.Chain.answer, ``HeapSim.Chain.failure,
       ``HeapSim.Pair.driver_path, ``HeapSim.Pair.run, ``HeapSim.limit_word,
       ``HeapSim.trap_log, ``HeapSim.exhausted, ``HeapSim.reserve_failure,
       ``HeapSim.Pressure.compact, ``HeapSim.Pressure.regular, ``HeapSim.Pressure.walk_sound,
       ``HeapSim.Pressure.checked, ``HeapSim.Pressure.replay,
       ``HeapSim.Pressure.exhausted_prefix, ``HeapSim.Pressure.continues,
       ``HeapSim.Pressure.predecessor,
       ``Run.replay, ``Run.physical_iff, ``Lowering.Literal.safe, ``Lowering.Literal.decoded_iff,
       ``Lowering.encoded_tag_eq, ``Lowering.answer_run, ``Lowering.Boxed.world_ok,
       ``Lowering.Boxed.packed, ``Lowering.Boxed.valid, ``Lowering.Boxed.steps, ``ScalarArgs.packed,
       ``Lowering.scalar_nil, ``Lowering.scalar_input, ``Lowering.Boxed.tagged_run],
     #[``formatted_limit, ``retry_edge, ``HeapSim.Boundary.unformatted,
       ``Allocator.capacity_trap, ``Allocator.Example.no_slot,
       ``HeapSim.Boundary.packed, ``HeapSim.Boundary.reserve_trap, ``HeapSim.Boundary.missing_limit,
       ``HeapSim.Pressure.rejected, ``HeapSim.Pressure.no_safe,
       ``Lowering.Boundary.tooth_wide_literal, ``Lowering.Boundary.heap_obstruction,
       ``Lowering.Boundary.wide_literal_excluded, ``Lowering.Boxed.tooth_boxed_guard,
       ``Lowering.Boxed.encoding_obstruction, ``Lowering.Boxed.boxed_excluded]⟩
  else if contract == ``X64UniversalIsaSound then
    ⟨#[``Native.Incoming.validate_sound, ``Native.Incoming.eight_execution,
       ``Native.Incoming.eight_raw, ``Native.Incoming.accessible_iff,
       ``Native.LinkCall.validate_sound, ``Native.LinkCall.validateDirect_sound,
       ``Native.LinkCall.Example.ordinary_execution, ``ThinProjection.mapped,
       ``ThinProjection.Checked.run, ``ThinProjection.Package.replay,
       ``x64_remaining, ``Native.RegGraph.simulation, ``Native.RegGraph.returnSlot_iff,
       ``Native.RegGraph.validate_sound, ``Native.RegGraph.Loop.certified,
       ``Native.RegGraph.Loop.simulation, ``Native.RegGraph.Loop.stack_arguments,
       ``Built.scalarExecution,
       ``Body.module_path, ``Body.path_checked, ``Body.path_linearScan, ``Body.path_allocated, ``Body.site_step,
       ``Body.Arc.run, ``Body.Exit.run, ``Body.test_edge, ``Body.Progress.refl, ``Body.Progress.trans,
       ``Body.Inv.restrict, ``Body.program_inv, ``Body.allocated_slot, ``Body.simulates_emitBodySlot,
       ``Body.Inv.control, ``Body.control_progress, ``Cycle.pins_of_writes, ``Cycle.header_cert,
       ``Cycle.cond_cert, ``Cycle.dec_cert, ``Cycle.add_cert, ``Cycle.back_cert,
       ``Cycle.iteration, ``Cycle.checked_iteration,
       ``Body.Transfer.jump, ``Body.Transfer.models, ``Body.conditional_source, ``Body.Path.lift,
       ``Body.Path.resume, ``Body.Path.entry, ``Body.start_size,
       ``Native.Chain.bound, ``Native.Move.lift, ``Native.Rules.run, ``Native.Entry.run,
       ``Native.Footprint.pure, ``Native.Footprint.raise, ``Native.Path.one, ``Native.Path.trans,
       ``Native.Path.raise, ``Native.Path.saved, ``Native.Path.trace, ``Placement.agree, ``Placement.isolated,
       ``Placement.separated_calls, ``ByteTrace.enumerate, ``ByteTrace.Changes.writes,
       ``ByteTrace.Changes.value, ``ByteTrace.Changes.project, ``ByteTrace.Changes.shape,
       ``Recorded.Accesses.project, ``ByteTrace.Changes.packet_at, ``ByteTrace.Changes.noFull,
       ``ByteTrace.Changes.mem_log, ``ByteTrace.Changes.ordered, ``Native.Trace.x86_run, ``Native.X.store,
       ``Native.X.pushed, ``Native.X.move, ``Native.Leaf.entry, ``Native.Leaf.execution,
       ``XExecution.complete,
       ``Native.x64_of_emission, ``XExecution.of_run, ``XExecution.of_path,
       ``Native.Move.invoke, ``Native.Move.ret, ``Native.Move.tail, ``Native.Chain.keep,
       ``Native.framed, ``Native.monitor, ``ByteTrace.projection,
       ``ByteTrace.Changes.reconstruct, ``Recorded.x86, ``Native.Leaf.identity_execution,
       ``Native.X.call, ``Native.X.ret, ``Native.X.tail,
       ``emitModuleX64_multifunc_simulates_zellic, ``Cycle.cyclic_simulates,
       ``Example.selected_returns, ``Example.sixth_returns, ``Example.eight_returns,
       ``Example.compare_returns, ``Example.byte_returns, ``Example.word_returns,
       ``Example.second_view_entry],
     #[``native_placement, ``Placement.overlay_excluded, ``Native.Incoming.tooth_stack_argument,
       ``Placement.x64_collision, ``Example.stack_mutation, ``Example.mutations]⟩
  else if contract == ``Arm64UniversalIsaSound then
    ⟨#[``Native.ArmLoader.validate_graph, ``Native.ArmLoader.validate_sound,
       ``Native.ArmLoader.eight_execution, ``Native.ArmLoader.arithmetic_execution,
       ``Native.ArmLoader.wide_checked, ``Native.ArmLoader.rotate_execution,
       ``Native.ArmLoader.validateLink_sound, ``Native.ArmLoader.backwards_execution,
       ``Native.ArmLoader.forwarded_loop, ``Project.Open.ArmClient.run,
       ``Project.Open.ArmClient.raw,
       ``Native.ArmLoader.Layout.loaded, ``Native.ArmLoader.execution,
       ``Native.ArmLoader.simulate, ``Native.ArmLoader.cycle_checked,
       ``Native.ArmLoader.loop_execution, ``Native.ArmLoader.seven_execution,
       ``Native.ArmLoader.raw_loop,
       ``ArmGraph.module_path, ``ArmGraph.path_checked, ``ArmGraph.site_step, ``ArmGraph.Arc.run,
       ``ArmGraph.resetFrame, ``ArmGraph.composeFrame, ``ArmGraph.arithmetic, ``ArmGraph.loadArgs,
       ``ArmGraph.test_edge, ``ArmGraph.frame_bounds,
       ``Body.Transfer.jump, ``Body.Transfer.models, ``Body.conditional_source, ``Body.Path.lift,
       ``Body.Path.resume, ``Body.Path.entry, ``Body.start_size,
       ``Native.Chain.bound, ``Native.Move.lift, ``Native.Rules.run, ``Native.Entry.run,
       ``Native.Footprint.pure, ``Native.Footprint.raise, ``Native.Path.one, ``Native.Path.trans,
       ``Native.Path.raise, ``Native.Path.saved, ``Native.Path.trace, ``Placement.agree, ``Placement.isolated,
       ``Placement.separated_calls, ``ByteTrace.enumerate, ``ByteTrace.Changes.writes,
       ``ByteTrace.Changes.value, ``ByteTrace.Changes.project, ``ByteTrace.Changes.shape,
       ``Recorded.Accesses.project, ``ByteTrace.Changes.arm, ``ByteTrace.Changes.compiled,
       ``Native.Trace.arm_run, ``Native.A.unchanged, ``Native.A.store, ``AExecution.complete,
       ``Native.arm64_of_emission, ``AExecution.of_run, ``AExecution.of_path,
       ``Native.Move.invoke, ``Native.Move.ret, ``Native.Move.tail, ``Native.Chain.keep,
       ``Native.framed, ``Native.monitor, ``ByteTrace.projection, ``Recorded.arm64,
       ``Native.Example.count_execution, ``Native.A.save, ``Native.A.transfer, ``Native.A.ret,
       ``loop_simulates_arm, ``count_simulates_arm, ``Compare.body,
       ``Examples.selected_returns, ``Examples.sixth_returns, ``Examples.eight_returns,
       ``Examples.compare_returns, ``Examples.all_comparisons, ``Examples.byte_returns, ``Examples.word_returns,
       ``Examples.second_view_returns, ``Examples.masked_widths, ``Examples.vector_transfer,
       ``Examples.indexed_heap_word, ``Examples.retain_paths],
     #[``native_placement, ``Placement.overlay_excluded, ``Native.ArmLoader.mutations,
       ``Native.ArmLoader.rotate_mutation,
       ``Placement.arm64_collision, ``Sinter.Cert.IsaSimulation.ArmLimit.no_return]⟩
  else if contract == ``MiddleEndRegionSound then
    ⟨#[``Sinter.Ir.Liveness.solveLive_eq, ``Sinter.Frontend.EraseM.Lists.runItem_foldl,
       ``middle_equivalence, ``Core.elaborateRegion_ok, ``Core.RegionLower.lower_eval,
       ``Core.RegionLower.middle_forward, ``Core.RegionLower.middle_eval,
       ``checkedMiddleEndFrom_wf, ``apex_wasm_binary_all_inputs], #[]⟩
  else if contract == ``ContainerLoaderSound then
    ⟨#[``Sinter.Object.ThinLink.linkMods_entry, ``LogicalRelation.Verified.merge,
       ``LogicalRelation.Verified.mergeMany, ``LogicalRelation.Verified.close,
       ``LogicalRelation.open_world_link_many_sound, ``LogicalRelation.Example.relay_open,
       ``LogicalRelation.Example.relay_high_bit, ``LogicalRelation.Example.Cycle.runs,
       ``OpenArrow.exactResult, ``OpenArrow.invoke, ``OpenArrow.field, ``OpenArrow.live,
       ``OpenArrow.linked, ``OpenArrow.capture, ``OpenCallback.link, ``OpenCallback.callback, ``OpenCallback.execute,
       ``Project.Open.Export.substitution, ``CaptureDispatch.captured,
       ``Project.Open.Export.verified, ``Project.Open.Export.linked, ``Project.Open.Export.link,
       ``Project.Package.replay, ``Project.Package.trace, ``Lowering.ScalarFlow.Package.execute,
       ``Lowering.ScalarFlow.Generate.Mask.installed,
       ``LogicalRelation.installed_link_sound, ``LogicalRelation.checkInstalled_sound,
       ``LogicalRelation.thinLink_sound, ``LogicalRelation.ThinMask.answer,
       ``LogicalRelation.Calls.observedTail, ``LogicalRelation.observe_tagged,
       ``ThinProjection.client_verified, ``ThinProjection.Route.linked,
       ``ThinProjection.Route.answer, ``ThinProjection.Checked.objects,
       ``Sinter.Cert.Relocation.thinLink_reorder, ``Sinter.Cert.Relocation.values,
       ``Sinter.Cert.Relocation.calls, ``Sinter.Assurance.Relocation.callback,
       ``Sinter.Assurance.Relocation.resumed, ``Sinter.Object.ThinLink.linkMods_standalone,
       ``Sinter.Object.ThinLink.linkMods_linked, ``Sinter.Object.ThinLink.linkMods_size,
       ``Sinter.Object.DwarfUnwind.layout_serial, ``Elf64Exe.writeWithDebug_serial,
       ``Source.compiled, ``Executed.of_safe, ``Executed.deliver, ``Replay.deliver,
       ``Erasure.Realized.execute, ``Executed.graphs_deliver, ``Project.dual,
       ``Project.Identity.installed, ``Immediate.checked, ``Immediate.answer,
       ``elf_layout, ``elf_debug_layout, ``Built.install, ``Built.loaded,
       ``mach_layout, ``Elf64Exe.checkLaunch_sound, ``NativePorts.mach_signature_extent,
       ``NativePorts.mach_signed, ``NativePorts.Darwin.executable_image],
     #[``Sinter.Assurance.Relocation.tooth_wrong_target,
       ``LogicalRelation.Example.Cycle.wrong_reader, ``CaptureDispatch.overflow]⟩
  else if contract == ``apex_streaming_delta_daemon_and_reflection_sound then
    ⟨#[``Sinter.Daemon.liveDaemon_batch_equiv, ``Sinter.Cert.sinter_decide_sound,
       ``Sinter.Cert.sinter_decide_anf], #[]⟩
  else ⟨#[], #[]⟩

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
      rules,existsRow]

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

open HeapSim.Boundary in
theorem scalar_input (x : UInt64) (hx : x.toNat < 2^63) :
    ScalarArgs [.scalar x] [tagScalar x] ready :=
  Lowering.scalar_input ready_ok.1 ready_ok.2 (.inl hx)

def twiceCall (x : UInt64) : Call :=
  ⟨⟨[.core (.scalar x)],.core (.scalar (x+x))⟩,[.scalar x],[tagScalar x],
    HeapSim.Boundary.ready,4096,4096⟩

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
  · refine ⟨?_,rfl⟩
    refine ⟨by decide +kernel,fun d hd => ?_⟩
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨?_,rfl⟩
    simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.mark,AlphaHygiene.scan,
      pureRbInsertDecl,AlphaHygiene.scanArms,AlphaHygiene.scanDefault,BitSet.contains_empty,BitSet.contains_insert]

/-- One concrete call through the premises of both lowering and physical
heap safety. This argument takes the nonzero branch of a two-way split. -/
def choose : AnfModule :=
  ⟨[{name := "choose",params := [(0,.owned)], body :=
    .ifScalar (.var 0) (.ret (.var 0)) (.ret (.scalar 99))}],0⟩

open HeapSim.Boundary in
theorem linked_call :
    PureWf choose ∧ evalPureModule 8 choose [.scalar 7] = some (.scalar 7) ∧
    ScalarArgs [.scalar 7] [tagScalar 7] ready ∧
    (∃ h, evalRcModule 16 (perceusCompileModule choose) [.scalar 7] = .ok (.scalar 7,h)) ∧
    ∃ r : Run, r.args = [tagScalar 7] ∧ r.initial = ready ∧
      r.result = .answer (tagScalar 7) ∧ r.exec (linked (perceusCompileModule choose)) := by
  refine ⟨?_,rfl,scalar_input _ (by decide),⟨{},rfl⟩,?run⟩
  · refine ⟨?_,rfl⟩
    refine ⟨by decide +kernel,fun d hd => ?_⟩
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨?_,rfl⟩
    simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.mark,AlphaHygiene.scan,
      BitSet.contains_empty]
  case run =>
    let m := linked (perceusCompileModule choose)
    have ok : (match evalModule 24 m [tagScalar 7] ready.views with
      | some (.returned v _ _) => v == tagScalar 7
      | _ => false) = true := by unfold m; decide +kernel
    cases h : evalModule 24 m [tagScalar 7] ready.views with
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
  let cfg : Elf64Exe.Launch := ⟨1,.scalar,0,0,0,0,0,none,false⟩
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
    let launch : Launch := ⟨1,.scalar,0,4,4,4,4,none,false⟩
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
