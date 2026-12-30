/- SPDX-License-Identifier: AGPL-3.0-only -/
import ZellicX86.Spec.MemoryEval
import Sinter.Frontend.LeanExpr
import Sinter.Perceus.RcSound
import Sinter.Cert.CheckNative
import Sinter.Object.Elf64Host
import Sinter.Object.MachO64Host
import Sinter.Opt.AeGraph
import Sinter.Ui.ComputeRaster
import Sinter.Frontend.CicErasureSim
import Sinter.Frontend.WasmCfgSim
import Sinter.Perceus.CheckPerceusSim
import Sinter.Perceus.LowerSsaSim
import Sinter.Perceus.TaggedWord
import Sinter.Opt.AeGraphValSound

/-!
# End-to-end certificates

* `apex_functional_pipeline_forall_inputs_sound` relates terminating CIC
  calls to specialized ANF, RC with an empty final heap, and both SSA runs.
  `apex_wasm_aegraph_forall_inputs_sound` covers all i64 arguments and
  memories, including traps, and checks both native images. The executable
  checks and CFG proof are independent of the inputs.
* A separate closed-entry packaging regression takes an exported kernel environment. The frontend checks rewrite
  declarations. In addition we replay monomorphic reflexive equality between
  definitions with the same type and body. Typing of the original environment is external.
  Specialization preserves all terminating pure results in both directions.
  Only this regression replays a closed scalar entry through Perceus and SinterSSA.
  Evaluation failure, fuel exhaustion and residual heap cells fail closed.
* Native refinement here means exact emitter output and acceptance by both
  byte checkers. Instruction semantics below concern the two AND instructions.
* Budgets count operations and bytes. No theorem assumes a clock rate.
-/

set_option autoImplicit false
namespace Sinter.Cert
open Sinter.Ir Sinter.Backend Sinter.Frontend Sinter.Perceus Sinter.Object
open Sinter.Vat Sinter.Ui Sinter.Opt.AeGraph

/-! ## 1. Exported kernel declarations to two standalone libraries -/

structure CertifiedDualIsaArtifact where
  kenv : KEnv
  optimized : AnfModule
  rc : AnfModule
  ir : SinterModule
  x64Code : ByteArray
  x64Witness : X64.X64ModWitness
  arm64Code : ByteArray
  arm64Witness : Arm64.Arm64ModWitness
  elf64So : ByteArray
  machO64Dylib : ByteArray

namespace CertifiedDualIsaArtifact

def elfExports (m : SinterModule) (w : X64.X64ModWitness) (size : Nat) : List Elf64Host.ElfExport :=
  let i := m.entryFunc.toNat
  let off := w.funcs[i]!.entryOff
  let stop := (w.funcs[i+1]?.map (·.entryOff)).getD size
  [⟨"mach_entry", off, stop - off⟩]

def darwinExports (m : SinterModule) (w : Arm64.Arm64ModWitness) : List MachO64Host.MachOExport :=
  [⟨"mach_entry", w.funcs[m.entryFunc.toNat]!.entryOff⟩]

def package (env : KEnv) (opt rc : AnfModule) (m : SinterModule)
    (x : ByteArray) (wx : X64.X64ModWitness) (a : ByteArray) (wa : Arm64.Arm64ModWitness) :
    CertifiedDualIsaArtifact :=
  ⟨env, opt, rc, m, x, wx, a, wa,
   Elf64Host.writeHostElf64So (elfExports m wx x.size) x,
   MachO64Host.writeHostMachO64Dylib "@rpath/libmach.dylib" (darwinExports m wa) a⟩

/-- The scalar ABI has 63 payload bits. Check the concrete return value,
    all heap addresses (including potential cycles), and the lowered result. -/
def checkClosedScalar (opt rc : AnfModule) (m : SinterModule) : Bool :=
  match evalPureModule 256 opt [], rc.funcs[rc.entryFunc]? with
  | some (.scalar v), some d =>
    match evalRcExp 512 rc.funcs {} {} [] d.body, evalModule 2048 m [] #[] with
    | .ok (.scalar r, h), some (.returned word _ _) =>
      d.params.isEmpty && v.toNat < 2^63 && r == v &&
      (List.range h.cells.size).all (fun i => decide (h.getCell i = .free)) &&
      word == tagScalar r
    | _, _ => false
  | _, _ => false

def checkBytes (a : CertifiedDualIsaArtifact) : Bool :=
  checkModuleWf a.ir &&
  checkNativeModuleX64 a.ir a.x64Code a.x64Witness &&
  checkNativeModuleArm64 a.ir a.arm64Code a.arm64Witness &&
  Elf64Host.checkStandaloneHostElf64 a.elf64So &&
  MachO64Host.checkStandaloneMachO64 a.machO64Dylib

end CertifiedDualIsaArtifact

open CertifiedDualIsaArtifact

private def refusal : EraseError → String
  | .unprovedCsimp .. => "unproved @[csimp]"
  | .noncomputableChoice .. => "Classical.choice"
  | .customAxiom .. => "custom axiom"
  | .unregisteredExtern .. => "unregistered extern"
  | e => reprStr e

/-- An arbitrary byte string can label a term as a theorem. For the standalone
    certificate we additionally replay the monomorphic `Eq.refl` fragment.
    After unfolding the two named definitions the sides must be identical.
    A proof requiring a stronger conversion procedure fails closed. -/
def rewriteDecl (rule : KCsimpRule) (ty : KExpr) : KDecl :=
  let src := KExpr.const rule.srcConst []
  let dst := KExpr.const rule.targetConst []
  .thm rule.proofThm []
    (KExpr.mkApps (.const (KName.mkSimple "Eq") [.succ .zero]) [ty, src, dst])
    (KExpr.mkApps (.const (KName.mkStr2 "Eq" "refl") [.succ .zero]) [ty, dst])

def replayRewrite (env : KEnv) (rule : KCsimpRule) : Bool :=
  match env.findDecl? rule.srcConst with
  | some (.defn name [] ty body none) =>
    decide (name = rule.srcConst ∧
      env.findDecl? rule.targetConst = some (.defn rule.targetConst [] ty body none) ∧
      env.findDecl? rule.proofThm = some (rewriteDecl rule ty))
  | _ => false

def RewritesVerified (env : KEnv) : Prop :=
  ∀ rule ∈ env.csimpRules, ∃ ty body,
    env.findDecl? rule.srcConst = some (.defn rule.srcConst [] ty body none) ∧
    env.findDecl? rule.targetConst = some (.defn rule.targetConst [] ty body none) ∧
    env.findDecl? rule.proofThm = some (rewriteDecl rule ty)

private theorem replaySound {env : KEnv} (ok : env.csimpRules.all (replayRewrite env) = true) :
    RewritesVerified env := by
  intro rule hr
  have good := List.all_eq_true.mp ok rule hr
  unfold replayRewrite at good
  split at good
  · rename_i name ty body eq
    obtain ⟨hn, hd, ht⟩ := of_decide_eq_true good
    subst name
    exact ⟨ty, body, eq, hd, ht⟩
  · cases good

/-- `compileKernelToAnf` specializes, unboxes and lifts monoid workers,
    then runs `perceusCompileModule`. Use its actual pair once. -/
def compileMachKEnvToCertifiedNative (kenvSlab : ByteArray) (entry : KName) :
    Except String CertifiedDualIsaArtifact :=
  match decodeKEnvBin kenvSlab with
  | .error e => .error e
  | .ok env =>
    match compileKernelToAnf env entry with
    | .error e => .error (refusal e)
    | .ok (opt, rc) =>
      if !(env.csimpRules.all (replayRewrite env)) then .error "unverified equality proof" else
      let m := lowerAnfToSinterModule rc
      if checkClosedScalar opt rc m then
        match X64.emitModuleX64 m, Arm64.emitModuleArm64 m with
        | some (x, wx), some (a, wa) =>
          let art := package env opt rc m x wx a wa
          if art.checkBytes then .ok art else .error "native certificate or host image rejected"
        | _, _ => .error "native emission failed"
      else .error "closed scalar execution certificate failed"

/-- Expose the intermediate pure module hidden by the frontend's final
    continuation. The factorization proof below checks this against the actual
    definition of `compileKernelToAnf`. -/
def eraseCone (env : KEnv) (entry : KName) (csimpMap : List (KName × KName)) :
    Except EraseError (Nat × EraseSt) :=
  let targetEntry := match csimpMap.find? (fun p => p.1 == entry) with
    | some (_, tgt) => tgt
    | none => entry
  let act : EraseM Nat := do
    match env.findDecl? targetEntry with
    | none => throw (.unknownConstant targetEntry)
    | some (.defn nm lps ty val ext?) => EraseM.ensureDefCompiled 256 nm lps ty val ext?
    | some (.opaqueDecl nm _ _ none) => throw (.bodylessOpaque nm)
    | some (.opaqueDecl nm lps ty (some val)) => EraseM.ensureDefCompiled 256 nm lps ty val none
    | some (.axiomDecl nm _ _) =>
      if nm.toString == "Classical.choice" then throw (.noncomputableChoice nm)
      else throw (.customAxiom nm)
    | some (.thm ..) =>
      let i := (← get).outFuncs.size
      modify fun s => { s with outFuncs := s.outFuncs.push { name := targetEntry.toString, params := [], body := .ret (.scalar 0) } }
      return i
    | _ => throw (.unknownConstant targetEntry)
  act.run { env, csimpMap }

def erasedAnf (p : Nat × EraseSt) : AnfModule := ⟨p.2.outFuncs.toList, p.1⟩

/-- A boxed dictionary holds the partial application `add 15`. Projecting
    the method and applying it to 27 produces 42. -/
def apexDictionaryEnv : KEnv :=
  let n := KName.mkSimple "n"
  let nat := KExpr.const (KName.mkSimple "Nat") []
  let unary := KExpr.forallE n nat nat
  let ty := KExpr.forallE n nat unary
  let body := KExpr.lam n nat (.lam n nat
    (KExpr.mkApps (.const (KName.mkStr2 "Nat" "add") []) [.bvar 1, .bvar 0]))
  let src := KName.mkSimple "plus"
  let dst := KName.mkSimple "add"
  let th := KName.mkSimple "same"
  let dict := KName.mkSimple "Dict"
  let ctor := KName.mkStr2 "Dict" "mk"
  let method := KExpr.app (.const src []) (.lit (.natVal 15))
  let box := KExpr.app (.const ctor []) method
  let main := KExpr.app (.proj dict 0 box) (.lit (.natVal 27))
  { decls := [
      .defn src [] ty body, .defn dst [] ty body,
      .thm th [] (KExpr.mkApps (.const (KName.mkSimple "Eq") [.succ .zero])
        [ty, .const src [], .const dst []])
        (KExpr.mkApps (.const (KName.mkStr2 "Eq" "refl") [.succ .zero]) [ty, .const dst []]),
      .indBlock [⟨dict, [], .sort (.succ .zero), [dict], [ctor], 0, 0, false, 0⟩]
        [{ name := ctor, levelParams := [], type := .forallE n unary (.const dict []),
           induct := dict, cidx := 0, numParams := 0, numFields := 1 }] [],
      .defn (KName.mkSimple "run") [] nat main ],
    csimpRules := [⟨src, dst, th⟩] }

def apexSlab := encodeKEnvBin apexDictionaryEnv
def apexEntry := KName.mkSimple "run"
def apexBuild := compileMachKEnvToCertifiedNative apexSlab apexEntry

def flipFirst (x : ByteArray) : ByteArray :=
  ByteArray.mk { toList := x.data.toList.set 0 (x.get! 0 ^^^ 1) }

def dictionaryEliminated (a : CertifiedDualIsaArtifact) : Bool :=
  match verifyAllCsimps a.kenv with
  | .error _ => false
  | .ok rules =>
    match eraseCone a.kenv apexEntry rules with
    | .error _ => false
    | .ok p =>
      -- Projection normalization exposes the saturated method during
      -- erasure. Only its direct call remains for specialization to fold.
      decide (Perceus.Specialize.count (erasedAnf p) = ⟨0,0,0,1⟩) &&
      decide (Perceus.Specialize.count a.optimized = ⟨0,0,0,0⟩)

private def foldedReturn (rc : AnfModule) : Bool :=
  match rc.funcs[rc.entryFunc]? with
  | some d => match d.body with
    | .ret (.scalar n) => n == 42
    | _ => false
  | none => false

/-- In the specialized example the entry is small enough for RcSound's
    static judgment as well. Every positive fuel suffices. -/
def TypedReturn (rc : AnfModule) : Prop :=
  ∃ d, rc.funcs[rc.entryFunc]? = some d ∧ PerceusTyped rc.funcs [] [] d.body ∧
    ∀ fuel : Nat, ∃ rv h, evalRcExp (fuel+1) rc.funcs {} {} [] d.body = .ok (rv, h) ∧
      ValRel h rv (.scalar 42) ∧ ClosedRcInv h { owned := [(0, rv)] }

private theorem foldedTyped {rc : AnfModule} (hf : foldedReturn rc = true) : TypedReturn rc := by
  unfold foldedReturn at hf
  split at hf
  · rename_i d hd
    split at hf
    · rename_i n hn
      have eq := beq_iff_eq.mp hf
      subst n
      have ty : PerceusTyped rc.funcs [] [] d.body := by rw [hn]; exact .retScalar 42
      refine ⟨d, hd, ty, fun fuel => ?_⟩
      have den : EnvDenotes {} {} [] := by
        constructor <;> intro _ _ h <;> cases h
      exact perceus_rc_sound ty (fuel+1) {} (fun _ => 0) {} [] (.scalar 42)
        rfl rfl empty_heap_rc_inv den (by rw [hn]; rfl)
    · cases hf
  · cases hf

/-- Evaluate the expensive serialized witness once, including both images,
    both observation tables and a mutation passed back to the byte checker. -/
private def inspectBuild (a : CertifiedDualIsaArtifact) : Bool :=
  match evalModule 16 a.ir [] #[] with
  | some (.returned n _ _) =>
    n == tagScalar 42 && dictionaryEliminated a && foldedReturn a.rc &&
    0 < a.x64Witness.observeTable.size && 0 < a.arm64Witness.observeTable.size &&
    0 < a.x64Code.size && !checkNativeModuleX64 a.ir (flipFirst a.x64Code) a.x64Witness
  | _ => false

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem buildFacts :
    (match apexBuild with
     | .ok a => inspectBuild a
     | .error _ => false) = true := by decide +kernel

private theorem buildAccepted :
    ∃ a, compileMachKEnvToCertifiedNative apexSlab apexEntry = .ok a ∧ inspectBuild a = true := by
  have h := buildFacts
  cases he : apexBuild with
  | error e => rw [he] at h; cases h
  | ok a => rw [he] at h; exact ⟨a, he, h⟩

private theorem frontendStages (env : KEnv) (entry : KName) (opt rc : AnfModule)
    (he : compileKernelToAnf env entry = .ok (opt, rc)) :
    ∃ rules p, verifyAllCsimps env = .ok rules ∧ eraseCone env entry rules = .ok p ∧
      opt = (Frontend.Specialize.compileAnf (erasedAnf p)).1 ∧
      rc = perceusCompileModule opt := by
  change (do
    let rules ← verifyAllCsimps env
    let (i, st) ← eraseCone env entry rules
    return Frontend.Specialize.compileAnf ⟨st.outFuncs.toList, i⟩) = .ok (opt, rc) at he
  cases hv : verifyAllCsimps env with
  | error e => rw [hv] at he; cases he
  | ok rules =>
    rw [hv] at he
    change (do
      let (i, st) ← eraseCone env entry rules
      return Frontend.Specialize.compileAnf ⟨st.outFuncs.toList, i⟩) = .ok (opt, rc) at he
    cases hp : eraseCone env entry rules with
    | error e => rw [hp] at he; cases he
    | ok p =>
      obtain ⟨i, st⟩ := p
      rw [hp] at he
      change Except.ok (ε := EraseError) (Frontend.Specialize.compileAnf (erasedAnf (i, st))) =
        .ok (opt, rc) at he
      obtain ⟨ho, hr⟩ := Prod.mk.inj (Except.ok.inj he)
      exact ⟨rules, (i, st), rfl, hp, ho.symm, by rw [← ho, ← hr]⟩

private theorem scalarOwnership (h : RcHeap) (v : UInt64) (free : ∀ i, h.getCell i = .free) :
    ClosedRcInv h { owned := [(0, .scalar v)] } := by
  refine ⟨fun p => ?_, (fun _ _ _ he => nomatch he), (fun _ _ he => nomatch he)⟩
  have z (n : Nat) : sumUpTo (fun q => cellChildRefs p (h.getCell q)) n = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => rw [sumUpTo, ih, free]; rfl
  unfold CellRcOk
  rw [free]
  exact ⟨z _, rfl, rfl, rfl⟩

/-- A single result ties together both evaluators, the Perceus heap and
    the SSA return. Every address is free, even outside the allocated prefix. -/
def ScalarRun (raw opt rc : AnfModule) (m : SinterModule) : Prop :=
  ∃ v d h arenas snaps,
    (∃ fuel, evalPureModule fuel raw [] = some (.scalar v)) ∧
    evalPureModule 256 opt [] = some (.scalar v) ∧
    rc.funcs[rc.entryFunc]? = some d ∧ d.params = [] ∧
    evalRcExp 512 rc.funcs {} {} [] d.body = .ok (.scalar v, h) ∧
    ValRel h (.scalar v) (.scalar v) ∧
    ClosedRcInv h { owned := [(0, .scalar v)] } ∧ (∀ i, h.getCell i = .free) ∧
    evalModule 2048 m [] #[] = some (.returned (tagScalar v) arenas snaps) ∧
    untagScalar (tagScalar v) = v

private theorem runSound (raw opt rc : AnfModule) (m : SinterModule)
    (back : ∀ v, evalPureModule 256 opt [] = some v → ∃ fuel, evalPureModule fuel raw [] = some v)
    (ok : checkClosedScalar opt rc m = true) : ScalarRun raw opt rc m := by
  unfold checkClosedScalar at ok
  split at ok
  · rename_i v d hv hd
    split at ok
    · rename_i r h w arenas snaps he hm
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.isEmpty_iff] at ok
      obtain ⟨⟨⟨⟨hn, hl⟩, rfl⟩, hf⟩, rfl⟩ := ok
      have free (i : Nat) : h.getCell i = .free := by
        by_cases hi : i < h.cells.size
        · exact of_decide_eq_true (List.all_eq_true.mp hf i (List.mem_range.mpr hi))
        · exact getCell_out_of_bounds h hi
      exact ⟨_, d, h, arenas, snaps, back _ hv, hv, hd, hn, he, .scalar _,
        scalarOwnership h _ free, free, hm, untagScalar_tagScalar _ hl⟩
    · cases ok
  · cases ok

private theorem slackOfWf {m : SinterModule} (hw : checkModuleWf m = true) :
    ∀ f ∈ m.funcs.toList, checkObserveBounded f = true := by
  intro f hf
  have ok := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hw).2 f hf
  unfold checkFuncWf checkFuncSlices at ok
  unfold checkObserveBounded
  cases hb : f.blockSlices with
  | none => simp [hb] at ok
  | some s =>
    rw [hb] at ok
    exact (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp ok).2).1

open ZellicX86 in
def ElfAudit (img : ByteArray) : Prop :=
  let rd := Elf64Host.rdByte img
  let hdr := ElfHeader.read rd
  let phs := readPhdrs rd hdr.phoff hdr.phnum
  hdr.type = ET_DYN ∧ hdr.machine = EM_X86_64 ∧
  ∃ dyn, phs.find? (·.type == PT_DYNAMIC) = some dyn ∧
    let tags := (List.range (dyn.filesz / 16)).map fun i => leNat rd (dyn.offset + 16*i) 8
    1 ∉ tags.takeWhile (· != DT_NULL)

open ZellicX86 in
private theorem elfAuditOfCheck (exports : List Elf64Host.ElfExport) (code : ByteArray)
    (ok : Elf64Host.checkStandaloneHostElf64 (Elf64Host.writeHostElf64So exports code) = true) :
    ElfAudit (Elf64Host.writeHostElf64So exports code) := by
  have hd := Elf64Host.writeHostElf64So_type_machine exports code ByteArray.empty
  refine ⟨hd.1, hd.2.1, ?_⟩
  unfold Elf64Host.checkStandaloneHostElf64 at ok
  rw [← Elf64Host.rdByte_direct] at ok
  dsimp only at ok ⊢
  split at ok
  · cases ok
  split at ok
  · cases ok
  split at ok
  · cases ok
  · rename_i dyn h
    refine ⟨dyn, h, ?_⟩
    intro hm
    have hn := (Bool.and_eq_true _ _ |>.mp ok).2
    rw [List.contains_iff_mem.mpr hm] at hn
    cases hn

open MachO64Host in
def DarwinAudit (img : ByteArray) : Prop :=
  rdU32List img.data.toList 0 = MH_MAGIC_64 ∧
  rdU32List img.data.toList 4 = CPU_TYPE_ARM64 ∧
  rdU32List img.data.toList 12 = MH_DYLIB ∧
  ∃ p, parseMachO64Dylib img = some p ∧ p.numLoadedDylibs = 0

open MachO64Host in
private theorem darwinAuditOfCheck (name : String) (exports : List MachOExport) (code : ByteArray)
    (ok : checkStandaloneMachO64 (writeHostMachO64Dylib name exports code) = true) :
    DarwinAudit (writeHostMachO64Dylib name exports code) := by
  obtain ⟨h1, h2, h3⟩ := writeHostMachO64Dylib_header name exports code
  refine ⟨h1, h2, h3, ?_⟩
  unfold checkStandaloneMachO64 at ok
  split at ok
  · cases ok
  · rename_i p h
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨p, h, ok.1.2⟩

/-- All fields refer to the very same pair of emitted buffers and side tables. -/
structure NativeCertificate (a : CertifiedDualIsaArtifact) : Prop where
  lowered : lowerAnfToSinterModule a.rc = a.ir
  wf : checkModuleWf a.ir = true
  bounded : ∀ fn ∈ a.ir.funcs.toList, checkObserveBounded fn = true
  xEmit : X64.emitModuleX64 a.ir = some (a.x64Code, a.x64Witness)
  armEmit : Arm64.emitModuleArm64 a.ir = some (a.arm64Code, a.arm64Witness)
  xCheck : checkNativeModuleX64 a.ir a.x64Code a.x64Witness = true
  armCheck : checkNativeModuleArm64 a.ir a.arm64Code a.arm64Witness = true
  xSize : a.x64Witness.funcs.size = a.ir.funcs.size
  xAlloc : ∀ i, i < a.ir.funcs.size →
    checkAllocNonAliasing a.ir.funcs[i]! a.x64Witness.funcs[i]!.alloc 10 = true
  xObs : ∀ e ∈ a.x64Witness.observeTable.toList, e.nativeOff.toNat ≤ a.x64Code.size
  armSize : a.arm64Witness.funcs.size = a.ir.funcs.size
  armWords : a.arm64Code.size % 4 = 0
  reserved : ∀ i, Arm64.physGprOf i ≠ 18
  armObs : ∀ e ∈ a.arm64Witness.observeTable.toList,
    e.nativeOff.toNat ≤ a.arm64Code.size ∧ e.nativeOff.toNat % 4 = 0
  preserves : ∀ s t, (∀ i (h : i < s.arenas.size), s.arenas[i].wf = true) →
    stepState a.ir s = some (.next t) → ∀ i (h : i < t.arenas.size), t.arenas[i].wf = true
  elf : a.elf64So = Elf64Host.writeHostElf64So
    (elfExports a.ir a.x64Witness a.x64Code.size) a.x64Code
  elfValid : Elf64Host.checkStandaloneHostElf64 a.elf64So = true ∧ ElfAudit a.elf64So
  dylib : a.machO64Dylib = MachO64Host.writeHostMachO64Dylib "@rpath/libmach.dylib"
    (darwinExports a.ir a.arm64Witness) a.arm64Code
  dylibValid : MachO64Host.checkStandaloneMachO64 a.machO64Dylib = true ∧ DarwinAudit a.machO64Dylib

def PipelineSound (bin : ByteArray) (entry : KName) (a : CertifiedDualIsaArtifact) : Prop :=
  decodeKEnvBin bin = .ok a.kenv ∧
  compileKernelToAnf a.kenv entry = .ok (a.optimized, a.rc) ∧
  RewritesVerified a.kenv ∧
  (∃ rules p, verifyAllCsimps a.kenv = .ok rules ∧ eraseCone a.kenv entry rules = .ok p ∧
    a.optimized = (Frontend.Specialize.compileAnf (erasedAnf p)).1 ∧
    a.rc = perceusCompileModule a.optimized ∧
    (∀ xs v, (∃ f, evalPureModule f (erasedAnf p) xs = some v) ↔
             (∃ g, evalPureModule g a.optimized xs = some v)) ∧
    ScalarRun (erasedAnf p) a.optimized a.rc a.ir) ∧
  NativeCertificate a

set_option maxHeartbeats 1000000 in
/-- Successful compilation supplies a semantic certificate for this invocation
    and both target libraries. No premise assumes any pass was correct. -/
theorem apex_zero_tcb_lean_to_native_pipeline_sound (bin : ByteArray) (entry : KName)
    (a : CertifiedDualIsaArtifact) (ok : compileMachKEnvToCertifiedNative bin entry = .ok a) :
    PipelineSound bin entry a := by
  unfold compileMachKEnvToCertifiedNative at ok
  split at ok
  · cases ok
  rename_i env hd
  split at ok
  · cases ok
  rename_i opt rc he
  split at ok
  · cases ok
  rename_i gate
  have hg : env.csimpRules.all (replayRewrite env) = true := by simpa using gate
  try dsimp only at ok
  split at ok
  · rename_i hrun
    split at ok
    · rename_i x wx y wy hx hy
      split at ok
      · rename_i hb
        cases ok
        obtain ⟨rules, p, hv, hp, ho, hr⟩ := frontendStages env entry opt rc he
        have equiv (xs : List PureVal) (v : PureVal) :
            (∃ f, evalPureModule f (erasedAnf p) xs = some v) ↔
            (∃ g, evalPureModule g opt xs = some v) := by
          rw [ho]
          exact Frontend.Specialize.compileAnf_pure_sound _ _ _ _
        have exec := runSound (erasedAnf p) opt rc _ (fun v h => (equiv [] v).mpr ⟨_, h⟩) hrun
        refine ⟨hd, he, replaySound hg, ⟨rules, p, hv, hp, ho, hr, equiv, exec⟩, ?_⟩
        simp only [checkBytes, Bool.and_eq_true] at hb
        obtain ⟨⟨⟨⟨hw, cx⟩, cy⟩, elf⟩, darwin⟩ := hb
        obtain ⟨_, sz, alloc, obs, keep⟩ := checkNativeModuleX64_sound _ _ _ cx
        obtain ⟨_, n, align, safe, table, _⟩ := checkNativeModuleArm64_sound _ _ _ cy
        exact ⟨rfl, hw, slackOfWf hw, hx, hy, cx, cy, sz, alloc, obs, n, align, safe, table,
          keep, rfl, ⟨elf, elfAuditOfCheck _ _ elf⟩, rfl, ⟨darwin, darwinAuditOfCheck _ _ _ darwin⟩⟩
      · cases ok
    · cases ok
  · cases ok

#trjitt_verify_axioms replaySound
#trjitt_verify_axioms foldedTyped
#trjitt_verify_axioms buildFacts
#trjitt_verify_axioms buildAccepted
#trjitt_verify_axioms frontendStages
#trjitt_verify_axioms scalarOwnership
#trjitt_verify_axioms runSound
#trjitt_verify_axioms slackOfWf
#trjitt_verify_axioms elfAuditOfCheck
#trjitt_verify_axioms darwinAuditOfCheck
#trjitt_verify_axioms apex_zero_tcb_lean_to_native_pipeline_sound

theorem apex_zero_tcb_pipeline_inhabited :
    ∃ a, compileMachKEnvToCertifiedNative apexSlab apexEntry = .ok a ∧
      PipelineSound apexSlab apexEntry a ∧ dictionaryEliminated a = true ∧ TypedReturn a.rc ∧
      0 < a.x64Witness.observeTable.size ∧ 0 < a.arm64Witness.observeTable.size ∧
      ∃ arenas snaps, evalModule 16 a.ir [] #[] = some (.returned (tagScalar 42) arenas snaps) := by
  obtain ⟨a, ha, hi⟩ := buildAccepted
  refine ⟨a, ha, apex_zero_tcb_lean_to_native_pipeline_sound _ _ _ ha, ?_⟩
  unfold inspectBuild at hi
  split at hi
  · rename_i n arenas snaps h
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hi
    obtain ⟨⟨⟨⟨⟨⟨rfl, counts⟩, folded⟩, x⟩, y⟩, _⟩, _⟩ := hi
    exact ⟨counts, foldedTyped folded, x, y, arenas, snaps, h⟩
  · cases hi

/-- #tooth. Reuse the successful artifact's witness and flip only bit zero
    of the first instruction. A failed compilation cannot satisfy this test. -/
theorem tooth_apex_x64_byte_refused :
    ∃ a, compileMachKEnvToCertifiedNative apexSlab apexEntry = .ok a ∧
      0 < a.x64Code.size ∧ checkNativeModuleX64 a.ir a.x64Code a.x64Witness = true ∧
      checkNativeModuleX64 a.ir (flipFirst a.x64Code) a.x64Witness = false := by
  obtain ⟨a, ha, hi⟩ := buildAccepted
  have cert := (apex_zero_tcb_lean_to_native_pipeline_sound _ _ _ ha).2.2.2.2
  unfold inspectBuild at hi
  split at hi
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hi
    exact ⟨a, ha, hi.1.2, cert.xCheck, hi.2⟩
  · cases hi

#trjitt_verify_axioms apex_zero_tcb_pipeline_inhabited
#trjitt_verify_axioms tooth_apex_x64_byte_refused

/-- #tooth. A missing equality declaration must fail before specialization. -/
def apexMissingEq : KEnv :=
  { apexDictionaryEnv with csimpRules :=
    [⟨KName.mkSimple "plus", KName.mkSimple "add", KName.mkSimple "missing"⟩] }

set_option maxRecDepth 65536 in
theorem tooth_apex_unproved_csimp_refused :
    compileMachKEnvToCertifiedNative (encodeKEnvBin apexMissingEq) apexEntry =
      .error "unproved @[csimp]" := rfl

set_option maxRecDepth 65536 in
theorem tooth_apex_choice_refused :
    compileMachKEnvToCertifiedNative (encodeKEnvBin envClassicalChoice) (KName.mkSimple "badNoncomp") =
      .error "Classical.choice" := rfl

#trjitt_verify_axioms tooth_apex_unproved_csimp_refused
#trjitt_verify_axioms tooth_apex_choice_refused

/-- #tooth. The theorem header and both definitions still match, but the
    serialized proof has been replaced by a natural number. -/
def forgedProofEnv : KEnv :=
  { apexDictionaryEnv with decls := apexDictionaryEnv.decls.map fun
      | .thm name us ty _ => .thm name us ty (.lit (.natVal 0))
      | d => d }

set_option maxRecDepth 65536 in
theorem tooth_apex_forged_equality_refused :
    compileMachKEnvToCertifiedNative (encodeKEnvBin forgedProofEnv) apexEntry =
      .error "unverified equality proof" := rfl

set_option maxRecDepth 65536 in
theorem tooth_apex_axiom_and_extern_refused :
    let bin := encodeKEnvBin envNoncompTrio
    compileMachKEnvToCertifiedNative bin (KName.mkSimple "useAx") = .error "custom axiom" ∧
    compileMachKEnvToCertifiedNative bin (KName.mkSimple "useBadExtern") =
      .error "unregistered extern" := ⟨rfl, rfl⟩

#trjitt_verify_axioms tooth_apex_forged_equality_refused
#trjitt_verify_axioms tooth_apex_axiom_and_extern_refused

set_option maxRecDepth 65536 in
/-- #tooth. A mathematical result with bit 63 set cannot round-trip
    through the tagged scalar ABI. Both targets must be withheld. -/
theorem tooth_apex_truncating_scalar_refused :
    let word := KExpr.const (KName.mkSimple "UInt64") []
    let ofNat := fun n => KExpr.app (.const (KName.mkStr2 "UInt64" "ofNat") []) (.lit (.natVal n))
    let value := KExpr.mkApps (.const (KName.mkStr2 "UInt64" "shiftLeft") []) [ofNat 1, ofNat 63]
    let env : KEnv := { decls := [.defn apexEntry [] word value] }
    (match compileMachKEnvToCertifiedNative (encodeKEnvBin env) apexEntry with
     | .error s => s == "closed scalar execution certificate failed"
     | .ok _ => false) = true := by decide +kernel

#trjitt_verify_axioms tooth_apex_truncating_scalar_refused

/-! ## 2. One optimized block, one live token and one effective address -/

abbrev ShapeOracle := UInt16 → List UInt64 → ObjHeap → Option (UInt64 × ObjHeap)

/-- The block suffix starts at the interrupted PC. Its first operation is
    the very load whose index and displacement are in the ISA registers. -/
structure AccessTrace where
  src : SinterModule
  before : ExecState
  atLoad : ExecState
  viewId : UInt16
  indexReg : VReg
  displacement : UInt32
  width : MemWidth
  tok : VReg
  defined : List VReg
  dag : ShapeDag
  summaries : Array CalleeShapeSummary
  call : ShapeOracle
  heap : ObjHeap
  profile : ZellicX86.Profile
  x : ZellicX86.State
  oracle : ZellicX86.Oracle
  arm : ArmState

namespace AccessTrace

def ir (t : AccessTrace) := (optimizeAeGraph t.src).1
def fn (t : AccessTrace) := t.ir.funcs[t.atLoad.funcId.toNat]!
def view (t : AccessTrace) := t.atLoad.arenas[t.viewId.toNat]!
def idx (t : AccessTrace) := t.atLoad.regs[t.indexReg.toNat]!
def addr (t : AccessTrace) := (t.idx + t.displacement.toUInt64).toBitVec
def ops (t : AccessTrace) : List SinterSlot :=
  let b := t.atLoad.blkId.toNat
  let slots := (t.fn.blockSlices.getD #[])[b]?.getD []
  (slots.drop (t.atLoad.pc.toNat - t.fn.blocks[b]!.startOp.toNat)).dropLast

def shapeCheck (t : AccessTrace) :=
  checkBlockShapeOps t.dag t.summaries t.ir.funcs t.fn t.ops t.tok (t.tok :: t.defined) []

def shapeExec (t : AccessTrace) :=
  execBlockShapeOps t.fn t.call t.ops (fun _ => none) t.atLoad.regs t.atLoad.arenas t.heap

open ZellicX86 in
structure Ready (t : AccessTrace) : Prop where
  rewrite : checkAeRewrite t.src t.ir (optimizeAeGraph t.src).2 = true
  arenas : ∀ i (h : i < t.before.arenas.size), t.before.arenas[i].wf = true
  step : stepState t.ir t.before = some (.next t.atLoad)
  viewBound : t.viewId.toNat < t.atLoad.arenas.size
  regBound : t.indexReg.toNat < t.atLoad.regs.size
  current : ∃ z d, t.ops.head? =
    some (.sliceLoad t.width z d t.viewId t.indexReg t.tok t.displacement)
  token : regTy? t.fn t.tok = some .tok
  typed : t.shapeCheck.isSome = true
  heapOk : checkObjHeapWf t.dag t.heap = true
  calls : ∀ cid args h rv h', checkObjHeapWf t.dag h = true →
    t.call cid args h = some (rv, h') → checkObjHeapWf t.dag h' = true ∧
      ((∃ i : cid.toNat < t.summaries.size, t.summaries[cid.toNat]'i = .preservesAllShapes) →
        PreservesHeapShapes h h')
  viewZero : t.viewId = 0
  tf : t.x.cpu.rflags.tf = false
  ac : t.x.cpu.rflags.ac = false
  fetch0 : fetchByte t.profile.feat t.x 0 = some 0x49#8
  fetch1 : fetchByte t.profile.feat t.x 1 = some 0x23#8
  fetch2 : fetchByte t.profile.feat t.x 2 = some 0x47#8
  fetch3 : fetchByte t.profile.feat t.x 3 = some 0x08#8
  canonical : (byteAddrs (t.x.cpu.gpr.r15 + 8#64) 8).any
    (fun a => !a.canonical t.profile.feat.la57) = false
  readable : faultingPages t.profile.feat t.x.cpu.pkru t.x.proc.mm.mem .read
    (byteAddrs (t.x.cpu.gpr.r15 + 8#64) 8) = []
  rax : t.x.cpu.gpr.rax = t.addr
  mask : ofBytesLE 64 (readBytes t.x.proc.mm.mem (t.x.cpu.gpr.r15 + 8#64) 8) =
    t.view.maskPow2Minus1.toBitVec
  noErr : read_err t.arm = StateError.None
  fetchA : fetch_inst (read_pc t.arm) t.arm =
    some (Arm64.encAndReg true Arm64.x13 Arm64.x13 Arm64.x14).toBitVec
  x13 : r (StateField.GPR 13#5) t.arm = t.addr
  x14 : r (StateField.GPR 14#5) t.arm = t.view.maskPow2Minus1.toBitVec

/-- Link the actual read to the result of each mask. -/
def quantities (m : SinterModule) :=
  m.funcs.toList.map fun f => f.regTypes.toList.map ValTy.qty

def Safe (t : AccessTrace) : Prop :=
  quantities t.ir = quantities t.src ∧
  checkModuleWf t.src = true ∧ checkModuleWf t.ir = true ∧
  (regTy? t.fn t.tok).map ValTy.qty = some WireQty.one ∧
  (∃ z d, t.ops.head? = some (.sliceLoad t.width z d t.viewId t.indexReg t.tok t.displacement) ∧
    t.atLoad.regs[t.indexReg.toNat]? = some t.idx) ∧
  (∃ s' k, (ZellicX86.instruction t.profile t.x).runStream t.oracle 0 =
      (.running s' none, k) ∧ s'.cpu.rip = t.x.cpu.rip.add 4 ∧
    read_err (stepi t.arm) = StateError.None ∧ read_pc (stepi t.arm) = read_pc t.arm + 4#64 ∧
    s'.cpu.gpr.rax = r (StateField.GPR 13#5) (stepi t.arm) ∧
    s'.cpu.gpr.rax.toNat = t.view.maskedOff t.idx t.displacement ∧
    s'.cpu.gpr.rax.toNat + t.width.bytes ≤ t.view.bytes.size ∧
    (r (StateField.GPR 13#5) (stepi t.arm)).toNat + t.width.bytes ≤ t.view.bytes.size) ∧
  t.shapeExec ≠ .shapeConfusionBug ∧
  ∀ regs arenas heap, t.shapeExec = .ok regs arenas heap → checkObjHeapWf t.dag heap = true

end AccessTrace

namespace MaskExample
open ZellicX86

/-- The RX page holds the memory-source AND at 0x1000 and the view-zero
    mask at 0x1108. RDX is zero so a register-source AND would give the
    wrong result. The oracle makes even undefined flag bits concrete. -/
def state : State :=
  let prot : Prot := { read := true, write := false, exec := true }
  let page : Mapping := {
    prot, backing := 0, pkey := 0, special := false,
    origin := none, area := 0, maxProt := prot, growsDown := false }
  let frame : Frame := fun i => match i.toNat with
    | 0 => 0x49 | 1 => 0x23 | 2 => 0x47 | 3 => 0x08
    | 0x108 => 31
    | _ => 0
  let mem : ZellicX86.Memory := {
    map := mapOn [(1, 1)] (fun _ => some page)
    backings := fun _ => .priv frame
    files := { page := fun _ _ => 0, size := fun _ => 0, denyWrite := fun _ => false, regular := fun _ => false }
    growsDown := [], fresh := 1, cover := [(1, 1)], covers := mapOn_covers }
  let cpu : Cpu := {
    gpr := { rax := 56, rdx := 0, rcx := 0, rbx := 0, rsp := 0, rbp := 0, rsi := 0, rdi := 0,
             r8 := 0, r9 := 0, r10 := 0, r11 := 0, r12 := 0, r13 := 0, r14 := 0, r15 := 0x1100 }
    rip := 0x1000
    rflags := { cf := false, pf := false, af := false, zf := false, sf := false, tf := false,
                if_ := true, df := false, of := false, iopl := 0, nt := false, rf := false,
                vm := false, ac := false, vif := false, vip := false, id := false }
    seg := { cs := 0x33, ss := 0x2B, ds := 0, es := 0, fs := 0, gs := 0, fsBase := 0, gsBase := 0 }
    x87 := { st := fun _ => 0, fcw := 0x037F, fsw := 0, full := 0, fop := 0, fip := 0, fdp := 0 }
    vec := { zmm := fun _ => 0, k := fun _ => 0, mxcsr := 0x1F80 }
    pkru := 0 }
  let proc : Proc := {
    mm := { mem, brkMin := 0, brk := 0, startBrk := 0, startData := 0, endData := 0 }
    files := fun _ => none
    opens := { pos := fun _ => { offset := 0, append := false, flags := 0 }, next := 0 }
    sighand := fun _ => SigAction.dfl
    signal := { pending := [], rlimits := fun _ => ⟨RLIM_INFINITY, RLIM_INFINITY⟩, unkillable := false }
    fdMax := 64 }
  let thread : ThreadK := {
    tid := 1, sigmask := 0, pending := [], altStack := AltStack.disabled, rseq := none,
    clearChildTid := 0, robustList := 0, cpuidFaults := false, tscFaults := false, shstk := none, uid := 1000 }
  ⟨proc, cpu, thread⟩

def profile : ZellicX86.Profile :=
  let feat : ZellicX86.Features := {
    ssse3 := false, sse41 := false, sha := false, bmi1 := false, lzcnt := false,
    avx := false, avx512f := false, apx := false, pku := false, nx := true,
    la57 := false, sse42 := false, bmi2 := false, avx2 := false, avx512bw := false,
    avx512dq := false, avx512vl := false, movbe := false, rdtscp := false, sse3 := false,
    fma := false, cetSs := false, rtm := false, hle := false, xsavec := false
  }
  {
    vendor := .intel
    feat := feat
    aux := { hwcap := 0, hwcap2 := 0, minSigStkSz := 2048 }
    cpus := 1
    cpuid := fun _ _ _ => { eax := 0, ebx := 0, ecx := 0, edx := 0 }
    xcr0 := none
    mxcsrMask := 0xFFFF
    tscAux := fun _ => 0
    fdpExcptnOnly := false
    fcsDeprecated := false
    amdErrPtrs := false
    linux := {
      vdsoData := fun _ => false
      vdsoText := []
      compatBrk := false
    }
  }

def quiet : ZellicX86.Oracle := fun _ r =>
  match r with
  | .undefined w => BitVec.zero w
  | .pick _ => ⟨0, Nat.zero_lt_succ _⟩
  | .between _ => ⟨[], fun _ h => nomatch h⟩
  | .read _ _ => .data [] (Nat.zero_le _)
  | .readFail _ _ => none
  | .write _ _ => .wrote 0 (Nat.zero_le _)
  | .writeRefused _ => none
  | .writeFault _ _ _ => .wrote 0 (Nat.zero_le _)
  | .fileAttrs _ => { noexec := false, append := false, swap := false, writeSealed := false }
  | .place _ => 0#64
  | .memFail _ => none
  | .growFail _ => false
  | .hugeFail _ => false
  | .dataLimitIgnored => false
  | .tsc => 0#64
  | .xinuse req => ⟨req, by simp⟩
  | .randomCount _ => .ok ⟨0, Nat.zero_lt_succ _⟩
  | .randomBytes k => ⟨List.replicate k 0, List.length_replicate⟩
  | .readlink .. => .target []
  | .stat _ => .error ⟨1, by omega⟩
  | .openAt .. => .error ⟨1, by omega⟩
  | .seekPast .. => false
  | .seek .. => .ok ⟨0, by decide⟩
  | .ioctlGet _ _ _ => .error ⟨1, by omega⟩
  | .close _ => none
  | .fdGrow _ => .error ⟨1, by omega⟩
  | .fcntl .. => none
  | .positional .. => false
  | .resumeIds _ => ⟨(0#32, 0#32, 0#32), ⟨by simp; omega, by simp; omega⟩⟩
  | .setRlimit .. => none
  | .queued _ => false
  | .initPkru => ⟨0#32, by decide⟩
  | .clock _ => { sec := 0#64, nsec := ⟨0, by decide⟩ }
  | .rtcAlarm => false
  | .timezone => 0#64
  | .cpuNode _ => ⟨(0#32, 0#32), by simp; omega⟩

/-- Load the object index at (48 + 8) & 31 = 24. The second load is
    redundant. After the call a fresh guard is required for token 7. -/
def main : SinterFunc :=
  SinterFunc.ofSlots "guarded_read" 1 .i64
    #[.i64,.tok,.i64,.i64,.shapeGuard,.i64,.i64,.tok,.shapeGuard,.i64,.i64,.tok]
    #[{ startOp := 0, endOp := 11, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.observePt 8 1, .sliceLoad .w64 true 2 0 0 1 8, .sliceLoad .w64 true 3 0 0 1 8,
      .shapeGuard 4 2 1 2, .shapeLoad 5 2 4 1 0, .call .i64 6 7 0 1 1 1,
      .shapeGuard 8 2 7 2, .shapeLoad 9 2 8 7 1, .alu .add64 10 6 9,
      .shapeStore 11 2 10 8 7 1, .ret .i64 10 11] #[0,5]

def trace : AccessTrace :=
  let before : ExecState := {
    funcId := 1, blkId := 0, pc := 0, regs := #[48,0,0,0,0,0,0,0,0,0,0,0],
    frames := [], arenas := #[sampleArena0], snaps := [] }
  let arm := set_program ArmState.default [(0, (Arm64.encAndReg true 13 13 14).toBitVec)]
  { src := { funcs := #[samplePureHelper, main], entryFunc := 1 }
    before
    atLoad := { before with pc := 1, snaps := [⟨8,1,0,0,before.regs⟩] }
    viewId := 0, indexReg := 0, displacement := 8, width := .w64, tok := 1, defined := [0]
    dag := sampleShapeDag, summaries := #[.mayMutateShapes]
    call := fun _ args h => some (args.head?.getD 0 + 1, h)
    heap := #[{ shapeId := 2, slots := #[40,60] }]
    profile, x := state, oracle := quiet
    arm := w (.GPR 13) 56 (w (.GPR 14) 31 arm) }

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
theorem ready : trace.Ready := by
  refine ⟨rfl, ?_, rfl, by decide, by decide, ⟨true, 2, rfl⟩, rfl, rfl, rfl, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, by decide +kernel, rfl,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · intro i hi
    change i < 1 at hi
    have : i = 0 := by omega
    subst i
    exact sampleArena0_wf
  · intro cid args h rv h' wf eq
    change some (args.head?.getD 0 + 1, h) = some (rv, h') at eq
    cases eq
    exact ⟨wf, fun _ => ⟨Nat.le_refl _, fun _ _ _ => ⟨rfl, rfl⟩⟩⟩

set_option maxRecDepth 65536 in
/-- #tooth Check the actual optimized slot against the four bytes fetched
    by the trace. The old register mask would zero this nonzero offset. -/
theorem tooth_emitted_memory_mask :
    (match trace.ops.head? with
     | some slot =>
       let code := (X64.emitBodySlot trace.fn (linearScanAlloc trace.fn 10) #[0, 0] 0 slot).view
       (List.range code.length).any fun i =>
         (code.drop i).take 4 == [0x49, 0x23, 0x47, 0x08] &&
         (List.range 4).all fun j =>
           fetchByte profile.feat state j == (code[i+j]?).map UInt8.toBitVec
     | none => false) = true ∧
    (state.cpu.gpr.rax &&& state.cpu.gpr.rdx).toNat = 0 ∧
    trace.view.maskedOff trace.idx trace.displacement = 24 := by decide +kernel

#trjitt_verify_axioms tooth_emitted_memory_mask

end MaskExample

private theorem optimizeQuantities (m : SinterModule) :
    AccessTrace.quantities (optimizeAeGraph m).1 = AccessTrace.quantities m := by
  simp only [AccessTrace.quantities, optimizeAeGraph, List.toList_toArray, List.map_map]
  rfl

/-- Spatial safety of the concrete AND steps, preservation of all register
    quantities, and shape safety of the actual optimized instruction suffix. -/
theorem apex_in_process_spatial_sfi_and_linear_shape_safety (t : AccessTrace) (h : t.Ready) :
    t.Safe := by
  obtain ⟨src, opt, _, _, preserves⟩ := checkAeRewrite_sound _ _ _ h.rewrite
  have viewWf : t.view.wf = true := by
    unfold AccessTrace.view
    rw [getElem!_pos t.atLoad.arenas _ h.viewBound]
    exact preserves _ _ h.arenas h.step _ h.viewBound
  have bound := ArenaView.maskedOff_in_bounds t.view viewWf t.idx t.displacement t.width
  obtain ⟨x', k, hx, pc, ax, _⟩ :=
    X64.step_x64_and64_rax_mem_r15 t.profile t.x t.oracle 0 h.tf h.ac
      h.fetch0 h.fetch1 h.fetch2 h.fetch3 h.canonical h.readable
  obtain ⟨err, apc, gpr, _⟩ := Arm64.step_arm64_and64_x13_x14 t.arm h.noErr h.fetchA
  rw [h.rax, h.mask] at ax
  rw [h.x13, h.x14] at gpr
  obtain ⟨out, hout⟩ := Option.isSome_iff_exists.mp h.typed
  have shapes := shapeGuard_linear_tok_sound t.dag t.summaries t.ir.funcs t.fn t.call h.calls
    t.ops t.tok (t.tok :: t.defined) [] out (fun _ => none) t.atLoad.regs t.atLoad.arenas t.heap
    hout (List.mem_cons_self ..) h.heapOk (by intro gf hg; cases hg)
  obtain ⟨z, d, head⟩ := h.current
  refine ⟨optimizeQuantities _, src, opt, by rw [h.token]; rfl, ⟨z, d, head, ?_⟩,
    ⟨x', k, hx, pc, err, apc, ax.trans gpr.symm, ?_, ?_, ?_⟩, shapes⟩
  · unfold AccessTrace.idx
    rw [getElem?_pos t.atLoad.regs _ h.regBound, getElem!_pos t.atLoad.regs _ h.regBound]
  · rw [ax]; rfl
  · rw [ax]; exact bound
  · rw [gpr]; exact bound

#trjitt_verify_axioms optimizeQuantities
#trjitt_verify_axioms apex_in_process_spatial_sfi_and_linear_shape_safety

open MaskExample in
set_option maxRecDepth 65536 in
theorem apex_spatial_trace_inhabited :
    trace.Ready ∧ trace.Safe ∧ trace.fn.getSlot? 2 = some (.mov .i64 3 2) ∧
    (match trace.shapeExec with
     | .ok regs _ heap => regs[10]! == 101 && heap[0]!.slots[1]! == 101
     | _ => false) = true :=
  ⟨ready, apex_in_process_spatial_sfi_and_linear_shape_safety _ ready, rfl, rfl⟩

#trjitt_verify_axioms MaskExample.ready
#trjitt_verify_axioms apex_spatial_trace_inhabited

open MaskExample in
set_option maxRecDepth 65536 in
/-- #tooth. Remove the post-call guard and redirect its uses to the
    pre-call guard in the same optimized instruction stream. -/
theorem tooth_apex_stale_guard_refused :
    let stale : List SinterSlot := trace.ops.filterMap fun
      | .shapeGuard 8 .. => none
      | .shapeLoad dst obj 8 tok i => some (.shapeLoad dst obj 4 tok i)
      | .shapeStore out obj val 8 tok i => some (.shapeStore out obj val 4 tok i)
      | op => some op
    checkBlockShapeOps trace.dag trace.summaries trace.ir.funcs trace.fn stale trace.tok
      (trace.tok :: trace.defined) [] = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

#trjitt_verify_axioms tooth_apex_stale_guard_refused

/-! ## 3. Two migrations of the same computation

The second interruption is measured from the first *resumed* state.
The continuation includes the frames, observation history and high words
passed to the resume API alongside the portable MVAT packet.
-/

structure SessionKey where
  vat : UInt32
  epoch : UInt32
  pins : UInt64

structure Hop where
  limit : Nat
  used : Nat
  obsId : UInt32
  observed : ExecState
  arena : ArenaView
  live : List (VReg × RegLoc)
  gpr : UInt8 → UInt64
  spill : UInt16 → UInt64

namespace Hop

def recovered (h : Hop) :=
  recoverObserveState h.observed.regs.size h.live h.gpr h.spill

def essence (h : Hop) (key : SessionKey) : VatEssence :=
  ⟨key.vat, h.obsId, h.observed.funcId, h.observed.blkId, h.observed.pc + 1,
   key.epoch, key.pins, h.recovered,
   (h.arena.basePtr, h.arena.maskPow2Minus1, h.arena.byteLen), h.arena.bytes⟩

def packet (h : Hop) (key : SessionKey) :=
  captureTeleportPacket key.vat key.epoch key.pins h.obsId h.observed h.live h.gpr h.spill

def resume (h : Hop) (key : SessionKey) :=
  resumeTeleportPacket (h.packet key) h.observed.frames h.observed.snaps h.observed.regsHi

/-- Total projection for specifying the next interrupt. The certificate
    proves the projection takes the successful branch. -/
def dest (h : Hop) (key : SessionKey) := (h.resume key).getD default

def table (m : SinterModule) (h : Hop) (gprs : Nat) :=
  (linearScanAlloc m.funcs[h.observed.funcId.toNat]! gprs).liveAtObs

/-- Executable finite checks of the source register and spill obligations. -/
def matchesMap (h : Hop) : Bool :=
  h.live.all fun (r, loc) =>
    readRegLoc h.gpr h.spill loc ==
      (if i : r.toNat < h.observed.regs.size then h.observed.regs[r.toNat] else 0)

def covers (h : Hop) : Bool :=
  (List.range h.observed.regs.size).all fun i =>
    (h.live.map Prod.fst).contains i.toUInt16 || h.observed.regs[i]! == 0

structure Ready (h : Hop) (m : SinterModule) (start : ExecState) : Prop where
  roll : rollForwardToObserve h.limit m start = some (h.used, h.obsId, h.observed)
  single : h.observed.arenas = #[h.arena]
  func : h.observed.funcId.toNat < m.funcs.size
  block : h.observed.blkId.toNat < m.funcs[h.observed.funcId.toNat].blocks.size
  pc : h.observed.pc.toNat + 1 < 2^32
  small : h.observed.regs.size < 65536
  budget : 64 + 8 * h.observed.regs.size + h.arena.bytes.size < essenceMaxBytes
  physical : h.matchesMap = true
  covered : h.covers = true

def Certified (h : Hop) (key : SessionKey) (m : SinterModule) (start : ExecState) (fuel : Nat) : Prop :=
  h.used ≤ h.limit ∧
  (h.essence key).wf = true ∧
  h.packet key = serializeEssence (h.essence key) ∧
  deserializeEssence (h.packet key) = some (h.essence key) ∧
  h.resume key = some (h.dest key) ∧
  runSteps fuel m (h.dest key) = runSteps (h.used + 1 + fuel) m start

private theorem recoveredSize (h : Hop) : h.recovered.size = h.observed.regs.size := by
  let value (i : Nat) := (recoverObserveReg? h.live h.gpr h.spill i.toUInt16).getD 0
  have aux (xs : List Nat) (acc : Array UInt64) :
      (xs.foldl (fun a i => a.push (value i)) acc).size = acc.size + xs.length := by
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih => rw [List.foldl_cons, ih, Array.size_push, List.length_cons]; omega
  exact (aux (List.range h.observed.regs.size) #[]).trans (by simp)

private theorem certify (key : SessionKey) (fuel : Nat) {h : Hop} {m : SinterModule} {s : ExecState}
    (unique : (h.live.map Prod.fst).Nodup) (ok : h.Ready m s) : h.Certified key m s fuel := by
  have matchLoc (r : VReg) (loc : RegLoc) (mem : (r, loc) ∈ h.live) :
      readRegLoc h.gpr h.spill loc =
        (if i : r.toNat < h.observed.regs.size then h.observed.regs[r.toNat] else 0) :=
    beq_iff_eq.mp (List.all_eq_true.mp ok.physical _ mem)
  have cover (i : Nat) (hi : i < h.observed.regs.size) :
      (∃ loc, (i.toUInt16, loc) ∈ h.live) ∨ h.observed.regs[i] = 0 := by
    have hc := List.all_eq_true.mp ok.covered i (List.mem_range.mpr hi)
    rcases (Bool.or_eq_true _ _).mp hc with hm | hz
    · obtain ⟨⟨r, loc⟩, hm, he⟩ := List.mem_map.mp (List.contains_iff_mem.mp hm)
      change r = i.toUInt16 at he
      subst r
      exact .inl ⟨loc, hm⟩
    · right
      rw [← getElem!_pos h.observed.regs i hi]
      exact beq_iff_eq.mp hz
  obtain ⟨slack, dst, resumeOk, run⟩ :=
    teleport_observePt_equiv h.limit h.used fuel m s h.observed key.vat key.epoch h.obsId
      key.pins h.arena h.live h.gpr h.spill ok.roll ok.single (fun _ => ok.block)
      ok.pc ok.small ok.budget unique matchLoc (fun i hi _ => cover i hi)
  have wf : (h.essence key).wf = true := by
    simp only [VatEssence.wf, VatEssence.wireBytesLen, essence, recoveredSize,
      Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨ok.small, ok.budget⟩
  have packetEq : h.packet key = serializeEssence (h.essence key) := by
    simp [packet, captureTeleportPacket, ok.single, essence, recovered]
  have d : h.dest key = dst := by
    change h.resume key = some dst at resumeOk
    rw [dest, resumeOk]; rfl
  refine ⟨slack, wf, packetEq, ?_, by rw [d]; exact resumeOk, by rw [d]; exact run⟩
  rw [packetEq]
  exact deserializeEssence_serializeEssence _ wf

#trjitt_verify_axioms recoveredSize
#trjitt_verify_axioms certify

end Hop

/-- The source maps are actual allocator rows for their own observation
    and PC. Two GPRs on the first side deliberately exercise stack spills. -/
def Hop.atTable (h : Hop) (m : SinterModule) (gprs : Nat) : Prop :=
  (h.obsId, h.observed.blkId, h.observed.pc, h.live) ∈ h.table m gprs

def Hop.uniqueKeys (h : Hop) (m : SinterModule) (gprs : Nat) : Bool :=
  (h.table m gprs).all fun row => decide (row.2.2.2.map Prod.fst).Nodup

structure RoundTrip (m : SinterModule) (s : ExecState) (key : SessionKey) (x arm : Hop) : Prop where
  xTable : x.atTable m 2
  armTable : arm.atTable m 16
  xKeys : x.uniqueKeys m 2 = true
  armKeys : arm.uniqueKeys m 16 = true
  outbound : x.Ready m s
  inbound : arm.Ready m (x.dest key)

def Continued (m : SinterModule) (s : ExecState) (key : SessionKey) (x arm : Hop) (fuel : Nat) : Prop :=
  x.Certified key m s (arm.used + 1 + fuel) ∧
  arm.Certified key m (x.dest key) fuel ∧
  runSteps fuel m (arm.dest key) = runSteps (x.used + 1 + (arm.used + 1 + fuel)) m s

namespace MigrationExample

/-- Two nonzero slack intervals. The first point needs three live values,
    the second four. Their final sum is 5*n + 6. -/
def fn : SinterFunc :=
  SinterFunc.ofSlots "paint_seed" 1 .i64
    #[.i64,.tok,.i64,.i64,.i64,.i64,.i64,.i64]
    #[{ startOp := 0, endOp := 9, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.aluImm .add64 2 0 1, .aluImm .add64 3 0 2, .observePt 7 1,
      .alu .add64 4 2 3, .observePt 8 1, .alu .add64 5 0 4, .alu .add64 6 2 3,
      .alu .add64 7 5 6, .ret .i64 7 1] #[0]

def program : SinterModule := { funcs := #[fn], entryFunc := 0 }

def start : ExecState :=
  { funcId := 0, blkId := 0, pc := 0, regs := #[17,0,0,0,0,0,0,0],
    arenas := #[sampleArena0], frames := [], snaps := [] }

def key : SessionKey := ⟨101, 1, 0⟩

def interrupt (s : ExecState) (gprs row : Nat) : Hop :=
  let (used, id, obs) := (rollForwardToObserve 4 program s).getD (0, 0, s)
  let live := (linearScanAlloc fn gprs).liveAtObs[row]!.2.2.2
  let (gpr, spill) := hostReadersOfLiveMap live obs.regs
  ⟨4, used, id, obs, sampleArena0, live, gpr, spill⟩

def x := interrupt start 2 0
def arm := interrupt (x.dest key) 16 1

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1000000 in
theorem ready : RoundTrip program start key x arm := by
  refine ⟨?_, ?_, rfl, rfl, ?_, ?_⟩
  · unfold Hop.atTable; decide +kernel
  · unfold Hop.atTable; decide +kernel
  · exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel, rfl⟩
  · exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide +kernel, rfl⟩

end MigrationExample

/-- Chaining the packet decoders also composes the two fuel equations.
    Equality includes snapshots, frame effects, trap status and arena contents. -/
theorem apex_dual_isa_observe_roundtrip (m : SinterModule) (s : ExecState) (key : SessionKey)
    (x arm : Hop) (fuel : Nat) (ok : RoundTrip m s key x arm) :
    Continued m s key x arm fuel := by
  have nx : (x.live.map Prod.fst).Nodup :=
    of_decide_eq_true (List.all_eq_true.mp ok.xKeys _ ok.xTable)
  have na : (arm.live.map Prod.fst).Nodup :=
    of_decide_eq_true (List.all_eq_true.mp ok.armKeys _ ok.armTable)
  have out := Hop.certify key (arm.used + 1 + fuel) nx ok.outbound
  have back := Hop.certify key fuel na ok.inbound
  exact ⟨out, back, back.2.2.2.2.2.trans out.2.2.2.2.2⟩

#trjitt_verify_axioms apex_dual_isa_observe_roundtrip
#trjitt_verify_axioms MigrationExample.ready

open MigrationExample in
set_option maxRecDepth 65536 in
theorem apex_roundtrip_inhabited :
    Continued program start key x arm 8 ∧ x.used = 2 ∧ arm.used = 1 ∧
    (linearScanAlloc fn 2).numSpills > 0 ∧ (linearScanAlloc fn 16).numSpills = 0 ∧
    (match runSteps 8 program (arm.dest key) with
     | some (.returned v _ snaps) => v == 91 && snaps.map (·.obsId) == [7,8]
     | _ => false) = true :=
  ⟨apex_dual_isa_observe_roundtrip _ _ _ _ _ _ ready, rfl, rfl, by decide +kernel, rfl, by decide +kernel⟩

#trjitt_verify_axioms apex_roundtrip_inhabited

open MigrationExample in
set_option maxRecDepth 65536 in
/-- #tooth. Damaging the magic byte after the first successful hop
    prevents the return migration. -/
theorem tooth_apex_corrupt_return_packet_refused :
    resumeTeleportPacket (flipFirst (arm.packet key)) arm.observed.frames
      arm.observed.snaps arm.observed.regsHi = none := by
  apply Option.isNone_iff_eq_none.mp
  decide +kernel

#trjitt_verify_axioms tooth_apex_corrupt_return_packet_refused

/-! ## 4. A frame across revocation, 32 forks, migration and composition -/

/-- A live scene, a revocable subscription, and the pending frame. The host
    chooses one of the 32 candidates. Each starts in the same epoch. -/
structure VatFrame where
  bank : MembraneBank
  ancestor : UInt8
  subscription : UInt64
  base : SoaSceneArena
  shared : UInt64 → Bool
  budget : UInt64
  facts : List UInt64
  vatId : UInt32
  epoch : UInt32
  candidates : Fin 32 → CowVatFork
  winner : Fin 32
  paintRow : UInt32
  program : SinterModule
  interrupted : ExecState
  x : Hop
  arm : Hop
  fuel : Nat
  pixels : UInt32
  width : UInt32
  band : UInt32
  banner : UInt32
  background : UInt32
  extra : Array DrawCmd32

namespace VatFrame

def descendant (f : VatFrame) (a : SoaSceneArena) (cap : UInt64) : Prop :=
  let i := (CapHandle.unpack cap).row.toNat
  ∃ hi : i < a.membrane_u8.size, ∃ hm : a.membrane_u8[i].toNat < f.bank.ancMask.size,
    (f.bank.ancMask[a.membrane_u8[i].toNat] &&& (1 <<< f.ancestor.toUInt64)) != 0

def revoked (f : VatFrame) := f.bank.revoke f.ancestor

/-- Each effect carrying a shared handle is revalidated at commit time. -/
def replay (f : VatFrame) (budget : UInt64) (e : DeferredIoEffect) : Except UInt32 UInt64 :=
  match e.sharedTok? with
  | none => sampleForkHostStep budget e
  | some cap =>
    match validateCapAccess f.revoked f.base rightRead cap with
    | .error _ => .error 403
    | .ok _ => sampleForkHostStep budget e

def settlement (f : VatFrame) (i : Fin 32) :=
  stitchCowFork f.replay f.base f.budget f.facts (f.candidates i)

def scene (f : VatFrame) := (f.settlement f.winner).1.1

/-- A denied subscription contributes no live pin to the outgoing packet. -/
def key (f : VatFrame) : SessionKey :=
  let pins := match validateCapAccess f.revoked f.scene rightRead f.subscription with
    | .ok row => (1 : UInt64) <<< row.toUInt64
    | .error _ => 0
  ⟨f.vatId, f.epoch, pins⟩

/-- The selected scene supplies the first scalar argument to the paint program. -/
def start (f : VatFrame) : ExecState :=
  let seed := (f.scene.style_u32[f.paintRow.toNat]?.getD 0).toUInt64
  { f.interrupted with regs := f.interrupted.regs.setIfInBounds 0 seed }

def result (f : VatFrame) := runSteps f.fuel f.program (f.arm.dest f.key)
def uninterrupted (f : VatFrame) :=
  runSteps (f.x.used + 1 + (f.arm.used + 1 + f.fuel)) f.program f.start

def layout (f : VatFrame) := layoutDirtyConeSoa f.scene f.band

def tape (f : VatFrame) (out : Option StepOutcome) : Array DrawCmd32 :=
  let tint := match out with
    | some (.returned n _ _) => n.toUInt32
    | _ => 0
  f.extra ++ emitSoaDrawTape f.layout (fun _ => tint ||| 0xff000000)

def pixel (f : VatFrame) (out : Option StepOutcome) (i : Nat) :=
  let cmds := f.tape out
  evalTileRasterPixelSpec (encodeDrawTapeWords cmds) f.pixels f.width f.band f.banner
    f.background cmds.size.toUInt32 i

def ForkSafe (f : VatFrame) (i : Fin 32) : Prop :=
  let c := f.candidates i
  let ((a, budget, facts), conflicts) := f.settlement i
  c.leakedHostIoCount = 0 ∧
  (∀ t, f.shared t = true → stepCowFork f.shared c (.spendTok t) = .error (.notMine t)) ∧
  (∀ r v q, readForkRow f.base { c with overlayRows := (r,v) :: c.overlayRows } q =
    if q == r then some v else readForkRow f.base c q) ∧
  a.wf = true ∧ (∀ x, x ∈ facts ↔ x ∈ f.facts ∨ x ∈ c.grownFacts) ∧
  ((conflicts = [] ∧ a = applyOverlayRows f.base c.overlayRows ∧
      budget = (replayDeferredIo f.replay f.budget c.deferredIo).1) ∨
   (conflicts ≠ [] ∧ a = f.base ∧ budget = f.budget ∧
      ∀ e err, (e, err) ∈ conflicts → e ∈ c.deferredIo ∧ ∃ b, f.replay b e = .error err))

structure Ready (f : VatFrame) : Prop where
  ancestorLt : f.ancestor.toNat < 64
  inherited : f.descendant f.base f.subscription
  baseWf : f.base.wf = true
  reachable : ∀ i : Fin 32, CowReachable f.shared (spawn32CowForks f.epoch)[i.val]! (f.candidates i)
  trip : RoundTrip f.program f.start ⟨f.vatId, f.epoch, 0⟩ f.x f.arm

/-- Both the packet and the I/O path must see the revocation. The tape
    uses precisely the final state of the migrated computation. -/
structure Integrity (f : VatFrame) : Prop where
  isolation : ∀ i, f.ForkSafe i
  refuse : ∀ cap, f.descendant f.base cap →
    ∀ b e, e.sharedTok? = some cap → f.replay b e = .error 403
  sever : ∀ cap, f.descendant f.base cap → ∀ rights r,
    validateCapAccess f.revoked f.scene rights cap ≠ .ok r
  pins : f.key.pins = 0
  migrate : Continued f.program f.start f.key f.x f.arm f.fuel
  geometry : f.layout.wf = true ∧ f.layout.size = f.scene.size
  sameTape : f.tape f.result = f.tape f.uninterrupted
  chrome : ∀ i, i < f.pixels.toNat → i / f.width.toNat < f.band.toNat →
    f.pixel f.result i = some (f.banner ||| 0xff000000) ∧
    ∀ cmds bg n, f.pixel f.result i =
      evalTileRasterPixelSpec cmds f.pixels f.width f.band f.banner bg n i

private theorem spawnAt (epoch : UInt32) {n : Nat} (i : Fin n) :
    (spawnCowForks n epoch)[i.val]! =
      (⟨i.val.toUInt8, epoch, [], [], [], [], [], 0⟩ : CowVatFork) := by
  let mk (n : Nat) : CowVatFork := ⟨n.toUInt8, epoch, [], [], [], [], [], 0⟩
  have aux (xs : List Nat) (acc : Array CowVatFork) :
      (xs.foldl (fun a j => a.push (mk j)) acc).toList = acc.toList ++ xs.map mk := by
    induction xs generalizing acc with
    | nil => simp
    | cons j xs ih => rw [List.foldl_cons, ih]; simp
  have ht : (spawnCowForks n epoch).toList = (List.range n).map mk :=
    aux (List.range n) #[]
  have hi : i.val < (spawnCowForks n epoch).size := by
    rw [← Array.length_toList, ht, List.length_map, List.length_range]
    exact i.isLt
  rw [getElem!_pos (spawnCowForks n epoch) _ hi, ← Array.getElem_toList]
  simp only [ht, List.getElem_map, List.getElem_range, mk]

private theorem membraneColumn (base : SoaSceneArena) (rows : List (UInt32 × SoaRowVal)) :
    (applyOverlayRows base rows).membrane_u8 = base.membrane_u8 := by
  unfold applyOverlayRows
  induction rows.reverse generalizing base with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons, ih]
    cases p
    dsimp only [SoaSceneArena.writeRow]
    split <;> rfl

private theorem deny (f : VatFrame) (h : f.ancestor.toNat < 64) (a : SoaSceneArena)
    (col : a.membrane_u8 = f.base.membrane_u8) (cap : UInt64)
    (dep : f.descendant f.base cap) (rights : UInt8) (r : UInt32) :
    validateCapAccess f.revoked a rights cap ≠ .ok r := by
  refine revokeMembrane_severs_all_descendants f.bank a f.ancestor h rights cap ?_ r
  rw [col]
  obtain ⟨_, _, bit⟩ := dep
  exact fun _ _ => bit

#trjitt_verify_axioms spawnAt
#trjitt_verify_axioms membraneColumn
#trjitt_verify_axioms deny

end VatFrame

namespace FrameExample

def bank := (MembraneBank.init64.deriveChild 2 1 0).getD MembraneBank.init64
def shared (t : UInt64) : Bool := t < 1000

def row (i : Fin 32) : SoaRowVal :=
  ⟨noNodeU32, noNodeU32, noNodeU32, i.val.toUInt32, liveRowBit ||| dirtyPaintBit, ⟨0,2,8,4⟩⟩

def effect (i : Fin 32) : DeferredIoEffect :=
  ⟨i.val.toUInt32, 1, if i.val == 17 then none else some sampleCapLive, i.val.toUInt64⟩

def candidate (i : Fin 32) : CowVatFork :=
  ⟨i.val.toUInt8, 1, [(1,row i)], [], [], [5000 + i.val.toUInt64], [effect i], 0⟩

def frame : VatFrame := {
  bank, ancestor := 1, subscription := sampleCapLive, base := sampleSoa1, shared
  budget := 100, facts := [1], vatId := 101, epoch := 1
  candidates := candidate, winner := 17, paintRow := 1
  program := MigrationExample.program
  interrupted := { MigrationExample.start with regs := Array.replicate 8 0 }
  x := MigrationExample.x, arm := MigrationExample.arm, fuel := 8
  pixels := 96, width := 16, band := 2, banner := 0x112233, background := 0
  extra := #[{ kind := .solidRect, x0 := 0, y0 := 0, x1 := 16, y1 := 6, rgba := 0xff0000ff }] }

private theorem reachable (i : Fin 32) :
    CowReachable shared (spawn32CowForks 1)[i.val]! (candidate i) := by
  rw [spawn32CowForks, VatFrame.spawnAt]
  let f : CowVatFork := ⟨i.val.toUInt8, 1, [], [], [], [], [], 0⟩
  let g := { f with overlayRows := [(1, row i)] }
  let k := { g with grownFacts := [5000 + i.val.toUInt64] }
  have one : CowReachable shared f g := .step (.writeSoaRow 1 (row i)) .init rfl
  have two : CowReachable shared f k := .step (.growMonotoneFact (5000 + i.val.toUInt64)) one rfl
  refine .step (.deferExternalIo (effect i)) two ?_
  unfold stepCowFork
  dsimp only [effect]
  split <;> rfl

set_option maxRecDepth 65536 in
theorem ready : frame.Ready := by
  refine ⟨by decide, ⟨by decide, by decide, by decide⟩, rfl, reachable, ?_⟩
  exact MigrationExample.ready

#trjitt_verify_axioms reachable

end FrameExample

open VatFrame in
/-- COW writes preserve the membrane column. Thus the pre-fork revocation
    still denies the descendant after settlement, which clears its pin in
    both migration packets. Layout uses the settled columns and rendering
    uses the migrated result, including on an adversarial command tape. -/
theorem apex_multivat_1khz_capability_fork_teleport_and_chrome_integrity
    (f : VatFrame) (h : f.Ready) : f.Integrity := by
  have forks (i : Fin 32) : f.ForkSafe i := by
    have reach := h.reachable i
    rw [spawn32CowForks, spawnAt] at reach
    exact fork_cow_isolation_and_stitch_sound f.shared f.replay f.base h.baseWf f.budget f.facts
      i.val.toUInt8 f.epoch (f.candidates i) reach
  have winner := (forks f.winner).2.2.2
  have col : f.scene.membrane_u8 = f.base.membrane_u8 := by
    rcases winner.2.2 with ⟨_, commit, _⟩ | ⟨_, rollback, _⟩
    · exact (congrArg SoaSceneArena.membrane_u8 commit).trans (membraneColumn _ _)
    · exact congrArg SoaSceneArena.membrane_u8 rollback
  have sever := deny f h.ancestorLt f.scene col
  have hk : f.key = ⟨f.vatId, f.epoch, 0⟩ := by
    unfold key
    cases he : validateCapAccess f.revoked f.scene rightRead f.subscription with
    | ok r => exact False.elim (sever _ h.inherited _ r he)
    | error e => rfl
  have trip : RoundTrip f.program f.start f.key f.x f.arm := by rw [hk]; exact h.trip
  have migrated := apex_dual_isa_observe_roundtrip _ _ _ _ _ f.fuel trip
  have same : f.result = f.uninterrupted := migrated.2.2
  have geometry := layoutDirtyCone_preserves_wf f.scene f.band winner.1
  refine ⟨forks, ?_, sever, (congrArg SessionKey.pins hk), migrated, geometry, congrArg f.tape same, ?_⟩
  · intro cap dep b e he
    unfold replay
    simp only [he]
    cases hv : validateCapAccess f.revoked f.base rightRead cap with
    | error err => rfl
    | ok r => exact False.elim (deny f h.ancestorLt f.base rfl cap dep rightRead r hv)
  · intro i hi band
    rw [same]
    exact ⟨trusted_chrome_non_occludable_spec _ _ _ _ _ _ _ i hi band,
      fun cmds bg n => trusted_chrome_tape_invariant_spec _ cmds _ _ _ _ _ bg _ n i hi band⟩

#trjitt_verify_axioms apex_multivat_1khz_capability_fork_teleport_and_chrome_integrity
#trjitt_verify_axioms FrameExample.ready

open FrameExample in
set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
theorem apex_multivat_frame_inhabited :
    frame.Ready ∧ frame.Integrity ∧
    validateCapAccess frame.bank frame.base rightRead frame.subscription = .ok 1 ∧
    validateCapAccess frame.revoked frame.scene rightRead frame.subscription = .error .membraneRevoked ∧
    (frame.settlement 0).2 = [(effect 0, 403)] ∧ (frame.settlement 0).1.1 = frame.base ∧
    (frame.settlement 17).2 = [] ∧ (frame.settlement 17).1.2.1 = 83 ∧
    frame.base.style_u32[1]! = 0 ∧ frame.scene.style_u32[1]! = 17 ∧
    (match frame.result with
      | some (.returned v _ snaps) => v == 91 && snaps.map (·.obsId) == [7,8]
      | _ => false) = true ∧
    (frame.tape frame.result).size = 2 ∧ frame.pixel frame.result 0 = some 0xff112233 := by
  have proof := apex_multivat_1khz_capability_fork_teleport_and_chrome_integrity _ ready
  exact ⟨ready, proof, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide +kernel, rfl,
    (proof.chrome 0 (by decide) (by decide)).1⟩

#trjitt_verify_axioms apex_multivat_frame_inhabited

/-! ## Input-quantified certificates

The CIC compiler and the general kernel frontend have different erasers.
Use the one proved by CicErasureSim here and the same post-erasure stages
as the load path. Each validation obligation is independent of runtime
values. The CFG invariant relates the pure program to the actual lowering
of its RC elaboration, so both simulations meet at the same scalar result.
-/

namespace Functional
open CicErasureSim CheckPerceusSim

structure Program where
  env : KEnv
  entry : KName
  mask : Mask
  raw : AnfModule
  limits : Perceus.Specialize.Limits := {}

def Program.pureAnf (p : Program) := (Frontend.Specialize.compileAnf p.raw p.limits).1
def Program.rc (p : Program) := (Frontend.Specialize.compileAnf p.raw p.limits).2
def Program.ssa (p : Program) := Tmc.lower p.rc #[]
def Program.tier2 (p : Program) := (optimizeAeGraph p.ssa).1

def Program.check (p : Program) : Bool :=
  checkPerceusModule p.pureAnf p.rc &&
  checkAeRewriteStrict p.ssa p.tier2 (optimizeAeGraph p.ssa).2

structure Ready (p : Program) (I : LowerSsaSim.Invariant) (budget : Nat) : Prop where
  erased : eraseCicToAnf p.env p.mask p.entry = .ok p.raw
  checked : p.check = true
  cfg : LowerSsaSim.Certified p.pureAnf p.ssa I budget

/-- Compile and replay the two executable validators once per program.
    The remaining proof obligation is the CFG invariant for the emitted code. -/
def compile (env : KEnv) (entry : KName) (ms : Mask) (limits : Perceus.Specialize.Limits := {}) :
    Option Program :=
  match eraseCicToAnf env ms entry with
  | .error _ => none
  | .ok raw =>
    let p : Program := ⟨env,entry,ms,raw,limits⟩
    if p.check then some p else none

theorem ready_of_compile {env : KEnv} {entry : KName} {ms : Mask}
    {limits : Perceus.Specialize.Limits} {p : Program} {I : LowerSsaSim.Invariant} {budget : Nat}
    (accepted : compile env entry ms limits = some p)
    (cfg : LowerSsaSim.Certified p.pureAnf p.ssa I budget) : Ready p I budget := by
  unfold compile at accepted
  split at accepted
  · cases accepted
  next raw erased =>
    dsimp only at accepted
    split at accepted
    next checked =>
      cases accepted
      exact ⟨erased,checked,cfg⟩
    · cases accepted

#trjitt_verify_axioms ready_of_compile

/-- The empty set is closed under heap edges and covers a scalar root.
    Exactness therefore rules out even disconnected cycles. -/
theorem free_of_scalar {h : RcHeap} {v : UInt64} (e : Exact h (.scalar v)) :
    ∀ i, h.getCell i = .free := by
  intro i
  cases hi : h.getCell i with
  | free => rfl
  | reuseHole k => exact False.elim (e.noHoles i k hi)
  | live n pl =>
    exact False.elim ((e.live i n pl hi).2 (fun _ => False)
      (fun _ hv => (Nat.lt_irrefl 0) hv) (fun _ h => False.elim h))

def Result (p : Program) (budget : Nat) (args : List UInt64) (v : UInt64) : Prop :=
  ∃ before after h bound,
    evalPureModule before p.raw (args.map PureVal.scalar) = some (.scalar v) ∧
    evalPureModule after p.pureAnf (args.map PureVal.scalar) = some (.scalar v) ∧
    (∀ k ≥ bound, evalRcModule k p.rc (args.map PureVal.scalar) = .ok (.scalar v,h)) ∧
    Exact h (.scalar v) ∧ ClosedRcInv h {owned := [(0,.scalar v)]} ∧
    (∀ i, h.getCell i = .free) ∧
    ∀ k ≥ after * budget, ∃ snaps,
      evalModule k p.ssa (args.map tagScalar) #[] = some (.returned (tagScalar v) #[] snaps) ∧
      evalModule k p.tier2 (args.map tagScalar) #[] = some (.returned (tagScalar v) #[] snaps)

#trjitt_verify_axioms free_of_scalar
end Functional

open CicErasureSim CheckPerceusSim in
/-- Forward simulation of each terminating scalar call. Arguments must fit
    the tagged ABI. The result is stated in terms of the exported tag. -/
theorem apex_functional_pipeline_forall_inputs_sound
    {p : Functional.Program} {I : LowerSsaSim.Invariant} {budget : Nat}
    (cert : Functional.Ready p I budget) :
    ∀ (args : List UInt64) (actuals : List KExpr) (ρ : List CicVal) (fuel : Nat) (v : UInt64),
      (∀ x ∈ args, x.toNat < 2^63) →
      Inputs p.env actuals p.mask ρ (args.map PureVal.scalar) →
      evalCic fuel p.env [] (KExpr.mkApps (.const p.entry []) actuals) = some (.scalar v) →
      Functional.Result p budget args v := by
  intro args actuals ρ fuel v small inputs run
  obtain ⟨n,_,raw,_,rel⟩ := cic_erasure_simulation_sound inputs cert.erased run
  cases rel
  obtain ⟨k,pureRun⟩ := (Frontend.Specialize.compileAnf_pure_sound p.raw p.limits _ _).mp ⟨n,raw⟩
  change evalPureModule k p.pureAnf _ = _ at pureRun
  obtain ⟨rcOk,aeOk⟩ := Bool.and_eq_true_iff.mp cert.checked
  obtain ⟨_,heap,bound,stable,values,exactHeap⟩ := checkPerceusModule_sound rcOk pureRun
  cases values
  refine ⟨n,k,heap,bound,raw,pureRun,stable,exactHeap,exactHeap.ownership,
    Functional.free_of_scalar exactHeap,?_⟩
  intro steps enough
  obtain ⟨snaps,lowered⟩ :=
    LowerSsaSim.anf_to_machssa_cfg_simulates cert.cfg args small pureRun enough
  exact ⟨snaps,lowered,(checkAeRewrite_evalModule_sound _ _ _ _ _ _ aeOk).trans lowered⟩

#trjitt_verify_axioms apex_functional_pipeline_forall_inputs_sound

/-! The structured Wasm path uses the exact output of the strict rewrite as
    input to both emitters. The native conclusion concerns byte partitions,
    host packaging and the standalone image checks. -/
namespace WasmPipeline
open Wasm.Cfg

structure Image where
  fn : SinterFunc
  x : ByteArray
  wx : X64.X64ModWitness
  arm : ByteArray
  wa : Arm64.Arm64ModWitness

def Image.ir (a : Image) := (optimizeAeGraph (single a.fn)).1
def Image.elf (a : Image) := Elf64Host.writeHostElf64So (elfExports a.ir a.wx a.x.size) a.x
def Image.dylib (a : Image) :=
  MachO64Host.writeHostMachO64Dylib "@rpath/libmach.dylib" (darwinExports a.ir a.wa) a.arm

def Image.check (a : Image) : Bool :=
  checkNativeModuleX64 a.ir a.x a.wx && checkNativeModuleArm64 a.ir a.arm a.wa &&
  Elf64Host.checkStandaloneHostElf64 a.elf && MachO64Host.checkStandaloneMachO64 a.dylib

def compile (q : Code) (arity : Nat) : Option Image := do
  let f ← compileStructuredWasm q arity
  let (ir,t) := optimizeAeGraph (single f)
  if checkAeRewriteStrict (single f) ir t then
    let (x,wx) ← X64.emitModuleX64 ir
    let (arm,wa) ← Arm64.emitModuleArm64 ir
    let a : Image := ⟨f,x,wx,arm,wa⟩
    if a.check then some a else none
  else none

structure Native (a : Image) : Prop where
  wf : checkModuleWf a.ir = true
  xEmit : X64.emitModuleX64 a.ir = some (a.x,a.wx)
  armEmit : Arm64.emitModuleArm64 a.ir = some (a.arm,a.wa)
  xCheck : checkNativeModuleX64 a.ir a.x a.wx = true
  armCheck : checkNativeModuleArm64 a.ir a.arm a.wa = true
  xBytes : NativePartition (layoutX64 a.ir a.wx) a.x a.wx.observeTable
  armBytes : NativePartition (layoutArm64 a.ir a.wa) a.arm a.wa.observeTable
  elf : Elf64Host.checkStandaloneHostElf64 a.elf = true ∧ ElfAudit a.elf
  darwin : MachO64Host.checkStandaloneMachO64 a.dylib = true ∧ DarwinAudit a.dylib

theorem link {a : Image} (x : X64.emitModuleX64 a.ir = some (a.x,a.wx))
    (arm : Arm64.emitModuleArm64 a.ir = some (a.arm,a.wa)) (ok : a.check = true) :
    Native a := by
  simp only [Image.check, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨cx,ca⟩,elf⟩,mac⟩ := ok
  obtain ⟨wf,_,_,_,_,_,part,_⟩ := checkNativeModuleArm64_sound _ _ _ ca
  exact ⟨wf,x,arm,cx,ca,checkNativeModuleX64_partition cx,part,
    ⟨elf,elfAuditOfCheck _ _ elf⟩,⟨mac,darwinAuditOfCheck _ _ _ mac⟩⟩

#trjitt_verify_axioms link
end WasmPipeline

set_option maxHeartbeats 1200000 in
open Wasm.Cfg in
/-- All arguments and all linear memories, including executions that trap.
    Both evaluators produce the same entire outcome, including memory. -/
theorem apex_wasm_aegraph_forall_inputs_sound {q : Code} {arity : Nat} {a : WasmPipeline.Image}
    (ok : WasmPipeline.compile q arity = some a) :
    WasmPipeline.Native a ∧
    ∀ (args : List UInt64) (mem : ArenaView), args.length = arity →
      checkModuleWf (single a.fn) = true ∧
      evalModule a.fn.numOps.toNat a.ir args #[mem] = some (evalStructured q args mem) := by
  unfold WasmPipeline.compile at ok
  obtain ⟨f,hf,ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  case isFalse => cases ok
  next ae =>
    obtain ⟨⟨x,wx⟩,hx,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨y,wy⟩,hy,ok⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at ok
    split at ok
    case isFalse => cases ok
    next valid =>
      cases ok
      refine ⟨WasmPipeline.link hx hy valid,?_⟩
      intro args mem len
      have sim := structuredWasm_to_machSsa_eval_sound q f args mem (len.symm ▸ hf)
      exact ⟨sim.1,(checkAeRewrite_evalModule_sound _ _ _ _ _ _ ae).trans sim.2⟩

#trjitt_verify_axioms apex_wasm_aegraph_forall_inputs_sound

namespace Functional.Twice
open LowerSsaSim

/-- A kernel definition with an actual argument. Delta reduction creates
    closure calls. Specialization exposes the addition and RC drops x. -/
def name := KName.mkSimple "twice"
def env : KEnv :=
  let word := KExpr.const (.mkSimple "UInt64") []
  ⟨[.defn name [] (.forallE .anonymous word word)
     (.lam .anonymous word (KExpr.mkApps (.const (.mkStr2 "UInt64" "add") []) [.bvar 0,.bvar 0])) none], []⟩

def prog : Program :=
  { env, entry := name, mask := [false]
    raw := (CicErasureSim.eraseCicToAnf env [false] name).toOption.getD ⟨[],0⟩
    limits := { inlineDepth := 12, budget := 96 } }

def body : AnfExp := .letVal 2 (.prim .add (.var 0) (.var 0)) (.ret (.var 2))
def code : List SinterSlot :=
  [.aluImm .sub64 2 0 1, .alu .add64 3 2 0]
def sum : Wire := .alu .add64 (.alu .sub64 (.reg 0) (.lit 1)) (.reg 0)
def regs (x : UInt64) : Regs := #[tagScalar x,0,0,0]

inductive Inv : Invariant where
  | start (x : UInt64) :
    Inv (project [(0,.input x)]) [] body ⟨0,0,0⟩ (regs x)

def specialized : AnfModule :=
  ⟨[{name := "cic.0", params := [(0,.owned)], body, nextFreshId := 5}],0⟩

def elaborated : AnfModule :=
  ⟨[{name := "cic.0", params := [(0,.owned)], nextFreshId := 5,
     body := .letVal 2 (.prim .add (.var 0) (.var 0)) (.drop 0 (.ret (.var 2)))}],0⟩

set_option maxRecDepth 32768 in
theorem stages : prog.pureAnf = specialized ∧ prog.rc = elaborated := ⟨rfl,rfl⟩

set_option maxRecDepth 65536 in
theorem facts :
    prog.check = true ∧
    prog.ssa.entryFunc = 0 ∧ readEntry prog.ssa 0 = some (0,4,[0]) ∧
    checkSlice prog.ssa ⟨0,0,0⟩ (.observePt 100 1 :: code) ⟨0,0,3⟩ = true ∧
    checkSlice prog.ssa ⟨0,0,3⟩ [.ret .i64 3 1] ⟨0,0,4⟩ = true ∧
    validate 4 code (.ret 3) sum = true := by
  unfold Program.check Program.tier2 Program.ssa
  rw [stages.1, stages.2]
  decide +kernel

private theorem cfg {m : SinterModule} (main : m.entryFunc = 0)
    (en : readEntry m 0 = some (0,4,[0]))
    (ops : checkSlice m ⟨0,0,0⟩ (.observePt 100 1 :: code) ⟨0,0,3⟩ = true)
    (ret : checkSlice m ⟨0,0,3⟩ [.ret .i64 3 1] ⟨0,0,4⟩ = true)
    (checked : validate 4 code (.ret 3) sum = true) :
    Certified specialized m Inv 6 := by
  constructor
  · intro ρ js e p rs live
    cases live with
    | start x =>
      let a : Symbol (regs x) := .input 0 x rfl
      have safe : Cell.Safe .add a.cell a.cell := by intro h; contradiction
      let z := Symbol.combine .add a a safe
      obtain ⟨r,run,out⟩ := validate_sound (rs := regs x) checked
      change rd r 3 = tagScalar x - 1 + tagScalar x at out
      have hsum : rd r 3 = tagScalar z.cell.raw := by
        rw [Cell.tagged, LowerSsaSim.tag_payload]
        exact out.trans (Perceus.tagged_add x x)
      exact ⟨[(0,.input x)],.observePt 100 1 :: code,_,rfl,by decide,checkSlice_sound ops,
        .emit (rs' := regs x) rfl (Region.prepend run
          (.prim (u := a.cell) (v := a.cell) rfl rfl safe
            (.done (.ret (.ret (c := z.cell) rfl hsum) (checkSlice_sound ret).first))))⟩
  · intro d hd args _ len
    have he : some ({ name := "cic.0", params := [(0,.owned)], body, nextFreshId := 5 }
        : AnfFunDecl) = some d := hd
    cases he
    change 1 = args.length at len
    match args with
    | [x] =>
      rw [main]
      exact ⟨_,_,readEntry_sound en rfl,.start x⟩
    | [] | _::_::_ => simp at len

#trjitt_verify_axioms cfg

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1200000 in
theorem ready : Ready prog Inv 6 := by
  obtain ⟨ok,main,en,ops,ret,checked⟩ := facts
  have erased : CicErasureSim.eraseCicToAnf env [false] name = .ok prog.raw := rfl
  have compiled : compile env name [false] prog.limits = some prog := by
    unfold compile
    rw [erased]
    change (if prog.check then some prog else none) = _
    rw [ok,ite_eq_left rfl]
  apply ready_of_compile compiled
  rw [stages.1]
  exact cfg main en ops ret checked

#trjitt_verify_axioms ready

def word (x : UInt64) := KExpr.app (.const (.mkStr2 "UInt64" "ofNat") []) (.lit (.natVal x.toNat))

open CicErasureSim in
private theorem literal (x : UInt64) :
    readExpr env (resolveBase env) none [] (.lit (.natVal x.toNat)) = .ok ⟨.word x,[]⟩ := by
  simp [readExpr,bounded,x.toNat_lt]

open CicErasureSim in
theorem all_inputs (x : UInt64) (small : x.toNat < 2^63) :
    Result prog 6 [x] (x+x) := by
  have val : evalCic 8 env [] (word x) = some (.scalar x) := by
    unfold evalCic decode word
    rw [readExpr,literal]
    rfl
  have args : Inputs env [word x] [false] [.scalar x] [.scalar x] := by
    simpa [Datum.source,Datum.target] using
      Inputs.live (env := env) (word x) (.word x) 8 .nil (by rw [Datum.source]; exact val)
  have call : evalCic 32 env [] (KExpr.app (.const name []) (word x)) = some (.scalar (x+x)) := by
    unfold evalCic decode word
    rw [readExpr,readExpr,readExpr,literal]
    rfl
  exact apex_functional_pipeline_forall_inputs_sound ready [x] [word x] [.scalar x] 32 (x+x)
    (by simpa using small) args call

/-- #tooth. Removing the final drop leaves ownership of the input unaccounted for. -/
theorem tooth_missing_drop :
    CheckPerceusSim.checkPerceusModule prog.pureAnf prog.pureAnf = false := by
  rw [stages.1]
  decide +kernel

#trjitt_verify_axioms stages
#trjitt_verify_axioms facts
#trjitt_verify_axioms literal
#trjitt_verify_axioms all_inputs
#trjitt_verify_axioms tooth_missing_drop
end Functional.Twice

namespace WasmPipeline
open Wasm.Cfg

/-- One i64 address, including addresses outside the supplied arena.
    The guard and both outcomes are part of the checked CFG. -/
def load64 : Code := .instr (.localGet 0) (.instr (.memLoad false .w64 true 0) .done)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem load64_accepted : (compile load64 1).isSome = true := by decide +kernel

theorem load64_all_memories :
    ∃ a, compile load64 1 = some a ∧ Native a ∧
      ∀ (addr : UInt64) (mem : ArenaView),
        evalModule a.fn.numOps.toNat a.ir [addr] #[mem] =
          some (evalStructured load64 [addr] mem) := by
  obtain ⟨a,ok⟩ := Option.isSome_iff_exists.mp load64_accepted
  obtain ⟨native,sim⟩ := apex_wasm_aegraph_forall_inputs_sound ok
  exact ⟨a,ok,native,fun addr mem => (sim [addr] mem rfl).2⟩

/-- #tooth. The address local is unavailable at arity zero. -/
theorem tooth_missing_address : compile load64 0 = none := by rfl

#trjitt_verify_axioms load64_accepted
#trjitt_verify_axioms load64_all_memories
#trjitt_verify_axioms tooth_missing_address
end WasmPipeline

end Sinter.Cert
