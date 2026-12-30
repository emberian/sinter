/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.LeanExpr
import Sinter.Frontend.WasmCfgSim
import Sinter.Cert.CheckNative
import Sinter.Object.Elf64Host
import Sinter.Object.MachO64Host
import Sinter.Runtime.RuntimeWf

/-! Closed native packaging witnesses. Keep the ISA model environments
out of these computations. The semantic refinements use their results. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Cert
open Sinter.Ir Sinter.Backend Sinter.Frontend Sinter.Perceus Sinter.Object
open Sinter.Opt.AeGraph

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

theorem replaySound {env : KEnv} (ok : env.csimpRules.all (replayRewrite env) = true) :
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

def foldedReturn (rc : AnfModule) : Bool :=
  match rc.funcs[rc.entryFunc]? with
  | some d => match d.body with
    | .ret (.scalar n) => n == 42
    | _ => false
  | none => false

/-- Evaluate the expensive serialized witness once, including both images,
    both observation tables and a mutation passed back to the byte checker. -/
def inspectBuild (a : CertifiedDualIsaArtifact) : Bool :=
  match evalModule 16 a.ir [] #[] with
  | some (.returned n _ _) =>
    n == tagScalar 42 && dictionaryEliminated a && foldedReturn a.rc &&
    0 < a.x64Witness.observeTable.size && 0 < a.arm64Witness.observeTable.size &&
    0 < a.x64Code.size && !checkNativeModuleX64 a.ir (flipFirst a.x64Code) a.x64Witness
  | _ => false

-- Resolve reads across segment boundaries without traversing page padding.
private theorem readList (img : ByteArray) :
    Elf64Host.rdByte img = Elf64Host.rdByteList img.data.toList := rfl

private theorem readSegment (a b : List UInt8) :
    Elf64Host.rdByteList (a ++ b) = fun i =>
      if i < a.length then Elf64Host.rdByteList a i else Elf64Host.rdByteList b (i - a.length) := by
  funext i
  have h (xs : List UInt8) (n : Nat) : Elf64Host.rdByteList xs n = (xs[n]?.getD 0).toBitVec := by
    rw [← List.head?_drop]
    unfold Elf64Host.rdByteList
    cases xs.drop n <;> rfl
  split
  next lt => rw [h,h,List.getElem?_append_left lt]
  next ge => rw [h,h,List.getElem?_append_right (Nat.le_of_not_gt ge)]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem buildFacts (b : ByteArray) (hb : b = apexSlab) :
    (match compileMachKEnvToCertifiedNative b apexEntry with
     | .ok a => inspectBuild a
     | .error _ => false) = true := by
  unfold compileMachKEnvToCertifiedNative checkBytes
  simp only [package,
    Elf64Host.checkStandaloneHostElf64, ← Elf64Host.rdByte_direct, readList,
    Elf64Host.writeHostElf64So,
    CodeBuf.zeros, CodeBuf.put, ByteArray.toList_data_append, readSegment,
    List.length_append, Array.toList_replicate, List.length_replicate]
  subst b
  witness_refl

theorem buildAccepted :
    ∃ a, compileMachKEnvToCertifiedNative apexSlab apexEntry = .ok a ∧ inspectBuild a = true := by
  have h := buildFacts apexSlab rfl
  cases he : compileMachKEnvToCertifiedNative apexSlab apexEntry with
  | error e => rw [he] at h; cases h
  | ok a => rw [he] at h; exact ⟨a, rfl, h⟩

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

/-- One i64 address, including addresses outside the supplied arena.
    The guard and both outcomes are part of the checked CFG. -/
def load64 : Code := .instr (.localGet 0) (.instr (.memLoad false .w64 true 0) .done)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem loadChecked (q : Code) (eq : q = load64) : (compile q 1).isSome = true := by
  simp only [compile, Image.check, Image.elf, Image.dylib,
    Elf64Host.checkStandaloneHostElf64, ← Elf64Host.rdByte_direct, readList,
    Elf64Host.writeHostElf64So,
    CodeBuf.zeros, CodeBuf.put, ByteArray.toList_data_append, readSegment,
    List.length_append, Array.toList_replicate, List.length_replicate]
  subst q
  witness_refl

theorem load64_accepted : (compile load64 1).isSome = true := loadChecked _ rfl

end WasmPipeline
end Sinter.Cert
