/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.LeanExpr
import Sinter.Frontend.Wasm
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

def checkContainers (a : CertifiedDualIsaArtifact) : Bool :=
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
      let m := checkedMiddleEnd (Tmc.lower rc #[])
      match X64.emitModuleX64 m, Arm64.emitModuleArm64 m with
      | some (x, wx), some (a, wa) =>
        let art := package env opt rc m x wx a wa
        if art.checkContainers then .ok art else .error "host image rejected"
      | _, _ => .error "native emission failed"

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
  act.run { env, csimpMap := indexAliases csimpMap }

def erasedAnf (p : Nat × EraseSt) : AnfModule := ⟨p.2.outFuncs.toList.map AnfFunDecl.closeSlots, p.1⟩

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

def inspectBuild (a : CertifiedDualIsaArtifact) : Bool :=
  dictionaryEliminated a &&
  0 < a.x64Witness.observeTable.size && 0 < a.arm64Witness.observeTable.size &&
  0 < a.x64Code.size && !checkNativeModuleX64 a.ir (flipFirst a.x64Code) a.x64Witness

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
  unfold compileMachKEnvToCertifiedNative checkContainers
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
open Wasm

structure Image where
  src : SinterModule
  x : ByteArray
  wx : X64.X64ModWitness
  arm : ByteArray
  wa : Arm64.Arm64ModWitness

def Image.ir (a : Image) := checkedMiddleEnd a.src
def Image.elf (a : Image) := Elf64Host.writeHostElf64So (elfExports a.ir a.wx a.x.size) a.x
def Image.dylib (a : Image) :=
  MachO64Host.writeHostMachO64Dylib "@rpath/libmach.dylib" (darwinExports a.ir a.wa) a.arm

def Image.check (a : Image) : Bool :=
  Elf64Host.checkStandaloneHostElf64 a.elf && MachO64Host.checkStandaloneMachO64 a.dylib

def compile (q : WasmModule) (entry : String) : Option Image := do
  let f ← compileWasmModule q entry
  let ir := checkedMiddleEnd f
  let (x,wx) ← X64.emitModuleX64 ir
  let (arm,wa) ← Arm64.emitModuleArm64 ir
  let a : Image := ⟨f,x,wx,arm,wa⟩
  if a.check then some a else none

/-- Follow the original Wasm instruction semantics on the caller's actual
memory, including traps. The memory in the answer comes from the returned
store. This is the scalar ABI with one linear memory. -/
private def project (r : Option (Option WasmVal × WasmStore ⊕ UInt32 × WasmStore)) :
    Option StepOutcome := do
  let result ← r
  match result with
  | .inl (some v,st) => return .returned v.lo #[st.mem] []
  | .inl (none,st) => return .returned 0 #[st.mem] []
  | .inr (code,st) => return .trapped code #[st.mem] []

def outcome (wm : WasmModule) (fuel fn : Nat) (args : List UInt64) (mem : ArenaView) :=
  project (evalWasmCall wm fuel fn (args.map fun x => ⟨x,0⟩) ⟨[],[],mem⟩)

def moduleOf (params : List WasmTy) (body : List WasmInstr) : WasmModule :=
  { types := [⟨params,some .i64⟩], funcTypes := [0], memories := [⟨1,none,false⟩]
    funcs := [⟨0,[],body⟩], exports := [⟨"run",0,0⟩] }

def loadBody : List WasmInstr := [.localGet 0, .memLoad .i64 .w64 true 0]
def load64 := moduleOf [.i32] loadBody

/-- The exact binary consumed by the CLI, including the memory section. -/
def loadBinary : ByteArray := ⟨#[
  0,97,115,109,1,0,0,0, 1,6,1,96,1,127,1,126, 3,2,1,0, 5,3,1,0,1,
  7,7,1,3,114,117,110,0,0, 10,9,1,7,0,32,0,41,3,0,11]⟩

set_option maxRecDepth 65536 in
theorem load_parsed : parseWasmBinary loadBinary = some load64 := by witness_refl

def loadSource := (compileWasmModule load64 "run").getD default

set_option maxRecDepth 65536 in
theorem load_compiled : compileWasmModule load64 "run" = some loadSource := by witness_refl

private def low (x : UInt64) := x &&& 0xffffffff

theorem end_offset (x : UInt64) (off : UInt32) (w : MemWidth) :
    (low x + (off.toNat + w.bytes).toUInt64).toNat = (low x).toNat + off.toNat + w.bytes := by
  have hx : (low x).toNat ≤ 4294967295 := by
    unfold low
    rw [UInt64.toNat_and]
    exact Nat.and_le_right
  have hw := w.bytes_le_16
  have ho := off.toNat_lt
  rw [UInt64.toNat_add, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (by change _ < 2^64; omega),
    Nat.mod_eq_of_lt (by omega)]
  omega

theorem cmp_oob (m : ArenaView) (i : UInt64) (w : MemWidth) (off : UInt32) :
    (evalCmp .ugt false (low i + (off.toNat + w.bytes).toUInt64) m.byteLen != 0) = true ↔
      (low i).toNat + off.toNat + w.bytes > m.byteLen.toNat := by
  simp only [evalCmp, Bool.false_eq_true, ↓reduceIte, ne_eq, bne_iff_ne, UInt64.lt_iff_toNat_lt, end_offset, gt_iff_lt]
  split <;> simp_all


theorem outcome_load (addr : UInt64) (mem : ArenaView) :
    let i := low addr
    outcome load64 2 0 [addr] mem =
      if i.toNat + 8 > mem.byteLen.toNat then some (.trapped 16 #[mem] [])
      else some (.returned (mem.readMasked .w64 true i 0) #[mem] []) := by
    let i := low addr
    have access : evalWasmAtomic load64 (some .i64) [⟨addr,0⟩] [⟨addr,0⟩]
        ⟨[],[],mem⟩ (.memLoad .i64 .w64 true 0) =
        if i.toNat + 8 > mem.byteLen.toNat then some (.trapped 16 ⟨[],[],mem⟩)
        else some (.normal [⟨mem.readMasked .w64 true i 0,0⟩] [⟨addr,0⟩] ⟨[],[],mem⟩) := rfl
    let finish := fun (r : Option WasmFlow) =>
      let executed := match r with
        | some (.normal stk locs st) => some (WasmFlow.normal stk locs st)
        | other => other
      let answer : Option (Option WasmVal × WasmStore ⊕ UInt32 × WasmStore) :=
        match executed with
        | none => none
        | some (.normal stk _ st) => some (.inl (stk.head?,st))
        | some (.brOut 0 v _ st) => some (.inl (v,st))
        | some (.brOut (_+1) _ _ _) => none
        | some (.retOut v st) => some (.inl (v,st))
        | some (.tailTo f args st) => evalWasmCallAux load64 2 1 f args st
        | some (.trapped c st) => some (.inr (c,st))
      project answer
    change finish (evalWasmAtomic load64 (some .i64) [⟨addr,0⟩] [⟨addr,0⟩]
        ⟨[],[],mem⟩ (.memLoad .i64 .w64 true 0)) = _
    rw [access]
    split <;> witness_refl

private def beforeBranch (addr : UInt64) (mem : ArenaView) (flag : UInt64) : ExecState :=
  ⟨0,0,4,#[addr,0,mem.byteLen,low addr,low addr + 8,flag,0,0,0],#[],[],#[mem],[]⟩

/- The comparison is the first control transfer. Factor it out before
reducing either interpreter, to keep the address and memory symbolic. -/
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem load_steps (addr : UInt64) (mem : ArenaView) :
    evalModule 8 loadSource [addr] #[mem] = outcome load64 2 0 [addr] mem := by
  let i := low addr
  let flag := evalCmp .ugt false (i + 8) mem.byteLen
  have prefixSteps : evalModule 8 loadSource [addr] #[mem] =
      runSteps 4 loadSource (beforeBranch addr mem flag) := by witness_refl
  rw [prefixSteps, outcome_load]
  have cmp : flag = if i.toNat + 8 > mem.byteLen.toNat then 1 else 0 := by
    have safe : (i+8).toNat = i.toNat+8 := end_offset addr 0 .w64
    simp [flag,evalCmp,UInt64.lt_iff_toNat_lt,safe]
  rw [cmp]
  split <;> witness_refl

/-- #tooth. Crossing the end by one byte traps with the original memory. -/
theorem tooth_oob (mem : ArenaView) (h : mem.byteLen = 8) :
    evalModule 8 loadSource [1] #[mem] = some (.trapped 16 #[mem] []) := by
  rw [load_steps]
  rcases mem with ⟨_,_,len,_⟩
  change len = 8 at h
  subst len
  rfl

/-- #tooth. Missing result on fallthrough and a branch reaching below
the current frame's stack floor are both rejected by production validation. -/
theorem tooth_stack_arity :
    compileWasmModule (moduleOf [] [.block (some .i64) [],.i64Const 5]) "run" = none ∧
    compileWasmModule (moduleOf [] [.i64Const 5,.block none [.br 1]]) "run" = none :=
  ⟨rfl,rfl⟩

/-- This branch skips both the load and the store. The other arm uses a
    nested conditional to choose the increment. The addresses and branch
    conditions are Wasm i32s, while the locals and return value are i64s. -/
def diamond := moduleOf [.i64,.i64] [
  .block (some .i64) [
    .localGet 0, .localGet 1, .i32WrapI64, .brIf 0, .drop,
    .localGet 0, .i32WrapI64, .localGet 0, .i32WrapI64, .memLoad .i64 .w64 true 0,
    .localGet 0, .i32WrapI64, .ifElse (some .i64) [.i64Const 1] [.i64Const 2],
    .intBin true .add64, .localTee 1, .memStore .i64 .w64 0, .localGet 1]]

/-- Exercise both arms through the production lowerer. Keep replay of
    the branching store out of the kernel's reduction of the native images. -/
private def checkDiamond : Bool := Id.run do
  let some m := compileWasmModule diamond "run" | return false
  let mem : ArenaView := ⟨0,7,8,⟨#[7,0,0,0,0,0,0,0]⟩⟩
  for (x,y) in [(0,0),(1,0),(11,1)] do
    for result in [outcome diamond 32 0 [x,y] mem, evalModule 64 m [x,y] #[mem]] do
      match result with
      | some (.returned v #[a] []) =>
        if y == 1 then
          if v != x || a.bytes.data != mem.bytes.data then return false
        else if x != 0 || v != 9 || a.bytes.data != #[9,0,0,0,0,0,0,0] then return false
      | some (.trapped 16 #[a] []) =>
        if x != 1 || a.bytes.data != mem.bytes.data then return false
      | _ => return false
  return true

#guard checkDiamond

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
private theorem loadChecked (q : WasmModule) (eq : q = load64) : (compile q "run").isSome = true := by
  simp only [compile, Image.check, Image.elf, Image.dylib,
    Elf64Host.checkStandaloneHostElf64, ← Elf64Host.rdByte_direct, readList,
    Elf64Host.writeHostElf64So,
    CodeBuf.zeros, CodeBuf.put, ByteArray.toList_data_append, readSegment,
    List.length_append, Array.toList_replicate, List.length_replicate]
  subst q
  witness_refl

theorem load64_accepted : (compile load64 "run").isSome = true := loadChecked _ rfl

end WasmPipeline
end Sinter.Cert
