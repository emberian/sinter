/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.CicErasureSim
import Sinter.Perceus.UnboxContify
import Sinter.Perceus.TailModMonoid
import Sinter.Cert.UpfrontNative
import Sinter.Cert.UpfrontObjects

/-!
One input-quantified correctness theorem for the tagged scalar compiler.
The input environment is the computational export consumed by CicErasureSim.
Only source declarations and replacement witnesses are inspected for admission.
Instruction selection rejects expressions outside the proved family.
-/
set_option autoImplicit false
namespace Sinter.Cert

open Sinter.Ir Sinter.Frontend Sinter.Perceus Sinter.Backend
open Perceus.Upfront CheckPerceusSim Frontend.CicErasureSim

structure VerifiedNativeBundle where
  arity : Nat
  erased : AnfModule
  optimized : AnfModule
  pureAnf : AnfModule
  rcAnf : AnfModule
  ssa : SinterModule
  x64 : ByteArray
  arm64 : ByteArray
  xWitness : X64.X64ModWitness
  aWitness : Arm64.Arm64ModWitness
  elf64So : ByteArray
  machO64Dylib : ByteArray

namespace UpfrontCompiler

/-- Resolve once. Read arity from the resolved entry, before constructing
    the worker table. This interface exports only live scalar arguments. -/
def eraseEntry (env : KEnv) (entry : KName) : Except String (Nat × AnfModule) :=
  if checkRules env then
    match resolveAt env (rewritten env) (env.decls.length + 2) entry [] with
    | .error why => .error s!"CIC erasure refused {reprStr why}"
    | .ok fn =>
      let n := fn.mask.length
      if fn.mask == List.replicate n false then
        .ok (n,⟨emit fn.mask.reverse 0 (wrapper fn 0 n).term,0⟩)
      else .error "the verified ABI requires live scalar arguments"
  else .error "unverified @[csimp] rule"

theorem eraseEntry_eq {env : KEnv} {entry : KName} {n : Nat} {m : AnfModule}
    (h : eraseEntry env entry = .ok (n,m)) :
    eraseCicToAnf env (List.replicate n false) entry = .ok m := by
  unfold eraseEntry at h
  split at h <;> try contradiction
  rename_i rules
  split at h <;> try contradiction
  rename_i fn resolved
  dsimp only at h
  split at h <;> try contradiction
  rename_i mask
  cases h
  rw [← beq_iff_eq.mp mask]
  simp only [eraseCicToAnf,eraseAtLevels,rules,↓reduceIte,resolved,compileSource,
    List.take_length,beq_self_eq_true]

def optimize (m : AnfModule) := tailModMonoid (UnboxContify.unboxContify m)

theorem optimize_sound (m : AnfModule) (a : List PureVal) (v : PureVal) :
    (∃ k, evalPureModule k m a = some v) ↔ (∃ k, evalPureModule k (optimize m) a = some v) :=
  (UnboxContify.unboxContify_sound _ _ _).trans (tailModMonoid_sound _ _ _)

def assemble (n : Nat) (erased optimized : AnfModule) (p : Upfront.Kernel) : VerifiedNativeBundle :=
  let ssa := p.ssa
  let (x,wx) := p.emitVerifiedX64
  let (a,wa) := p.emitVerifiedArm64
  let pureAnf := p.anf
  { arity := n, erased, optimized, pureAnf, rcAnf := elabPerceusSafe pureAnf, ssa
    x64 := x, arm64 := a, xWitness := wx, aWitness := wa
    elf64So := UpfrontObjects.elf x, machO64Dylib := UpfrontObjects.macho a }

/-- Literal arguments in the scalar computational model. -/
def actuals (a : Args) : List KExpr := a.map fun x => .lit (.natVal x.toNat)

theorem literal (env : KEnv) (x : UInt64) :
    evalCic 1 env [] (.lit (.natVal x.toNat)) = some (CicVal.scalar x) := by
  have hx : x.toNat < 2^64 := UInt64.toNat_lt x
  simp [evalCic,decode,readExpr,bounded,hx,reduce,Except.toOption]

theorem inputs (env : KEnv) (a : Args) :
    Inputs env (actuals a) (List.replicate a.length false)
      (a.reverse.map CicVal.scalar) (a.map PureVal.scalar) := by
  rw [← List.reverse_reverse a]
  generalize a.reverse = xs
  induction xs with
  | nil => exact .nil
  | cons x as ih =>
    have step := Inputs.live (.lit (.natVal x.toNat)) (.word x) 1 ih
      (by rw [Datum.source]; exact literal env x)
    have rep (k : Nat) : List.replicate k false ++ [false] = List.replicate (k+1) false := by
      induction k with
      | zero => rfl
      | succ k ih => exact congrArg (false :: ·) ih
    simpa [actuals,Datum.source,Datum.target,rep] using step

theorem all_free {heap : RcHeap} {v : UInt64} (h : Exact heap (.scalar v)) :
    ∀ i, heap.getCell i = .free := by
  intro i
  cases hi : heap.getCell i with
  | free => rfl
  | reuseHole k => exact False.elim (h.noHoles i k hi)
  | live n pl =>
    exact False.elim ((h.live i n pl hi).2 (fun _ => False)
      (fun _ hv => (Nat.lt_irrefl 0) hv) (fun _ hf => False.elim hf))

structure Static (b : VerifiedNativeBundle) : Prop where
  lowered : lowerVerifiedAnfToSsa b.optimized = .ok b.ssa
  elaborated : elabPerceusSafe b.pureAnf = b.rcAnf
  rc : checkPerceusModule b.pureAnf b.rcAnf = true
  wf : checkModuleWf b.ssa = true
  xEmitted : X64.emitModuleX64 b.ssa = some (b.x64,b.xWitness)
  aEmitted : Arm64.emitModuleArm64 b.ssa = some (b.arm64,b.aWitness)
  xValid : checkNativeModuleX64 b.ssa b.x64 b.xWitness = true
  aValid : checkNativeModuleArm64 b.ssa b.arm64 b.aWitness = true
  xEntry : b.xWitness.funcs[0]!.entryOff = 0
  aEntry : b.aWitness.funcs[0]!.entryOff = 0
  frame : Arm64.frameBytes b.aWitness.funcs[0]!.alloc.numSpills
    b.aWitness.funcs[0]!.alloc.numSpill128 ≤ 4080
  xGraph : ∃ g, checkGraph xIsa g b.ssa (layoutX64 b.ssa b.xWitness) = true
  aGraph : ∃ g, checkGraph aIsa g b.ssa (layoutArm64 b.ssa b.aWitness) = true
  elfBytes : b.elf64So = UpfrontObjects.elf b.x64
  machoBytes : b.machO64Dylib = UpfrontObjects.macho b.arm64
  elfText : (b.elf64So.data.toList.drop 4096).take b.x64.size = b.x64.data.toList
  machoText : (b.machO64Dylib.data.toList.drop 1024).take b.arm64.size = b.arm64.data.toList
  elf : Object.Elf64Host.checkStandaloneHostElf64 b.elf64So = true
  macho : Object.MachO64Host.checkStandaloneMachO64 b.machO64Dylib = true

set_option maxRecDepth 65536 in
theorem assemble_sound (n : Nat) (erased optimized : AnfModule) (p : Upfront.Kernel)
    (lo : lower optimized = .ok p) : Static (assemble n erased optimized p) := by
  obtain ⟨x,xe,xp,xs⟩ := p.emitVerifiedX64_sound
  obtain ⟨a,ae,ap,asize,frame⟩ := p.emitVerifiedArm64_sound
  have lowered : lowerVerifiedAnfToSsa optimized = .ok p.ssa := by
    unfold lowerVerifiedAnfToSsa
    rw [lo]
    rfl
  exact ⟨lowered, rfl, p.elabPerceusSafe_checks, p.wf,
    X64.emitSupported_eq _ p.wf p.supportsX64, Arm64.emitSupported_eq _ p.wf p.supportsArm64,
    x,a,xe,ae,frame,⟨p.xGraph,p.xFragment⟩,⟨p.aGraph,p.aFragment⟩,rfl,rfl,
    UpfrontObjects.elf_text p.emitVerifiedX64.1 xp, UpfrontObjects.macho_text p.emitVerifiedArm64.1 ap,
    UpfrontObjects.elf_ok p.emitVerifiedX64.1 xp xs, UpfrontObjects.macho_ok p.emitVerifiedArm64.1 ap asize⟩

theorem entry_exp {m : AnfModule} {args : List PureVal} {heap : RcHeap}
    {v : UInt64} {bound : Nat}
    (stable : ∀ k ≥ bound, evalRcModule k m args = .ok (.scalar v,heap)) :
    ∃ d, m.funcs[m.entryFunc]? = some d ∧
      ∀ k ≥ bound, evalRcExp k m.funcs (encodeArgs {} args).2
        (entryEnv d.params (encodeArgs {} args).1) [] (entryBody m.entryFunc d) =
          .ok (.scalar v,heap) := by
  have h := stable bound (Nat.le_refl _)
  unfold evalRcModule at h stable
  cases hd : m.funcs[m.entryFunc]? <;> simp only [hd] at h stable <;> try contradiction
  split at h <;> try contradiction
  rename_i len
  refine ⟨_,rfl,?_⟩
  simpa only [len,↓reduceIte] using stable

def Runs (b : VerifiedNativeBundle) (a : Args) (v : UInt64) : Prop :=
  (∃ k, evalPureModule k b.erased (a.map PureVal.scalar) = some (.scalar v)) ∧
  (∃ k, evalPureModule k b.optimized (a.map PureVal.scalar) = some (.scalar v)) ∧
  evalPureModule 4 b.pureAnf (a.map PureVal.scalar) = some (.scalar v) ∧
  (∃ heap bound, (∀ k ≥ bound, evalRcModule k b.rcAnf (a.map PureVal.scalar) = .ok (.scalar v,heap)) ∧
    Exact heap (.scalar v) ∧ (∀ i, heap.getCell i = .free) ∧
    ∃ d, b.rcAnf.funcs[b.rcAnf.entryFunc]? = some d ∧
      ∀ k ≥ bound, let encoded := encodeArgs {} (a.map PureVal.scalar)
        evalRcExp k b.rcAnf.funcs encoded.2 (entryEnv d.params encoded.1) []
          (entryBody b.rcAnf.entryFunc d) = .ok (.scalar v,heap)) ∧
  (∃ k sn, evalModule k b.ssa (a.map tagScalar) #[] = some (.returned (tagScalar v) #[] sn)) ∧
  (∀ o : ZellicX86.Oracle, ∃ steps s k,
    runX64Steps Scalar.baseProfile o steps (Compositional.x64CallEntry b.x64 (a.map tagScalar)) 0 =
      some (s,k) ∧ s.cpu.gpr.rax = (tagScalar v).toBitVec ∧
      s.cpu.gpr.rsp = 0x12000 ∧ s.cpu.rip = 0x100) ∧
  ∃ steps, let s := runArm64Steps steps (armCallEntry b.arm64 0 (a.map tagScalar))
    read_err s = .None ∧ read_gpr 64 0 s = (tagScalar v).toBitVec ∧
    read_pc s = 0x100#64 ∧ read_gpr 64 31 s = armStackTop

theorem run_sound {env : KEnv} {entry : KName} {n : Nat} {m : AnfModule} {p : Upfront.Kernel}
    (er : eraseEntry env entry = .ok (n,m)) (lo : lower (optimize m) = .ok p)
    (cert : Static (assemble n m (optimize m) p))
    (a : Args) (fuel : Nat) (v : UInt64) (len : a.length = n)
    (small : ∀ x ∈ a, x.toNat < 2^63)
    (ev : evalCic fuel env [] (KExpr.mkApps (.const entry []) (actuals a)) = some (.scalar v)) :
    Runs (assemble n m (optimize m) p) a v := by
  have erasure := eraseEntry_eq er
  rw [← len] at erasure
  obtain ⟨k,_,raw,_,rel⟩ := cic_erasure_simulation_sound (inputs env a) erasure ev
  cases rel
  obtain ⟨j,opt⟩ := (optimize_sound m _ _).mp ⟨k,raw⟩
  obtain ⟨arity,eq⟩ := lower_sound lo opt
  have pureRun := p.anf_eval a arity
  rw [eq] at pureRun
  obtain ⟨_,heap,bound,stable,related,exactHeap⟩ := checkPerceusModule_sound cert.rc pureRun
  cases related
  obtain ⟨steps,sn,ssa⟩ := (lowerVerifiedAnfToSsa_sound cert.lowered).2 a j v small opt
  refine ⟨⟨k,raw⟩,⟨j,opt⟩,pureRun,⟨heap,bound,stable,exactHeap,all_free exactHeap,entry_exp stable⟩,⟨steps,sn,ssa⟩,?_,?_⟩
  · obtain ⟨_,checked⟩ := cert.xGraph
    exact fun o => simulates_multiblock_cfg_x64 cert.xValid checked o ssa
  · obtain ⟨_,checked⟩ := cert.aGraph
    obtain ⟨n,s,rfl,err,val,sp,pc⟩ := simulates_multiblock_cfg_arm64 cert.aValid checked ssa
    exact ⟨n,err,val,pc,sp⟩

#trjitt_verify_axioms assemble_sound
#trjitt_verify_axioms run_sound
end UpfrontCompiler

open UpfrontCompiler

/-- Compile one scalar entry with the Sinter view-table ABI, including
    multiplication, bitwise operations, two-way branches and counted successor loops. -/
def compileVerified (env : KEnv) (entry : KName) : Except String VerifiedNativeBundle :=
  match eraseEntry env entry with
  | .error e => .error e
  | .ok (n,m) =>
    let opt := optimize m
    match lower opt with
    | .error e => .error e
    | .ok p => .ok (assemble n m opt p)

/-- Admission discharges all static obligations. The remaining premises
    concern a runtime call only. Tagged arithmetic preserves the returned
    word even on overflow. Recovering the untagged value requires it to fit. -/
theorem compileVerified_correct {env : KEnv} {entry : KName} {b : VerifiedNativeBundle}
    (ok : compileVerified env entry = .ok b) :
    VerifiedCsimpEnv env ∧
    eraseCicToAnf env (List.replicate b.arity false) entry = .ok b.erased ∧
    b.optimized = optimize b.erased ∧ Static b ∧
    ∀ (args : List UInt64) (fuel : Nat) (v : UInt64),
      args.length = b.arity → (∀ x ∈ args, x.toNat < 2^63) →
      evalCic fuel env [] (KExpr.mkApps (.const entry []) (actuals args)) = some (.scalar v) →
      Runs b args v := by
  unfold compileVerified at ok
  split at ok <;> try contradiction
  rename_i n m er
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i p lo
  cases ok
  have cert := assemble_sound n m (optimize m) p lo
  exact ⟨(erase_spec (eraseEntry_eq er)).1,eraseEntry_eq er,rfl,cert,run_sound er lo cert⟩

#trjitt_verify_axioms compileVerified_correct
end Sinter.Cert
