/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean.Elab.Deriving.ToExpr
import Sinter.Splice.BabyBearSplice
import Sinter.Cert.CheckNative
import Sinter.Runtime.RuntimeWf

/-! Inspect the compiled and decoded images, then replay the VM a bounded
number of steps at a time. The quoted checkpoints supply data only. The
kernel validates every transition, including all memory and register state. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000

namespace Sinter.Splice.BabyBear
open Trjitt.Sbpf Trjitt.SvmSyscalls Sinter.Splice

private def imageOf (c : CompiledSbpfContract) :=
  (c.text.data, c.resources.stackBytes, c.resources.cuBound)

local elab "contract_image" : term => do
  let .ok c := compiledHybridOrder | throwError "compilation failed"
  return Lean.toExpr (imageOf c)

private def image : Array UInt8 × Nat × Nat := contract_image
private def compiled : CompiledSbpfContract :=
  match compiledHybridOrder with
  | .ok c => { c with text := ⟨image.1⟩, resources := {stackBytes := image.2.1, cuBound := image.2.2} }
  | .error _ => { insns := [], text := .empty, finalCtx := [], alloc := allocContractVars 0 [],
                  resources := {stackBytes := 0, cuBound := 0} }

private theorem compile_eq : compiledHybridOrder = .ok compiled := by witness_refl

local elab "contract_code" : term => do
  let .ok v := verifyCompiledContractV3 compiled | throwError "verification failed"
  return Lean.toExpr (v.insns, v.isLeader)

private def decoded : Array (Option Insn) × Array Bool := contract_code
private def program : VerifiedProgram :=
  { version := .v3, entryPc := 0, numSlots := decoded.1.size, insns := decoded.1,
    isLeader := decoded.2, blocks := #[], pcToBlock := #[], cfg := {} }

-- The verifier depends only on the emitted text.
private def binary : CompiledSbpfContract :=
  { text := ⟨image.1⟩, insns := [], finalCtx := [], alloc := allocContractVars 0 [],
    resources := { stackBytes := image.2.1, cuBound := image.2.2 } }

private theorem verifyText (a b : CompiledSbpfContract) (same : a.text = b.text) :
    verifyCompiledContractV3 a = verifyCompiledContractV3 b := by
  unfold verifyCompiledContractV3
  rw [same]

private theorem text_eq : compiled.text = binary.text := by witness_refl

private theorem decode_ok :
    verifyDecodeStreamV3Loop binary.text (binary.text.data.toList.length / 8) 0 binary.text.data.toList =
      .ok decoded.1.toList := by witness_refl

private theorem verifyWith (c : CompiledSbpfContract) (slots : Array (Option Insn))
    (ok : verifyDecodeStreamV3Loop c.text (c.text.data.toList.length / 8) 0 c.text.data.toList =
      .ok slots.toList) :
    verifyCompiledContractV3 c = (do
      let n := c.text.data.toList.length
      if n == 0 then throw .emptyProgram
      if n % 8 != 0 then throw .unalignedText
      let count := n / 8
      let first := ({toList := List.replicate count false} : Array Bool).set! 0 true
      let flags ← verifyMarkLeadersLoopWithMode count slots true count 0 first
      return {version := .v3, entryPc := 0, numSlots := count, insns := slots, isLeader := flags, blocks := #[], pcToBlock := #[], cfg := {}}) := by
  unfold verifyCompiledContractV3
  dsimp only
  rw [ok]
  rfl

private def count := decoded.1.size
private def leaders := verifyMarkLeadersLoopWithMode count decoded.1 true
private def first := ({toList := List.replicate count false} : Array Bool).set! 0 true

local elab "leader_flags" : term => do
  let .ok flags := leaders 260 0 first | throwError "leader marking failed"
  return Lean.toExpr flags

private def flags : Array Bool := leader_flags

private theorem firstFlags (k : Nat) : leaders (k+260) 0 first = leaders k 260 flags := by
  witness_refl

private theorem lastFlags : leaders (count-260) 260 flags = .ok decoded.2 := by
  witness_refl

private theorem allFlags : leaders count 0 first = .ok decoded.2 := by
  have sum : count = count - 260 + 260 := by witness_refl
  exact (congrArg (fun n => leaders n 0 first) sum).trans ((firstFlags _).trans lastFlags)

private theorem verified (c : CompiledSbpfContract) (slots : Array (Option Insn)) (mark : Array Bool)
    (size : c.text.data.toList.length = slots.size * 8) (pos : 0 < slots.size)
    (ok : verifyDecodeStreamV3Loop c.text (c.text.data.toList.length / 8) 0 c.text.data.toList =
      .ok slots.toList)
    (done : verifyMarkLeadersLoopWithMode slots.size slots true slots.size 0
      (({toList := List.replicate slots.size false} : Array Bool).set! 0 true) = .ok mark) :
    verifyCompiledContractV3 c = .ok { version := .v3, entryPc := 0, numSlots := slots.size, insns := slots, isLeader := mark, blocks := #[], pcToBlock := #[], cfg := {} } := by
  rw [verifyWith c slots ok]
  have ne : slots.size * 8 ≠ 0 := by omega
  simp only [size, beq_eq_false_iff_ne.mpr ne, Bool.false_eq_true, ↓reduceIte,
    Nat.mul_mod_left, bne_self_eq_false, Nat.mul_div_cancel _ (by decide : 0 < 8), done]
  rfl

private theorem verifyBinary : verifyCompiledContractV3 binary = .ok program :=
  verified binary decoded.1 decoded.2 (by witness_refl) (by decide +kernel) decode_ok allFlags

private theorem verify_eq : verifyCompiledContractV3 compiled = .ok program :=
  (verifyText _ _ text_eq).trans verifyBinary

local elab "sample_bytes" : term => return Lean.toExpr sampleInitArena.data
private def input : ByteArray := ⟨sample_bytes⟩
private theorem input_eq : sampleInitArena = input := by witness_refl

local elab "pure_image" : term => do
  let .ok vs a := evalContractPure hybridOrderProg input | throwError "pure execution failed"
  return Lean.toExpr (vs, a.data)

private def pureImage : Array UInt64 × Array UInt8 := pure_image

-- Stop the pure interpreter just before constructing the digest.
private def splitBody : Nat → ContractStm → (ContractStm → ContractStm) × ContractStm
  | k+1, .seq a b =>
    let (front, back) := splitBody k b
    (fun tail => .seq a (front tail), back)
  | _, s => (id, s)

private def halves := splitBody 32 hybridOrderProg.body
private def startVars := Array.replicate hybridOrderProg.numVars (0 : UInt64)

local elab "pure_mid" : term => do
  let .ok vs a := evalStmPure hybridOrderProg (halves.1 .nop) startVars input
    | throwError "pure prefix failed"
  return Lean.toExpr (vs, a.data)

private def mid : Array UInt64 × Array UInt8 := pure_mid

private theorem beforeDigest (tail : ContractStm) :
    evalStmPure hybridOrderProg (halves.1 tail) startVars input =
    evalStmPure hybridOrderProg tail mid.1 ⟨mid.2⟩ := by witness_refl

private theorem afterDigest :
    evalStmPure hybridOrderProg halves.2 mid.1 ⟨mid.2⟩ = .ok pureImage.1 ⟨pureImage.2⟩ := by
  witness_refl

private theorem pure_eq :
    evalContractPure hybridOrderProg input = .ok pureImage.1 ⟨pureImage.2⟩ := by
  have same : hybridOrderProg.body = halves.1 halves.2 := by witness_refl
  exact (congrArg (fun code => evalStmPure hybridOrderProg code startVars input) same).trans
    ((beforeDigest halves.2).trans afterDigest)

private def initial := mkContractVmState input 600 (max 64 image.2.1)
private def execute := runFuel program (solanaBuiltinSyscallHandler (SyscallCfg.ofProgram program))

private def stateAt : Nat → VmState → VmState
  | 0, st => st
  | n+1, st =>
    match stepInsn program (solanaBuiltinSyscallHandler (SyscallCfg.ofProgram program)) st with
    | .cont next => stateAt n next
    | .halt _ last => last

private def restore (d : Array UInt64 × Nat × Int64 × Array UInt8 × Array UInt8) : VmState :=
  { initial with regs := d.1, pc := d.2.1, cu := d.2.2.1, mem :=
      { initial.mem with
        stack := { initial.mem.stack with data := ⟨d.2.2.2.1⟩ }
        heap := { initial.mem.heap with data := ⟨d.2.2.2.2⟩ } } }

local elab "vm_state" k:num : term => do
  let st := stateAt k.getNat initial
  return Lean.toExpr (st.regs, st.pc, st.cu, st.mem.stack.data.data, st.mem.heap.data.data)

private def at80 := restore (vm_state 80)
private def at160 := restore (vm_state 160)
private def at240 := restore (vm_state 240)
private def at320 := restore (vm_state 320)
private def at345 := restore (vm_state 345)
private def atEnd := restore (vm_state 512)

private theorem run80 (n : Nat) : execute (n+80) initial = execute n at80 := by witness_refl

private theorem run160 (n : Nat) : execute (n+80) at80 = execute n at160 := by witness_refl

private theorem run240 (n : Nat) : execute (n+80) at160 = execute n at240 := by witness_refl

private theorem run320 (n : Nat) : execute (n+80) at240 = execute n at320 := by witness_refl

private theorem run345 (n : Nat) : execute (n+25) at320 = execute n at345 := by witness_refl

private theorem runEnd : execute 167 at345 = .halt .ok atEnd := by witness_refl

private theorem run_eq : execute 512 initial = .halt .ok atEnd :=
  (run80 432).trans ((run160 352).trans ((run240 272).trans ((run320 192).trans ((run345 167).trans runEnd))))

private theorem stackSize : compiled.resources.stackBytes = image.2.1 := by witness_refl

private theorem viaRun (c : CompiledSbpfContract) (v : VerifiedProgram) (i : ByteArray) (n : Nat)
    (st : VmState) (h : verifyCompiledContractV3 c = .ok v) (sz : c.resources.stackBytes = n)
    (finished : runFuel v (solanaBuiltinSyscallHandler (SyscallCfg.ofProgram v)) 512
      (mkContractVmState i 600 (max 64 n)) = .halt .ok st) :
    runCompiledContractV3 c i 600 512 = some (st.getReg 0, st.mem.heap.data, 600 - st.cu.toInt.toNat) := by
  simp only [runCompiledContractV3, h, sz, finished]

private theorem output_eq : runCompiledContractV3 compiled input 600 512 =
    some (atEnd.getReg 0, atEnd.mem.heap.data, 600 - atEnd.cu.toInt.toNat) :=
  viaRun compiled program input image.2.1 atEnd verify_eq stackSize run_eq

private def settlementDigest (heap : ByteArray) :=
  sha256Final (sha256UpdateSlice sha256Init heap (hybridOrderLayout.slots[7]!).offset 36)

local elab "expected_digest" : term => return Lean.toExpr (settlementDigest atEnd.mem.heap.data).data

private def digest : ByteArray := ⟨expected_digest⟩

private theorem digest_eq : settlementDigest atEnd.mem.heap.data = digest := by witness_refl

private theorem settlement (heap : ByteArray) (eq : heap = atEnd.mem.heap.data)
    (dig : settlementDigest heap = digest) :
    checkSettlement image.2.2 image.2.1 ⟨pureImage.2⟩
      (some (atEnd.getReg 0, heap, 600 - atEnd.cu.toInt.toNat)) = true := by
  unfold settlementDigest at dig
  simp only [checkSettlement, dig]
  subst heap
  witness_refl

private theorem finalChecks :
    checkSettlement image.2.2 image.2.1 ⟨pureImage.2⟩
      (some (atEnd.getReg 0, atEnd.mem.heap.data, 600 - atEnd.cu.toInt.toNat)) = true :=
  settlement _ rfl digest_eq

private theorem combine (c : CompiledSbpfContract) (v : VerifiedProgram) (i : ByteArray)
    (vars : Array UInt64) (heap : ByteArray) (out : Option (UInt64 × ByteArray × Nat))
    (bound stack : Nat) (hc : compiledHybridOrder = .ok c) (hi : sampleInitArena = i)
    (hp : evalContractPure hybridOrderProg i = .ok vars heap)
    (hv : verifyCompiledContractV3 c = .ok v)
    (ho : runCompiledContractV3 c i 600 512 = out)
    (hb : c.resources.cuBound = bound) (hs : c.resources.stackBytes = stack)
    (ok : checkSettlement bound stack heap out = true) : checkHybridOrderEndToEnd = true := by
  unfold checkHybridOrderEndToEnd
  rw [hc, hi, hp]
  simp only [checkImages, hv, ho, hb, hs, ok]
  rfl

private theorem bound_eq : compiled.resources.cuBound = image.2.2 := by witness_refl

/-- **Inhabited End-to-End `sBPFv3` Verification, Execution, CU Accounting & Pure-Spec Parity Theorem:**
    1. `compiledHybridOrder` compiles with `0` errors (`resources.cuBound ≤ 600`, `stackBytes ≤ 4096`),
    2. Raw `sBPFv3` `.text` passes `Trjitt.Sbpf.verifyProgramWithConfig .v3` (`isOk = true`),
    3. Executing on `Trjitt.Sbpf.runFuel` with `solanaBuiltinSyscallHandler` returns `r0 = 0`,
       consumes `≤ resources.cuBound ≤ 600` CUs, computes exact `expectedHornerExt5`, computes
       exact 32-byte FIPS 180-4 SHA-256 settlement digest, updates `vaultBal = 375,000`, `status = 2`,
       `lockedAmt = 0`, AND matches `evalContractPure` bit-for-bit across the entire 256-byte arena! -/
theorem hybrid_order_sbpf_and_pure_verified : checkHybridOrderEndToEnd = true :=
  combine _ _ _ _ _ _ _ _ compile_eq input_eq pure_eq verify_eq output_eq bound_eq stackSize finalChecks

def nativeValueCheck (i : ByteArray) : Prop :=
    (match evalContractPure hybridOrderProg i with
     | .ok _ pureArena =>
       let postInitArena := writeExt5Bytes i (hybridOrderLayout.slots[5]!).offset expectedHornerExt5
       let view : Sinter.Ir.ArenaView := {
         basePtr := 0x10000, maskPow2Minus1 := 255, byteLen := 256,
         bytes := ByteArray.mk { toList := postInitArena.data.toList ++ List.replicate 16 0 } }
       match Sinter.Ir.evalModule 16 nativeConservationModule [] #[view] with
       | some (.returned rv _ _) =>
         rv == 375000 + expectedHornerExt5.l0.toUInt64 &&
         (readExt5Bytes pureArena (hybridOrderLayout.slots[5]!).offset).l0 == expectedHornerExt5.l0
       | _ => false
     | _ => false) = true

private theorem nativeValue (i : ByteArray) (h : i = input)
    (hp : evalContractPure hybridOrderProg i = .ok pureImage.1 ⟨pureImage.2⟩) :
    nativeValueCheck i := by
  unfold nativeValueCheck
  rw [hp]
  subst i
  witness_refl

theorem hybrid_order_multitarget_native_parity :
    Sinter.Ir.checkModuleWf nativeConservationModule = true ∧
    (match Sinter.Backend.X64.emitModuleX64 nativeConservationModule with
     | some (code, wit) => Sinter.Cert.checkNativeModuleX64 nativeConservationModule code wit
     | none => false) = true ∧
    (match Sinter.Backend.Arm64.emitModuleArm64 nativeConservationModule with
     | some (code, wit) => Sinter.Cert.checkNativeModuleArm64 nativeConservationModule code wit
     | none => false) = true ∧
    nativeValueCheck sampleInitArena :=
  ⟨rfl, by decide +kernel, by decide +kernel,
    nativeValue sampleInitArena input_eq ((congrArg (evalContractPure hybridOrderProg) input_eq).trans pure_eq)⟩

end Sinter.Splice.BabyBear
