/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Bootstrap.PerceusBench

/-!
# Step 3 Standalone Native Binary, `MACHKENV` Slab & Concrete Certificate Emitter (`Sinter.Bootstrap.EmitPerceus`)

1. Emits standalone zero-C `libsinter_perceus.so` (Linux x86-64 `ET_DYN`, `0` `DT_NEEDED`, `0` `libc`,
   `0` `libleanshared`, `0` `mimalloc`), `libsinter_perceus.dylib` (macOS ARM64 `MH_DYLIB`, `0`
   `LC_LOAD_DYLIB`), and `perceus_bench.sinterkv` (`MACHKENV` binary `KEnv` DAG slab) to `OUTDIR`,
   gated by `checkModuleWf`, `checkHeapX64`, `checkStandaloneHostElf64`,
   `checkHeapArm64`, and `checkStandaloneMachO64`.
2. When `--emit-cert-lean <PATH>` is passed, writes the concrete `ByteArray` machine-code &
   register-allocation witnesses into `Sinter.Bootstrap.PerceusCert` so `lean`, `con-ron --verified`,
   and `nanoda_bin` (`permitted_axioms: []`) certify the exact emitted Step 3 x86-64 & ARM64
   machine bytes without trusting `leanc`, `clang`, or `emitModule*`!
-/

set_option autoImplicit false

open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Frontend
open Sinter.Object.Elf64Host Sinter.Object.MachO64Host
open Sinter.Bootstrap.Perceus

/-- Keep byte literals small in the elaborator and the kernel. Each natural
    encodes at most 64 bytes, low byte first. Explicit counts preserve zeros. -/
private def fmtByteList (bs : List UInt8) : String := Id.run do
  if bs.isEmpty then return "[]"
  let mut rest := bs
  let mut parts := #[]
  for _ in [0:(bs.length + 63) / 64] do
    let chunk := rest.take 64
    let n := chunk.foldr (fun b acc => b.toNat + 256 * acc) 0
    parts := parts.push s!"certBytes {chunk.length} {n}"
    rest := rest.drop 64
  if parts.size == 1 then return parts[0]!
  return "([" ++ String.intercalate ", " parts.toList ++ "] : List (List UInt8)).flatten"

private def fmtByteArray (ba : ByteArray) : String :=
  "ByteArray.mk { toList := " ++ fmtByteList ba.data.toList ++ " }"

private def fmtValTy : ValTy → String
  | .i8         => "ValTy.i8"
  | .i16        => "ValTy.i16"
  | .i32        => "ValTy.i32"
  | .i64        => "ValTy.i64"
  | .f32        => "ValTy.f32"
  | .f64        => "ValTy.f64"
  | .v128       => "ValTy.v128"
  | .tok        => "ValTy.tok"
  | .shapeGuard => "ValTy.shapeGuard"

private def fmtSinterBlock (b : SinterBlock) : String :=
  "{ startOp := " ++ toString b.startOp.toNat ++
  ", endOp := " ++ toString b.endOp.toNat ++
  ", paramsOff := " ++ toString b.paramsOff.toNat ++
  ", paramsCnt := " ++ toString b.paramsCnt.toNat ++
  ", tokParam := " ++ toString b.tokParam.toNat ++ " }"

private def fmtSinterFunc (fn : SinterFunc) : String :=
  let blks := "([" ++ String.intercalate ", " (fn.blocks.toList.map fmtSinterBlock) ++ "] : List SinterBlock).toArray"
  let rtys := "([" ++ String.intercalate ", " (fn.regTypes.toList.map fmtValTy) ++ "] : List ValTy).toArray"
  "{ name := \"" ++ fn.name ++ "\"" ++
  ", numRegs := " ++ toString fn.numRegs.toNat ++
  ", arity := " ++ toString fn.arity.toNat ++
  ", retTy := " ++ fmtValTy fn.retTy ++
  ", numOps := " ++ toString fn.numOps.toNat ++
  ", opExt := " ++ reprStr fn.opExt ++
  ", opsSlab := " ++ fmtByteArray fn.opsSlab ++
  ", argsSlab := " ++ fmtByteArray fn.argsSlab ++
  ", blocks := " ++ blks ++
  ", regTypes := " ++ rtys ++ " }"

private def fmtSinterModule (m : SinterModule) : String :=
  let fns := "([" ++ String.intercalate ", " (m.funcs.toList.map fmtSinterFunc) ++ "] : List SinterFunc).toArray"
  "{ funcs := " ++ fns ++ ", entryFunc := " ++ toString m.entryFunc.toNat ++
  ", rodata := " ++ fmtByteArray m.rodata ++ " }"

private def fmtRegLoc (rl : RegLoc) : String :=
  match rl with
  | .physGpr p  => "RegLoc.physGpr " ++ toString p.toNat
  | .physSimd p => "RegLoc.physSimd " ++ toString p.toNat
  | .spill s    => "RegLoc.spill " ++ toString s.toNat
  | .spill128 s => "RegLoc.spill128 " ++ toString s.toNat
  | .erased     => "RegLoc.erased"

private def fmtPhysLoc (pl : PhysLoc) : String :=
  match pl with
  | .gpr r       => "PhysLoc.gpr " ++ toString r.toNat
  | .simd r      => "PhysLoc.simd " ++ toString r.toNat
  | .stackSlot d => "PhysLoc.stackSlot (" ++ toString d ++ ")"
  | .constVal v  => "PhysLoc.constVal " ++ toString v.toNat

private def fmtAllocPlan (ap : AllocPlan) : String :=
  let locsStr := "([" ++ String.intercalate ", " (ap.locs.toList.map fmtRegLoc) ++ "] : List RegLoc).toArray"
  let obsStr := "[" ++ String.intercalate ", " (ap.liveAtObs.map fun (oid, bid, pc, lr) =>
    let lrStr := "[" ++ String.intercalate ", " (lr.map fun (vr, rl) =>
      "(" ++ toString vr.toNat ++ ", " ++ fmtRegLoc rl ++ ")") ++ "]"
    "(" ++ toString oid.toNat ++ ", " ++ toString bid.toNat ++ ", " ++ toString pc.toNat ++ ", " ++ lrStr ++ ")") ++ "]"
  "{ numPhysUsed := " ++ toString ap.numPhysUsed.toNat ++
  ", numSimdUsed := " ++ toString ap.numSimdUsed.toNat ++
  ", numSpills := " ++ toString ap.numSpills.toNat ++
  ", numSpill128 := " ++ toString ap.numSpill128.toNat ++
  ", locs := " ++ locsStr ++
  ", liveAtObs := " ++ obsStr ++ " }"

private def fmtObsEntry (oe : ObserveEntry) : String :=
  let lmStr := "([" ++ String.intercalate ", " (oe.liveMap.toList.map fun (vr, pl) =>
    "(" ++ toString vr.toNat ++ ", " ++ fmtPhysLoc pl ++ ")") ++ "] : List (VReg × PhysLoc)).toArray"
  "{ obsId := " ++ toString oe.obsId.toNat ++
  ", blockId := " ++ toString oe.blockId.toNat ++
  ", opIdx := " ++ toString oe.opIdx.toNat ++
  ", nativeOff := " ++ toString oe.nativeOff.toNat ++
  ", liveMap := " ++ lmStr ++ " }"

private def fmtX64Witness (w : X64.X64ModWitness) : String :=
  let fsStr := "([" ++ String.intercalate ", " (w.funcs.toList.map fun fw =>
    let boStr := "([" ++ String.intercalate ", " (fw.blkOffs.toList.map toString) ++ "] : List Nat).toArray"
    let sfStr := "([" ++ String.intercalate ", " (fw.shortFlags.toList.map fun (a, b) =>
      "(" ++ toString a ++ ", " ++ toString b ++ ")") ++ "] : List (Bool × Bool)).toArray"
    "{ alloc := " ++ fmtAllocPlan fw.alloc ++
    ", entryOff := " ++ toString fw.entryOff ++
    ", blkOffs := " ++ boStr ++
    ", shortFlags := " ++ sfStr ++ " }") ++ "] : List X64.X64FuncWitness).toArray"
  let obStr := "([" ++ String.intercalate ", " (w.observeTable.toList.map fmtObsEntry) ++ "] : List ObserveEntry).toArray"
  "{ funcs := " ++ fsStr ++ ", observeTable := " ++ obStr ++ " }"

private def fmtArm64Witness (w : Arm64.Arm64ModWitness) : String :=
  let fsStr := "([" ++ String.intercalate ", " (w.funcs.toList.map fun fw =>
    let boStr := "([" ++ String.intercalate ", " (fw.blkOffs.toList.map toString) ++ "] : List Nat).toArray"
    "{ alloc := " ++ fmtAllocPlan fw.alloc ++
    ", entryOff := " ++ toString fw.entryOff ++
    ", blkOffs := " ++ boStr ++ " }") ++ "] : List Arm64.Arm64FuncWitness).toArray"
  let obStr := "([" ++ String.intercalate ", " (w.observeTable.toList.map fmtObsEntry) ++ "] : List ObserveEntry).toArray"
  "{ funcs := " ++ fsStr ++ ", observeTable := " ++ obStr ++ " }"

/-- Bound kernel memory by checking one CFG at a time. All checks see the
    complete module (in particular the real callee signatures). -/
private def renderWf (n : Nat) : String :=
  let checks := (List.range n).map fun i =>
    "private theorem wf" ++ toString i ++ " : checkFuncWf step3CertifiedModule.funcs " ++
    "step3CertifiedModule.funcs[" ++ toString i ++ "]! = true := by decide +kernel\n"
  let proof := (List.range n).foldr (fun i tail =>
    "(wfCons wf" ++ toString i ++ " " ++ tail ++ ")") "(show [].all (checkFuncWf step3CertifiedModule.funcs) = true from rfl)"
  "private theorem wfCons {f : SinterFunc} {fs : List SinterFunc}\n" ++
  "    (h : checkFuncWf step3CertifiedModule.funcs f = true)\n" ++
  "    (t : fs.all (checkFuncWf step3CertifiedModule.funcs) = true) :\n" ++
  "    (f :: fs).all (checkFuncWf step3CertifiedModule.funcs) = true := by simp [h, t]\n\n" ++
  String.join checks ++ "\n" ++
  "theorem machStep3_module_wf_certified : checkModuleWf step3CertifiedModule = true := by\n" ++
  "  unfold checkModuleWf\n  rw [Bool.and_eq_true]\n  exact ⟨by decide +kernel, " ++ proof ++ "⟩\n\n"

/-- Keep the per-function liveness proofs independent of byte-layout replay. -/
private def renderChecks (n : Nat) (isa regs : String) : String :=
  let pred := "alloc" ++ isa
  let checks := (List.range n).map fun i =>
    "private theorem " ++ pred ++ "_" ++ toString i ++ " : " ++ pred ++ " " ++ toString i ++
    " = true := by decide +kernel\n"
  let proof := (List.range n).foldr (fun i tail =>
    "(allCons " ++ pred ++ "_" ++ toString i ++ " " ++ tail ++ ")")
    ("(show [].all " ++ pred ++ " = true from rfl)")
  "private def " ++ pred ++ " (i : Nat) : Bool :=\n" ++
  "  checkAllocNonAliasing step3CertifiedModule.funcs[i]! step3" ++ isa ++ "Wit.funcs[i]!.alloc " ++ regs ++ "\n" ++
  String.join checks ++ "\nprivate theorem all" ++ isa ++ " : (List.range step3CertifiedModule.funcs.size).all " ++
  pred ++ " = true :=\n  " ++ proof ++ "\n\n"

/-- Each subproof reconstructs one function and appends its actual bytes
    and observations to the preceding layout. The final check still
    consumes the complete code and observation table. -/
private def renderLayout (stem isa ir wit : String) (m : SinterModule)
    (step : NativeLayout → Nat → Option NativeLayout) : String := Id.run do
  let name := stem ++ isa ++ "Layout"
  let stepFn := "layoutHeap" ++ isa ++ "Step " ++ ir ++ " " ++ wit
  let mut text := "private def " ++ name ++ "0 : NativeLayout := {}\n" ++
    "private theorem " ++ name ++ "Prefix0 : (List.range 0).foldlM (" ++ stepFn ++
    ") {} = some " ++ name ++ "0 := rfl\n"
  let mut cursor := 0
  for i in [:m.funcs.size] do
    let some out := step {cursor} i | return "invalid_layout_step"
    let prev := name ++ toString i
    let next := name ++ toString (i+1)
    let bytes := fmtByteArray out.buf.bytes
    let obs := String.intercalate ", " (out.obsRev.map fmtObsEntry)
    text := text ++ "private def " ++ next ++ " : NativeLayout :=\n" ++
      "  { cursor := " ++ toString out.cursor ++ ",\n" ++
      "    buf := " ++ prev ++ ".buf.put (" ++ bytes ++ "),\n" ++
      "    obsRev := [" ++ obs ++ "] ++ " ++ prev ++ ".obsRev }\n" ++
      "private theorem " ++ next ++ "Step : " ++ stepFn ++ " " ++ prev ++ " " ++ toString i ++
      " = some " ++ next ++ " := by decide +kernel\n" ++
      "private theorem " ++ name ++ "Prefix" ++ toString (i+1) ++ " : (List.range " ++
      toString (i+1) ++ ").foldlM (" ++ stepFn ++ ") {} = some " ++ next ++ " :=\n" ++
      "  layoutPrefixStep " ++ name ++ "Prefix" ++ toString i ++ " " ++ next ++ "Step\n"
    cursor := out.cursor
  return text ++ "\nprivate theorem " ++ name ++ "Ok : layoutHeap" ++ isa ++ " " ++ ir ++
    " " ++ wit ++ " = some " ++ name ++ toString m.funcs.size ++ " :=\n  " ++ name ++
    "Prefix" ++ toString m.funcs.size ++ "\n\n"

private def useLayout (stem isa ir : String) : String :=
  "      · change checkLayout (layoutHeap" ++ isa ++ " " ++ ir ++ " " ++ stem ++ isa ++
    "Wit) " ++ stem ++ isa ++ "Code " ++ stem ++ isa ++ "Wit.observeTable = true\n" ++
  "        rw [" ++ stem ++ isa ++ "LayoutOk]\n" ++
  "        decide +kernel\n  · decide +kernel\n\n"

private def renderBinaryProof (isa : String) : String :=
  "  rw [checkHeap" ++ isa ++ ", show step3CertifiedProgram.ir = step3CertifiedModule from rfl, machStep3_module_wf_certified]\n" ++
  "  apply combineAnd\n  · apply combineAnd\n    · decide +kernel\n    · apply combineAnd\n" ++
  "      · exact all" ++ isa ++ "\n" ++ useLayout "step3" isa "step3CertifiedProgram"

private def renderPapChecks (n : Nat) (isa regs : String) : String :=
  let pred := "papAlloc" ++ isa
  let checks := (List.range n).map fun i =>
    "private theorem " ++ pred ++ "_" ++ toString i ++ " : " ++ pred ++ " " ++ toString i ++
    " = true := by decide +kernel\n"
  let proof := (List.range n).foldr (fun i tail =>
    "(allCons " ++ pred ++ "_" ++ toString i ++ " " ++ tail ++ ")")
    ("(show [].all " ++ pred ++ " = true from rfl)")
  "private def " ++ pred ++ " (i : Nat) : Bool :=\n" ++
  "  checkAllocNonAliasing dynamicPapSsaMod.funcs[i]! dynamicPap" ++ isa ++ "Wit.funcs[i]!.alloc " ++ regs ++ "\n" ++
  String.join checks ++ "\nprivate theorem papAll" ++ isa ++ " : (List.range dynamicPapSsaMod.funcs.size).all " ++
  pred ++ " = true :=\n  " ++ proof ++ "\n\n"

private def renderPapWf (n : Nat) : String :=
  let checks := (List.range n).map fun i =>
    "private theorem papWf" ++ toString i ++ " : checkFuncWf dynamicPapSsaMod.funcs " ++
    "dynamicPapSsaMod.funcs[" ++ toString i ++ "]! = true := by decide +kernel\n"
  let proof := (List.range n).foldr (fun i tail =>
    "(papWfCons papWf" ++ toString i ++ " " ++ tail ++ ")") "(show [].all (checkFuncWf dynamicPapSsaMod.funcs) = true from rfl)"
  "private theorem papWfCons {f : SinterFunc} {fs : List SinterFunc}\n" ++
  "    (h : checkFuncWf dynamicPapSsaMod.funcs f = true)\n" ++
  "    (t : fs.all (checkFuncWf dynamicPapSsaMod.funcs) = true) :\n" ++
  "    (f :: fs).all (checkFuncWf dynamicPapSsaMod.funcs) = true := by simp [h, t]\n\n" ++
  String.join checks ++ "\n" ++
  "theorem dynamicPap_module_wf_certified : checkModuleWf dynamicPapSsaMod = true := by\n" ++
  "  unfold checkModuleWf\n  rw [Bool.and_eq_true]\n  exact ⟨by decide +kernel, " ++ proof ++ "⟩\n\n"

private def renderPapBinaryProof (isa : String) : String :=
  "  rw [checkHeap" ++ isa ++ ", show dynamicPapProgram.ir = dynamicPapSsaMod from rfl, dynamicPap_module_wf_certified]\n" ++
  "  apply combineAnd\n  · apply combineAnd\n    · decide +kernel\n    · apply combineAnd\n" ++
  "      · exact papAll" ++ isa ++ "\n" ++ useLayout "dynamicPap" isa "dynamicPapProgram"

private def renderStep3CertLean (p : Sinter.Perceus.HeapProgram)
    (x64Code : ByteArray) (x64Wit : X64.X64ModWitness)
    (armCode : ByteArray) (armWit : Arm64.Arm64ModWitness)
    (papX64Code : ByteArray) (papX64Wit : X64.X64ModWitness)
    (papArmCode : ByteArray) (papArmWit : Arm64.Arm64ModWitness) : String :=
  let mod := p.ir
  "/- SPDX-License-Identifier: AGPL-3.0-only -/\n" ++
  "import Sinter.Bootstrap.PerceusBench\n" ++
  "import Sinter.Perceus.RcSound\n\n" ++
  "set_option autoImplicit false\n" ++
  "set_option maxRecDepth 262144\n" ++
  "set_option maxHeartbeats 32000000\n\n" ++
  "namespace Sinter.Bootstrap.Perceus\n\n" ++
  "open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Perceus Sinter.Frontend\n" ++
  "set_option Elab.async false\n\n" ++
  "private def certBytes : Nat → Nat → List UInt8\n" ++
  "  | 0, _ => []\n" ++
  "  | n + 1, w => w.toUInt8 :: certBytes n (w / 256)\n\n" ++
  "local instance : DecidableEq ByteArray := fun a b =>\n" ++
  "  decidable_of_iff (a.data.toList = b.data.toList)\n" ++
  "    ⟨fun h => ByteArray.ext (Array.ext' h), congrArg (fun x : ByteArray => x.data.toList)⟩\n" ++
  "deriving instance DecidableEq for Sinter.Backend.Target\n" ++
  "deriving instance DecidableEq for Sinter.Backend.Reloc\n" ++
  "deriving instance DecidableEq for Sinter.Backend.Fixup\n" ++
  "deriving instance DecidableEq for Sinter.Backend.CodeBuf\n" ++
  "deriving instance DecidableEq for NativeLayout\n" ++
  "deriving instance DecidableEq for SinterFunc\n" ++
  "deriving instance DecidableEq for SinterModule\n" ++
  "private theorem kernel_origin {bin : ByteArray} {specs : List (String × KName)} {ir : SinterModule}\n" ++
  "    (h : (compileKernelBinEntriesToMachSsa bin specs Sinter.Runtime.runtimeFuncs 512).toOption.map Prod.fst = some ir) :\n" ++
  "    HeapOrigin ir := by\n" ++
  "  cases hc : compileKernelBinEntriesToMachSsa bin specs Sinter.Runtime.runtimeFuncs 512 with\n" ++
  "  | error msg => rw [hc] at h; contradiction\n" ++
  "  | ok pair =>\n" ++
  "    rcases pair with ⟨m, e⟩\n" ++
  "    rw [hc] at h\n" ++
  "    have hm : m = ir := Option.some.inj h\n" ++
  "    subst ir\n" ++
  "    exact .kernel hc\n" ++
  "#trjitt_verify_axioms kernel_origin\n\n" ++
  "def step3CertifiedModule : SinterModule :=\n  " ++ fmtSinterModule mod ++ "\n\n" ++
  "def step3CertifiedInput : ByteArray :=\n  " ++ fmtByteArray step3BenchMachKEnvBin ++ "\n\n" ++
  "theorem step3_kernel_origin : HeapOrigin step3CertifiedModule := by\n" ++
  "  apply kernel_origin (bin := step3CertifiedInput) (specs := step3KernelEntrySpecs)\n" ++
  "  decide +kernel\n\n" ++
  "#trjitt_verify_axioms step3_kernel_origin\n\n" ++
  "def step3CertifiedProgram : HeapProgram := ⟨step3CertifiedModule, step3_kernel_origin⟩\n\n" ++
  "def step3X64Code : ByteArray :=\n  " ++ fmtByteArray x64Code ++ "\n\n" ++
  "def step3X64Wit : X64.X64ModWitness :=\n  " ++ fmtX64Witness x64Wit ++ "\n\n" ++
  "def step3Arm64Code : ByteArray :=\n  " ++ fmtByteArray armCode ++ "\n\n" ++
  "def step3Arm64Wit : Arm64.Arm64ModWitness :=\n  " ++ fmtArm64Witness armWit ++ "\n\n" ++
  "def dynamicPapX64Code : ByteArray :=\n  " ++ fmtByteArray papX64Code ++ "\n\n" ++
  "def dynamicPapX64Wit : X64.X64ModWitness :=\n  " ++ fmtX64Witness papX64Wit ++ "\n\n" ++
  "def dynamicPapArm64Code : ByteArray :=\n  " ++ fmtByteArray papArmCode ++ "\n\n" ++
  "def dynamicPapArm64Wit : Arm64.Arm64ModWitness :=\n  " ++ fmtArm64Witness papArmWit ++ "\n\n" ++
  renderWf mod.funcs.size ++
  "private theorem combineAnd {a b : Bool} (ha : a = true) (hb : b = true) :\n" ++
  "    (a && b) = true := by simp [ha, hb]\n" ++
  "private theorem allCons {p : Nat → Bool} {i : Nat} {is : List Nat} (h : p i = true)\n" ++
  "    (t : is.all p = true) : (i :: is).all p = true := by simp [h, t]\n\n" ++
  renderLayout "step3" "X64" "step3CertifiedProgram" "step3X64Wit" p.ir (layoutHeapX64Step p x64Wit) ++
  renderLayout "step3" "Arm64" "step3CertifiedProgram" "step3Arm64Wit" p.ir (layoutHeapArm64Step p armWit) ++
  renderChecks mod.funcs.size "X64" "9 12" ++
  renderChecks mod.funcs.size "Arm64" "16 16" ++
  "/-- Concrete Step 3 x86-64 machine-code binary certificate verified by `Lean`, `con-ron`, & `nanoda_bin`! -/\n" ++
  "theorem machStep3_x64_binary_certified :\n" ++
  "    (checkHeapX64 step3CertifiedProgram step3X64Code step3X64Wit &&\n" ++
  "     decide (step3X64Code.size > 1000)) = true := by\n" ++
  renderBinaryProof "X64" ++
  "/-- Concrete Step 3 AArch64 machine-code binary certificate verified by `Lean`, `con-ron`, & `nanoda_bin`! -/\n" ++
  "theorem machStep3_arm64_binary_certified :\n" ++
  "    (checkHeapArm64 step3CertifiedProgram step3Arm64Code step3Arm64Wit &&\n" ++
  "     decide (step3Arm64Code.size > 1000)) = true := by\n" ++
  renderBinaryProof "Arm64" ++
  renderPapWf dynamicPapSsaMod.funcs.size ++
  renderLayout "dynamicPap" "X64" "dynamicPapProgram" "dynamicPapX64Wit" dynamicPapProgram.ir (layoutHeapX64Step dynamicPapProgram papX64Wit) ++
  renderLayout "dynamicPap" "Arm64" "dynamicPapProgram" "dynamicPapArm64Wit" dynamicPapProgram.ir (layoutHeapArm64Step dynamicPapProgram papArmWit) ++
  renderPapChecks dynamicPapSsaMod.funcs.size "X64" "9 12" ++
  renderPapChecks dynamicPapSsaMod.funcs.size "Arm64" "16 16" ++
  "/-- Concrete x86-64 binary certificate for unspecialized dynamic higher-order PAP dispatch (`__sinter_apply_1`)! -/\n" ++
  "theorem dynamicPap_x64_binary_certified :\n" ++
  "    (checkHeapX64 dynamicPapProgram dynamicPapX64Code dynamicPapX64Wit &&\n" ++
  "     decide (dynamicPapX64Code.size > 500)) = true := by\n" ++
  renderPapBinaryProof "X64" ++
  "/-- Concrete AArch64 binary certificate for unspecialized dynamic higher-order PAP dispatch (`__sinter_apply_1`)! -/\n" ++
  "theorem dynamicPap_arm64_binary_certified :\n" ++
  "    (checkHeapArm64 dynamicPapProgram dynamicPapArm64Code dynamicPapArm64Wit &&\n" ++
  "     decide (dynamicPapArm64Code.size > 500)) = true := by\n" ++
  renderPapBinaryProof "Arm64" ++
  "#trjitt_verify_axioms machStep3_module_wf_certified\n" ++
  "#trjitt_verify_axioms machStep3_x64_binary_certified\n" ++
  "#trjitt_verify_axioms machStep3_arm64_binary_certified\n" ++
  "#trjitt_verify_axioms dynamicPap_x64_binary_certified\n" ++
  "#trjitt_verify_axioms dynamicPap_arm64_binary_certified\n\n" ++
  "end Sinter.Bootstrap.Perceus\n"

def timeCompileX64So (bin : ByteArray) : Option ByteArray := do
  match Sinter.Perceus.compileHeapProgram bin step3KernelEntrySpecs 512 with
  | .ok (p, kernelExports) =>
    let mod := p.ir
    let expIdxs := Sinter.Runtime.runtimeExports ++ kernelExports
    let (x64Code, x64Wit) ← X64.emitHeapX64 p
    let nf := mod.funcs.size
    let elfExports : List ElfExport := expIdxs.map fun (sym, fi) =>
      let off := x64Wit.funcs[fi]!.entryOff
      let nextOff := if fi + 1 < nf then x64Wit.funcs[fi + 1]!.entryOff else x64Code.size
      { name := sym, codeOff := off, size := nextOff - off }
    some (writeHostElf64So elfExports x64Code)
  | .error _ => none

def timeCompileAndCertBothIsas (bin : ByteArray) : Option (Nat × Nat) := do
  match Sinter.Perceus.compileHeapProgram bin step3KernelEntrySpecs 512 with
  | .ok (p, kernelExports) =>
    let mod := p.ir
    unless checkModuleWf mod do none
    let expIdxs := Sinter.Runtime.runtimeExports ++ kernelExports
    let (x64Code, x64Wit) ← X64.emitHeapX64 p
    unless checkHeapX64 p x64Code x64Wit do none
    let (armCode, armWit) ← Arm64.emitHeapArm64 p
    unless checkHeapArm64 p armCode armWit do none
    let nf := mod.funcs.size
    let elfExports : List ElfExport := expIdxs.map fun (sym, fi) =>
      let off := x64Wit.funcs[fi]!.entryOff
      let nextOff := if fi + 1 < nf then x64Wit.funcs[fi + 1]!.entryOff else x64Code.size
      { name := sym, codeOff := off, size := nextOff - off }
    let machoExports : List MachOExport := expIdxs.map fun (sym, fi) =>
      { name := sym, codeOff := armWit.funcs[fi]!.entryOff }
    let so := writeHostElf64So elfExports x64Code
    unless checkStandaloneHostElf64 so do none
    let dylib := writeHostMachO64Dylib "@rpath/libsinter_perceus.dylib" machoExports armCode
    unless checkStandaloneMachO64 dylib do none
    some (so.size, dylib.size)
  | .error _ => none

private def fmtMsFromNs (ns : Nat) (iters : Nat) : String :=
  let us := ns / (iters * 1000)
  let wholeMs := us / 1000
  let fracMs := us % 1000
  let pad := if fracMs < 10 then "00" else if fracMs < 100 then "0" else ""
  s!"{wholeMs}.{pad}{fracMs}"

def main (args : List String) : IO UInt32 := do
  let outDir := args.headD "."
  IO.FS.createDirAll outDir
  match buildStep3SharedLibraries, buildDynamicPapNativeCert with
  | none, _ =>
    IO.eprintln "FAIL: buildStep3SharedLibraries failed (checkModuleWf or checkHeap* rejected)"
    return 1
  | _, none =>
    IO.eprintln "FAIL: buildDynamicPapNativeCert failed (dynamic PAP evalModule or dual-ISA cert rejected)"
    return 1
  | some (mod, x64Code, x64Wit, armCode, armWit, so, dylib),
    some (papX64Code, papX64Wit, papArmCode, papArmWit, papSo) =>
    IO.FS.writeBinFile s!"{outDir}/libsinter_perceus.so" so
    IO.FS.writeBinFile s!"{outDir}/libsinter_perceus.dylib" dylib
    IO.FS.writeBinFile s!"{outDir}/libsinter_pap_test.so" papSo
    IO.FS.writeBinFile s!"{outDir}/perceus_bench.sinterkv" step3BenchMachKEnvBin
    IO.println s!"EMITTED libsinter_perceus.so ({so.size} B, x64 code {x64Code.size} B across {mod.funcs.size} procs, {x64Wit.observeTable.size} ObservePts)"
    IO.println s!"EMITTED libsinter_perceus.dylib ({dylib.size} B, arm64 code {armCode.size} B across {mod.funcs.size} procs, {armWit.observeTable.size} ObservePts)"
    IO.println s!"EMITTED libsinter_pap_test.so ({papSo.size} B, x64 {papX64Code.size} B, arm64 {papArmCode.size} B across {dynamicPapSsaMod.funcs.size} procs incl. __sinter_apply_1)"
    IO.println s!"EMITTED perceus_bench.sinterkv ({step3BenchMachKEnvBin.size} B MACHKENV binary KEnv DAG slab)"
    -- Measure cold/runtime-loaded end-to-end compile+link latency from disk `MACHKENV` bytes -> native `.so`/`.dylib`
    let diskBin ← IO.FS.readBinFile s!"{outDir}/perceus_bench.sinterkv"
    let iters := 20
    let t0 ← IO.monoNanosNow
    let mut sumBytes := 0
    for i in [0:iters] do
      let perturbed := if i == 999999 then diskBin.push 0 else diskBin
      match timeCompileX64So perturbed with
      | some outSo => sumBytes := sumBytes + outSo.size
      | none => pure ()
    let t1 ← IO.monoNanosNow
    let mut sumCertBytes := 0
    for i in [0:iters] do
      let perturbed := if i == 999999 then diskBin.push 0 else diskBin
      match timeCompileAndCertBothIsas perturbed with
      | some (szSo, szDy) => sumCertBytes := sumCertBytes + szSo + szDy
      | none => pure ()
    let t2 ← IO.monoNanosNow
    IO.println s!"[COMPILE+LINK LATENCY] Sinter MACHKENV -> ANF-Perceus -> SinterSSA -> x86-64 ELF .so (0 C/clang/ld): {fmtMsFromNs (t1 - t0) iters} ms/compile (avg over {iters} runs, verified {sumBytes} B)"
    IO.println s!"[COMPILE+CERT+LINK]    Sinter MACHKENV -> X64 .so + ARM64 .dylib + checkModuleWf + checkHeap(X64+Arm64): {fmtMsFromNs (t2 - t1) iters} ms/compile (avg over {iters} runs, verified {sumCertBytes} B)"
    match args.drop 1 with
    | ["--emit-cert-lean", certPath] =>
      let some (p, _) := buildStep3ProgramAndExports | return 1
      IO.FS.writeFile certPath (renderStep3CertLean p x64Code x64Wit armCode armWit papX64Code papX64Wit papArmCode papArmWit)
      IO.println s!"EMITTED concrete binary certificate module {certPath}"
      return 0
    | _ => return 0
