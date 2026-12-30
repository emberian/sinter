/- SPDX-License-Identifier: AGPL-3.0-only -/
import Inputs
import Sinter.Cert.UpfrontCompilerSound
import Sinter.Cert.ApexCorrectness
import Sinter.Frontend.OleanGraph
import Sinter.Perceus.LowerSsaSim

/-! Executable cross-checks and a paired compile-time benchmark. None of
    the replay routines in this test are linked into the verified path. -/
set_option autoImplicit false
open Sinter.Frontend.OleanPlugin Sinter.Backend
open Sinter.Cert Sinter.Frontend Sinter.Frontend.CicErasureSim
open Sinter.Perceus Sinter.Perceus.CheckPerceusSim Sinter.Ir Sinter.Object

namespace Proofs
open Sinter.Perceus.Upfront Sinter.Frontend.CicErasureSim.Examples
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def count : KName := .mkSimple "count"
def countEnv : KEnv :=
  let step := lam nat (lam nat (.app (constE (.mkStr2 "Nat" "succ")) (.bvar 0)))
  let body := KExpr.mkApps (.const (.mkStr2 "Nat" "rec") [one])
    [lam nat nat,.bvar 1,step,.bvar 0]
  ⟨[.defn count [] (piE nat (piE nat nat)) (lam nat (lam nat body))],[]⟩

def accepts (env : KEnv) (n : KName) : Bool :=
  match compileVerified env n with
  | .ok _ => true
  | .error _ => false

theorem count_compiles : accepts countEnv count = true := by decide +kernel

theorem count_runs :
    evalCic 64 countEnv [] (KExpr.mkApps (constE count) [num 39,num 3]) =
      some (.scalar 42) := by rfl

/-- The original closure-converted program is executable, but the
    constructor RC checker rejects its PAPs before specialization. -/
theorem tooth_raw_rc :
    (match UpfrontCompiler.eraseEntry countEnv count with
     | .ok (_,m) => checkPerceusModule m (elabPerceusSafe m)
     | .error _ => true) = false := by decide +kernel

theorem tooth_partial :
    accepts ⟨[.opaqueDecl count [] (piE nat nat) none],[]⟩ count = false := by rfl

theorem tooth_unproved_csimp :
    accepts {countEnv with csimpRules := [⟨count,count,.mkSimple "missing"⟩]} count = false := by rfl

/-- The dynamic backedge can execute up to 63 times. The captured
    argument is returned through a second procedure. -/
theorem lexical_loop :
    (lower LowerSsaSim.ShiftLoop.src).toOption = some .second := by decide +kernel

theorem dynamic_select :
    (lower Kernel.mux.anf).toOption = some .mux := by decide +kernel

/-- End-to-end compileVerified witnesses for multiplication, bitwise ops,
    commutative normalization (`1 + x`), and conditional select (`Nat.casesOn` → `mux`). -/
def mulEnv : KEnv :=
  let u64 := KExpr.const (.mkSimple "UInt64") []
  ⟨[.defn (.mkSimple "mul") [] (piE u64 (piE u64 u64))
      (lam u64 (lam u64 (KExpr.mkApps (constE (.mkStr2 "UInt64" "mul")) [.bvar 1, .bvar 0]))),
    .defn (.mkSimple "band") [] (piE u64 (piE u64 u64))
      (lam u64 (lam u64 (KExpr.mkApps (constE (.mkStr2 "UInt64" "land")) [.bvar 1, .bvar 0]))),
    .defn (.mkSimple "succComm") [] (piE nat nat)
      (lam nat (KExpr.mkApps (constE (.mkStr2 "Nat" "add")) [num 1, .bvar 0])),
    .defn (.mkSimple "choose") [] (piE nat (piE u64 (piE u64 u64)))
      (lam nat (lam u64 (lam u64
        (KExpr.mkApps (.const (.mkStr2 "Nat" "casesOn") [one])
          [lam nat u64, .bvar 2, .bvar 0, lam nat (.bvar 2)]))))], []⟩

theorem upfront_mul_band_comm_mux_compile :
    accepts mulEnv (.mkSimple "mul") = true ∧
    accepts mulEnv (.mkSimple "band") = true ∧
    accepts mulEnv (.mkSimple "succComm") = true ∧
    accepts mulEnv (.mkSimple "choose") = true ∧
    evalCic 32 mulEnv [] (KExpr.mkApps (constE (.mkSimple "mul")) [num 6, num 7]) = some (.scalar 42) ∧
    evalCic 32 mulEnv [] (KExpr.mkApps (constE (.mkSimple "choose")) [num 0, num 10, num 42]) = some (.scalar 42) ∧
    evalCic 32 mulEnv [] (KExpr.mkApps (constE (.mkSimple "choose")) [num 3, num 42, num 10]) = some (.scalar 42) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, rfl, rfl, rfl⟩

theorem real_dce : Kernel.four.ssa.funcs[0]!.numOps < Kernel.four.raw.funcs[0]!.numOps := by
  decide +kernel

#trjitt_verify_axioms upfront_mul_band_comm_mux_compile

#trjitt_verify_axioms count_compiles
#trjitt_verify_axioms count_runs
#trjitt_verify_axioms tooth_raw_rc
#trjitt_verify_axioms tooth_partial
#trjitt_verify_axioms tooth_unproved_csimp
#trjitt_verify_axioms lexical_loop
#trjitt_verify_axioms dynamic_select
#trjitt_verify_axioms real_dce
end Proofs

private def audit (b : VerifiedNativeBundle) : Bool :=
  checkPerceusModule b.pureAnf b.rcAnf &&
  (if wf : checkModuleWf b.ssa then
    checkNativeModuleX64OfWf b.ssa b.x64 b.xWitness wf &&
    checkNativeModuleArm64OfWf b.ssa b.arm64 b.aWitness wf
   else false) &&
  Elf64Host.checkStandaloneHostElf64 b.elf64So &&
  MachO64Host.checkStandaloneMachO64 b.machO64Dylib

private def sym (name : String) := KName.mkStr2 "UpfrontFixture" name

private def samples : List (String × List UInt64 × UInt64) :=
  [("keep",[7],7),("double",[13],26),("quadruple",[8],32),("next",[40],41),
   ("add",[16,26],42),("sum3",[10,12,20],42),("diff",[53,11],42),
   ("product",[6,7],42),("band",[0x7f,42],42),("bor",[32,10],42),("bxor",[63,21],42),
   ("choose",[0,10,42],42),("choose",[5,42,10],42),
   ("branch",[0,11,42],42),("branch",[1,42,11],42),
   ("counted",[42,0],42),("counted",[41,1],42),("counted",[0,42],42),
   ("addTwice",[12,15],42),("countFrom",[9,33],42),("countInline",[9,33],42)]

/-- The sixteen values defined before the loop must survive both calls.
    Index eleven wraps to three, so the second load must see the first
    unaligned store. A tail call observes the final reduction. -/
private def spillLoop : SinterModule :=
  let defs : Array SinterSlot := (Array.range 16).map fun i =>
    .const64 .i64 (11+i.toUInt16) (i+1).toUInt64
  let uses : Array SinterSlot := (Array.range 16).map fun i =>
    .alu .add64 (27+i.toUInt16) (if i == 0 then 6 else 26+i.toUInt16) (11+i.toUInt16)
  let f := SinterFunc.ofSlots "spillLoop" 1 .i64
    (#[.i64,.tok,.i64,.i64,.tok,.i64,.i64,.tok,.i64,.tok,.tok] ++ Array.replicate 32 .i64)
    #[⟨0,18,0,1,1⟩,⟨18,24,2,1,4⟩,⟨24,41,0,0,9⟩]
    (defs ++ #[.const64 .i64 2 11, .br 1 0 1 1, .observePt 3 4,
      .sliceLoad .w64 true 5 0 2 4 0, .call .i64 6 10 1 4 1 4,
      .sliceStore .w64 7 0 2 6 10 0, .aluImm .sub64 8 3 1,
      .brCond 8 1 3 1 2 0 0 7] ++ uses ++ #[.tailCall 1 5 1 9])
    #[0,2,3,8,5,42]
  let inc := SinterFunc.ofSlots "increment" 1 .i64 #[.i64,.tok,.i64]
    #[⟨0,2,0,1,1⟩] #[.aluImm .add64 2 0 1,.ret .i64 2 1] #[0]
  { funcs := #[f,inc], entryFunc := 0 }

/-- The emitters really generate both site tables for the same well-formed
    cyclic program. The executable test additionally checks the machine state
    before each dynamically visited site, including both returns from CALL. -/
private def spillGraphs : Bool :=
  checkModuleWf spillLoop &&
    (X64.emitModuleX64 spillLoop).any (fun (bytes,x) =>
      checkNativeModuleX64 spillLoop bytes x &&
      x.funcs[0]!.alloc.numSpills > 0 &&
        (AutoGraph.buildGraphX64 spillLoop x).any fun g => g.sites.length == 43) &&
    (Arm64.emitModuleArm64 spillLoop).any (fun (bytes,a) =>
      checkNativeModuleArm64 spillLoop bytes a &&
      a.funcs[0]!.alloc.numSpills > 0 &&
        (AutoGraph.buildGraphArm64 spillLoop a).any fun g => g.sites.length == 43)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem tooth_spill_loop_graphs : spillGraphs = true := by decide +kernel

#trjitt_verify_axioms tooth_spill_loop_graphs

private def checkWords : IO Unit := do
  for op in [AluOp.add64,.sub64,.and64,.or64,.xor64,.mul64,.shl64,.lshr64,.ashr64,
      .add32,.sub32,.and32,.or32,.xor32,.mul32,.shl32,.lshr32,.ashr32] do
    let m : SinterModule := {funcs := #[Cfg.X.Examples.fn (.alu op 3 0 1)], entryFunc := 0}
    let some (_,x) := X64.emitModuleX64 m | throw <| IO.userError "word x86 emission"
    let some (_,a) := Arm64.emitModuleArm64 m | throw <| IO.userError "word ARM emission"
    unless (AutoGraph.buildGraphX64 m x).any (fun g => checkGraph xIsa g m (layoutX64 m x)) do
      throw <| IO.userError s!"x86 word graph {repr op}"
    unless (AutoGraph.buildGraphArm64 m a).any (fun g => checkGraph aIsa g m (layoutArm64 m a)) do
      throw <| IO.userError s!"ARM word graph {repr op}"
  let f := SinterFunc.ofSlots "choose" 3 .i64 #[.i64,.i64,.i64,.tok,.i64]
    #[⟨0,2,0,3,3⟩] #[.select .i64 4 0 1 2,.ret .i64 4 3] #[0,1,2]
  let m : SinterModule := {funcs := #[f], entryFunc := 0}
  let some (x,xw) := X64.emitModuleX64 m | throw <| IO.userError "select x86 emission"
  let some (a,aw) := Arm64.emitModuleArm64 m | throw <| IO.userError "select ARM emission"
  for args in [[0,17,42],[5,42,17]] do
    unless AutoGraph.checkPathX64 m x xw MaskExample.quiet 2 args #[] &&
        AutoGraph.checkPathArm64 m a aw 2 args #[] do throw <| IO.userError "select execution"
  IO.println "PASS both word widths, arithmetic shifts, multiplication and select"

private def checkSpillLoop : IO Unit := do
  let m := spillLoop
  unless checkModuleWf m do throw <| IO.userError "malformed spill loop"
  let some (x,xw) := X64.emitModuleX64 m | throw <| IO.userError "spill loop x86 emission"
  let some (a,aw) := Arm64.emitModuleArm64 m | throw <| IO.userError "spill loop ARM emission"
  let nx := xw.funcs[0]!.alloc.numSpills
  let na := aw.funcs[0]!.alloc.numSpills
  unless nx > 0 && na > 0 do throw <| IO.userError "missing stack spills"
  let ar := #[Masked.view]
  let some (.returned 166 out [_,_]) := evalModule 100 m [2] ar
    | throw <| IO.userError "spill loop SSA result"
  unless out[0]!.readMasked .w64 true 11 0 == 29 do
    throw <| IO.userError "spill loop masked store"
  unless AutoGraph.checkPathX64 m x xw MaskExample.quiet 100 [2] ar do
    throw <| IO.userError "spill loop x86 graph"
  unless AutoGraph.checkPathArm64 m a aw 100 [2] ar do
    throw <| IO.userError "spill loop ARM graph"
  -- Overflow from a different initial payload must propagate through
  -- every store/load pair, through the reduction and through the tail call.
  let other := #[Masked.view.writeMasked .w64 11 0 0xffffffffffffffff]
  let some (.returned 141 modified snaps) := evalModule 100 m [5] other
    | throw <| IO.userError "wrapped spill loop result"
  unless snaps.length == 5 && modified[0]!.readMasked .w64 true 11 0 == 4 &&
      AutoGraph.checkPathX64 m x xw MaskExample.quiet 100 [5] other &&
      AutoGraph.checkPathArm64 m a aw 100 [5] other do
    throw <| IO.userError "wrapped spill loop graph"
  if AutoGraph.checkPathX64 m x xw MaskExample.quiet 1 [2] ar ||
      AutoGraph.checkPathArm64 m a aw 1 [2] ar then
    throw <| IO.userError "accepted an incomplete path"
  IO.println s!"PASS masked loop, calls and tail call, {nx} x86 and {na} ARM spill slots"

private def checkMachines (b : VerifiedNativeBundle) (args : List UInt64) (t : UInt64)
    (name : String) : IO Unit := do
  let some gx := AutoGraph.buildGraphX64 b.ssa b.xWitness
    | throw <| IO.userError s!"missing x86 graph for {name}"
  let some ga := AutoGraph.buildGraphArm64 b.ssa b.aWitness
    | throw <| IO.userError s!"missing ARM graph for {name}"
  unless checkGraph xIsa gx b.ssa (layoutX64 b.ssa b.xWitness) &&
      checkGraph aIsa ga b.ssa (layoutArm64 b.ssa b.aWitness) do
    throw <| IO.userError s!"graph check failed for {name}"
  let mut x := Compositional.x64CallEntry b.x64 args
  let mut pos := 0
  let mut arm := armCallEntry b.arm64 0 args
  let mut nx := 0
  let mut na := 0
  for _ in [:4096] do
    if x.cpu.rip == 0x100 && read_pc arm == 0x100 then break
    if x.cpu.rip != 0x100 then
      let some (next,k) := runX64Steps Scalar.baseProfile MaskExample.quiet 1 x pos
        | throw <| IO.userError s!"x86 stopped for {name} at step {nx}"
      x := next
      pos := k
      nx := nx + 1
    if read_pc arm != 0x100 then
      arm := runArm64Steps 1 arm
      na := na + 1
  unless x.cpu.rip == 0x100 && x.cpu.gpr.rsp == 0x12000 && x.cpu.gpr.rax == t.toBitVec do
    throw <| IO.userError s!"x86 execution failed for {name}"
  unless read_err arm == .None && read_pc arm == 0x100 && read_gpr 64 31 arm == armStackTop &&
      read_gpr 64 0 arm == t.toBitVec do throw <| IO.userError s!"ARM execution failed for {name}"
  IO.println s!"PASS {name} {args} -> {t}, x86 {nx} and ARM {na} instructions"

private def testOne (env : KEnv) (name : String) (args : List UInt64) (v : UInt64) : IO Unit := do
  let entry := sym name
  let .ok b := compileVerified env entry | throw <| IO.userError s!"compile failed for {name}"
  unless audit b do throw <| IO.userError s!"audit failed for {name}"
  let some (.scalar u) := evalCic 512 env [] (KExpr.mkApps (.const entry []) (UpfrontCompiler.actuals args))
    | throw <| IO.userError s!"CIC failed for {name}"
  unless u == v do throw <| IO.userError s!"CIC mismatch for {name}"
  for m in [b.erased, b.optimized, b.pureAnf] do
    let some (.scalar w) := evalPureModule 4096 m (args.map PureVal.scalar)
      | throw <| IO.userError s!"ANF failed for {name}"
    unless w == v do throw <| IO.userError s!"ANF mismatch for {name}"
  let .ok (.scalar r,heap) := evalRcModule 64 b.rcAnf (args.map PureVal.scalar)
    | throw <| IO.userError s!"RC failed for {name}"
  unless r == v && heap.cells.isEmpty do throw <| IO.userError s!"RC mismatch for {name}"
  let some (.returned t _ sn) := evalModule 4096 b.ssa (args.map tagScalar) #[]
    | throw <| IO.userError s!"SSA failed for {name}"
  unless t == tagScalar v do throw <| IO.userError s!"SSA mismatch for {name}"
  if ["countFrom","countInline","counted"].contains name then
    unless b.ssa.funcs[0]!.blocks.size == 3 && sn.length == args[1]!.toNat + 1 do
      throw <| IO.userError s!"counted backedge missing for {name}"
  else
    unless sn.isEmpty do throw <| IO.userError s!"unexpected observations for {name}"
    if ["branch","choose"].contains name && b.ssa.funcs[0]!.blocks.size != 3 then
      throw <| IO.userError s!"branch missing for {name}"
  let some off := MachO64Host.lookupMachOSym b.machO64Dylib UpfrontObjects.symbol.toUTF8.data.toList
    | throw <| IO.userError "Mach-O symbol missing"
  let code := b.machO64Dylib.extract off.toNat (off.toNat + b.arm64.size)
  unless code == b.arm64 do throw <| IO.userError "Mach-O code mismatch"
  unless b.elf64So.extract 4096 (4096 + b.x64.size) == b.x64 do
    throw <| IO.userError "ELF code mismatch"
  checkMachines b (args.map tagScalar) t name

-- The IO boundary prevents loop-invariant code motion across repetitions.
@[noinline] private def timeCompile (env : KEnv) (entry : KName) (replay : Bool) : IO Nat := do
  let t ← IO.monoNanosNow
  let .ok b := compileVerified env entry | throw <| IO.userError "benchmark compilation failed"
  if replay && !audit b then throw <| IO.userError "benchmark replay failed"
  if b.elf64So.size == 0 || b.machO64Dylib.size == 0 then throw <| IO.userError "empty output"
  return (← IO.monoNanosNow) - t

def main (argv : List String) : IO Unit := do
  let path ← match argv with
    | [] => pure ".lake/build/lib/lean/Inputs.olean"
    | [path] => pure path
    | _ => throw <| IO.userError "expected at most one Inputs.olean path"
  let .ok m := decodeOleanModuleData (← IO.FS.readBinFile path)
    | throw <| IO.userError "decode failed"
  let env := mergeKEnvs [m.kenv]
  for (name,args,v) in samples do testOne env name args v
  checkSpillLoop
  checkWords
  for (name,_,_) in samples do
    let entry := sym name
    let mut direct := #[]
    let mut checked := #[]
    for i in [:110] do
      let first := i % 2 == 0
      let x ← timeCompile env entry first
      let y ← timeCompile env entry (!first)
      if i ≥ 10 then
        direct := direct.push (if first then y else x)
        checked := checked.push (if first then x else y)
    IO.println s!"MEDIAN_NS {name} {direct.qsort (· < ·) |>.getD 50 0} {checked.qsort (· < ·) |>.getD 50 0}"
