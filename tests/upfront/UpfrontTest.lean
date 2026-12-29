/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.UpfrontCompilerSound
import Sinter.Frontend.OleanGraph
import Sinter.Perceus.LowerSsaSim

/-! Executable cross-checks and a paired compile-time benchmark. None of
    the replay routines in this test are linked into the verified path. -/
set_option autoImplicit false
open Sinter.Frontend.OleanPlugin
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
   ("addTwice",[12,15],42),("countFrom",[9,33],42),("countInline",[9,33],42)]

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
  let some (.returned t _ []) := evalModule 64 b.ssa (args.map tagScalar) #[]
    | throw <| IO.userError s!"SSA failed for {name}"
  unless t == tagScalar v do throw <| IO.userError s!"SSA mismatch for {name}"
  let some off := MachO64Host.lookupMachOSym b.machO64Dylib UpfrontObjects.symbol.toUTF8.data.toList
    | throw <| IO.userError "Mach-O symbol missing"
  let code := b.machO64Dylib.extract off.toNat (off.toNat + b.arm64.size)
  unless code == b.arm64 do throw <| IO.userError "Mach-O code mismatch"
  let s := runArm64Steps (code.size / 4) (armCallEntry code 0 (args.map tagScalar))
  unless read_err s == .None && read_pc s == 0x100#64 && read_gpr 64 31 s == armStackTop &&
      read_gpr 64 0 s == t.toBitVec do throw <| IO.userError s!"ARM execution failed for {name}"
  IO.println s!"PASS {name} {args} -> {v}, ARM {code.size / 4} instructions"

-- The IO boundary prevents loop-invariant code motion across repetitions.
@[noinline] private def timeCompile (env : KEnv) (entry : KName) (replay : Bool) : IO Nat := do
  let t ← IO.monoNanosNow
  let .ok b := compileVerified env entry | throw <| IO.userError "benchmark compilation failed"
  if replay && !audit b then throw <| IO.userError "benchmark replay failed"
  if b.elf64So.size == 0 || b.machO64Dylib.size == 0 then throw <| IO.userError "empty output"
  return (← IO.monoNanosNow) - t

def main (argv : List String) : IO Unit := do
  let [path] := argv | throw <| IO.userError "expected Inputs.olean"
  let .ok m := decodeOleanModuleData (← IO.FS.readBinFile path)
    | throw <| IO.userError "decode failed"
  let env := mergeKEnvs [m.kenv]
  for (name,args,v) in samples do testOne env name args v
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
