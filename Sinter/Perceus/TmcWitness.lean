/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.TmcAndLayout
import Sinter.Runtime.CallRowsCheck

/-! Execution certificates for the destination loop used in the Perceus gate. -/
set_option autoImplicit false
set_option Elab.async false
namespace Sinter.Perceus
open Sinter.Ir

namespace Tmc
open Sinter.Ir.Slab

/-- List.map (· + 1) on a monomorphic list. Physical Cons fields are
    [tail | head]. Perceus, not the fixture, selects reset and reuse. -/
def mapSucc : AnfModule :=
  let step := AnfExp.letVal 3 (.prim .add (.var 2) (.scalar 1))
    (.letVal 4 (.directCall 0 [.var 1])
      (.letVal 5 (.ctorBox 1 [.var 4, .var 3]) (.ret (.var 5)) (.scannedPtr 1)))
  ⟨[{ name := "mapSucc", params := [(0,.owned)],
      signature := .reads [2],
      body := .cases 0 [.mk 0 true [] (.ret (.scalar 0)), .mk 1 false [1,2] step] none }], 0⟩

def mapSsa := lower (perceusCompileModule mapSucc) Runtime.runtimeFuncs

-- Quote only the generated suffix. Kernel conversion checks that the
-- snapshot and the result of lowering are the very same module.
local elab "map_image" : term =>
  return Lean.toExpr ((mapSsa.funcs.toList.drop Runtime.runtimeFuncs.size).map Runtime.CallRows.snapshot)

private def rows : List Runtime.CallRows.Snapshot := map_image
private def image : SinterModule :=
  ⟨⟨Runtime.runtimeFuncs.toList ++ rows.map Runtime.CallRows.restore⟩,Runtime.runtimeFuncs.size.toUInt16,.empty⟩

set_option maxRecDepth 131072 in
set_option maxHeartbeats 3200000 in
private theorem image_eq : mapSsa = image := by witness_refl

set_option maxRecDepth 131072 in
set_option maxHeartbeats 3200000 in
/-- Check static validity separately from the small-step frame and
    destination checks below. -/
theorem mapSsa_wf : checkModuleWf mapSsa = true := by
  rw [image_eq,checkModuleWf_eq_fast, Runtime.checkSuffix_eq Runtime.runtimeFuncs Runtime.runtimeFuncs_wf]
  · rw [Runtime.checkSuffix,Bool.and_eq_true]
    refine ⟨by decide +kernel,?_⟩
    check_dispatch_proc
    decide +kernel
  · witness_refl

def mapInput (rc : UInt32 := 1) : Array ArenaView :=
  let bs : List UInt8 :=
    [152,0,0,0,0,0,0,0, 0,1,0,0,0,0,0,0] ++ List.replicate 112 0 ++
    [rc.toUInt8,0,0,0,1,0,1,1, 1,0,0,0,0,0,0,0, 128,0,0,0,0,0,0,0] ++ List.replicate 120 0
  #[{ basePtr := 0x100000, maskPow2Minus1 := 255, byteLen := 256, bytes := ByteArray.mk { toList := bs } },
    { basePtr := 0x200000, maskPow2Minus1 := 31, byteLen := 64, bytes := ByteArray.mk { toList := List.replicate 64 0 } }]

-- Abstract the one fetch in the existing small-step definition. This
-- avoids maintaining a second copy of the instruction semantics. The
-- kernel checks the abstraction by conversion with the original reader.
private def abstractOp (outer inner : Lean.Name) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let .defnInfo info ← Lean.getConstInfo outer | throwError "expected a definition"
  let op ← Lean.getConstInfo inner
  Lean.Meta.withLocalDeclD `op op.type fun arg => do
    let body := info.value.replace fun e => if e.isConstOf inner then some arg else none
    Lean.Meta.mkLambdaFVars #[arg] body

local elab "step_template" : term => abstractOp ``stepState ``SinterFunc.getSlot?
local elab "eval_template" : term => abstractOp ``evalModule ``runSteps

private def stepWith : (SinterFunc → Nat → Option SinterSlot) →
    SinterModule → ExecState → Option StepOutcome := step_template

private def indexedStep := stepWith SinterFunc.indexedReader

private theorem indexedStep_eq : indexedStep = stepState := by
  rw [indexedStep, SinterFunc.indexedReader_eq, SinterFunc.slotReader_eq]
  rfl

private def indexedRun : Nat → SinterModule → ExecState → Option StepOutcome
  | 0, _, _ => none
  | n+1, m, s =>
    match indexedStep m s with
    | none => none
    | some (.next t) => indexedRun n m t
    | some done => some done

private theorem indexedRun_eq : indexedRun = runSteps := by
  funext n m s
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [indexedRun, runSteps, indexedStep_eq]
    cases stepState m s with
    | none => rfl
    | some t => cases t <;> first | rfl | exact ih _

private abbrev Run := Nat → SinterModule → ExecState → Option StepOutcome
private abbrev Eval := Nat → SinterModule → List UInt64 → Array ArenaView → Option StepOutcome
private def evalWith : Run → Eval := eval_template

private theorem evalWith_eq : evalWith indexedRun = evalModule := by
  rw [indexedRun_eq]
  rfl

/-- Check every small step, including steps between observation points.
    An exhausted run, trap, or transient call frame fails the check. -/
private def frameFreeWith (step : SinterModule → ExecState → Option StepOutcome) (m : SinterModule) : Nat → ExecState → Bool
  | 0, _ => false
  | fuel+1, s =>
    s.frames.length == 0 && match step m s with
      | some (.next next) => frameFreeWith step m fuel next
      | some (.returned ..) => true
      | _ => false

private def mapWith (step : SinterModule → ExecState → Option StepOutcome) (ev : Eval) : Bool :=
  let m := mapSsa
  let fn := m.funcs[m.entryFunc.toNat]!
  let regs := (Array.replicate fn.numRegs.toNat (0 : UInt64)).set! 0 128
  let s : ExecState := {
    funcId := m.entryFunc, blkId := 0, pc := 0, regs, frames := [], arenas := mapInput 1, snaps := [] }
  fn.getArgs fn.blocks[0]!.paramsOff fn.blocks[0]!.paramsCnt == some [0] &&
    frameFreeWith step m 120 s &&
    match ev 120 m [128] (mapInput 1) with
    | some (.returned root ars _) =>
      let b := ars[0]!.bytes
      root == 128 && baReadU64LE b 24 == 0 && baReadU64LE b 32 == 1 &&
        baReadU64LE b 136 == tagScalar 0 && baReadU64LE b 144 == 129
    | _ => false

def mapWitness : Bool := mapWith stepState evalModule

/-- Inject a forged pending destination at the generated worker's loop
    header. Even if an earlier pass supplied an alias, the machine must
    trap before writing the base case through that alias. -/
private def trapWith (run : Run) : Bool :=
  let m := mapSsa
  let fn := m.funcs[m.entryFunc.toNat]!
  let header := fn.blocks[1]!
  let params := (fn.getArgs header.paramsOff header.paramsCnt).getD []
  let args : List UInt64 := [128,128,8,tagScalar 0]
  let regs := (params.zip args).foldl (fun rs (r,w) => rs.set! r.toNat w)
    (Array.replicate fn.numRegs.toNat (0 : UInt64))
  let s : ExecState := {
    funcId := m.entryFunc, blkId := 1, pc := header.startOp, regs,
    frames := [], arenas := mapInput 2, snaps := [] }
  match run 80 m s with
  | some (.trapped 92 ars _) =>
    baReadU64LE ars[0]!.bytes 136 == 1 &&
    baReadU64LE ars[0]!.bytes 128 == packSplitObjHdr 2 1 1 1
  | _ => false

private def sharedDestinationTrap := trapWith runSteps

end Tmc

set_option maxRecDepth 65536 in
open Tmc in
/-- #tooth An unchecked write would change the value visible through a
    second reference. The checked destination operation refuses the store. -/
theorem tooth_tmc_shared_dst_refused :
    let c : Cell := ⟨2, ⟨1, [.scalar 7], []⟩, .value (.scalar 0)⟩
    let h := put (fun _ => none) 0 c
    let bad := put h 0 { c with hole := .value (.scalar 9) }
    readSpine h 1 0 = some (.ctor 1 [.scalar 7, .scalar 0]) ∧
    readSpine bad 1 0 = some (.ctor 1 [.scalar 7, .scalar 9]) ∧
    fill h 0 (.value (.scalar 9)) = none ∧ sharedDestinationTrap = true :=
  ⟨rfl, rfl, rfl, by
    refine (congrArg trapWith indexedRun_eq.symm).trans ?_
    decide +kernel⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 131072 in
theorem tmc_list_map_constant_stack_witness : Tmc.mapWitness = true := by
  refine (congrArg (fun op => Tmc.mapWith op evalModule) Tmc.indexedStep_eq.symm).trans ?_
  refine (congrArg (Tmc.mapWith Tmc.indexedStep) Tmc.evalWith_eq.symm).trans ?_
  decide +kernel

end Sinter.Perceus
