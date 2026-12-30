/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.AllocatorProofs
import Sinter.Cert.EmitCorrect

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 131072
set_option maxHeartbeats 8000000
namespace Sinter.Cert.StackArgs
open Sinter.Ir Sinter.Perceus Sinter.Backend

private def args8 := (List.range 8).map fun i => (i,BorrowMode.owned)

private def sample : SinterModule :=
  lowerAnfToSinterModule ⟨[
    { name := "grow", params := [],
      body := .tailCall 1 ((List.range 8).map fun i => .scalar (i+1).toUInt64) },
    { name := "rotate", params := args8,
      body := .tailCall 2 ([1,2,3,4,5,6,7,0].map AnfAtom.var) },
    { name := "sixth", params := args8, body := .ret (.var 5) }], 0⟩

private def edges : Bool :=
  let a := sample.funcs[0]!.decodeAllSlots.getD []
  let b := sample.funcs[1]!.decodeAllSlots.getD []
  a.any (fun | .call _ _ _ 1 _ 8 _ => true | _ => false) &&
  b.any (fun | .tailCall 2 _ 8 _ => true | _ => false) &&
  sample.funcs.toList.all (fun f => (f.decodeAllSlots.getD []).all fun
    | .sliceStore .. | .sliceLoad .. => false
    | _ => true)

/-- With no runtime or heap views the only possible path is a stack call,
    a tail jump reusing its three slots, and the tagged seventh argument. -/
theorem direct_eight :
    edges && checkModuleWf sample &&
      (match evalModule 64 sample [] #[] with
       | some (.returned v _ _) => v == tagScalar 7
       | _ => false) = true := by decide +kernel

private def certificates : Bool :=
  match X64.emitModuleX64 sample, Arm64.emitModuleArm64 sample with
  | some (x,xw), some (a,aw) =>
    checkNativeModuleX64 sample x xw && checkNativeModuleArm64 sample a aw &&
    !checkNativeModuleX64 sample (x.set! 0 0) xw &&
    !checkNativeModuleArm64 sample (a.extract 0 (a.size - 4)) aw
  | _, _ => false

-- Check each mutation in its own reduction cache. Successful emission
-- already implies acceptance of the original bytes on each ISA.
private theorem rejectX :
    (X64.emitModuleX64 sample).any (fun (x,w) => !checkNativeModuleX64 sample (x.set! 0 0) w) = true :=
  by decide +kernel

private theorem rejectA :
    (Arm64.emitModuleArm64 sample).any (fun (a,w) =>
      !checkNativeModuleArm64 sample (a.extract 0 (a.size - 4)) w) = true :=
  by decide +kernel

/-- #tooth Both accepted witnesses must reject damaged images. -/
theorem stack_certificates : certificates = true := by
  have hx := rejectX
  have ha := rejectA
  simp only [Option.any_eq_true] at hx ha
  obtain ⟨⟨x,xw⟩,ex,badX⟩ := hx
  obtain ⟨⟨a,aw⟩,ea,badA⟩ := ha
  simp only [certificates,ex,ea,X64.emitModuleX64_sound ex,Arm64.emitModuleArm64_sound ea,
    badX,badA,Bool.and_self]

theorem tooth_growing_jump :
    let fn := sample.funcs[0]!
    X64.emitTermSlot? fn default #[] #[] 0 false false (.tailCall 1 0 8 0) = none ∧
    Arm64.emitTermSlot? fn default #[] #[] 0 (.tailCall 1 0 8 0) = none := by decide +kernel

/-- Seven operands live in a PAP. The eighth arrives via apply. The
    dispatcher cannot tail-jump out of its own two-argument frame. -/
private def widePap : AnfModule :=
  ⟨[{ name := "last", params := args8, body := .ret (.var 7) },
    { name := "caller", params := [], body :=
      .letVal 0 (.mkPap 0 8 ((List.range 7).map fun i => .scalar i.toUInt64))
        (.letVal 1 (.applyN (.var 0) [.scalar 79]) (.ret (.var 1))) }], 1⟩

private def papModule := lowerAnfToSinterModule (perceusCompileModule widePap) Runtime.allocatorRuntime

private def papTrial : Option Bool := do
  let m := papModule
  let app ← m.funcs.back?
  let slots ← app.decodeAllSlots
  let (v, heap :: _) ← Runtime.evalModulePredecoded 3000 m [] (Runtime.mkFreshHeapArenas 2048 64)
    | none
  return app.name == "__sinter_apply_1" && v == tagScalar 79 &&
    Sinter.Ir.Slab.baReadU64LE ⟨⟨heap⟩⟩ 24 == 1 &&
    slots.any (fun | .call _ _ _ _ _ 8 _ => true | _ => false) &&
    !slots.any (fun | .tailCall _ _ 8 _ => true | _ => false)

theorem saturated_eight : papTrial = some true := by
  have ready : Runtime.ready papModule.funcs.toList = true := by as_aux_lemma => decide +kernel
  simp only [papTrial,Runtime.eval_ready 3000 papModule ready]
  decide +kernel

end Sinter.Cert.StackArgs
