/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Allocator
import Sinter.Cert.CheckNative

set_option autoImplicit false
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

/-- #tooth Both accepted witnesses must reject damaged images. -/
theorem stack_certificates : certificates = true := by decide +kernel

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

private def papTrial : Option Bool := do
  let m := lowerAnfToSinterModule (perceusCompileModule widePap) Runtime.allocatorRuntime
  let app ← m.funcs.back?
  let slots ← app.decodeAllSlots
  let (v, heap :: _) ← Runtime.evalModulePredecoded 3000 m [] (Runtime.mkFreshHeapArenas 2048 64)
    | none
  return app.name == "__sinter_apply_1" && v == tagScalar 79 &&
    Trjitt.FastByteSlab.baReadU64LE ⟨⟨heap⟩⟩ 24 == 1 &&
    slots.any (fun | .call _ _ _ _ _ 8 _ => true | _ => false) &&
    !slots.any (fun | .tailCall _ _ 8 _ => true | _ => false)

theorem saturated_eight : papTrial = some true := by decide +kernel

#trjitt_verify_axioms saturated_eight
#trjitt_verify_axioms direct_eight
#trjitt_verify_axioms stack_certificates
#trjitt_verify_axioms tooth_growing_jump

end Sinter.Cert.StackArgs
