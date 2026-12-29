-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.Allocator
import Sinter.Perceus.ArrayCow

namespace Sinter.Runtime
open Sinter.Perceus Sinter.Ir

/-- The program keeps the original and the two updated arrays alive. The
    second set and last push have space and one reference each. -/
private def cowDriver : AnfFunDecl := {
  name := "cow_driver", params := []
  body := .letVal 0 (.arrayReserve (.scalar 2)) <|
    .letVal 1 (.arrayPushCow 0 (.scalar 4)) <|
    .dup 1 <| .letVal 2 (.arraySetCow 1 (.scalar 0) (.scalar 7)) <|
    .dup 1 <| .letVal 3 (.arrayPushCow 1 (.scalar 5)) <|
    .letVal 4 (.arraySetCow 2 (.scalar 0) (.scalar 9)) <|
    .letVal 5 (.arrayPushCow 4 (.scalar 8)) <|
    .letVal 6 (.arraySwapCow 5 (.scalar 0) (.scalar 1)) <|
    .letVal 7 (.ctorBox 0 [.var 1,.var 6,.var 3]) (.ret (.var 7)) }

private def cowModule := lowerAnfToSinterModule ⟨[cowDriver],0⟩ runtimeFuncs

private def inspectCow (m : SinterModule) : Bool :=
  match evalModulePredecoded 1500 m [] (mkFreshHeapArenas 512 64) with
  | some (ptr, heap :: _) =>
    let atWord := fun (off : Nat) => Trjitt.FastByteSlab.baReadU64LE ⟨⟨heap⟩⟩ off
    ptr == 248 && atWord 24 == 4 &&
      atWord 256 == 128 && atWord 264 == 168 && atWord 272 == 208 &&
      atWord 136 == 1 && atWord 152 == tagScalar 4 &&
      atWord 176 == 2 && atWord 192 == tagScalar 8 && atWord 200 == tagScalar 9 &&
      atWord 216 == 2 && atWord 232 == tagScalar 4 && atWord 240 == tagScalar 5
  | _ => false

set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem array_ssa_witness : inspectCow cowModule = true := by decide +kernel

/-- #tooth. Replace the uniqueness check by an unconditional identity. -/
private def destructive : SinterFunc :=
  SinterFunc.ofSlots "bad_prepare" 2 .i64 #[.i64,.i64,.tok]
    #[{ startOp := 0, endOp := 1, paramsOff := 0, paramsCnt := 2, tokParam := 2 }]
    #[.ret .i64 0 2] #[0,1]

set_option maxRecDepth 131072 in
set_option maxHeartbeats 5000000 in
theorem tooth_array_ssa_refuses_destructive_update :
    let m := { cowModule with funcs := cowModule.funcs.set! ArrayLayout.prepare.toNat destructive }
    checkModuleWf m = true ∧ inspectCow m = false := by decide +kernel

#trjitt_verify_axioms array_ssa_witness
#trjitt_verify_axioms tooth_array_ssa_refuses_destructive_update
end Sinter.Runtime
