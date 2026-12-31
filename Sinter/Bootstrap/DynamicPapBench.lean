/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Bootstrap.DynamicPapReplay
import Sinter.Cert.DirectHeap
import Sinter.Object.Elf64Host

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 12000000

namespace Sinter.Bootstrap.Perceus

open Sinter.Perceus Sinter.Ir Sinter.Backend Sinter.Cert
open Sinter.Object.Elf64Host

def dynamicPapFullMod : SinterModule :=
  lowerAnfToSinterModule (perceusCompileModule dynamicPapDispatchMod) Sinter.Runtime.runtimeFuncs

def dynamicPapProgram : HeapProgram := ⟨dynamicPapFullMod, .anf dynamicPapDispatchMod⟩

/-- Emit and dual-ISA certify (`checkHeapX64` + `checkHeapArm64` + standalone ELF/Mach-O)
    the unspecialized dynamic higher-order PAP module (`__sinter_apply_1`), also checking exact
    `Sinter.Ir.evalModule` semantics on both dynamic closure choices! -/
def buildDynamicPapNativeCert :
    Option (ByteArray × X64.X64ModWitness × ByteArray × Arm64.Arm64ModWitness × ByteArray) := do
  unless checkModuleWf dynamicPapFullMod do none
  let arenas0 := Sinter.Runtime.mkFreshHeapArenas 2048 64
  match evalModule 4200 dynamicPapFullMod [tagScalar 1, tagScalar 5] arenas0,
        evalModule 4200 dynamicPapFullMod [tagScalar 0, tagScalar 5] arenas0 with
  | some (.returned rv1 _ _), some (.returned rv0 _ _ ) =>
    unless rv1 == tagScalar 140 && rv0 == tagScalar 210 do none
  | _, _ => none
  let (xCode, xWit) ← X64.emitHeapX64 dynamicPapProgram
  unless checkHeapX64 dynamicPapProgram xCode xWit do none
  let (aCode, aWit) ← Arm64.emitHeapArm64 dynamicPapProgram
  unless checkHeapArm64 dynamicPapProgram aCode aWit do none
  let nf := dynamicPapFullMod.funcs.size
  let expIdxs : List (String × Nat) :=
    [("mach_drain_drops", 6), ("dynamic_pap_entry", dynamicPapFullMod.entryFunc.toNat)]
  let elfExports : List ElfExport := expIdxs.map fun (sym, fi) =>
    let off := xWit.funcs[fi]!.entryOff
    let nextOff := if fi + 1 < nf then xWit.funcs[fi + 1]!.entryOff else xCode.size
    { name := sym, codeOff := off, size := nextOff - off }
  let so := writeHostElf64So elfExports xCode
  unless checkStandaloneHostElf64 so do none
  some (xCode, xWit, aCode, aWit, so)

end Sinter.Bootstrap.Perceus
