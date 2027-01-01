-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.CountedArray
import Sinter.Foundry.NativeReport
import Sinter.Cert.CheckNative

/-! Reify source maps into counted raw-slice kernels. Source-to-map
    certificates are ordinary Lean proofs. Replay both native output
    certificates and export the x86 image for the independent host test. -/
set_option autoImplicit false
open Sinter.Core Sinter.Core.Counted Sinter.Core.CountedArray Sinter.Ir Sinter.Cert Sinter.Backend
open Sinter.Object.Elf64Host

def mask (xs : Array UInt64) (k : UInt64) := xs.map (fun x => x ^^^ k)
def sum (xs : Array UInt64) (k : UInt64) := xs.map (fun x => x + k)
def diff (xs : Array UInt64) (k : UInt64) := xs.map (fun x => x - k)
def rev (xs : Array UInt64) (k : UInt64) := xs.map (fun x => k - x)
def paired (xs : Array UInt64) (k : UInt64) := xs.map (fun x => (x + k) ^^^ k)
def inc32 (xs : Array UInt32) (k : UInt32) := xs.map (fun x => x + k)
derive_counted_map mask as maskKernel
derive_counted_map sum as sumKernel
derive_counted_map diff as diffKernel

open Lean Elab Command in
run_cmd liftTermElabM do
  for fn in [``rev,``paired,``inc32] do
    if (← Sinter.Elab.CountedArray.infer? fn).isSome then throwError "accepted {fn}"

#guard maskKernel.op == .xor && sumKernel.op == .add && diffKernel.op == .sub
#guard admits ⟨0,31,32,ByteArray.mk (Array.replicate 48 0)⟩ 24 1
#guard !admits ⟨0,31,32,ByteArray.mk (Array.replicate 48 0)⟩ 24 2
-- Supplying a valid extent does not create a view if the mask is bad.
#guard !admits ⟨0,60,64,ByteArray.mk (Array.replicate 80 0)⟩ 24 3

example (off : UInt32) (xs : Array UInt64) (k : UInt64) (v : ArenaView)
    (ok : Represents off xs v) :
    let w := result maskKernel.op off xs.size k v
    Represents off (mask xs k) w ∧ Frame off xs.size v w :=
  maskKernel.agrees off xs k v ok

#print axioms Sinter.Core.CountedArray.Adapter.agrees

def bor (xs : Array UInt64) (k : UInt64) := xs.map (fun x => x ||| k)
def band (xs : Array UInt64) (k : UInt64) := xs.map (fun x => x &&& k)
derive_counted_map bor as orKernel
derive_counted_map band as andKernel

private def probeView : ArenaView := ⟨0,63,64,ByteArray.mk (Array.replicate 80 0)⟩

-- One count would be valid if guard bytes could be borrowed.
#guard (maskKernel.invoke? 24 probeView 6 77 512).isNone
#guard (maskKernel.invoke? 24 probeView 5 77 512).any fun s =>
  match s with
  | .returned 5 vs _ => vs[0]!.bytes == (result .xor 24 5 77 probeView).bytes
  | _ => false

private def materialize : Option SinterModule := do
  let start := Sinter.Perceus.ArrayLayout.dataOff
  let fs ← [maskKernel.lower "wordXor" start,sumKernel.lower "wordAdd" start,
    diffKernel.lower "wordSub" start,orKernel.lower "wordOr" start,andKernel.lower "wordAnd" start].mapM id
  return {funcs := fs.toArray, entryFunc := 0}

def main (args : List String) : IO Unit := do
  let some m := materialize | throw (IO.userError "failed to lower map")
  unless checkModuleWf m do throw (IO.userError "malformed SSA")
  let some (x,xw) := X64.emitModuleX64 m | throw (IO.userError "x86 emission")
  let some (arm,aw) := Arm64.emitModuleArm64 m | throw (IO.userError "ARM emission")
  unless checkNativeModuleX64 m x xw && checkNativeModuleArm64 m arm aw do
    throw (IO.userError "native replay failed")
  let syms := Sinter.Object.DebugSym.procedures m (xw.funcs.map (·.entryOff)) x.size
  let exports : List ElfExport := syms.toList.map fun (name,off,size) =>
    {name,codeOff := off.toNat,size := size.toNat}
  let some elf := Sinter.Object.DebugSym.hostElf exports x syms | throw (IO.userError "ELF symbols")
  unless checkStandaloneHostElf64 elf do throw (IO.userError "ELF replay")
  IO.FS.writeBinFile (args.headD "maps.so") elf
