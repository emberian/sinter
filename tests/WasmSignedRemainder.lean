-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Backend.WasmEmit

/-! Distinguish imported Wasm signed remainder from SSA-origin remainder,
and exercise both paths of unsigned wide division in a real Wasm engine. -/
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
open Sinter.Ir Sinter.Frontend.Wasm Sinter.Backend.WasmEmit Sinter.Object.WasmBinary

namespace WasmArithmetic

def signed (is64 : Bool) (op : AluOp) : WasmModule :=
  let t := if is64 then WasmTy.i64 else .i32
  { types := [⟨[t,t],some t⟩], funcTypes := [0], exports := [⟨"run",0,0⟩],
    funcs := [⟨0,[],[.localGet 0,.localGet 1,.intBin is64 op]⟩] }

def agrees (is64 : Bool) (op : AluOp) (a b : UInt64) (expected : Option UInt64) : Bool := Id.run do
  let src := signed is64 op
  let store : WasmStore := ⟨[],[],sampleArena0⟩
  let some ir := compileWasmModule src | return false
  return wasmWord (some src) 32 [a,b] store == expected &&
    resultWord (evalModule 32 ir [a,b] #[]) == expected &&
    wasmWord (reemit src ir) 96 [a,b] store == expected

theorem signed_boundary :
    agrees false .srem32 0x80000000 0xffffffff (some 0) ∧
    agrees true .srem64 0x8000000000000000 0xffffffffffffffff (some 0) ∧
    agrees false .sdiv32 0x80000000 0xffffffff none ∧
    agrees true .sdiv64 0x8000000000000000 0xffffffffffffffff none ∧
    agrees false .srem32 42 0 none ∧ agrees true .srem64 42 0 none := by decide +kernel

/-- A direct SSA remainder must still trap at signed division overflow. -/
theorem ssa_boundary :
    wasmWord (binaryOutput .srem32) 64 [0x80000000,0xffffffff] ⟨[],[],sampleArena0⟩ = none ∧
    wasmWord (binaryOutput .srem64) 64 [0x8000000000000000,0xffffffffffffffff] ⟨[],[],sampleArena0⟩ = none := by
  decide +kernel

def limb (name : String) (dst : VReg) : SinterFunc :=
  SinterFunc.ofSlots name 3 .i64 #[.i64,.i64,.i64,.tok,.i64,.i64]
    #[⟨0,2,0,3,3⟩] #[.wide .udiv128 4 5 0 1 2,.ret .i64 dst 3] #[0,1,2]

def pair : SinterModule := {funcs := #[limb "quot" 4,limb "rem" 5],entryFunc := 0}
def wideOutput := emitWasmModule pair [("quot",0),("rem",1)]
theorem wide_valid : checkModuleWf pair = true ∧ wideOutput.map validateWasmModule = some true := by
  decide +kernel

/-- The outer unsigned comparison is also the precondition for using
    the two ordinary word operations when the upper limb is zero. -/
theorem single_limb (a d : UInt64) (hd : 0 < d.toNat) :
    evalWide .udiv128 a d 0 = (a / d,a % d) := by
  simp only [evalWide,UInt64.toNat_zero,hd,↓reduceIte,Nat.mul_zero,Nat.add_zero,
    ← UInt64.toNat_div,← UInt64.toNat_mod,UInt64.ofNat_toNat]

end WasmArithmetic

open WasmArithmetic
def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected an output directory")
  let some wide := wideOutput | throw (IO.userError "wide emitter failure")
  let some raw32 := binaryOutput .srem32 | throw (IO.userError "srem32 emitter failure")
  let some raw64 := binaryOutput .srem64 | throw (IO.userError "srem64 emitter failure")
  for (name,m) in [("wide",wide),("raw32",raw32),("raw64",raw64),
      ("rem32",signed false .srem32),("rem64",signed true .srem64),
      ("div32",signed false .sdiv32),("div64",signed true .sdiv64)] do
    IO.FS.writeBinFile s!"{dir}/{name}.wasm" (encodeWasmBinary m)
