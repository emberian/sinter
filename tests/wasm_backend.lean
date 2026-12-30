/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.WasmEmit
import Sinter.Frontend.LeanExpr

open Sinter.Ir Sinter.Frontend.Wasm Sinter.Object.WasmBinary Sinter.Backend.WasmEmit

def abi : WasmModule :=
  { types := [⟨[.i32],some .i32⟩], funcTypes := [0],
    globals := [⟨.i32,true,⟨42,0⟩⟩],
    exports := [⟨"run",0,0⟩,⟨"g",3,0⟩],
    funcs := [⟨0,[],[.globalGet 0,.localGet 0,.intBin false .add32,.globalSet 0,.globalGet 0]⟩] }

def oob : WasmModule :=
  { types := [⟨[],none⟩], funcTypes := [0], memories := [{min := 1}],
    exports := [⟨"run",0,0⟩,⟨"memory",2,0⟩],
    funcs := [⟨0,[],[.i32Const 65530,.v128Const 1 2,.memStore .v128 .w128 0]⟩] }

def longChain : SinterModule :=
  let blocks : Array SinterBlock := ((List.range 48).map fun i =>
    ⟨i.toUInt32, (i+1).toUInt32, 0, if i == 0 then 1 else 0, (i+1).toUInt16⟩).toArray
  let slots : Array SinterSlot := ((List.range 48).map fun i =>
    if i == 47 then .ret .i64 0 48 else .br (i+1).toUInt16 0 0 (i+1).toUInt16).toArray
  let f := SinterFunc.ofSlots "long" 1 .i64 (#[.i64] ++ Array.replicate 48 .tok) blocks slots #[0]
  { funcs := #[f], entryFunc := 0 }

def indirect : WasmModule :=
  { types := [⟨[],some .i64⟩], funcTypes := [0,0],
    tables := [{min := 1, max := some 1}], elems := [⟨0,[1]⟩],
    exports := [⟨"π",0,0⟩,⟨"table",1,0⟩],
    funcs := [⟨0,[],[.i32Const 0,.callIndirect 0]⟩,
              ⟨0,[],[.i64Const 0x8000000000000000]⟩] }

def dead : WasmModule :=
  { types := [⟨[.i64],some .i64⟩], funcTypes := [0], exports := [⟨"run",0,0⟩],
    funcs := [⟨0,[],(List.replicate 64 [WasmInstr.i64Const 200,.drop]).flatten ++ [.localGet 0]⟩] }

/-- A small optimizer witness goes through the same byte-array encoder,
    decoder, middle end and re-emitter as the command line. -/
def redundantAdd : WasmModule :=
  { types := [⟨[.i64],some .i64⟩], funcTypes := [0], exports := [⟨"run",0,0⟩],
    funcs := [⟨0,[],[.i64Const 200,.drop,.localGet 0,.i64Const 1,.intBin true .add64]⟩] }

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem optimized_bytes_eval :
    (match parseWasmBinary (encodeWasmBinary redundantAdd) with
     | none => false
     | some src =>
       match compileWasmModule src with
       | none => false
       | some ir =>
         let opt := Sinter.Frontend.checkedMiddleEnd ir
         match reemit src opt with
         | none => false
         | some target =>
           let out := parseWasmBinary (encodeWasmBinary target)
           let s : WasmStore := ⟨[],[],sampleArena0⟩
           opt.funcs[0]!.numOps < ir.funcs[0]!.numOps &&
             wasmWord (some src) 32 [41] s == some 42 &&
             resultWord (evalModule 32 ir [41] #[]) == some 42 &&
             resultWord (evalModule 32 opt [41] #[]) == some 42 &&
             out.map validateWasmModule == some true &&
             wasmWord out 32 [41] s == some 42) = true := by decide +kernel

#trjitt_verify_axioms optimized_bytes_eval

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "missing output directory")
  -- Independent integration test only. The CLI does not decode its output.
  for name in ["tree","map","sum","cow"] do
    let raw ← IO.FS.readBinFile s!"{dir}/{name}.wasm"
    let some m := parseWasmBinary raw | throw (IO.userError s!"failed to decode {name}")
    unless validateWasmModule m do throw (IO.userError s!"ill-typed output for {name}")
    unless (encodeWasmBinary m).data == raw.data do throw (IO.userError s!"unstable bytes for {name}")
  let some simd := parseWasmBinary sampleWasmSimdTailBytes | throw (IO.userError "SIMD")
  let some swap := swapOutput | throw (IO.userError "swap")
  let some irr := twoEntryOutput | throw (IO.userError "irreducible CFG")
  let some chain := emitWasmModule longChain [("run",0)] | throw (IO.userError "chain")
  for (name,wm) in [("simd",{simd with exports := simd.exports ++ [⟨"memory",2,0⟩]}),
                    ("abi",abi), ("oob",oob), ("dead",dead), ("indirect",indirect), ("swap",swap), ("two",irr), ("chain",chain)] do
    let bytes := encodeWasmBinary wm
    IO.FS.writeBinFile s!"{dir}/{name}.wasm" bytes
