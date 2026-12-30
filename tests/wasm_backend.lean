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
         let opt := Sinter.Opt.eliminateDeadPureSlots ir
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

namespace Structured
open Sinter.Core

/-- Three arms use different result names. They leave the same value
number in block parameter 14. The final multiply must become a copy. -/
def diamond : SinterFunc :=
  SinterFunc.ofSlots "diamond" 4 .i64
    #[.i64,.i64,.i64,.i64,.tok,.i64,.tok,.tok,.i64,.tok,.i64,.tok,.i64,.tok,.i64,.i64,.i64]
    #[⟨0,2,0,4,4⟩,⟨2,3,0,0,6⟩,⟨3,5,0,0,7⟩,⟨5,7,0,0,9⟩,⟨7,9,0,0,11⟩,⟨9,12,7,1,13⟩]
    #[.alu .add64 5 2 3,.brCond 0 1 0 0 2 0 0 4,
      .brCond 1 3 0 0 4 0 0 6,
      .alu .mul64 8 2 3,.br 5 4 1 7,
      .alu .mul64 10 2 3,.br 5 5 1 9,
      .alu .mul64 12 2 3,.br 5 6 1 11,
      .alu .mul64 15 2 3,.alu .add64 16 15 5,.ret .i64 16 13]
    #[0,1,2,3,8,10,12,14]

def choose : SinterFunc :=
  SinterFunc.ofSlots "choose" 4 .i64
    #[.i64,.i64,.i64,.i64,.tok,.tok,.tok,.tok,.tok,.tok,.i64]
    #[⟨0,1,0,4,4⟩,⟨1,2,0,0,5⟩,⟨2,3,0,0,6⟩,⟨3,4,0,0,7⟩,⟨4,5,0,0,8⟩,⟨5,6,4,1,9⟩]
    #[.brCond 0 1 0 0 2 0 0 4,.brCond 1 3 0 0 4 0 0 5,.br 5 1 1 6,
      .br 5 2 1 7,.br 5 3 1 8,.ret .i64 10 9] #[0,1,2,3,10]

/-- A zero-trip exit, a snapshot at the header, and a call in the
latch. Only the product of the external operands may be cached. -/
def counted : SinterFunc :=
  SinterFunc.ofSlots "counted" 2 .i64
    #[.i64,.i64,.tok,.i64,.i64,.tok,.tok,.i64,.i64,.i64,.tok,.i64,.tok,.i64]
    #[⟨0,1,0,2,2⟩,⟨1,3,2,2,5⟩,⟨3,9,0,0,6⟩,⟨9,10,0,0,10⟩]
    #[.br 1 0 2 2,.observePt 1 5,.brCond 3 2 0 0 3 0 0 5,
      .alu .mul64 7 1 1,.call .i64 11 12 1 2 1 6,.alu .add64 13 11 7,
      .alu .add64 8 13 4,.aluImm .sub64 9 3 1,.br 1 4 2 12,.ret .i64 4 10]
    #[0,1,3,4,9,8]

def identityWord : SinterFunc :=
  SinterFunc.ofSlots "identity" 1 .i64 #[.i64,.tok] #[⟨0,1,0,1,1⟩] #[.ret .i64 0 1] #[0]

def table : SinterFunc :=
  SinterFunc.ofSlots "table" 1 .i64 #[.i64,.tok,.tok,.tok,.tok,.i64,.i64,.i64]
    #[⟨0,1,0,1,1⟩,⟨1,3,0,0,2⟩,⟨3,5,0,0,3⟩,⟨5,7,0,0,4⟩]
    #[.brTable 0 1 3 3 1,.const64 .i64 5 11,.ret .i64 5 2,
      .const64 .i64 6 22,.ret .i64 6 3,.const64 .i64 7 33,.ret .i64 7 4] #[0,1,2,1]

def suite : SinterModule := {funcs := #[counted,identityWord,diamond,choose,table],entryFunc := 0}

/-- Prefix sharing crosses a switch and a loop. A trapping division
cannot move or enter a branchless plan. A changed operand kills sharing. -/
def propagation : IO Unit := do
  let x := scalar 2 (.bin .add64 0 1)
  let y := scalar 3 (.bin .add64 0 1)
  let bad := scalar 4 (.bin .udiv64 0 1)
  let killed := SRegion.seq (scalar 1 (.lit .i64 0)) y
  let choice := SRegion.switch 0 #[y,killed] (.branch 1 bad y #[]) #[3]
  let loop := SRegion.loop 1 #[] #[] (.seq y bad) #[]
  let edge (src : VReg) := SRegion.step (.edge ⟨1,0,#[4,5],#[1,src]⟩)
  let pair := SRegion.branch 1 (.seq x (edge 2)) (.seq y (edge 3)) #[4,5]
  let merge := RegionCSE.pass.visit ⟨6,[]⟩ (.seq pair x)
  let longBody := (List.range 70).foldr (fun i rest =>
    SRegion.seq (scalar 2 (.imm .add64 0 i.toUInt32)) rest) x
  let many := stats false false (optimize 3 (.loop 1 #[] #[] longBody #[]))
  let numbered := RegionCSE.pass.visit ⟨5,[]⟩ (.seq x choice)
  let acrossLoop := RegionCSE.pass.visit ⟨5,[]⟩ (.seq x loop)
  let motion := stats false false (optimize 5 loop)
  let branch := stats false false (optimize 5 (.branch 0 bad y #[]))
  unless (stats false false numbered).cse == 2 && (stats false false acrossLoop).cse == 1 &&
      (stats false false merge).cse == 1 && many.saved == 71 &&
      motion.hoists == 1 &&
      branch.collapsed == 0 do
    throw (IO.userError "incorrect propagation, invalidation or division speculation")

def test : IO WasmModule := do
  propagation
  unless checkModuleWf suite do throw (IO.userError "invalid structured regressions")
  let ds := stats false false (Sinter.Core.compile diamond)
  let ls := stats false false (Sinter.Core.compile counted)
  unless ds.cse == 1 && ds.collapsed == 2 && ds.nested == 1 &&
      ls.movedMulti == 1 && ls.hoists == 1 && ls.saved == 1 do
    throw (IO.userError s!"unexpected rewrites {ds.line} / {ls.line}")
  for n in [0,1,3] do
    let result := evalFunc 80 suite [n,5] #[]
    unless resultWord result == some (5 + n*25 + n*(n+1)/2) do
      throw (IO.userError "incorrect structured call result")
    let some (.returned _ _ snaps) := result | throw (IO.userError "no result")
    unless snaps.length == n.toNat+1 && (snaps.head?.map fun s => rdReg s.regs 7) == some 0 do
      throw (IO.userError "speculation changed the zero-trip snapshot")
  let some wm := emitWasmModule suite [("counted",0),("diamond",2),("choose",3),("table",4)]
    | throw (IO.userError "structured lowering failed")
  unless validateWasmModule wm && wm.funcs[3]!.body.any (fun | .select => true | _ => false) &&
      !(wm.funcs[3]!.body.any (fun | .ifElse .. => true | _ => false)) &&
      !(wm.funcs[4]!.body.any (fun | .loop .. => true | _ => false)) do
    throw (IO.userError "expected branchless choice and direct table")
  return wm

end Structured

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "missing output directory")
  -- Independent integration test only. The CLI does not decode its output.
  for name in ["tree","map","sum","cow"] do
    let raw ← IO.FS.readBinFile s!"{dir}/{name}.wasm"
    let some m := parseWasmBinary raw | throw (IO.userError s!"failed to decode {name}")
    unless validateWasmModule m do throw (IO.userError s!"ill-typed output for {name}")
    unless (encodeWasmBinary m).data == raw.data do throw (IO.userError s!"unstable bytes for {name}")
  let some simd := parseWasmBinary sampleWasmSimdTailBytes | throw (IO.userError "SIMD")
  let regions ← Structured.test
  let some swap := swapOutput | throw (IO.userError "swap")
  let some irr := twoEntryOutput | throw (IO.userError "irreducible CFG")
  let some chain := emitWasmModule longChain [("run",0)] | throw (IO.userError "chain")
  for (name,wm) in [("simd",{simd with exports := simd.exports ++ [⟨"memory",2,0⟩]}),
                    ("abi",abi), ("oob",oob), ("dead",dead), ("indirect",indirect), ("swap",swap), ("two",irr), ("chain",chain), ("regions",regions)] do
    let bytes := encodeWasmBinary wm
    IO.FS.writeBinFile s!"{dir}/{name}.wasm" bytes
