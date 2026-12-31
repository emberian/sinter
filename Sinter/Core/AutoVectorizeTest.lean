/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Foundry.ExoNative
import Sinter.Backend.WasmEmit
import Sinter.Cert.CheckNative

set_option autoImplicit false
namespace Sinter.Core.AutoVectorizeTest
open Sinter.Ir Sinter.Isa.FloatSimd Sinter.Backend Sinter.Cert Sinter.Foundry.ExoSchedule

private def packs (a b : SinterSlot) : Bool :=
  match autoVectorizeRegion (.seq (instruction a) (.seq (instruction b) .cfg)) with
  | .seq (.packed _) .cfg => true
  | _ => false

def ops : List Packed.Op :=
  [.add,.sub,.xor,.and,.or,.fadd false,.fsub false,.fmul false,.fdiv false,
   .fadd true,.fsub true,.fmul true,.fdiv true]

-- A cost rejection must not make a dependency test pass vacuously.
private def legal (a b : SinterSlot) := (Packed.recognize? a b).isSome

#guard ops.all fun k =>
  let a := k.slot ⟨4,0,1⟩
  legal a (k.slot ⟨5,2,3⟩) && legal a (k.slot ⟨5,2,1⟩) &&
  !legal a (k.slot ⟨5,4,3⟩) && !legal a (k.slot ⟨5,2,4⟩) &&
  !legal a (k.slot ⟨4,2,3⟩) && !legal a (k.slot ⟨1,2,3⟩)

#guard !legal (.alu .add64 4 0 1) (.alu .sub64 5 2 3) &&
  !legal (.alu .udiv64 4 0 1) (.alu .udiv64 5 2 3) &&
  !legal (.fpSimd FpSimdOp.f64AddRaw.code 4 0 1 noReg 0)
    (.fpSimd FpSimdOp.f64Add.code 5 2 3 noReg 0)

-- The escape loop squares two scalars and immediately needs both products.
private def squares (raw : Bool) : Packed.Pair := ⟨.fmul raw,⟨4,0,0⟩,⟨5,1,1⟩⟩
#guard (squares true).cost false == (4,6) && (squares true).cost true == (2,4)
#guard ops.all fun k =>
  !packs (k.slot ⟨4,0,1⟩) (k.slot ⟨5,2,3⟩) &&
  packs (k.slot ⟨4,0,0⟩) (k.slot ⟨5,1,1⟩) == (k.floating && !k.raw)

-- These canonical pairs would save a NaN check. Reject swapped operands,
-- in-place updates, and a dependence through the next iteration.
#guard
  let k := Packed.Op.fmul false
  let a := k.slot ⟨4,0,1⟩
  (Packed.select? a (k.slot ⟨5,2,3⟩) true).isSome &&
  (Packed.select? a (k.slot ⟨5,1,0⟩) true).isNone &&
  !packs (k.slot ⟨0,0,0⟩) (k.slot ⟨5,1,1⟩)

#guard
  let k := Packed.Op.fmul false
  let body := SRegion.seq (instruction (k.slot ⟨4,0,0⟩)) (instruction (k.slot ⟨5,1,1⟩))
  match autoVectorizeRegion (.seq body (.loop 1 #[0,1] #[4,5] body #[])) with
  | .seq (.packed _) (.loop _ _ _ (.seq _ _) _) => true
  | _ => false

#guard match autoVectorizeRegion (.branch 3 (scalarKernel .add) (scalarKernel .xor) #[]) with
  | .branch _ (.counted a) (.counted b) _ =>
    a.width == 2 && a.packed && b.width == 2 && b.packed
  | _ => false

#guard match autoVectorizeRegion (.loop 1 #[] #[] (scalarKernel .add) #[]) with
  | .loop _ _ _ (.counted l) _ => l.width == 2 && l.packed
  | _ => false

/-- Four raw words in, one order-sensitive checksum out.
The source contains no vector registers or vector instructions. -/
def arithmetic (op : Packed.Op) (name : String) (square := false) : SinterFunc := Id.run do
  let mut regs : Array ValTy := #[.i64,.i64,.i64,.i64,.tok,.tok]
  let mut code : Array SinterSlot := #[.br 1 0 0 4]
  if op.floating then
    regs := regs ++ #[.f64,.f64,.f64,.f64,.f64,.f64,.i64,.i64,.i64]
    for i in [:4] do
      code := code.push (.fpSimd FpSimdOp.f64FromBitsI64.code (6+i.toUInt16) i.toUInt16 noReg noReg 0)
    code := code ++ #[op.slot ⟨10,6,if square then 6 else 7⟩,op.slot ⟨11,8,if square then 8 else 9⟩,
      .fpSimd FpSimdOp.i64FromBitsF64.code 12 10 noReg noReg 0,
      .fpSimd FpSimdOp.i64FromBitsF64.code 13 11 noReg noReg 0,
      .alu .sub64 14 12 13,.ret .i64 14 5]
  else
    regs := regs ++ #[.i64,.i64,.i64]
    code := code ++ #[op.slot ⟨6,0,1⟩,op.slot ⟨7,2,3⟩,.alu .sub64 8 6 7,.ret .i64 8 5]
  return SinterFunc.ofSlots name 4 .i64 regs
    #[⟨0,1,0,4,4⟩,⟨1,code.size.toUInt32,0,0,5⟩] code #[0,1,2,3]

private def selected (op : Packed.Op) (fn : SinterFunc) : Bool × Bool :=
  let info := branchInfo fn false
  let hit := fun (ws : Windows) => ws.any fun | .packed p => decide (p.op = op) | _ => false
  (hit info.xWindows,hit info.aWindows)

#guard ops.all fun op =>
  let canonical := op.floating && !op.raw
  selected op (arithmetic op "pair") == (false,canonical) &&
  selected op (arithmetic op "square" true) == (canonical,canonical)

/-- The latch is a different block from the two squares. Neither product
is a direct operand of the other, but both feed loop parameters. -/
private def carried : SinterFunc :=
  let k := Packed.Op.fmul false
  SinterFunc.ofSlots "carried" 3 .i64
    #[.i64,.i64,.i64,.tok,.f64,.f64,.f64,.f64,.i64,.tok,.f64,.f64,.i64,.tok,.tok,.i64]
    #[⟨0,3,0,3,3⟩,⟨3,8,6,3,9⟩,⟨8,9,0,0,13⟩,⟨9,11,0,0,14⟩]
    #[.fpSimd FpSimdOp.f64FromBitsI64.code 4 0 noReg noReg 0,
      .fpSimd FpSimdOp.f64FromBitsI64.code 5 1 noReg noReg 0,.br 1 3 3 3,
      .observePt 0 9,k.slot ⟨10,6,6⟩,k.slot ⟨11,7,7⟩,
      .aluImm .sub64 12 8 1,.brCond 8 2 0 0 3 0 0 9,
      .br 1 9 3 13,.fpSimd FpSimdOp.i64FromBitsF64.code 15 10 noReg noReg 0,.ret .i64 15 14]
    #[0,1,2,4,5,2,6,7,8,10,11,12]

#guard checkModuleWf {funcs := #[carried], entryFunc := 0} &&
  selected (.fmul false) carried == (false,false)

/-- Both loads may be unaligned. The first and last byte contribute
different bits, exposing lost upper halves or reversed mask order. -/
def byteMask : SinterFunc :=
  SinterFunc.ofSlots "mask" 1 .i64 #[.i64,.tok,.v128,.v128,.v128,.i64]
    #[⟨0,5,0,1,1⟩]
    #[.sliceLoad .w128 true 2 0 0 1 0,.sliceLoad .w128 true 3 0 0 1 16,
      .fpSimd FpSimdOp.i8x16Eq.code 4 2 3 noReg 0,
      .fpSimd FpSimdOp.i8x16Bitmask.code 5 4 noReg noReg 0,.ret .i64 5 1] #[0]

def maps : List Counted.Op := [.xor,.and,.or,.add,.sub]

def suite : Option SinterModule := do
  let fs ← maps.zipIdx.mapM fun (op,i) => compileMap s!"map{i}" op
  let pairs := ops.zipIdx.map fun (op,i) => arithmetic op s!"pair{i}"
  return {funcs := (pairs ++ fs ++ [byteMask,arithmetic (.fmul false) "square" true]).toArray, entryFunc := 0}

def tails (op : Counted.Op) (off : UInt32) : Bool := Id.run do
  let some fn := compileMap "map" op 0 off | return false
  let m : SinterModule := {funcs := #[fn],entryFunc := 0}
  let key := (0xfedcba9876543210 : UInt64)
  let bytes := ByteArray.mk ((Array.range 272).map fun i => (i*37).toUInt8)
  let view : ArenaView := ⟨0,255,256,bytes⟩
  for i in [:((256-off.toNat)/8 + 1)] do
    let n := i.toUInt64
    let some (.returned ret vs _) := evalModule 1024 m [n,key] #[view] | return false
    let expected := Counted.mapView {view := 0,count := 0,op,operands := #[1],offset := off} #[n,key] view
    if ret != n || vs[0]!.bytes != expected.bytes then return false
  return true

#guard maps.all fun op => [0,1,7,Sinter.Perceus.ArrayLayout.dataOff].all (tails op)

/-- Exercise the structured Wasm lowering directly, independently of
the slice ABI lowering to blocks used in the native replay suite. -/
def directMap (op : Counted.Op) (offset : UInt32) : Option Sinter.Frontend.Wasm.WasmModule := do
  let fn ← compileMap "map" op
  let sig ← WasmEmit.funcType fn
  let c : WasmEmit.Context := ⟨fn,sig,#[sig],none,false⟩
  let r := autoVectorizeRegion (scalarKernel op 0 offset)
  let .ok (code,locals) := WasmEmit.Direct.lower c r | none
  let init := [Sinter.Frontend.Wasm.WasmInstr.localGet 0,c.set 0,.localGet 1,c.set 1]
  let body := init ++ code ++ [c.get 0]
  return WasmEmit.assemble [sig] [⟨0,fn.regTypes.toList.map WasmEmit.ty ++ locals.toList,body⟩]
    [("map",0)]

#guard maps.all fun op => (directMap op 7).any Sinter.Frontend.Wasm.validateWasmModule

/-- Damage the selected packed square itself. Finding the opcode in the
emitted bytes also prevents a silent fallback to scalar emission. -/
private def corrupt (code : ByteArray) (ins : Array UInt8) : Option ByteArray := do
  let i ← (List.range code.size).find? fun i => (code.extract i (i+ins.size)).data == ins
  return code.set! i (code[i]! ^^^ 1)

def replay : Bool := Id.run do
  let some m := suite | return false
  let some (x,xw) := X64.emitModuleX64 m | return false
  let some (a,aw) := Arm64.emitModuleArm64 m | return false
  let some w := WasmEmit.emitWasmModule m (m.funcs.toList.map (·.name) |>.zipIdx) | return false
  let some badX := corrupt x #[0x66,0x45,0x0f,0x59,0xe4] | return false
  let some badA := corrupt a #[0x9c,0xdf,0x7c,0x6e] | return false
  return checkModuleWf m && checkNativeModuleX64 m x xw && checkNativeModuleArm64 m a aw &&
    Sinter.Frontend.Wasm.validateWasmModule w &&
    !checkNativeModuleX64 m badX xw &&
    !checkNativeModuleArm64 m badA aw

#guard replay

end Sinter.Core.AutoVectorizeTest
