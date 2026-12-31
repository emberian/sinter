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

#guard ops.all fun k =>
  let a := k.slot ⟨4,0,1⟩
  packs a (k.slot ⟨5,2,3⟩) && packs a (k.slot ⟨5,2,1⟩) &&
  !packs a (k.slot ⟨5,4,3⟩) && !packs a (k.slot ⟨5,2,4⟩) &&
  !packs a (k.slot ⟨4,2,3⟩) && !packs a (k.slot ⟨1,2,3⟩)

#guard !packs (.alu .add64 4 0 1) (.alu .sub64 5 2 3) &&
  !packs (.alu .udiv64 4 0 1) (.alu .udiv64 5 2 3) &&
  !packs (.fpSimd FpSimdOp.f64AddRaw.code 4 0 1 noReg 0)
    (.fpSimd FpSimdOp.f64Add.code 5 2 3 noReg 0)

#guard match autoVectorizeRegion (.branch 3 (scalarKernel .add) (scalarKernel .xor) #[]) with
  | .branch _ (.counted a) (.counted b) _ =>
    a.width == 2 && a.packed && b.width == 2 && b.packed
  | _ => false

/-- Four raw words in, one order-sensitive checksum out.
The source contains no vector registers or vector instructions. -/
def arithmetic (op : Packed.Op) (name : String) : SinterFunc := Id.run do
  let mut regs : Array ValTy := #[.i64,.i64,.i64,.i64,.tok,.tok]
  let mut code : Array SinterSlot := #[.br 1 0 0 4]
  if op.floating then
    regs := regs ++ #[.f64,.f64,.f64,.f64,.f64,.f64,.i64,.i64,.i64]
    for i in [:4] do
      code := code.push (.fpSimd FpSimdOp.f64FromBitsI64.code (6+i.toUInt16) i.toUInt16 noReg noReg 0)
    code := code ++ #[op.slot ⟨10,6,7⟩,op.slot ⟨11,8,9⟩,
      .fpSimd FpSimdOp.i64FromBitsF64.code 12 10 noReg noReg 0,
      .fpSimd FpSimdOp.i64FromBitsF64.code 13 11 noReg noReg 0,
      .alu .sub64 14 12 13,.ret .i64 14 5]
  else
    regs := regs ++ #[.i64,.i64,.i64]
    code := code ++ #[op.slot ⟨6,0,1⟩,op.slot ⟨7,2,3⟩,.alu .sub64 8 6 7,.ret .i64 8 5]
  return SinterFunc.ofSlots name 4 .i64 regs
    #[⟨0,1,0,4,4⟩,⟨1,code.size.toUInt32,0,0,5⟩] code #[0,1,2,3]

-- Require actual selection as well as successful native replay.
#guard ops.all fun op =>
  let info := branchInfo (arithmetic op "pair") false
  let selected := fun (ws : Windows) => ws.any fun
    | .packed p => decide (p.op = op)
    | _ => false
  selected info.xWindows && selected info.aWindows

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
  return {funcs := (pairs ++ fs ++ [byteMask]).toArray, entryFunc := 0}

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

/-- Damage the selected packed add itself. Finding the opcode in the
emitted bytes also prevents a silent fallback to scalar emission. -/
private def corrupt (code : ByteArray) (ins : Array UInt8) : Option ByteArray := do
  let i ← (List.range code.size).find? fun i => (code.extract i (i+ins.size)).data == ins
  return code.set! i (code[i]! ^^^ 1)

def replay : Bool := Id.run do
  let some m := suite | return false
  let some (x,xw) := X64.emitModuleX64 m | return false
  let some (a,aw) := Arm64.emitModuleArm64 m | return false
  let some w := WasmEmit.emitWasmModule m (m.funcs.toList.map (·.name) |>.zipIdx) | return false
  let some badX := corrupt x #[0x66,0x45,0x0f,0xd4,0xe5] | return false
  let some badA := corrupt a #[0x9c,0x87,0xfd,0x4e] | return false
  return checkModuleWf m && checkNativeModuleX64 m x xw && checkNativeModuleArm64 m a aw &&
    Sinter.Frontend.Wasm.validateWasmModule w &&
    !checkNativeModuleX64 m badX xw &&
    !checkNativeModuleArm64 m badA aw

#guard replay

end Sinter.Core.AutoVectorizeTest
