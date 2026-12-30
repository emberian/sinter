/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Foundry.FoundryBench
import Sinter.Cert.CheckNative
import Sinter.Object.Elf64Host

/-! Native unspecialized comparisons. All fetch each opcode from view
zero, including 13 (end of round), and use the guest's actual decoder to
build the switch arms. The general VM checks bytecode and stack bounds
at runtime. For prechecked programs we can drop those tests, or even
cache the top three words in registers. No variant needs an allocator. -/
open Sinter Sinter.Ir Sinter.Backend Sinter.Object.Elf64Host
open Sinter.Foundry.Crc

/-- Registers 9..14 carry PC, count, CRC and either three cached values
or a stack pointer. Register 3 is the read-only polynomial. -/
def reference (cached checked : Bool) : SinterFunc := Id.run do
  let mut types : Array ValTy :=
    #[.i64,.i64,.tok,.i64,.i64,.i64,.i64,.tok,.tok,.i64,.i64,.i64,.i64,.i64,.i64,.tok,.i64,.i64]
  let mut args : Array VReg := #[0,1,5,6,4,5,6,4,4,4,9,10,11,12,13,14,10,11]
  let width : UInt8 := if cached then 6 else 4
  let mut bs : Array SinterBlock := #[⟨0,3,0,2,2⟩,⟨3,4,2,2,7⟩,⟨4,8,10,width,15⟩,⟨8,9,0,0,8⟩]
  let mut ops : Array SinterSlot := #[
    .const64 .i64 3 polynomial, .const64 .i64 4 0, .br 1 0 2 2,
    .brCond 5 2 4 width 3 0 0 7, .observePt 0 15,
    .sliceLoad .w8 true 16 0 9 15 0, .aluImm .add64 17 9 1, .brTable 16 18 14 18 15,
    .ret .i64 6 8]
  if checked then
    -- Read the capabilities once at entry. Check each fetch before it
    -- can wrap through the masked view. Block 33 returns the error word.
    types := types ++ #[.i64,.i64,.i64,.tok,.i64]
    bs := #[⟨0,5,0,2,2⟩,⟨5,6,2,2,7⟩,⟨6,9,10,width,15⟩,⟨9,10,0,0,8⟩,⟨10,13,0,0,21⟩]
    ops := #[.const64 .i64 3 polynomial, .const64 .i64 4 0,
      .viewLen 18 0 2, .viewLen 19 1 2, .br 1 0 2 2,
      .brCond 5 2 4 width 3 0 0 7, .observePt 0 15, .cmp .ult false 20 9 18,
      .brCond 20 4 0 0 33 0 0 15, .ret .i64 6 8, .sliceLoad .w8 true 16 0 9 21 0,
      .aluImm .add64 17 9 1, .brTable 16 18 14 33 21]
  for i in [:14] do args := args.push (if checked then 5+2*i else 4+i).toUInt16
  for i in [:15] do
    if checked && i < 14 then
      let start := ops.size.toUInt32
      let t := types.size.toUInt16
      let mut ok := t+1
      types := types ++ #[.tok,.i64]
      if i == 13 then
        -- The decode rule at end of round requires an empty stack.
        ops := ops.push (.cmp .eq false (t+1) 12 4)
      else
        let x := t+2
        types := types.push .i64
        let arity := if (step {} i.toUInt8).isSome then 0
          else if (step {stack := [0]} i.toUInt8).isSome then 1 else 2
        let some (frame,_) := step {stack := List.replicate arity 0} i.toUInt8 | return default
        if frame.stack.length > arity then
          -- SP is measured in bytes. The next push writes [SP+16,SP+24).
          ops := (ops.push (.aluImm .add64 x 12 24)).push (.cmp .ule false (t+1) x 19)
          if arity > 0 then
            types := types ++ #[.i64,.i64]
            ops := (ops.push (.cmp .ne false (t+3) 12 4)).push (.alu .and64 (t+4) (t+1) (t+3))
            ok := t+4
        else
          ops := (ops.push (.const64 .i64 x (arity*8).toUInt64)).push (.cmp .uge false (t+1) 12 x)
      ops := ops.push (.brCond ok (bs.size+1).toUInt16 0 0 33 0 0 t)
      bs := bs.push ⟨start,ops.size.toUInt32,0,0,t⟩
    let token := types.size.toUInt16
    types := types.push .tok
    let mut tok := token
    let pc := ops.size.toUInt32
    if i == 14 then
      if checked then ops := (ops.push (.const64 .i64 22 0xffffffffffffffff)).push (.ret .i64 22 tok)
      else ops := ops.push (.trap 1)
    else if i == 13 then ops := (ops.push (.observePt 1 tok)).push (.br 1 16 2 tok)
    else
      let mut stack : List VReg := if cached then [12,13,14] else []
      -- Find the input arity of the opcode. SP+8 is the current top.
      unless cached do
        for off in [8,0] do
          if (step ⟨10,11,stack,0⟩ i.toUInt8).isNone then
            let src := types.size.toUInt16
            types := types.push .i64
            ops := ops.push (.sliceLoad .w64 true src 1 12 tok off)
            stack := stack ++ [src]
      let d := types.size.toUInt16
      let some (t,op) := step ⟨10,11,stack,d⟩ i.toUInt8 | return default
      if let some (.set dst e) := op then
        types := types.push .i64
        ops := ops.push (e.slot dst)
      let argOff := args.size.toUInt16
      args := args ++ #[17,t.count,t.crc]
      if cached then
        args := args ++ ((t.stack ++ [4,4,4]).take 3).toArray
      else
        let mut sp : VReg := 12
        if stack.length != t.stack.length then
          sp := types.size.toUInt16
          types := types.push .i64
          ops := ops.push (.aluImm (if stack.length < t.stack.length then .add64 else .sub64) sp 12 8)
        for (x,j) in t.stack.reverse.zipIdx do
          if stack.reverse[j]? != some x then
            let out := types.size.toUInt16
            types := types.push .tok
            ops := ops.push (.sliceStore .w64 out 1 12 x tok (16 - stack.length*8 + j*8).toUInt32)
            tok := out
        args := args.push sp
      ops := ops.push (.br 2 argOff width tok)
    bs := bs.push ⟨pc,ops.size.toUInt32,0,0,token⟩
  return SinterFunc.ofSlots "reference" 2 .i64 types bs ops args

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  for (name,cached,checked) in [("checked",false,true),("stack",false,false),("cached",true,false)] do
    let m := Foundry.single (reference cached checked)
    let some (code,w) := X64.emitModuleX64 m | throw (IO.userError s!"{name} emission failed")
    unless Cert.checkNativeModuleX64 m code w do throw (IO.userError s!"{name} certificate")
    IO.FS.writeBinFile (dir ++ "/" ++ name ++ ".so") (writeHostElf64So [⟨"interpret",0,code.size⟩] code)
  IO.FS.writeBinFile (dir ++ "/program") ⟨(program ++ [13]).toArray⟩
