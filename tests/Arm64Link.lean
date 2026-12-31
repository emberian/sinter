/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.Arm64LinkTest

/-! Supply the Sample.olean compiled by tests/run_olean_replay.sh. -/
set_option autoImplicit false
open Sinter Sinter.Assurance Sinter.Ir Sinter.Backend Sinter.Cert
open Native.ArmLoader

private def checkClient (src : Source) (name : String) : IO Unit := do
  let some ex := Project.Open.expose src (.mkSimple name)
    | throw (IO.userError s!"projection rejected {name}")
  let some c := ex.armClient
    | throw (IO.userError s!"failed to link and validate {name}")
  let off := offset c.witness c.ir.entryFunc
  let target := offset c.witness 1
  unless c.ir.entryFunc == 0 && target != off && validateLink c.ir c.code c.witness do
    throw (IO.userError "missing interprocedural transfer")
  for i in [off+4,off+16,off+24,target] do
    if validateLink c.ir (c.code.set! i (c.code[i]! ^^^ 1)) c.witness then
      throw (IO.userError s!"accepted damaged instruction at {i}")
  for x in ([0,1,42,128,0x800000000000002a,0xffffffffffffffff] : List UInt64) do
    let vs := Lowering.Boxed.world.views
    let layout : Layout :=
      ⟨aBase,c.code,c.code,off,[x],vs,64,0x200000000,0x300000000⟩
    let s := layout.state
    let pushed := _root_.run 1 s
    let child := _root_.run 7 s
    let ret := _root_.run 9 s
    let top := read_gpr 64 31 s
    let low := read_gpr 64 31 pushed
    let some (.returned value _ snaps) := evalModule 3 c.ir [x] vs
      | throw (IO.userError "linked caller failed")
    unless value == x && snaps.length == 1 && (evalModule 2 c.ir [x] vs).isNone &&
        low + 64 == top && low.toNat + 63 < top.toNat &&
        read_gpr 64 31 child == top && (read_pc child).toNat == aBase+target &&
        read_gpr 64 0 child == layout.table && read_gpr 64 1 child == x.toBitVec &&
        read_gpr 64 19 child == read_gpr 64 19 s && read_gpr 64 30 child == read_gpr 64 30 s &&
        read_err ret == .None && read_pc ret == read_gpr 64 30 s &&
        read_gpr 64 0 ret == x.toBitVec && read_gpr 64 31 ret == top do
      throw (IO.userError s!"SSA or Arm mismatch for {name} on {x}")
  IO.println s!"{name}: caller {off}, provider {target}, six inputs and four mutations checked"

/-- Ordinary and observed relays share the same stack interval. The
loop body can run for many more steps than there are validation nodes. -/
private def checkChain (m : SinterModule) (x : UInt64) (fuel steps count : Nat)
    (expected : UInt64) (depth : Nat) : IO Unit := do
  let some (code,w) := Arm64.emitModuleArm64 m | throw (IO.userError "emission failed")
  unless validateLink m code w do throw (IO.userError "uncertified relay chain")
  let vs := Lowering.Boxed.world.views
  let layout : Layout :=
    ⟨aBase,code,code,offset w m.entryFunc,[x],vs,64,0x200000000,0x300000000⟩
  let some (.returned value _ sn) := evalModule fuel m [x] vs
    | throw (IO.userError "chain did not return in SSA")
  let top := read_gpr 64 31 layout.state
  let mut t := layout.state
  for i in [:depth] do
    let low := stepi t
    t := _root_.run 6 low
    unless read_gpr 64 31 low + 64 == top && read_gpr 64 31 t == top do
      throw (IO.userError s!"unexpected stack interval on edge {i}")
  let result := _root_.run (steps-7*depth) t
  unless read_err result == .None && read_pc result == 256 &&
      read_gpr 64 31 result == top && read_gpr 64 0 result == expected.toBitVec &&
      value == expected && sn.length == count do
    throw (IO.userError "chain result, observations or return state mismatch")
  IO.println s!"{depth} tail transfer(s), {steps} Arm steps, {count} SSA observations"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected Sample.olean")
  checkChain backwards 42 5 16 2 42 2
  checkChain Examples.loop 1024 4101 3082 1025 0 1
  let src := Source.olean (← IO.FS.readBinFile file)
  for name in ["idNat","poly","erasedAfter"] do checkClient src name
