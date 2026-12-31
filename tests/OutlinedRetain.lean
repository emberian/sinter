/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.Allocator
open Sinter.Ir Sinter.Runtime Sinter.Perceus

def main : IO Unit := do
  -- Four releases select the shared helper. Each retain keeps one owner
  -- across its matching release, so count one never triggers collection.
  let e := (List.range 4).foldl (fun b _ => AnfExp.dup 0 (.drop 0 b)) (.ret (.var 0))
  let d : AnfFunDecl := {name := "roundtrip",params := [(0,.owned)],body := e}
  for rt in [runtimeFuncs.extract 0 7,runtimeFuncs] do
    let m := lowerAnfToSinterModule ⟨[d],0⟩ rt
    let f := m.funcs[rt.size]!
    unless m.funcs.size == rt.size + 2 && checkFuncWf m.funcs f do throw (IO.userError "fixture")
    let some slots := f.decodeAllSlots | throw (IO.userError "invalid caller")
    let calls := slots.countP fun | .call .. => true | _ => false
    let tags := slots.countP fun | .aluImm .and64 _ _ 1 => true | _ => false
    unless calls == 8 && tags == 4 do throw (IO.userError s!"calls {calls}, tags {tags}")
    for (x,hdr) in ([(3,0xffffffff),(2,19),(128,2),(128,0),(128,0xffffffff)] : List (UInt64 × UInt64)) do
      let a := mkFreshHeapArenas
      let mem := a.set! 0 (a[0]!.writeMasked .w64 128 0 hdr)
      let trap := x == 128 && hdr == 0xffffffff
      let unchanged := fun (out : Array ArenaView) =>
        out[0]!.bytes == mem[0]!.bytes && out[1]!.bytes == mem[1]!.bytes
      let good : Bool := match evalModule 3000 m [x] mem with
        | some (.trapped 11 out _) => trap && unchanged out
        | some (.returned v out _) => !trap && v == x && unchanged out
        | _ => false
      unless good do throw (IO.userError s!"failure: {rt.size} {x} {hdr}")
    IO.println s!"PASS {rt.size} functions: immediate, sentinel, shared, immortal and overflow"
