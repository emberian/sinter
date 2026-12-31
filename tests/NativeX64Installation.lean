/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.NativeX64Install
import Sinter.Assurance.NativeX64GraphTest

set_option autoImplicit false
open Sinter.Assurance Sinter.Ir Sinter.Object Sinter.Cert ZellicX86
open Native.RegGraph Native.RegGraph.Loop

/-- The emitted loop has a checked graph for every successful package. -/
example {b : Images} {fmt : ElfFormat} (built : Built program b fmt)
    {args vs k out reserve table sp} (iso : LogicalRelation.Isolated vs)
    (placed : Placement.x64 Elf64Exe.base b.elf b.xCode args vs reserve table sp)
    (can : Addr.canonical profile.feat.la57 sp = true)
    (run : evalModule k program args vs = some out) :
    XExecution Elf64Exe.base b.elf b.xCode b.xCfg.entry args vs out := by
  have ok := certified.2
  simp only [built.x,Option.any_some,Bool.and_eq_true] at ok
  obtain ⟨s,_,ex⟩ := (built.scalarExecution ok.1.2).2 iso placed can run
  exact ⟨s,ex⟩

def main : IO Unit := do
  let cfg : Elf64Exe.Launch := ⟨1,.scalar,0,0,0,0,0,none,false⟩
  let some ⟨b,_⟩ := buildDebugImages program cfg cfg #[] false
    | throw (IO.userError "debug package failed")
  unless validate program b.xCode b.xWitness && b.xCfg.entry == 9 &&
      b.elf.extract Elf64Exe.codeOff (Elf64Exe.codeOff+b.xCode.size) == b.xCode do
    throw (IO.userError "graph or placement mismatch")
  for n in [0,1,37] do
    let some (.returned v _ sn) := evalModule 200 program [n] #[sampleArena0]
      | throw (IO.userError "loop did not return")
    unless v == 3*n && sn.length == n.toNat+1 do
      throw (IO.userError "wrong loop outcome")
