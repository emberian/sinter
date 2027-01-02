/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.RegionLower

/-! Run with `lake env lean --run tests/RegionDemand.lean`. -/
set_option autoImplicit false
open Sinter.Ir Sinter.Core

private def edge (i : UInt16) : SRegion := .step (.edge ⟨i,0,#[],#[]⟩)

private def arm (i : UInt16) (n : Nat) : SRegion :=
  .seq (edge 1) ((List.range n).foldr (fun j r =>
    .seq (scalar (j+4).toUInt16 (.imm .add64 0 j.toUInt32)) r) (edge i))

private def fork (a b : SRegion) := SRegion.branch 0 a b #[]
private def calls : Array (List SinterSlot) := #[[.call .i64 2 3 1 0 1 0] ]
private def loop (r : SRegion) := SRegion.loop 1 #[] #[] r #[]

-- Matching exits alone cannot eliminate a block. One private arm can.
example : RegionBuild.requested #[] (fork (edge 3) (edge 3)) = false := by decide +kernel
example : RegionBuild.requested #[] (fork (arm 3 2) (edge 3)) = true := by decide +kernel
example : RegionBuild.requested #[] (fork (arm 3 2) (edge 4)) = false := by decide +kernel

-- Calls suppress preheaders but not an independently visible nested edit.
example : RegionBuild.requested calls (loop (edge 1)) = false := by decide +kernel
example : RegionBuild.requested #[] (loop (edge 1)) = true := by decide +kernel
example : RegionBuild.requested calls (loop (fork (edge 3) (arm 3 2))) = true := by decide +kernel

example (f : SinterFunc) : buildNative f = buildNativeReference f := buildNative_eq f

def main : IO Unit := do
  for n in [:65] do
    let yes := fork (arm 3 n) (edge 3)
    let no := fork (arm 3 n) (edge 4)
    for b in [false,true] do
      let slots := if b then calls else #[]
      unless RegionBuild.requested slots yes &&
          RegionBuild.requested slots (fork no yes) &&
          !RegionBuild.requested slots no do
        throw (IO.userError s!"unexpected edit demand at arm length {n}")
      unless !(RegionDemand.reads (!b) (optimize 80 no false)) do
        throw (IO.userError s!"unexpected post-pass edit at arm length {n}")
  IO.println "PASS direct, nested and call-crossing region demand"
