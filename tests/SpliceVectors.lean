-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Splice.EulerNative

/-! Make portable reference vectors and the exact bytes used by the proofs. -/
open Sinter.Splice Sinter.Splice.Euler

def next (x : F) : F :=
  let y := x ^^^ (x <<< 23)
  let z := y ^^^ (y >>> 17)
  z ^^^ (z <<< 26)

def columns (a : Mat) : List F := [a.a, a.b, a.c, a.d]

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected output directory")
  IO.FS.createDirAll dir
  let mut lines := ["# SPDX-License-Identifier: AGPL-3.0-only"]
  let mut x : F := 0xa3b195354a39b70d123456789abcdef0
  let mut m := I
  for i in [:256] do
    x := next x
    let k := match i with
      | 0 => 0
      | 1 => 1
      | 2 => 1 <<< 127
      | 3 => ~~~0
      | 4 => 0x87
      | 5 => 1 <<< 64
      | _ => x
    if i ≥ 128 then
      let a := next x
      let b := next a
      let c := next b
      let d := next c
      x := d
      m := ⟨a,b,c,d⟩
    let t := advance m k
    let row := columns m ++ [k,0x86] ++ columns t
    lines := String.intercalate " " (row.map fun y => toString y.toNat) :: lines
    m := t
  IO.FS.writeFile (dir ++ "/vectors.txt") (String.intercalate "\n" lines.reverse ++ "\n")
  writeKernel dir
