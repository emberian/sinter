-- SPDX-License-Identifier: AGPL-3.0-only
import Lean.Data.Json
import Sinter.Elab.ObservationMeter

/-! Compare trusted standalone Linux programs across independent executable
    files. The meter checks both output streams in every run. The first
    group uses the original files, followed by three fresh copies each.
    Use a separate directory per file to keep basenames intact. -/
open System Lean Sinter.Elab.ObservationMeter
set_option autoImplicit false

private def medianMs (xs : Array Nat) : Float :=
  let sorted := xs.qsort (· < ·)
  (sorted[2]! + sorted[3]!).toFloat / 2000

def main (args : List String) : IO Unit := do
  let n :: files := args | throw (IO.userError "usage: BenchCopies.lean N EXE EXE ...")
  let some count := n.toNat? | throw (IO.userError "expected a natural number")
  if files.length < 2 then throw (IO.userError "supply at least two executables")
  let orig ← files.toArray.mapM fun f => IO.FS.realPath (FilePath.mk f)
  IO.FS.withTempDir fun tmp => do
    let mut paths := orig
    for _ in [:3] do
      for src in orig do
        let sub := tmp / toString paths.size
        IO.FS.createDir sub
        let file := sub / src.fileName.get!
        discard <| IO.Process.run {cmd := "cp", args := #["--reflink=never","--",src.toString,file.toString]}
        unless (← IO.FS.readBinFile src) == (← IO.FS.readBinFile file) do
          throw (IO.userError s!"copy differs from {src}")
        paths := paths.push file
    let samples ← measure paths #[count]
    for h : i in [:orig.size] do
      let fresh := (Array.range 3).map fun j => samples[i + (j+1)*orig.size]!
      let medians := fresh.map medianMs
      IO.println (Json.mkObj [("program",toJson orig[i].toString),("n",toJson count),
        ("originalMs",toJson (medianMs samples[i]!)),("copiesMs",toJson medians),
        ("medianCopyMs",toJson (medians.qsort (· < ·))[1]!),("samplesUs",toJson fresh)]).compress
