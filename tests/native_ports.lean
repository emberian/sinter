/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.NativePortsTest
import Sinter.Core.ScopedAeGraphTest

def main (args : List String) : IO Unit := do
  match args with
  | ["verify",dir] => Sinter.Object.NativePortsTest.verify dir
  | ["regions"] => Sinter.Core.ScopedAeGraphTest.benchmark
  | mode :: paths => Sinter.Object.NativePortsTest.benchmark mode paths
  | _ => throw (IO.userError "expected verify DIR, regions, or a cursor benchmark mode and inputs")
