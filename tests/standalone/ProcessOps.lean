/- SPDX-License-Identifier: AGPL-3.0-only -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [src,dst] =>
    let pid ← IO.Process.getPID
    IO.println pid.toNat
    try
      IO.FS.rename src dst
      IO.Prim.setAccessRights dst 416
      return 0
    catch _ => return 7
  | _ => return 2

def greet (args : List String) : IO Unit := do
  match args with
  | [name] => IO.println ("hello, " ++ name)
  | _ => IO.println "hello"

def ticks : IO Unit := do
  IO.println (← IO.monoNanosNow)
