-- SPDX-License-Identifier: AGPL-3.0-only
def applyArgs (r : IO.Ref String) (xs : List String) : IO Unit := do
  for x in xs do
    if x = "stop" then throw (IO.userError "stop")
    r.modify (· ++ x)

def main (args : List String) : IO UInt32 := do
  let r ← IO.mkRef (args.head?.getD "empty")
  try
    applyArgs r args
    IO.println (← r.get)
    return 6
  catch _ =>
    IO.eprintln (← r.get)
    return 9
