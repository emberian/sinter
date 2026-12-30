-- SPDX-License-Identifier: AGPL-3.0-only
def takeAndReplace (r : IO.Ref String) : BaseIO String := do
  let old ← ST.Prim.Ref.swap r "third"
  let snapshot ← ST.Prim.Ref.get r
  ST.Prim.Ref.set r old
  pure snapshot

def main : IO UInt32 := do
  let a ← IO.mkRef "one"
  let b ← IO.mkRef "two"
  let cells ← IO.mkRef [a,b,a]
  let held ← cells.get
  cells.set []
  for r in held do
    let old ← r.get
    r.set (old ++ "!")
    IO.println old
  IO.println (← takeAndReplace a)
  IO.println (← a.get)
  IO.println (← b.get)
  let x ← IO.mkRef 0
  for i in [1:10:2] do
    x.modify fun n => n + i
  try
    throw (IO.userError "handled")
  catch _ =>
    IO.eprint "handled"
  return UInt32.ofNat (← x.get)
