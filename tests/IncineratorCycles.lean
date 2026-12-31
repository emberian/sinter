-- SPDX-License-Identifier: AGPL-3.0-only
/- Compile the same main with the standalone runtime and with leanc -O3.
   The optional argument changes only the number of discarded cycles.
   The first closure stays reachable across every intervening collection. -/

abbrev Callback := Nat → BaseIO Nat

@[noinline] def makeCycle (k : Nat) : BaseIO (IO.Ref Callback) := do
  let cell ← IO.mkRef (fun _ : Nat => pure 0 : Callback)
  let f : Callback := fun depth => do
    if depth == 0 then return k
    (← cell.get) (depth - 1)
  if k % 2 == 0 then
    cell.set f
  else
    let old ← cell.swap f
    discard <| old 0
  return cell

@[noinline] def checkCycle (cell : IO.Ref Callback) : BaseIO Nat := do
  (← cell.get) 1

def main (args : List String) : IO UInt32 := do
  let n := (args.headD "100000").toNat?.getD 100000
  let live ← makeCycle 37
  let mut sum := 0
  for i in [:n] do
    sum := sum + (← checkCycle (← makeCycle i))
  let saved ← checkCycle live
  IO.println (sum + saved)
  return if sum == n * (n - 1) / 2 && saved == 37 then 0 else 1

abbrev STItem (s : Type) := Nat × (Unit → ST s Nat)

/-- A three-object cycle. The callback captures the cell through the
    pair stored in that very cell. -/
@[noinline] def makeSTCycle (s : Type) (k : Nat) : ST s (ST.Ref s (STItem s)) := do
  let cell ← ST.mkRef (σ := s) ((0, fun _ => pure 0) : STItem s)
  cell.set (k, fun _ => do return (← cell.get).1)
  return cell

/-- Check the payload through the cell and leave the cycle intact.
    A native caller can inspect the heap before and after a drain. -/
def stCycles (n : Nat) : Nat := runST fun s => do
  let mut sum := 0
  for i in [:n] do
    let r ← makeSTCycle s i
    sum := sum + (← r.get).1
  return sum
