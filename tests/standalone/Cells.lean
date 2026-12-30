-- SPDX-License-Identifier: AGPL-3.0-only
structure State where
  cell : IO.Ref String

def initState (s : String) : IO State := do
  return ⟨← IO.mkRef s⟩

def update (state : State) (suffix : String) : IO String := do
  state.cell.modifyGet fun s => (s, s ++ suffix)

def localCount (args : List String) : Nat := runST fun σ => do
  let r ← ST.mkRef (σ := σ) 0
  for _ in args do
    r.modify (· + 1)
  return ← r.get

def main (args : List String) : IO Unit := do
  let start ← IO.monoNanosNow
  let st ← initState "λ"
  let alias := st.cell
  let first ← alias.get
  for arg in args do
    IO.println (← update st arg)
  let old ← alias.swap "done"
  st.cell.set old
  let other ← IO.mkRef old
  if ← alias.ptrEq other then throw (IO.userError "distinct")
  if ← alias.ptrEq st.cell then IO.println (← alias.get)
  let out ← IO.getStdout
  out.putStrLn first
  IO.println (localCount args)
  let stop ← IO.monoNanosNow
  if stop < start then IO.eprint "clock"
