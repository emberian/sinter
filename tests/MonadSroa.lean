-- SPDX-License-Identifier: AGPL-3.0-only
/- A handler in StateT sees its entry state. A handler in StateRefT
   sees the write that happened before throw. Repeat across calls. -/
structure Context where
  delta : Nat
  seed : Nat

abbrev Mutable := ReaderT Context (StateRefT Nat (EIO IO.Error))
abbrev Rollback := ReaderT Context (StateT Nat (Except Nat))

def mutableStep : Mutable Nat := do
  try
    set ((← get) + (← read).delta)
    throw (IO.userError "step")
  catch _ =>
    get

def pureStep : Rollback Nat := do
  try
    set ((← get) + (← read).delta)
    throw 1
  catch _ =>
    get

def mutableLoop (n : Nat) : Mutable Nat := do
  match n with
  | 0 => get
  | n+1 =>
    let _ ← mutableStep
    mutableLoop n

def pureLoop (n : Nat) : Rollback Nat := do
  match n with
  | 0 => get
  | n+1 =>
    let _ ← pureStep
    pureLoop n

def rollback (n : Nat) : Nat :=
  match ((pureLoop n).run ⟨3,7⟩).run 7 with
  | .ok (a,s) => 100*a+s
  | .error _ => 0

def survives (n : Nat) : IO Nat := do
  let (a,s) ← ((mutableLoop n).run ⟨3,7⟩).run 7
  return 100*a+s

def localLoop (n : Nat) : Nat := runST fun σ => do
  let cell ← ST.mkRef (σ := σ) (7,0)
  for _ in [:n] do
    let _ ← cell.modifyGet fun (x,y) => (x,(x+3,y+1))
  let (x,y) ← cell.get
  return 100*x+y

def escaped (n : Nat) : IO Nat := do
  let cell ← IO.mkRef n
  let alias := cell
  alias.set (n+1)
  let other ← IO.mkRef n
  if ← cell.ptrEq other then return 0
  if ← cell.ptrEq alias then return ← alias.get
  return 0

def main (args : List String) : IO Unit := do
  let n := (args.head?.getD "0").toNat!
  IO.println (rollback n)
  IO.println (← survives n)
  IO.println (localLoop n)
  IO.println (← escaped n)
