-- SPDX-License-Identifier: AGPL-3.0-only

abbrev Counter := StateM Nat
abbrev Checked := StateT Nat Option

def counts (n : Nat) : Counter Nat := do
  let mut sum := 1
  let mut count := 0
  for i in [:n] do
    modify (· + i + 2)
    if i == 17 then break
    if i % 3 == 0 then continue
    sum := sum + (← get)
    count := count + 1
  for x in #[3, 5, 7] do modify (· + x)
  for x in [2, 4] do sum := sum + x
  return sum * 100 + count

def chars (n : Nat) : Checked Nat := do
  let mut sum := n
  for ch in "é🌿a" do
    modify (· + ch.toNat)
    if n == 3 && ch == '🌿' then failure
    sum := sum + (← get)
    if n == 2 then break
  let mut i := 0
  while i < n do
    i := i + 1
    modify (· + i)
    if i == 11 then break
  return sum + i

def high (n : Nat) : StateM UInt64 Nat := do
  for i in [:n] do modify (· + i.toUInt64)
  return n + 1

def stateLoops (n : Nat) : Nat := Id.run do
  let (a, s) := (counts n).run 9
  let (b, t) := ((chars n).run 7).getD (999, 123)
  let (c, w) := (high n).run 0x8000000000000001
  return a + s * 3 + b + t * 17 + c + (w ^^^ 0x8000000000000000).toNat

-- A nonstandard instance visits one item regardless of the input.
private abbrev oneItem : ForIn Counter (Array Nat) Nat where
  forIn _ b f := do
    match ← f 41 b with
    | .done x | .yield x => return x

def customFor (n : Nat) : Nat :=
  let act : Counter Nat := do
    let _ ← @ForIn.forIn Counter (Array Nat) Nat oneItem Unit #[1, 2, 3] () fun i _ => do
      modify (· + i)
      return .yield ()
    get
  (act.run n).1

def mapped (n : Nat) : Nat := Id.run do
  let mut sum := 0
  for x in (Array.replicate n 7).map (fun k => k + n) do
    sum := sum + x
  return sum

-- Unlike the early-exit cases, both loops must run the full input.
def repeated (n : Nat) : Nat :=
  let act : Checked Nat := do
    for i in [:n] do modify (· + i)
    let mut i := 0
    while i < n do
      modify (· + 2)
      i := i + 1
    return i
  match act.run 4 with
  | some (i, s) => i + s
  | none => 0

def main : IO Unit := do
  for n in [0, 1, 2, 3, 10, 17, 18, 129, 512] do
    IO.println s!"{n} {stateLoops n} {customFor n} {mapped n} {repeated n}"
