/- SPDX-License-Identifier: AGPL-3.0-only -/
-- Isolate saturated calls. Each iteration has one dynamic binary
-- and one dynamic ternary application. Both closures are loop invariant.
def sum2 (a b : Nat) : Nat := a + b
def flip2 (a b : Nat) : Nat := b + a
def sum3 (a b c : Nat) : Nat := a + b + c
def flip3 (a b c : Nat) : Nat := c + b + a

structure Ops where
  f : Nat → Nat → Nat
  g : Nat → Nat → Nat → Nat

def selectOps (n : Nat) : Ops :=
  let f := if n % 2 = 0 then sum2 else flip2
  let g := if n % 3 = 0 then sum3 else flip3
  ⟨f,g⟩

partial def runPap (ops : Ops) (n acc : Nat) : Nat :=
  if n = 0 then acc else runPap ops (n-1) (ops.g (ops.f acc n) 1 2)

-- Expected n*(n+1)/2 + 3*n, with three allocations independent of n.
@[export macro_entry] def bench (n : Nat) : Nat :=
  runPap (selectOps n) n 0
