-- SPDX-License-Identifier: AGPL-3.0-only
set_option autoImplicit false
namespace StateBindTest

structure Store where
  key : Nat
  pos : Nat

structure Action (α : Type) where
  run : Store → α × Store

instance : Monad Action where
  pure a := ⟨fun s => (a,s)⟩
  bind a k := ⟨fun s => match a.run s with
    | (x,⟨key,pos⟩) => (k x).run ⟨key,pos⟩⟩

-- The rewritten step can reuse both projections of the same result.
theorem runBind {α β : Type} (a : Action α) (k : α → Action β) (s : Store) :
    (a >>= k).run s = (k (a.run s).1).run (a.run s).2 := by
  simp only [bind]

def read (i : Nat) : Action Nat :=
  ⟨fun s => (i+s.key,⟨s.key+s.pos,s.pos+1⟩)⟩

def chain (n : Nat) : Action Nat := do
  let a ← read n
  let b ← read (a+n)
  let c ← read (a+b)
  pure (a+b+c)

def score (a : Action Nat) (n : Nat) :=
  let p := a.run ⟨n+3,5⟩
  p.1 + 7*p.2.key + 19*p.2.pos

def check (n : Nat) := score (chain n) n

-- Nearly the same syntax, but the operation changes the next state.
-- Merely checking the layout and the name of the class is insufficient.
structure Shift (α : Type) where
  run : Store → α × Store

instance : Monad Shift where
  pure a := ⟨fun s => (a,s)⟩
  bind a k := ⟨fun s => match a.run s with
    | (x,⟨key,pos⟩) => (k x).run ⟨key,pos+1⟩⟩

def changed (n : Nat) : Shift Nat := do
  let a ← pure n
  let b ← pure (a+1)
  pure (a+b)
def reject (n : Nat) := ((changed n).run ⟨n,0⟩).2.pos
example (n : Nat) : reject n = 2 := rfl
end StateBindTest

namespace StateBindTest
def fetch (x : UInt16) : Action UInt16 :=
  ⟨fun s => (x + s.key.toUInt16, ⟨s.key+4,s.pos+1⟩)⟩
def narrow (x : UInt16) : Action UInt16 := do
  let y ← fetch x
  let z ← fetch (x+y)
  pure (x+z)
def wrapped (n : Nat) := ((narrow n.toUInt16).run ⟨n+1,2⟩).1.toNat
def wide (x : UInt64) : Action UInt64 := do
  let y ← pure x
  pure (x+y)
end StateBindTest
