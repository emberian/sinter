/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Refine.InternTable

set_option autoImplicit false
namespace Sinter.Perceus

/-- Provenance before optimization. The path runs from the innermost lift
to its declaration. Each index is local to one parent body. Neither global
procedure numbers nor the fresh variable and join cursors enter this key.
The specialization digest is a routing hint. Native reuse additionally
requires the positional ABI and the complete normalized machine input. -/
structure WorkerOrigin where
  decl : Frontend.KName
  path : List (String × Nat) := []
  specialization : UInt64 := 0
  deriving DecidableEq, Repr, Inhabited, Hashable

def WorkerOrigin.child (o : WorkerOrigin) (kind : String) (index : Nat) :=
  {o with path := (kind,index) :: o.path}

def WorkerOrigin.specialize (o : WorkerOrigin) (kind : String) (key : UInt64) :=
  {o.child kind 0 with specialization := mixHash o.specialization key}

/-- A declaration call starts a new tree. A lift reserves just one child
in the enclosing tree, regardless of how many nested workers it produces. -/
structure LiftCursor where
  parent : Option WorkerOrigin := none
  next : Nat := 0

def LiftCursor.reserve (c : LiftCursor) (kind : String) : Option WorkerOrigin × LiftCursor :=
  (c.parent.map (·.child kind c.next), {c with next := c.next + 1})

theorem LiftCursor.siblings (o : WorkerOrigin) (n : Nat) (kind : String) :
    let c : LiftCursor := ⟨some o,n⟩
    (c.reserve kind).1 ≠ ((c.reserve kind).2.reserve kind).1 := by
  simp [reserve, WorkerOrigin.child]

end Sinter.Perceus
