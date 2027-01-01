-- SPDX-License-Identifier: AGPL-3.0-only

/-! The pure interface is also used during compilation, below the
interaction-tree semantics of observation plans. -/
set_option autoImplicit false
namespace Sinter.Core.Observation
variable {X A : Type}

/-- The client sees the early answer and then chooses a question, possibly
    through an effectful interaction. The implementation must fix one
    retained value before that choice. The type of legal questions can
    depend on what the client was told. -/
structure Deferred {V : Type} (early : X → V) (Question : V → Type)
    (want : (x : X) → Question (early x) → A) (Saved : Type) where
  save : X → Saved
  read : (v : V) → Saved → Question v → A
  correct : ∀ x q, read (early x) (save x) q = want x q

namespace Deferred

variable {V Saved : Type} {early : X → V} {Question : V → Type}
  {want : (x : X) → Question (early x) → A}

def pack (d : Deferred early Question want Saved) (x : X) := (early x, d.save x)

/-- Keep the reply function paired with its own early answer. A caller
    deciding what to ask cannot accidentally use another request's state. -/
def issue (d : Deferred early Question want Saved) (x : X) : (v : V) × (Question v → A) :=
  let (v,saved) := d.pack x
  ⟨v, d.read v saved⟩

theorem issue_read (d : Deferred early Question want Saved) (x : X) (q : Question (early x)) :
    (d.issue x).2 q = want x q :=
  d.correct x q

end Deferred
end Sinter.Core.Observation
