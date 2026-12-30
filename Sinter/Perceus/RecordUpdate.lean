/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.RcSound
import Trjitt.AxiomGate

/-!
Turn a sequence of projections into a single boxed match. The frontend
supplies the complete physical layout, including unprojected fields.
Inferring width from a later allocation could leak references or read past
the end of a constructor.
-/
namespace Sinter.Perceus.RecordUpdate

/-- Limit speculation to a straight line containing a COW operation on
    this projection. Never move an update, a call or a conditional. -/
private def follows (aliases : List AnfVar) : AnfExp → Bool
  | .letVal v rhs b =>
    let rest := aliases.erase v
    match rhs with
    | .arraySetCow a .. | .arrayPushCow a .. | .arraySwapCow a .. =>
      aliases.contains a || follows rest b
    | .runtimeCall (.bytes op) (.var a :: _) =>
      (op.consumes && aliases.contains a) || follows rest b
    | .atom (.var x) => follows (if aliases.contains x then v :: rest else rest) b
    | _ => follows rest b
  | _ => false

def mutates (dst : AnfVar) (e : AnfExp) : Bool := follows [dst] e

/-- CPS builds the inner update first. If it already opened this same
    record, move its match to the first update, keeping its globally fresh
    binders and physical layout. Only a single exhaustive arm qualifies. -/
def existing (obj : AnfVar) (tag : UInt16) (width : Nat) : AnfExp → Option (List AnfVar)
  | .letVal v _ b => if v == obj then none else existing obj tag width b
  | .cases p [.mk t false fs _] none =>
    if p == obj && t == tag && fs.length == width then some fs else none
  | _ => none

/-- All aliases of a slot use one fresh binding. Perceus must retain it
    when a snapshot survives an update. Stop at control flow and shadowing. -/
def redirect (obj : AnfVar) (tag : UInt16) (fields : List AnfVar) : AnfExp → AnfExp
  | .letVal v rhs b =>
    let r := match rhs with
      | .projField p i =>
        if p == obj then (fields[i]?.map fun f => AnfRhs.atom (.var f)).getD rhs else rhs
      | _ => rhs
    .letVal v r (if v == obj then b else redirect obj tag fields b)
  | e@(.cases p [.mk t false fs b] none) =>
    if p == obj && t == tag && fs == fields then b else e
  | b => b

/-- A whole-record use or a projection outside the straight line vetoes
    opening here. Perceus independently checks ownership and enclosing join
    captures before resetting a boxed scrutinee. -/
def openRecord (obj : AnfVar) (tag : UInt16) (fields : List AnfVar) (e : AnfExp) : AnfExp :=
  let b := redirect obj tag fields e
  if expMentionsVar obj b then e else .cases obj [.mk tag false fields b] none

/-- The guard applies to the entire remaining expression, including
    calls, case alternatives, jumps and captures. -/
theorem live_record_unchanged (x : AnfVar) (tag : UInt16) (fs : List AnfVar) (e : AnfExp)
    (h : expMentionsVar x (redirect x tag fs e) = true) : openRecord x tag fs e = e :=
  ite_eq_left h

#trjitt_verify_axioms live_record_unchanged

/-- Exact buffer count at the reset boundary, for any live siblings,
    array length and multiplicity. A unique parent transfers its edges.
    A shared parent keeps them, so every occurrence adds a reference.
    In particular even one saved field prevents an in-place update. -/
theorem reset_array_count {h : RcHeap} {p a r n : Nat} {tag : UInt16}
    {fs xs : List RcVal} (parent : h.getCell p = .live (r+1) (.ctor tag fs))
    (buffer : h.getCell a = .live n (.array xs))
    (live : ∀ q, .ptr q ∈ fs → ∃ c pl, c ≥ 1 ∧ h.getCell q = .live c pl) :
    ∃ t h', h.resetCtor (.ptr p) fs.length = .ok (t,fs,h') ∧
      h'.getCell a = .live (if r = 0 then n else n + listPtrRefs a fs) (.array xs) := by
  have ne : p ≠ a := by
    intro eq
    subst a
    rw [parent] at buffer
    simp at buffer
  cases r with
  | zero =>
    refine ⟨.hole p fs.length, h.setCell p (.reuseHole fs.length), ?_, ?_⟩
    · simp [RcHeap.resetCtor, parent]
    · exact (getCell_setCell_ne h ne _).trans buffer
  | succ r =>
    let g := h.setCell p (.live (r+1) (.ctor tag fs))
    have good : ∀ q, .ptr q ∈ fs → ∃ c pl, c ≥ 1 ∧ g.getCell q = .live c pl := by
      intro q hq
      by_cases e : p = q
      · subst q
        exact ⟨_,_,Nat.succ_pos r,getCell_setCell_self h (live_implies_lt_size h parent) _⟩
      · unfold g
        rw [getCell_setCell_ne h e]
        exact live q hq
    obtain ⟨h',dup,_,_,_,counts⟩ := dupVals_sound fs good
    refine ⟨.none, h', ?_, ?_⟩
    · unfold g at dup
      simp [RcHeap.resetCtor, parent, dup]
    · have before : g.getCell a = .live n (.array xs) := (getCell_setCell_ne h ne _).trans buffer
      specialize counts a
      rw [before] at counts
      exact counts

#trjitt_verify_axioms reset_array_count

private def update (n : UInt64) : AnfExp :=
  .letVal 1 (.projField 0 0) <|
  .letVal 2 (.arraySetCow 1 (.scalar 0) (.scalar n)) <|
  .letVal 3 (.projField 0 1) <|
  .letVal 4 (.ctorBox 0 [.var 2,.var 3]) (.ret (.var 4))

private def compiled (n : UInt64) : AnfExp :=
  (perceusElabExp 32 [] [0] 7 (openRecord 0 0 [5,6] (update n))).1

set_option maxRecDepth 16384 in
/-- The original and RC-elaborated update agree on arbitrary pure
    arrays, including the out-of-bounds case, and arbitrary siblings. -/
theorem update_pure (xs : List PureVal) (sibling : PureVal) (n : UInt64) :
    let env := [(0, PureVal.ctor 0 [.array xs, sibling])]
    evalPureExp 32 [] env [] (compiled n) = evalPureExp 32 [] env [] (update n) := by
  cases xs <;> rfl

private def run (parentRC arrayRC : Nat) (old new : UInt64) :=
  evalRcExp 32 [] { cells := #[.live arrayRC (.array [.scalar old]),
    .live parentRC (.ctor 0 [.ptr 0, .scalar 9])] }
    { owned := [(0,.ptr 1)] } [] (compiled new)

set_option maxRecDepth 16384 in
/-- Same two addresses, both counts one, no allocation. -/
theorem unique_update (a b : UInt64) :
    run 1 1 a b = .ok (.ptr 1, { cells := #[.live 1 (.array [.scalar b]),
      .live 1 (.ctor 0 [.ptr 0,.scalar 9])], reuseHits := 2 }) := by
  rfl

set_option maxRecDepth 16384 in
/-- #tooth. An external owner of the old record forces both copies.
    An external owner of just the array forces only the buffer copy.
    Compare the entire resulting heap, including the old payload and RCs. -/
theorem tooth_persistent_snapshot (a b : UInt64) :
    run 2 1 a b = .ok (.ptr 3, { cells := #[.live 1 (.array [.scalar a]),
      .live 1 (.ctor 0 [.ptr 0,.scalar 9]), .live 1 (.array [.scalar b]),
      .live 1 (.ctor 0 [.ptr 2,.scalar 9])], freshAllocs := 2 }) ∧
    run 1 2 a b = .ok (.ptr 1, { cells := #[.live 1 (.array [.scalar a]),
      .live 1 (.ctor 0 [.ptr 2,.scalar 9]), .live 1 (.array [.scalar b])], freshAllocs := 1, reuseHits := 1 }) := by
  exact ⟨rfl,rfl⟩

#trjitt_verify_axioms update_pure
#trjitt_verify_axioms unique_update
#trjitt_verify_axioms tooth_persistent_snapshot

end Sinter.Perceus.RecordUpdate
