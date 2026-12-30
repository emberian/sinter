-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Anf

namespace Sinter.Perceus
set_option autoImplicit false

private theorem dup_preserves_other (h h' : RcHeap) (a : HeapAddr) (xs : List RcVal)
    (fresh : RcVal.ptr a ∉ xs) (dup : h.dupVals xs = .ok h') :
    h'.cells.size = h.cells.size ∧ h'.getCell a = h.getCell a := by
  induction xs generalizing h with
  | nil =>
    simp [RcHeap.dupVals] at dup
    subst h'
    exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [List.mem_cons, not_or] at fresh
    cases x with
    | scalar => exact ih h fresh.2 dup
    | ptr b =>
      have ne : a ≠ b := fun e => fresh.1 (congrArg RcVal.ptr e)
      cases live : h.getCell b with
      | free | reuseHole => simp [RcHeap.dupVals,RcHeap.dupVal,live] at dup <;> contradiction
      | live rc obj =>
        by_cases zero : rc = 0
        · simp [RcHeap.dupVals,RcHeap.dupVal,live,zero] at dup <;> contradiction
        simp [RcHeap.dupVals,RcHeap.dupVal,live,zero] at dup
        obtain ⟨sz,keep⟩ := ih _ fresh.2 dup
        rw [sz,keep]
        unfold RcHeap.setCell
        split
        · rename_i hb
          by_cases ha : a < h.cells.size <;> simp [RcHeap.getCell, Array.set!, Array.setIfInBounds, ha, hb, Ne.symm ne]
        · exact ⟨rfl,rfl⟩

/-- The shared branch of the RC evaluator decrements the old header,
    duplicates the retained slots and allocates a fresh cell. This covers
    both push (all slots retained) and set (all but the replaced slot).
    Acyclicity is needed only for the slots being duplicated. -/
theorem cow_shared_alias_preserved (h copied : RcHeap) (a rc : Nat)
    (old retained updated : List RcVal)
    (live : h.getCell a = .live (rc+2) (.array old))
    (acyclic : RcVal.ptr a ∉ retained)
    (dup : (h.setCell a (.live (rc+1) (.array old))).dupVals retained = .ok copied) :
    let (p,out) := copied.allocFresh (.array updated)
    p ≠ a ∧ out.getCell a = .live (rc+1) (.array old) ∧
      out.getCell p = .live 1 (.array updated) := by
  have bound : a < h.cells.size := by
    by_cases hn : a < h.cells.size
    · exact hn
    simp [RcHeap.getCell, hn] at live
  obtain ⟨size,keep⟩ := dup_preserves_other _ _ _ _ acyclic dup
  simp [RcHeap.setCell, bound, RcHeap.getCell, Array.set!, Array.setIfInBounds] at size keep
  have lt : a < copied.cells.size := size.symm ▸ bound
  refine ⟨Nat.ne_of_gt lt, ?_, ?_⟩
  · simpa [RcHeap.allocFresh, RcHeap.getCell, lt, Array.getElem_push, Nat.lt_succ_of_lt lt] using keep
  · simp [RcHeap.getCell]

#trjitt_verify_axioms cow_shared_alias_preserved

private def probe (rc : Nat) (rhs : AnfRhs) : Option (RcVal × List HeapCell) :=
  let h : RcHeap := { cells := #[.live rc (.array [.scalar 4,.scalar 8])] }
  let env : RcEnv := { owned := [(0,.ptr 0)] }
  match evalRcRhs 8 [] h env rhs with
  | .ok (v,out,_) => some (v,out.cells.toList)
  | _ => none

private def testSet := AnfRhs.arraySetCow 0 (.scalar 1) (.scalar 12)
private def testPush := AnfRhs.arrayPushCow 0 (.scalar 12)
private def testSwap := AnfRhs.arraySwapCow 0 (.scalar 1) (.scalar 0)
private def cell (xs : List UInt64) := HeapCell.live 1 (.array (xs.map RcVal.scalar))

theorem cow_unique_and_shared :
    probe 1 testSet = some (.ptr 0,[cell [4,12]]) ∧
    probe 2 testSet = some (.ptr 1,[cell [4,8],cell [4,12]]) ∧
    probe 1 testPush = some (.ptr 0,[cell [4,8,12]]) ∧
    probe 2 testPush = some (.ptr 1,[cell [4,8],cell [4,8,12]]) ∧
    probe 2 testSwap = some (.ptr 1,[cell [4,8],cell [8,4]]) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- #tooth. Reject destructive set, unchanged push and destructive swap. -/
theorem tooth_cow_alias_mutations :
    probe 2 testSet ≠ some (.ptr 0,[cell [4,12]]) ∧
    probe 1 testPush ≠ some (.ptr 0,[cell [4,8]]) ∧
    probe 2 testSwap ≠ some (.ptr 0,[cell [8,4]]) := by decide +kernel

#trjitt_verify_axioms cow_unique_and_shared
#trjitt_verify_axioms tooth_cow_alias_mutations

/-- Specialize the shared-copy argument to an actual consuming push
    in the evaluator, with an arbitrary element, including a pointer. -/
theorem eval_shared_push (h copied : RcHeap) (a r : Nat) (old : List RcVal) (v : RcVal)
    (live : h.getCell a = .live (r+2) (.array old))
    (acyclic : RcVal.ptr a ∉ old)
    (dup : (h.setCell a (.live (r+1) (.array old))).dupVals old = .ok copied) :
    let env : RcEnv := {owned := [(0,.ptr a),(1,v)]}
    let (p,out) := copied.allocFresh (.array (old ++ [v]))
    evalRcRhs 1 [] h env (.arrayPushCow 0 (.var 1)) = .ok (.ptr p,out,{}) ∧
    p ≠ a ∧ out.getCell a = .live (r+1) (.array old) ∧
      out.getCell p = .live 1 (.array (old ++ [v])) := by
  refine ⟨?_,cow_shared_alias_preserved h copied a r old old _ live acyclic dup⟩
  simp [evalRcRhs, Bind.bind, Except.bind, RcHeap.allocFresh, RcEnv.consumeOwned, RcEnv.consumeAtom, RcEnv.removeFirst, live, dup]

theorem eval_shared_set (h copied : RcHeap) (a r : Nat) (old : List RcVal)
    (i : UInt64) (v : RcVal) (valid : i.toNat < old.length)
    (live : h.getCell a = .live (r+2) (.array old))
    (acyclic : RcVal.ptr a ∉ old)
    (dup : (h.setCell a (.live (r+1) (.array old))).dupVals
      ((List.range old.length).filterMap fun j => if j == i.toNat then none else old[j]?) = .ok copied) :
    let env : RcEnv := {owned := [(0,.ptr a),(1,v)]}
    let (p,out) := copied.allocFresh (.array (old.set i.toNat v))
    evalRcRhs 1 [] h env (.arraySetCow 0 (.scalar i) (.var 1)) = .ok (.ptr p,out,{}) ∧
    p ≠ a ∧ out.getCell a = .live (r+1) (.array old) ∧
      out.getCell p = .live 1 (.array (old.set i.toNat v)) := by
  refine ⟨?_,cow_shared_alias_preserved h copied a r old _ _ live ?_ dup⟩
  · simp only [beq_iff_eq] at dup
    simp [evalRcRhs, Bind.bind, Except.bind, RcHeap.allocFresh, RcEnv.consumeOwned, RcEnv.consumeAtom, RcEnv.removeFirst,
      RcEnv.peekAtom, live, valid, dup]
  · intro hmem
    obtain ⟨j,_,hj⟩ := List.mem_filterMap.mp hmem
    split at hj
    · contradiction
    · exact acyclic (List.mem_of_getElem? hj)

#trjitt_verify_axioms eval_shared_push
#trjitt_verify_axioms eval_shared_set

private def box := ObjPayload.ctor 0 [.scalar 7]
private def repeatAndDrop (n : UInt64) : Option (HeapCell × HeapCell × HeapCell) := do
  let h : RcHeap := {cells := #[.live 1 box]}
  let env : RcEnv := {owned := [(0,.ptr 0)]}
  let (arr,rep,_) ← (evalRcRhs 8 [] h env (.arrayReplicate (.scalar n) (.var 0))).toOption
  let after ← (rep.dropVal 8 arr).toOption
  return (rep.getCell 0,after.getCell 0,after.getCell 1)

theorem array_replicate_drop_witness :
    repeatAndDrop 3 = some (.live 3 box,.free,.free) ∧
    repeatAndDrop 0 = some (.free,.free,.free) ∧
    probe 1 (.arrayGet 0 (.scalar 1)) = some (.scalar 8,[cell [4,8]]) := by decide +kernel

/-- #tooth. Reject a missing retain, loss of the empty case's owned value,
    and reading the capacity instead of checking the size. -/
theorem tooth_array_replicate_and_bounds :
    repeatAndDrop 3 ≠ some (.live 1 box,.free,.free) ∧
    repeatAndDrop 0 ≠ some (.live 1 box,.live 1 box,.free) ∧
    probe 1 (.arrayGet 0 (.scalar 2)) = none := by decide +kernel

#trjitt_verify_axioms array_replicate_drop_witness
#trjitt_verify_axioms tooth_array_replicate_and_bounds

namespace JoinCow

/-- The array is a capture, not a parameter. It must reach the jump,
    and it can be consumed once the continuation starts. -/
private def joinUpdate (rhs : AnfRhs) : AnfExp :=
  .jp 7 [] (.letVal 2 rhs (.ret (.var 2))) (.jmp 7 [])

private def compiled (e : AnfExp) : AnfExp :=
  (perceusElabExp 32 [] [0] 8 e true).1

private def run (rc : Nat) (xs : List RcVal) (e : AnfExp) :=
  evalRcExp 32 [] {cells := #[.live rc (.array xs)]} {owned := [(0,.ptr 0)]} [] (compiled e)

set_option maxRecDepth 8192 in
/-- All element lists, including pointer slots. On a unique input the
    compiled join changes neither the address nor any existing slot. -/
theorem push_unique (xs : List RcVal) (x : UInt64) :
    run 1 xs (joinUpdate (.arrayPushCow 0 (.scalar x))) =
      .ok (.ptr 0, {cells := #[.live 1 (.array (xs ++ [.scalar x]))], reuseHits := 1}) := by
  rfl

set_option maxRecDepth 8192 in
/-- A real second owner still forces a fresh cell with the old value
    preserved, for both the push and the swap used by the heap loops. -/
theorem preserve_snapshot (a b x : UInt64) :
    let xs := [RcVal.scalar a, .scalar b]
    run 2 xs (joinUpdate (.arrayPushCow 0 (.scalar x))) =
      .ok (.ptr 1, {cells := #[.live 1 (.array xs), .live 1 (.array (xs ++ [.scalar x]))],
                    freshAllocs := 1}) ∧
    run 2 xs (joinUpdate testSwap) =
      .ok (.ptr 1, {cells := #[.live 1 (.array xs), .live 1 (.array [.scalar b,.scalar a])],
                    freshAllocs := 1}) := by
  exact ⟨rfl, rfl⟩

/-- #tooth. The update's result is discarded. A jump via an inner join
    must still see the original capture. Removing the back-edge retain
    would either mutate the return value or lose the owner. -/
private def loop (jump : AnfExp) : AnfExp :=
  .jp 7 [1] (.ifScalar (.var 1)
    (.letVal 2 testPush jump) (.ret (.var 0))) (.jmp 7 [.scalar 1])

private def original (jump : AnfExp) : Bool :=
  match run 1 [.scalar 4] (loop jump) with
  | .ok (.ptr 0,h) => h.cells.toList == [cell [4],.free]
  | _ => false

set_option maxRecDepth 8192 in
theorem tooth_reenter :
    let j := AnfExp.jmp 7 [.scalar 0]
    original j = true ∧ original (.jp 8 [] j (.jmp 8 [])) = true := by
  decide +kernel

#trjitt_verify_axioms push_unique
#trjitt_verify_axioms preserve_snapshot
#trjitt_verify_axioms tooth_reenter

end JoinCow
end Sinter.Perceus
