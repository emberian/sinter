-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationOwnership

set_option autoImplicit false
namespace Sinter.Perceus.ObservationOwnership.Test

private def sample (write : UInt64) : Region :=
  ⟨0,1,2,3,0,write,some 0,.scannedPtr 0,.scannedPtr 0,
    .letVal 4 (.arrayLen 2) (.ret (.var 3))⟩

private def lower (e : AnfExp) := (perceusElabExp 16 [] [0,1] 8 e).1


private def extraRC : AnfExp → Nat
  | .letVal _ _ k _ => extraRC k
  | .dup x k | .drop x k => (if x == 2 then 1 else 0) + extraRC k
  | _ => 0

theorem gain :
    extraRC (lower (sample 1).source) = 2 ∧
    extraRC (lower (sample 1).schedule) = 0 ∧
    extraRC (lower (sample 0).schedule) = 2 := ⟨rfl,rfl,rfl⟩

private def dead := {sample 1 with body := .letVal 4 (.arrayLen 2) (.ret (.var 4))}
private def call := {sample 1 with body := .letVal 5 (.directCall 9 []) (sample 1).body}
private def shadow := {sample 1 with child := 0}

theorem refuse :
    (sample 0).check = .overlap ∧ dead.check = .lifetime ∧ call.check = .lifetime ∧
    shadow.check = .alias := ⟨rfl,rfl,rfl,rfl⟩

private def execute (rc : Nat) (e : AnfExp) : Option (RcVal × List HeapCell) := do
  let h : RcHeap := { cells := #[.live rc (.array [.ptr 1,.scalar 7]),.live 1 (.array [])] }
  let env : RcEnv := { owned := [(0,.ptr 0),(1,.scalar 9)] }
  let (v,out) ← (evalRcExp 24 [] h env [] e).toOption
  return (v,out.cells.toList)

private def child (n : Nat) := HeapCell.live n (.array [])
private def old := HeapCell.live 1 (.array [.ptr 1,.scalar 7])
private def new := HeapCell.live 1 (.array [.ptr 1,.scalar 9])

theorem checked_lowering :
    execute 1 (lower (sample 1).source) = some (.ptr 0,[new,child 1]) ∧
    execute 1 (lower (sample 1).schedule) = some (.ptr 0,[new,child 1]) ∧
    execute 2 (lower (sample 1).source) = some (.ptr 2,[old,child 2,new]) ∧
    execute 2 (lower (sample 1).schedule) = some (.ptr 2,[old,child 2,new]) :=
  ⟨rfl,rfl,rfl,rfl⟩

-- Bypassing the retain would release the child before its last use.
theorem stale :
    execute 1 (sample 0).source = none ∧
    execute 1 (lower (sample 0).target) = none ∧
    execute 1 (lower (sample 0).schedule) =
      some (.ptr 0,[.live 1 (.array [.scalar 9,.scalar 7]),.free]) := ⟨rfl,rfl,rfl⟩

private def parent (rc : UInt32) : Parent :=
  ⟨65536,128,128,packObjHdr rc arrayObjTag 0,2⟩

theorem storage_controls :
    ((sample 1).store? (parent 1) 65536 7).map (·.offset) = some 160 ∧
    (sample 1).store? (parent 2) 65536 7 = none ∧
    (sample 1).store? (parent 0) 65536 7 = none ∧
    (sample 1).store? {parent 1 with limit := 4096} 4096 7 = none ∧
    (sample 1).store? {parent 1 with actual := 512} 65536 7 = none ∧
    (sample 2).store? (parent 1) 65536 7 = none := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

private def proposal (mode : BorrowMode) (write : UInt64) (fb : Option UInt64) : Option (Loan × AnfExp) :=
  let e := ({sample write with fallback := fb} : Region).source
  let m : AnfModule := {funcs := [{name := "loan", params := [(0,mode),(1,.owned)],body := e}]}
  propose? m (ObservationGraph.build m) 1 e

private def checkLoan (mode : BorrowMode) (write : UInt64) (fb : Option UInt64) :=
  (proposal mode write fb).map Prod.fst

#guard checkLoan .owned 1 (some 0) == some ⟨1,2,3,0,1,2,3⟩
#guard checkLoan .borrowed 1 (some 0) == none
#guard checkLoan .owned 0 (some 0) == none
#guard checkLoan .owned 1 none == none

#guard (proposal .owned 1 (some 0)).any fun (_,e) =>
  extraRC (lower e) == 0 && [1,2].all fun n =>
    execute n (lower e) == execute n (lower (sample 1).source)

-- A failed set leaves a shared parent at the original address.
theorem out_of_bounds :
    let untouched := HeapCell.live 2 (.array [.ptr 1,.scalar 7])
    execute 2 (lower (sample 2).source) = some (.ptr 0,[untouched,child 1]) ∧
    execute 2 (lower (sample 2).schedule) = some (.ptr 0,[untouched,child 1]) := ⟨rfl,rfl⟩

open Sinter.Core.Observation.World Sinter.Splice

private def arena : ArenaLayout := ⟨0,168,#[⟨0,"payload",152,16,8⟩]⟩
private def ref : SliceRef := ⟨0,0,16⟩
private def w : Window :=
  ⟨arena,[(ref,.nonZeroBytes 1)],ref,.nonZeroBytes 1,152,rfl,by simp⟩

-- Prefix of the arena through the second payload word. The physical
-- plan is computed with the full normal heap limit above.
private def bytes : ByteArray := ⟨Array.replicate 168 1⟩
set_option maxRecDepth 4096 in
private def x : w.Input := by
  refine ⟨bytes,?_⟩
  intro r inv mem
  change (r,inv) ∈ [(ref,SliceInvariant.nonZeroBytes 1)] at mem
  simp only [List.mem_singleton,Prod.mk.injEq] at mem
  obtain ⟨rfl,rfl⟩ := mem
  exact ⟨152,rfl,by decide,by change 152 + 1 ≤ 168; decide,0,by decide,
    by change (1 : UInt8) ≠ 0; decide⟩

private def stores (j : UInt64) : List Store :=
  ((sample j).store? (parent 1) 65536 9).toList

set_option maxRecDepth 4096 in
theorem prior_and_current :
    let i : w.Index := ⟨0,by decide⟩
    let now := Core.Observation.World.run (stores 0) bytes
    w.protect (stores 1) x = none ∧
    (w.protect (stores 0) x).isSome = true ∧
    post arena (stores 0) w.facts = [] ∧
    w.refresh (stores 0) x i = w.facts ∧
    w.resume (w.protect (stores 0) x) now (.prior i) = 1 ∧
    w.resume (w.protect (stores 0) x) now (.current i) = 9 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Sinter.Perceus.ObservationOwnership.Test
