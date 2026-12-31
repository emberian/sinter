-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationCheck

set_option autoImplicit false
set_option maxRecDepth 16384
namespace Sinter.Perceus.ObservationCheck.Test
open Uplift Sinter.Core.Omni ObservationRecipe

private def decl (ps : List Nat) (body : AnfExp) : AnfFunDecl :=
  {name := "helper", params := ps.map (·,.owned), body, nextFreshId := 8}

private def fold : Fold := ⟨1,.mul,.add⟩
private def ds := [{ decl [0,1] (client 1 2) with nextFreshId := 3 },decl [0,1] (producer 1 2),
  decl [0] (observer 2 fold),decl [0,1] (.tailCall 0 [.var 0,.var 1])]

-- Independent emitter. Compute seed * left + right. This distinguishes
-- the two recursive answers even when both children have the same shape.
private def proposed (left := 4) (right := 5) (rep := SlotRep.scannedPtr 0) (self := 0) : AnfExp :=
  .ifScalar (.var 0)
    (.letVal 2 (.prim .sub (.var 0) (.scalar 1)) (
     .letVal 3 (.prim .add (.var 1) (.scalar 2)) (
     .letVal 4 (.directCall self [.var 2,.var 1]) (
     .letVal 5 (.directCall self [.var 2,.var 3]) (
     .letVal 6 (.prim .mul (.var 1) (.var left)) (
     .letVal 7 (.prim .add (.var 6) (.var right)) (.ret (.var 7))) rep)))))
    (.ret (.scalar 1))

private def good := proposed 4 5
private def out := commit ds 0 (check? ds 0 1 2 good)
private def input := [PureVal.scalar 2,.scalar 3]

theorem recognized :
    (check? ds 0 1 2 good).isSome = true ∧ out[0]!.body = good ∧
    out[0]!.nextFreshId = 8 ∧ out[1]! = ds[1]! ∧ out[2]! = ds[2]! ∧
    evalPureModule 64 ⟨ds,3⟩ input = some (.scalar 18) ∧
    evalPureModule 64 ⟨out,3⟩ input = some (.scalar 18) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Observe the graph, proposal, validation and actual changed body together.
private def m : AnfModule := ⟨ds,3⟩
#guard ((extract m).toList.filterMap (propose? ds)).length == 1
#guard fits (optimize m).funcs[0]!.body good
#guard evalPureModule 64 (optimize m) input == some (.scalar 18)

private def rejected (table : List AnfFunDecl) (body : AnfExp) : Prop :=
  (check? table 0 1 2 body).isSome = false ∧
  commit table 0 (check? table 0 1 2 body) = table

theorem unbound : rejected ds (proposed 4 99) := ⟨rfl,rfl⟩
theorem wrongWidth : rejected ds (proposed 4 5 (.rawWord 32)) := ⟨rfl,rfl⟩
theorem staleTarget : rejected ds (proposed 4 5 (.scannedPtr 0) 1) := ⟨rfl,rfl⟩
theorem staleProducer : rejected (ds.set 1 (decl [0,1] (producer 1 3))) good := ⟨rfl,rfl⟩
theorem staleObserver : rejected (ds.set 2 (decl [0] (observer 2 ⟨1,.add,.mul⟩))) good :=
  ⟨rfl,rfl⟩

theorem wrongOrder :
    rejected ds (proposed 5 4) ∧
    evalPureModule 64 ⟨ds.set 0 (decl [0,1] (proposed 5 4)),3⟩ input = some (.scalar 22) :=
  ⟨⟨rfl,rfl⟩,rfl⟩

private def writeTwice : AnfExp :=
  .letVal 8 (.runtimeCall (.process .write) [.var 1]) (
  .letVal 9 (.runtimeCall (.process .write) [.var 1]) good)

theorem duplicateVisible : rejected ds writeTwice := ⟨rfl,rfl⟩

private def uniform := ds.set 1 (decl [0,1] (producer 1 0))
private def shared (stride : UInt64) : AnfExp :=
  .ifScalar (.var 0)
    (.letVal 2 (.prim .sub (.var 0) (.scalar 1)) (
     .letVal 3 (.prim .add (.var 1) (.scalar stride)) (
     .letVal 4 (.directCall 0 [.var 2,.var 1]) (
     .letVal 6 (.prim .mul (.var 1) (.var 4)) (
     .letVal 7 (.prim .add (.var 6) (.var 4)) (.ret (.var 7)))))))
    (.ret (.scalar 1))

-- Reuse of a child answer is valid only if the input shift is zero.
theorem unequal : rejected ds (shared 2) := ⟨rfl,rfl⟩

private def sharedOut := commit uniform 0 (check? uniform 0 1 2 (shared 0))
theorem bothAccepted :
    (check? uniform 0 1 2 (shared 0)).isSome = true ∧
    (check? uniform 0 1 2 (worker 0 0 fold false)).isSome = true ∧
    sharedOut[0]!.body = shared 0 ∧
    evalPureModule 64 ⟨uniform,3⟩ input = some (.scalar 16) ∧
    evalPureModule 64 ⟨sharedOut,3⟩ input = some (.scalar 16) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

private def um : AnfModule := ⟨uniform,3⟩
private def choices := (extract um).toList.flatMap (proposals uniform)
#guard choices.length == 2 && choices.all fun r => (validate? uniform r).isSome
#guard choices.all fun r => (validate? ds r).isNone
#guard choices.all fun r => (validate? uniform { r with inputSlots := [1,0] }).isNone
#guard choices.all fun r =>
  let bad := { r.worker with signature := FieldLayout.words [0,1] true }
  (validate? uniform { r with worker := bad }).isNone

-- Check syntax before running the deep case. Falling back to materialization
-- here would require a tree with over a trillion internal nodes.
#guard fits (optimize um).funcs[0]!.body (shared 0) &&
  evalPureModule 512 (optimize um) [.scalar 40,.scalar 1] == some (.scalar 1099511627776)

-- Transfer the computed answer back to the unoptimized caller. Reduction
-- only needs to execute the checked single-call body.
theorem deepOriginal :
    ∃ fuel, evalPureModule fuel um [.scalar 40,.scalar 1] = some (.scalar 1099511627776) :=
  (sound uniform 0 1 2 (shared 0) 3 [.scalar 40,.scalar 1] (.scalar 1099511627776)).mpr
    ⟨512,rfl⟩

theorem invalidSeeds :
    evalPureModule 64 ⟨sharedOut,0⟩ [.scalar 0,.array []] = some (.scalar 1) ∧
    evalPureModule 64 ⟨sharedOut,0⟩ [.scalar 1,.array []] = none :=
  ⟨rfl,rfl⟩

private def after : PureVal → OmniTree SyscallE UInt64
  | .scalar x => .vis x .ret
  | _ => .ret 0

private def handler : Handler SyscallE Unit := syscall (fun _ _ => True)

theorem visible :
    ∃ fuel v, evalPureModule fuel (optimize m) input = some v ∧
      Exec handler (after v) () 42 () ⟨[.syscall 18 42],0⟩ := by
  apply (exec_iff m input handler after _ _ _ _).mp
  refine ⟨64,.scalar 18,rfl,?_⟩
  have e : handler 18 () 42 () ⟨[.syscall 18 42],0⟩ := ⟨trivial,rfl,rfl⟩
  exact Exec.vis (b := .idle) e (.ret 42 ())

end Sinter.Perceus.ObservationCheck.Test
