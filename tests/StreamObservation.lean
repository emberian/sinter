-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.StreamObservation

set_option autoImplicit false
set_option maxRecDepth 16384
namespace Sinter.Perceus.Uplift.StreamObservation.Test
open Sinter.Core.Observation Sinter.Core.Omni

private def decl (ps : List Nat) (body : AnfExp) : AnfFunDecl :=
  {name := "helper", params := ps.map (·,.owned), body}

private def stages : Stages := [(2,.map .add 1),(3,.filter .mod 2 0)]
private def ds : List AnfFunDecl :=
  [decl [0,1,2] (pipeline 1 4 stages),
   decl [0,1] (sourceBody 1 1),
   decl [0] (stageBody 2 (.map .add 1)),
   decl [0] (stageBody 3 (.filter .mod 2 0)),
   decl [0,1] (sinkBody 4 (.fold .add))]

private def out := commit ds 0 (fuse? ds 0)

-- Check that the recognizer actually fires and installs the loop.
theorem recognized :
    (fuse? ds 0).isSome = true ∧ out[0]!.body = fused 0 1 stages (.fold .add) ∧
    evalPureModule 128 ⟨out,0⟩ [.scalar 5,.scalar 0,.scalar 0] = some (.scalar 6) :=
  ⟨rfl,rfl,rfl⟩

theorem selected_loop (n i : UInt64) (z : PureVal) :
    loop 1 stages (.fold .add) n.toNat i z = call out 0 [.scalar n,.scalar i,z] :=
  loop_call (has_ok rfl) n i z

theorem executable_plan :
    let p := plan (E := SyscallE) 1 stages .length (.scalar 0)
    p.run (p.project (5,0)) = .ret (some (.scalar 2)) ∧
    loop 1 stages .collect 5 0 nilV = some (encode [2,4]) ∧
    loop 1 stages (.fold .add) 1 0 (.array []) = some (.array []) :=
  ⟨rfl,rfl,rfl⟩

private theorem contract (n : UInt64) (z : PureVal) :
    Answers (E := SyscallE) (.ret (generate 1 n.toNat 0)) (query stages (.fold .add) z)
      (.ret (call out 0 [.scalar n,.scalar 0,z])) := by
  apply fuse_answers (src := 1) (sink := 4)
  · exact has_ok rfl
  · intro p hp
    simp [stages] at hp
    rcases hp with rfl | rfl <;> exact has_ok rfl
  · exact has_ok rfl
  · exact has_ok rfl

-- The first request depends on the answer. Its reply determines whether
-- the second request takes place, and supplies the second request number.
private def client : PureVal → OmniTree SyscallE UInt64
  | .scalar x => .vis x fun a => if a == 0 then .ret x else .vis a .ret
  | _ => .ret 0

private def handler : Handler SyscallE Unit := syscall (fun _ _ => True)

theorem adaptive :
    ∃ fuel v, evalPureModule fuel ⟨out,0⟩ [.scalar 5,.scalar 0,.scalar 0] = some v ∧
      Exec handler (client v) () 42 () ⟨[.syscall 6 3, .syscall 3 42],0⟩ := by
  apply (exec_iff (contract 5 (.scalar 0)) handler client _ _ _ _).mp
  refine ⟨.scalar 6,rfl,?_⟩
  have first : handler 6 () 3 () ⟨[.syscall 6 3],0⟩ := ⟨trivial,rfl,rfl⟩
  have second : handler 3 () 42 () ⟨[.syscall 3 42],0⟩ := ⟨trivial,rfl,rfl⟩
  have tail : Exec handler (.vis 3 .ret) () (42 : UInt64) () ⟨[.syscall 3 42],0⟩ :=
    Exec.vis (b := .idle) second (.ret 42 ())
  exact Exec.vis (h := handler) (e := 6) (k := fun a => if a == 0 then .ret 6 else .vis a .ret)
    first tail

-- An invalid fold seed cannot be turned into an effect on a failure value.
theorem no_client (r : UInt64) (b : Bill) :
    ¬ ∃ fuel v, evalPureModule fuel ⟨out,0⟩ [.scalar 5,.scalar 0,.array []] = some v ∧
      Exec handler (client v) () r () b := by
  rw [← exec_iff (contract 5 (.array [])) handler client]
  rintro ⟨v,h,_⟩
  change none = some v at h
  contradiction

-- Using the source list again as the seed makes it escape the chain.
theorem escaped :
    let body := AnfExp.letVal 3 (.directCall 1 [.var 0,.var 1]) (
      .letVal 4 (.directCall 2 [.var 3]) (.tailCall 4 [.var 4,.var 3]))
    let shared := ds.set 0 (decl [0,1,2] body)
    (fuse? shared 0).isSome = false ∧ commit shared 0 (fuse? shared 0) = shared :=
  ⟨rfl,rfl⟩

end Sinter.Perceus.Uplift.StreamObservation.Test
