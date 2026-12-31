/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LoweringLiteral
import Sinter.Assurance.StageDomains

/-! Keep the signature-only counterexample and check execution
against the primitive-only range condition. A successful RC path, a valid
linked procedure and a formatted arena can coexist with a non-resource trap or an undecodable return. -/
set_option autoImplicit false
set_option Elab.async false
set_option warningAsError true
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

namespace Sinter.Assurance.Lowering
open Ir Perceus Perceus.RcSound Cert Cert.LogicalRelation

namespace Boundary

/-- The RC interpreter creates a snapshot even in a scalar declaration.
The lowerer requires a multi-result signature for this instruction. -/
def snapshot := single (.letVal 0 (.returnFields 0 [.scalar 42]) (.ret (.var 0)))

local macro "#tooth " id:ident " : " t:term " := " prf:term : command =>
  `(theorem $id : $t := $prf)

#tooth tooth_snapshot :
    SignatureOnly snapshot ∧ ¬ PureWf snapshot ∧ TableFits (perceusCompileModule snapshot) ∧
    TaggedSteps (perceusCompileModule snapshot) [] ∧
    evalRcModule 8 (perceusCompileModule snapshot) [] =
      .ok (.ptr 0,{cells := #[.live 1 (.ctor 0 [.scalar 42])]}) ∧
    checkModuleWf (image snapshot) = false ∧
    ∀ n args vs, evalModule n (image snapshot) args vs = none := by
  refine ⟨⟨⟨Nat.zero_lt_succ _,?_⟩,rfl⟩,?_,by unfold TableFits; decide +kernel,?_,rfl,?_,?_⟩
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨?_,rfl⟩
    simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.scan,AlphaHygiene.mark,BitSet.contains_empty]
  · intro wf
    exact Domain.no_return_fields wf (d := snapshot.funcs[0]) (List.mem_cons_self ..)
      (x := 0) (t := 0) (xs := [.scalar 42]) (b := .ret (.var 0)) (rep := .scannedPtr 0) .here
  · intro d hd _
    obtain rfl := Option.some.inj hd
    exact InRange.bind rfl trivial (fun _ _ => InRange.ret)
  · rw [image,linked_wf_suffix]; witness_refl
  · intro n args vs
    rw [evalModule_eq_indexed]; witness_refl

theorem wf_obstruction :
    ¬ (∀ p, SignatureOnly p → TableFits (perceusCompileModule p) → checkModuleWf (image p) = true) := by
  intro check
  obtain ⟨wf,_,fit,_,_,bad,_⟩ := tooth_snapshot
  exact Bool.noConfusion ((check _ wf fit).symm.trans bad)

/-- Inserting one let binding between the literal and the guard changes
the scalar region. There is no narrow primitive on either branch. -/
def letGuard (x : UInt64) := single (.letVal 0 (.atom (.scalar x))
  (.ifScalar (.var 0) (.ret (.scalar 42)) (.cases 0 [] none)))

def boundGuard := letGuard 0x8000000000000000

private theorem guard_range (x : UInt64) : TaggedSteps (perceusCompileModule (letGuard x)) [] := by
  intro d hd _
  obtain rfl := Option.some.inj hd
  refine InRange.bind (by rfl) (by trivial) (fun _ _ => InRange.step (by trivial) ?_)
  intro q edge
  cases edge with
  | branch =>
    split
    · exact InRange.drop fun _ _ => InRange.ret
    · refine InRange.step (by trivial) ?_
      intro _ edge
      cases edge with
      | arm _ pick | project _ pick => cases pick

theorem let_guard_iff (x : UInt64) :
    ScalarSteps (perceusCompileModule (letGuard x)) [] ↔ Taggable x := by
  refine ⟨fun steps => steps.2 _ rfl rfl _ .refl rfl _ rfl,fun fit => ⟨guard_range x,?_⟩⟩
  intro d hd _
  obtain rfl := Option.some.inj hd
  refine Along.bindLiteral (fun _ => fit) (Along.step ?_ ?_)
  · intro y read
    change Except.ok (RcVal.scalar x) = Except.ok (RcVal.scalar y) at read
    cases read
    exact fit
  · intro q edge
    cases edge with
    | branch =>
      split
      · exact Along.drop fun _ _ => Along.ret (FitsAtom.literal (.inl (by decide)))
      · refine Along.step ?_ ?_
        · intro y read
          change Except.ok (RcVal.scalar x) = Except.ok (RcVal.scalar y) at read
          cases read
          exact fit
        · intro _ edge
          cases edge with
          | arm _ pick | project _ pick => cases pick

/-- A trap other than exhaustion excludes both results at every budget.
The module is a variable here, so no step of this argument evaluates a
lowered image. -/
private theorem trap_excludes {m : SinterModule} {n : Nat} {c : UInt32} {r : Run}
    (bad : Allocator.observe (evalModule n m r.args r.initial.views) = .trap c r.initial.views)
    (code : c ≠ 10) : ¬ r.exec m := by
  intro exec
  unfold Run.exec at exec
  cases e : evalModule n m r.args r.initial.views with
  | none => rw [e] at bad; contradiction
  | some o =>
    rw [e,same_outcome e exec] at bad
    cases result : r.result <;> rw [result] at bad <;>
      simp only [Result.outcome,Allocator.observe,reduceCtorEq,
        Allocator.Result.trap.injEq] at bad
    exact code bad.1.symm

private theorem guard_valid : checkModuleWf (image boundGuard) = true := by
  rw [image,linked_wf_suffix]; witness_refl

private theorem guard_trap (vs : Arenas) :
    Allocator.observe (evalModule 24 (image boundGuard) [] vs) = .trap 96 vs := by
  rw [evalModule_eq_indexed]; witness_refl

/- The validated image takes the missing-case trap. Determinism rules
out a different result at any other fuel, on every initial memory. -/
#tooth tooth_bound_guard :
    PureWf boundGuard ∧ TableFits (perceusCompileModule boundGuard) ∧
    TaggedSteps (perceusCompileModule boundGuard) [] ∧
    evalRcModule 16 (perceusCompileModule boundGuard) [] = .ok (.scalar 42,{}) ∧
    checkModuleWf (image boundGuard) = true ∧
    (∀ vs, Allocator.observe (evalModule 24 (image boundGuard) [] vs) = .trap 96 vs) ∧
    ∀ r : Run, r.args = [] → ¬r.exec (image boundGuard) :=
  ⟨single_wf rfl (by simp [NoShadowExp,AlphaHygiene.scan,AlphaHygiene.mark,
       AlphaHygiene.scanArms,AlphaHygiene.scanDefault,BitSet.contains_empty]) rfl,TableFits.of_wf guard_valid,guard_range _,rfl,guard_valid,guard_trap,
    fun _ args => trap_excludes (n := 24) (by rw [args]; exact guard_trap _) (by decide)⟩

/-- Even adding successful validation to the dynamic field would not
exclude the let-bound guard. -/
theorem lower_obstruction :
    ¬ (∀ {p xs v h k args w}, PureWf p → TableFits (perceusCompileModule p) →
      TaggedSteps (perceusCompileModule p) xs →
      evalRcModule k (perceusCompileModule p) xs = .ok (v,h) → PackedArgs xs args w →
      checkModuleWf (image p) = true →
      ∃ r : Run, r.args = args ∧ r.initial = w ∧ r.exec (image p)) := by
  intro lower
  obtain ⟨wf,fit,range,run,check,_,bad⟩ := tooth_bound_guard
  obtain ⟨ok,limit⟩ := HeapSim.Boundary.ready_ok
  obtain ⟨r,args,_,exec⟩ := lower wf fit range run (packed_nil ok limit) check
  exact bad r args exec

theorem bound_guard_excluded : ¬ ScalarSteps (perceusCompileModule boundGuard) [] := by
  intro steps
  have fit : Taggable 0x8000000000000000 :=
    steps.2 _ rfl rfl _ .refl rfl _ rfl
  exact absurd fit (by unfold Taggable; decide)

/- A returned literal has no primitive on its path, so the range
premise holds at any width. The run is safe and its word is odd, which
no decoding world can read as a box of the full-width source value. -/
#tooth tooth_wide_literal :
    let x : UInt64 := 0x8000000000000000
    let r := Literal.output x HeapSim.Boundary.ready
    PureWf (Literal.source x) ∧ TableFits (perceusCompileModule (Literal.source x)) ∧
    TaggedSteps (perceusCompileModule (Literal.source x)) [] ∧
    evalRcModule 1 (perceusCompileModule (Literal.source x)) [] = .ok (.scalar x,{}) ∧
    PackedArgs [] r.args r.initial ∧ r.exec (Literal.code x) ∧ r.safe (Literal.code x) ∧
    ¬ r.decoded (.scalar x) {} := by
  dsimp only
  obtain ⟨wf,fit,range,run,_⟩ := Literal.valid 0x8000000000000000
  obtain ⟨ok,limit⟩ := HeapSim.Boundary.ready_ok
  have packed := packed_nil ok limit
  have safe := Literal.safe 0x8000000000000000 ok
  refine ⟨wf,fit,range,run,packed,Run.exec_of_safe safe,safe,?_⟩
  intro dec
  exact absurd ((Literal.decoded_iff _ packed).mp dec) (by decide)

theorem heap_obstruction :
    ¬ (∀ {p xs v h k} (r : Run), PureWf p → TableFits (perceusCompileModule p) →
      TaggedSteps (perceusCompileModule p) xs →
      evalRcModule k (perceusCompileModule p) xs = .ok (v,h) →
      PackedArgs xs r.args r.initial → r.exec (image p) → r.decoded v h) := by
  intro heap
  obtain ⟨wf,fit,range,run,packed,exec,_,bad⟩ := tooth_wide_literal
  exact bad (heap _ wf fit range run packed exec)

theorem wide_literal_excluded :
    ¬ ScalarSteps (perceusCompileModule (Literal.source 0x8000000000000000)) [] := by
  rw [Literal.steps_iff]
  unfold Taggable
  decide

end Boundary
end Sinter.Assurance.Lowering
