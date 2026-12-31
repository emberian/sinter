/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.DischargedStages
import Sinter.Assurance.LoweringControl
import Sinter.Assurance.LoweringWitness

/-! Source-directed fragments of the stage contracts. The linked and
optimized computations use the same words, views, outcome and budget. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1500000
namespace Sinter.Assurance
open Ir Perceus Perceus.RcSound Cert Cert.LogicalRelation

namespace Lowering

theorem Simple.check {d : AnfFunDecl} (shape : Simple d) (ds : List AnfFunDecl) :
    checkDecl ds d (perceusCompileDecl ds d) = true := by
  rw [checkDecl,Bool.and_eq_true,decide_eq_true_eq]
  cases shape <;> refine ⟨⟨rfl,rfl,by simp⟩,?_⟩ <;> witness_refl

/-- The grammar alone supplies scope, scalar signatures, and RC
correctness. Only the linked table needs a capacity bound. -/
theorem simple_stages {p : AnfModule} (entry : p.entryFunc < p.funcs.length)
    (shapes : ∀ d ∈ p.funcs, Simple d) :
    PureWf p ∧
    (∀ {xs v k}, evalPureModule k p xs = some v →
      ∃ rv h, Owned (perceusCompileModule p) xs v rv h) ∧
    (TableFits (perceusCompileModule p) ↔
      checkModuleWf (linked (perceusCompileModule p)) = true) := by
  refine ⟨⟨⟨entry,?_⟩,List.all_eq_true.mpr ?_⟩,?_,?_,TableFits.of_wf⟩
  · intro d hd
    cases shapes d hd <;> refine ⟨?_,rfl⟩ <;>
      simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.mark,AlphaHygiene.scan,
        AlphaHygiene.scanArms,AlphaHygiene.scanDefault,BitSet.contains_empty,BitSet.contains_insert]
  · intro d hd
    cases shapes d hd <;> rfl
  · intro xs v k run
    exact owned_of_sound (Production.table_sound (fun d hd => (shapes d hd).check _) run)
  · intro fit
    apply simple_wf p entry shapes
    intro empty
    have pos := fit.1
    rw [empty] at pos
    exact Nat.lt_irrefl _ pos

/-- This bound is on the word computed by the RC interpreter. The proof
uses its actual operands, including values at the top of the payload range. -/
def addition (x y : UInt64) :=
  single (.letVal 0 (.prim .add (.scalar x) (.scalar y)) (.ret (.var 0)))

theorem addition_range (x y : UInt64) (small : x.toNat + y.toNat < 2^63) :
    TaggedSteps (perceusCompileModule (addition x y)) [] := by
  intro d hd _
  obtain rfl := Option.some.inj hd
  refine InRange.bind (by rfl) ?_ (fun _ _ => InRange.ret)
  intro _ a b left right
  change Except.ok (RcVal.scalar x) = Except.ok (RcVal.scalar a) at left
  change Except.ok (RcVal.scalar y) = Except.ok (RcVal.scalar b) at right
  cases left
  cases right
  refine ⟨by omega,by omega,?_⟩
  change (x+y).toNat < 2^63
  rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by change x.toNat + y.toNat < 2^64; omega)]
  exact small

namespace Count

/-- The countdown never changes an arena. For the heap/work pair, all
intermediate writes are confined too. Every successful budget agrees
with the terminating run, including the returned word and views. -/
theorem heap {x : UInt64} {w : World} (small : x.toNat < 2^63)
    (packed : PackedArgs [.scalar x] [tagScalar x] w) (pair : w.views.size ≤ 2)
    {r : Run} (args : r.args = [tagScalar x]) (world : r.initial = w)
    (exec : r.exec code) :
    r.safe code ∧ r.decoded (.scalar 42) {} := by
  obtain ⟨t,a,b,ev,out,views⟩ := executes x w small
  have other := exec
  unfold Run.exec at ev other
  rw [a,b,out,views] at ev
  rw [args,world] at other
  have eq := same_outcome other ev
  have result : r.result = .answer (tagScalar 42) ∧ r.final = w.views := by
    cases h : r.result <;> rw [h] at eq <;> simp only [Result.outcome,
      StepOutcome.returned.injEq,reduceCtorEq] at eq
    · exact ⟨congrArg Result.answer eq.1,eq.2.1⟩
  obtain ⟨_,ρ,im,_⟩ := packed
  have iso := im.valid.spatial
  refine ⟨HeapSim.successful result.1 (by rw [world]; exact iso) (by rw [world]; exact pair) exec,?_⟩
  rw [Run.decoded,world,result.1,result.2]
  exact ⟨Preserved.refl iso,w,rfl,im.valid,ρ,im,.inl ⟨.inl (by decide),rfl⟩⟩

theorem physical {x : UInt64} {w : World} (small : x.toNat < 2^63)
    (packed : PackedArgs [.scalar x] [tagScalar x] w) (pair : w.views.size ≤ 2) :
    ∃ r : Run, r.args = [tagScalar x] ∧ r.initial = w ∧ r.result = .answer (tagScalar 42) ∧
      r.exec code ∧ r.safe code ∧ r.decoded (.scalar 42) {} ∧ r.exec (optimized rc) := by
  obtain ⟨r,a,b,exec,out,_⟩ := executes x w small
  obtain ⟨safe,dec⟩ := heap small packed pair a b exec
  exact ⟨r,a,b,out,exec,safe,dec,(middle_equivalence Runtime.runtimeFuncs.size code _ _ _).1 _ exec⟩

end Count
end Lowering

namespace ReturnRoot

/-- The identity accepts every packed root, including shared objects
and boxed words. The physical simulation uses no width restriction. -/
theorem stages {xs : List PureVal} {v : PureVal} {args : AbiWords} {w : World} {k : Nat}
    (run : evalPureModule k source xs = some v) (packed : PackedArgs xs args w) :
    PureWf source ∧ TableFits rc ∧ Lowering.TaggedSteps rc xs ∧
    ∃ rv h, Owned rc xs v rv h ∧ ∃ r : Run, r.args = args ∧ r.initial = w ∧
      r.exec code ∧ r.safe code ∧ r.decoded rv h ∧ r.exec (optimized rc) := by
  have shapes : ∀ d ∈ source.funcs, Lowering.Simple d := by
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact .identity _
  obtain ⟨valid,insert,capacity⟩ := Lowering.simple_stages (by decide) shapes
  obtain ⟨rv,h,own⟩ := insert run
  obtain ⟨n,stable⟩ := own.stable
  obtain ⟨r,a,b,exec,safe,dec⟩ := lower (stable n (Nat.le_refl _)) packed
  refine ⟨valid,capacity.mpr wf,?_,rv,h,own,r,a,b,exec,safe,dec,
    (middle_equivalence Runtime.runtimeFuncs.size code _ _ _).1 _ exec⟩
  intro d hd _
  obtain rfl := Option.some.inj hd
  exact Lowering.InRange.ret

end ReturnRoot
end Sinter.Assurance
