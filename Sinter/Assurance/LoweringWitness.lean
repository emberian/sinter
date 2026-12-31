/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LoweringSuffix
import Sinter.Assurance.LoweringSteps
import Sinter.Assurance.PhysicalFailure

/-! Distinguish the input grammar, physical limits, and the observable
contract. A wrong return word alone would still satisfy Run.exec. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000

namespace Sinter.Assurance.Lowering
open Ir Perceus Perceus.RcSound Cert Cert.LogicalRelation Sinter.Runtime

def single (body : AnfExp) (layout : FieldLayout := {}) : AnfModule :=
  ⟨[{name := "main",params := [],body,signature := layout}],0⟩

def vector := single (.ret (.scalar 0)) {result := .v128}

def image (p : AnfModule) := linked (perceusCompileModule p)

/-- #tooth. Even with a nonempty representable table and a successful
RC evaluation, the scalar calling convention rejects a vector result. -/
theorem tooth_vector :
    PureScope vector ∧ evalRcModule 1 (perceusCompileModule vector) [] = .ok (.scalar 0,{}) ∧
    (image vector).funcs.size = runtimeFuncs.size + 1 ∧ (image vector).funcs.size ≤ 65535 ∧
    WfFast.check (image vector).funcs.toList (image vector).funcs[runtimeFuncs.size]! = false ∧
    checkModuleWf (image vector) = false := by
  refine ⟨⟨by decide +kernel,?_⟩,rfl,by witness_refl,by decide +kernel,by witness_refl,?_⟩
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨rfl,rfl⟩
  · rw [image,linked_wf_suffix]; witness_refl

def guardProgram (n : UInt64) :=
  single (.ifScalar (.scalar n) (.ret (.scalar 42)) (.ret (.scalar 7)))

/-- #tooth. Mutating the literal to its tagged payload reproduces the
former branch decision. Both paths execute the production linker. -/
theorem tooth_guard :
    let n := 0x8000000000000000
    let p := guardProgram n
    PureWf p ∧ evalRcModule 4 (perceusCompileModule p) [] = .ok (.scalar 42,{}) ∧
    checkModuleWf (image p) = true ∧
    ∀ vs, Scalar.Checks.returnedWord (evalModule 12 (image p) [] vs) = some (tagScalar 42) ∧
      Scalar.Checks.returnedWord (evalModule 12 (image (guardProgram (Scalar.payload n))) [] vs)
        = some (tagScalar 7) := by
  dsimp only
  refine ⟨⟨⟨by decide +kernel,?_⟩,rfl⟩,rfl,?_,?_⟩
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    exact ⟨rfl,rfl⟩
  · rw [image,linked_wf_suffix]; witness_refl
  · intro vs
    rw [evalModule_eq_indexed]
    exact ⟨by witness_refl,by witness_refl⟩

def carry := single (.letVal 0 (.prim .add (.scalar 0x7fffffffffffffff) (.scalar 1))
  (.ifScalar (.var 0) (.ret (.scalar 42)) (.cases 0 [] none)))

private theorem stable {m : SinterModule} {s : ExecState} {o : StepOutcome} {n : Nat}
    (run : runSteps n m s = some o) (extra : Nat) : runSteps (n+extra) m s = some o := by
  induction n generalizing s with
  | zero => contradiction
  | succ n ih =>
    rw [Nat.succ_add,runSteps]
    rw [runSteps] at run
    cases e : stepState m s <;> rw [e] at run
    · contradiction
    · rename_i t
      cases t with
      | next => exact ih run
      | returned | trapped => exact run

private theorem stableModule {m : SinterModule} {args : AbiWords} {vs : Arenas}
    {o : StepOutcome} {n : Nat} (run : evalModule n m args vs = some o) (extra : Nat) :
    evalModule (n+extra) m args vs = some o := by
  unfold evalModule at run ⊢
  split at run <;> try contradiction
  rename_i fn
  rw [dite_eq_left fn]
  dsimp only at run ⊢
  split at run <;> try contradiction
  rename_i blk
  rw [dite_eq_left blk]
  split at run <;> try contradiction
  split at run <;> try contradiction
  rename_i argsLen
  rw [ite_eq_left argsLen]
  exact stable run extra

/-- Different budgets cannot change a completed result or its memory
and observation trace. -/
theorem same_outcome {m : SinterModule} {args : AbiWords} {vs : Arenas}
    {a b : StepOutcome} {n k : Nat} (one : evalModule n m args vs = some a)
    (two : evalModule k m args vs = some b) : a = b := by
  have same := stableModule one k
  rw [Nat.add_comm,stableModule two] at same
  exact (Option.some.inj same).symm

theorem packed_nil {w : World} (ok : HeapOK w) (limit : HeapLimit w) : PackedArgs [] [] w := by
  refine ⟨limit,?_⟩
  have free (a : Nat) : ({} : RcHeap).getCell a = .free := getCell_out_of_bounds _ (by simp)
  change ∃ ρ, Physical {} ρ w ∧ EncodedList w ρ [] []
  exact ⟨fun _ => 0,⟨ok,fun i _ busy => False.elim (busy (free i)),
    fun i _ _ live => by rw [free] at live; contradiction⟩,trivial⟩

private def traps : Option StepOutcome → Bool
  | some (.trapped 96 ..) => true
  | _ => false

private theorem trap_excludes {m : SinterModule} {n : Nat} {r : Run}
    (bad : traps (evalModule n m r.args r.initial.views) = true) : ¬ r.exec m := by
  intro exec
  unfold Run.exec at exec
  cases e : evalModule n m r.args r.initial.views with
  | none => rw [e] at bad; contradiction
  | some o =>
    rw [e] at bad
    rw [same_outcome e exec] at bad
    cases result : r.result <;> rw [result] at bad <;> contradiction

private theorem carry_bad (vs : Arenas) :
    traps (evalModule 24 (image carry) [] vs) = true := by
  rw [evalModule_eq_indexed]; witness_refl

/-- #tooth. The carry controls a branch to a missing case. The source
takes the other arm. Trap 96 cannot witness either allowed Result. -/
theorem tooth_carry :
    PureWf carry ∧ checkModuleWf (image carry) = true ∧ (image carry).funcs.size ≤ 65535 ∧
    evalRcModule 16 (perceusCompileModule carry) [] = .ok (.scalar 42,{}) ∧
    PackedArgs [] [] HeapSim.Boundary.ready ∧
    ∀ r : Run, r.args = [] → ¬r.exec (image carry) := by
  obtain ⟨ok,limit⟩ := HeapSim.Boundary.ready_ok
  refine ⟨⟨⟨by decide +kernel,?_⟩,rfl⟩,?_,by decide +kernel,rfl,packed_nil ok limit,?_⟩
  · intro d hd
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨?_,rfl⟩
    simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.mark,AlphaHygiene.scan,
      AlphaHygiene.scanArms,AlphaHygiene.scanDefault,BitSet.contains_empty]
  · rw [image,linked_wf_suffix]; witness_refl
  · intro r args
    exact trap_excludes (n := 24) (by rw [args]; exact carry_bad _)

/-- The discarded carry occurs at entry. Inspecting just the eventual
reply (42) or the table size would miss it. -/
theorem carry_out_of_range : ¬ TaggedSteps (perceusCompileModule carry) [] := by
  intro range
  have first := range _ rfl rfl _ .refl
  have bound : (0x8000000000000000 : UInt64).toNat < 2^63 :=
    (first rfl _ _ rfl rfl).2.2
  exact Nat.lt_irrefl _ bound

/-- Even excluding the overflow sentinel explicitly does not suffice. -/
theorem bounded_wf_obstruction :
    ¬ (∀ p, PureScope p → runtimeFuncs.size + p.funcs.length ≤ (image p).funcs.size →
      (image p).funcs.size ≤ 65535 → checkModuleWf (image p) = true) := by
  intro accept
  obtain ⟨wf,_,size,fit,_,bad⟩ := tooth_vector
  have enough : runtimeFuncs.size + vector.funcs.length ≤ (image vector).funcs.size :=
    Nat.le_of_eq size.symm
  exact Bool.noConfusion ((accept _ wf enough fit).symm.trans bad)

/-- Strengthening the hypotheses with actual SSA validity still does
not give the forward field of the stage. -/
theorem checked_execution_obstruction :
    ¬ (∀ {p xs v h k args w}, PureWf p → (image p).funcs.size ≤ 65535 →
        checkModuleWf (image p) = true →
        evalRcModule k (perceusCompileModule p) xs = .ok (v,h) → PackedArgs xs args w →
        ∃ r : Run, r.args = args ∧ r.initial = w ∧ r.exec (image p)) := by
  intro lower
  obtain ⟨wf,ok,fit,run,args,bad⟩ := tooth_carry
  obtain ⟨r,eq,_,exe⟩ := lower wf fit ok run args
  exact bad r eq exe

end Sinter.Assurance.Lowering
