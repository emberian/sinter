/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.CprUnbox
import Sinter.Assurance.OwnershipBoundary
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
namespace Sinter.Assurance.OwnershipBoundary
open Sinter.Perceus Sinter.Perceus.RcSound

def guarded (declared : Option ResultShape) : AnfModule :=
  ⟨[{name := "callee", params := [(0,.owned)], body := .ret (.var 0),
     signature := {returns := declared}},
    {name := "caller", params := [(1,.owned)],
     body := .letVal 2 (.directCall 0 [.var 1])
       (.ifScalar (.scalar 0) (.ret (.var 2)) (.ret (.scalar 0)))}],1⟩

theorem guarded_scope (declared : Option ResultShape) : PureScope (guarded declared) := by
  refine ⟨Nat.succ_lt_succ (Nat.zero_lt_succ _),fun d hd => ?_⟩
  simp only [guarded,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl <;> refine ⟨?_,rfl⟩ <;>
    simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.scan,AlphaHygiene.mark,
      BitSet.contains_empty,BitSet.contains_insert]


def declaredPair : ResultShape := ⟨[⟨0,[.scannedPtr 0,.scannedPtr 0]⟩],false,1,none⟩

/- A mention in a dead branch passes the old result-source test.
The callee has a well-formed signature but returns an ordinary pointer.
Checking the actual handoff rules rejects both halves of this protocol. -/
theorem tooth_guarded :
    let p := guarded (some declaredPair)
    WorkerResults.validShape declaredPair = true ∧ PureScope p ∧
    (∀ d ∈ p.funcs, Syntax.results false (fun i => p.funcs[i]?.any fun w =>
      w.signature.returns.isSome) [] d.body = true ∧ WorkerResults.check p d = false) ∧
    ¬ ResultSources p ∧
    evalPureModule 8 p [.ctor 4 []] = some (.scalar 0) ∧
    (∀ r h, ¬ Owned (perceusCompileModule p) [.ctor 4 []] (.scalar 0) r h) ∧
    ∃ r h, Owned (perceusCompileModule (guarded none)) [.ctor 4 []] (.scalar 0) r h := by
  intro p
  refine ⟨rfl,guarded_scope _,?_,?_,rfl,fun r h own => ?_,?_⟩
  · intro d hd
    simp only [p,guarded,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl <;> exact ⟨rfl,by witness_refl⟩
  · intro src
    have ok := (Bool.and_eq_true_iff.mp (src _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))).2
    have bad : WorkerResults.check p p.funcs[1]! = false := by witness_refl
    exact Bool.noConfusion (bad.symm.trans ok)
  · have run : evalRcModule 16 (perceusCompileModule p) [.ctor 4 []] =
        .ok (.scalar 0,{cells := #[.live 1 (.ctor 4 [])],freshAllocs := 1}) := rfl
    obtain ⟨hr,hh⟩ := unique own run
    subst hr hh
    have leak : (1 : Nat) = 0 := own.exactCounts.counts 0
    contradiction
  · refine Ownership.insert_scalar (p := guarded none) (k := 8) ⟨guarded_scope _,rfl⟩ ?_ rfl
    intro d hd
    simp only [guarded,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl | rfl
    · exact .inl (.ret _)
    · exact .inl (.call (.branch (.ret _) (.ret _)))

def pairArm : ResultArm := ⟨0,[.scannedPtr 0,.scannedPtr 0]⟩
def splitCode (tag : UInt16) : AnfModule :=
  let shape : ResultShape := ⟨[pairArm,{pairArm with tag := 1}],true,2,none⟩
  let worker : AnfFunDecl := {
    name := "produce", params := [], nextFreshId := 4, signature := {returns := some shape, result := shape.primary}
    body := .letVal 0 (.returnFields tag [.scalar 42,.scalar 17]) (.ret (.var 0)) .tagged63 }
  let caller : AnfFunDecl := {
    name := "consume", params := [], nextFreshId := 4
    body := .letVal 0 (.directCall 0 []) (.letVal 1 (.projField 0 0) (.ret (.var 1))) }
  let decode : CprUnbox.Decoder := ⟨⟨[pairArm],false,1,none⟩,true,[]⟩
  (CprUnbox.lowerWith? ⟨[worker,caller],1⟩ #[some decode,none]).getD ⟨[],0⟩

/-- The last lane transfer frees cell zero. Reading the discriminant
after that transfer used to fail with a type mismatch. -/
theorem split_return :
    let p := freshenModule (splitCode 1)
    ResultSources p ∧ evalPureModule 32 p [] = some (.ctor 1 [.scalar 42]) ∧
    evalRcModule 32 (perceusCompileModule p) [] =
      .ok (.ptr 1,{cells := #[.free,.live 1 (.ctor 1 [.scalar 42])],freshAllocs := 1}) := by
  intro p
  refine ⟨?_,by witness_refl,by witness_refl⟩
  intro d hd
  change d ∈ [_,_] at hd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl | rfl <;> witness_refl

end Sinter.Assurance.OwnershipBoundary
