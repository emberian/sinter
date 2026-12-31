/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OwnershipStage

/-! Closed literal bodies at the production CPS entry. A large Nat and a
UTF-8 string each require a runtime call, even in a nullary declaration.
The witnesses cover all magnitudes and byte lengths. -/
set_option autoImplicit false
namespace Sinter.Assurance.Literal
open Frontend Perceus Perceus.Production

def lower (env : KEnv) (e : KExpr) :=
  ((EraseM.lowerExprCps 1 [] [] e (fun a => pure (.ret a))).run {env}).toOption.map Prod.fst

private def wrap (b : AnfExp) : AnfModule := ⟨[{name := "literal",params := [],body := b}],0⟩

def Correct (env : KEnv) (e : KExpr) (value : BoundaryValue) :=
  MathEval env [] e value ∧
  ∃ b v, lower env e = some b ∧ PureScope (wrap b) ∧ Represents (wrap b).funcs value v ∧
    evalPureModule 2 (wrap b) [] = some v ∧
    ∃ r h, Owned (perceusCompileModule (wrap b)) [] v r h

private theorem body {b : AnfExp} (src : Flow b) (ok : Syntax.body (wrap b) [] [] b = true)
    (clean : NoShadowExp {} b = true) {v : PureVal}
    (run : evalPureModule 2 (wrap b) [] = some v) :
    PureScope (wrap b) ∧ ∃ r h, Owned (perceusCompileModule (wrap b)) [] v r h := by
  have wf : PureScope (wrap b) := by
    refine ⟨Nat.zero_lt_succ _,fun d hd => ?_⟩
    simp only [wrap,List.mem_singleton] at hd
    subst d
    exact ⟨.nil,ok⟩
  refine ⟨wf,insert_owned wf ?_ ?_ run⟩
  · intro d hd
    simp only [wrap,List.mem_singleton] at hd
    subst d
    exact clean
  · intro d hd
    simp only [wrap,List.mem_singleton] at hd
    subst d
    exact .inr src

set_option maxRecDepth 32768 in
theorem natural (env : KEnv) (n : Nat) : Correct env (.lit (.natVal n)) (.nat n) := by
  refine ⟨.nat n,?_⟩
  by_cases small : n < 2^62
  · let b := AnfExp.ret (.scalar n.toUInt64)
    have run : evalPureModule 2 (wrap b) [] = some (.scalar n.toUInt64) := rfl
    obtain ⟨wf,owned⟩ := body (.ret _) rfl rfl run
    refine ⟨b,_,?_,wf,?_,run,owned⟩
    · simp only [lower,EraseM.lowerExprCps,small,↓reduceIte]; rfl
    · simpa only [small,↓reduceIte,magnitude,PureVal.ofPayload] using Represents.nat (ds := (wrap b).funcs) n
  · let b := AnfExp.letVal 1 (.runtimeCall (.natLiteral n) []) (.ret (.var 1))
    have run : evalPureModule 2 (wrap b) [] = some (PureVal.nat n) := rfl
    have clean : NoShadowExp {} b = true := by
      simp [NoShadowExp,b,AlphaHygiene.scan,AlphaHygiene.mark,BitSet.contains_empty]
    obtain ⟨wf,owned⟩ := body (.bind (.nat _) (.ret _)) rfl clean run
    refine ⟨b,_,?_,wf,?_,run,owned⟩
    · simp only [lower,EraseM.lowerExprCps,small,↓reduceIte]; rfl
    · unfold PureVal.nat NatPayload.encode
      split
      · rename_i h
        exact (small h).elim
      · simpa only [small,↓reduceIte,magnitude,PureVal.ofPayload] using Represents.nat (ds := (wrap b).funcs) n

set_option maxRecDepth 32768 in
theorem utf8 (env : KEnv) (s : String) : Correct env (.lit (.strVal s)) (.string s) := by
  let b := AnfExp.letVal 1 (.runtimeCall (.literal s.toUTF8.data.toList) []) (.ret (.var 1))
  have run : evalPureModule 2 (wrap b) [] =
      some (.array (s.toUTF8.data.toList.map fun x => .scalar x.toUInt64)) := rfl
  have clean : NoShadowExp {} b = true := by
    simp [NoShadowExp,b,AlphaHygiene.scan,AlphaHygiene.mark,BitSet.contains_empty]
  obtain ⟨wf,owned⟩ := body (.bind (.bytes _) (.ret _)) rfl clean run
  exact ⟨.str s,b,_,rfl,wf,.string s,run,owned⟩

end Sinter.Assurance.Literal
