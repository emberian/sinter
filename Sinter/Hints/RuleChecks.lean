/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Hints.RuleLaws

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace Sinter.Hints.RuleChecks
open Sinter.Frontend Sinter.Frontend.CicErasureSim Sinter.Hints.VerifiedRules

def wrap := KName.mkSimple "wrap"
def twice := KName.mkSimple "twice"
def nat := KExpr.const (.mkSimple "Nat") []
def one := KLevel.succ .zero
def x := KExpr.bvar 0
def w (a : KExpr) := KExpr.app (.const wrap []) a
def ty := KExpr.forallE .anonymous nat (bareEq one nat (w (w x)) (w x))
def defn := KDecl.defn wrap [] (.forallE .anonymous nat nat) (.lam .anonymous nat x) none
def kernel : KEnv :=
  {decls := [.thm twice [] ty (.lam .anonymous nat (reflTerm one nat (w x))), defn]}

def high : VerifiedExprRule kernel :=
  ⟨⟨twice,.high,false⟩,⟨wrap,.app (.atom (.const wrap [])) (.app (.atom (.const wrap [])) (.slot 0)),
    .app (.atom (.const wrap [])) (.slot 0)⟩,rfl⟩
def inlineWrap (p : RulePhase) : VerifiedExprRule kernel :=
  ⟨⟨wrap,p,true⟩,⟨wrap,.app (.atom (.const wrap [])) (.slot 0), .slot 0⟩,rfl⟩
def prg : Program kernel := ⟨[high, inlineWrap .inlineDefs],rfl⟩

theorem wrap_laws : prg.valid := by
  intro r hr
  change r ∈ [high, inlineWrap .inlineDefs] at hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ((inferLaw kernel high.templates).get (by rfl)).down
  · exact ((inferLaw kernel (inlineWrap .inlineDefs).templates).get (by rfl)).down

/-- No assumptions on the call site, fuel, substitution or result. -/
theorem all_inputs (e : KExpr) (ρ : List CicVal) (v : CicVal) :
    (∃ k, evalCic k kernel ρ e = some v) ↔
    (∃ k, evalCic k kernel ρ (runPhasedRules prg e).expr = some v) :=
  runPhasedRules_sound prg wrap_laws e false ρ v

def input := w (w x)
def fired (r : Result) :=
  r.events.filterMap fun ev => if ev.miss.isNone then some ev.phase.number else none

theorem phases_fire :
    applyVerifiedRule .high high input = .ok (w x) ∧
    (runPhasedRules prg input).expr = x ∧
    fired (runPhasedRules prg input true) = [2,1] ∧
    evalCic 16 kernel [.scalar 37] input = some (.scalar 37) ∧
    evalCic 1 kernel [.scalar 37] (runPhasedRules prg input).expr = some (.scalar 37) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- #tooth. Even this definitional equality cannot preserve timeouts. -/
theorem tooth_fixed_fuel :
    evalCic 1 kernel [.scalar 37] input = none ∧
    evalCic 1 kernel [.scalar 37] (runPhasedRules prg input).expr = some (.scalar 37) :=
  ⟨rfl,rfl⟩

/-- #tooth. The matcher refuses early application, and program admission
also rejects a conflicting inline tag before any call is visited. -/
theorem tooth_early :
    applyVerifiedRule .high (inlineWrap .inlineDefs) (w x) = .error .phase ∧
    checkSchedule [high,inlineWrap .high] = .error (.prematureInline wrap) ∧
    applyVerifiedRule .inlineDefs high input = .error .phase ∧
    applyVerifiedRule .high high x = .error .head :=
  ⟨rfl,rfl,rfl,rfl⟩

def poisoned (bad : KName) (opaqueBody : Bool := false) : KEnv :=
  let aux := KName.mkSimple "aux"
  let dep := if opaqueBody then KDecl.opaqueDecl bad [] ty (some (.const twice []))
             else KDecl.axiomDecl bad [] ty
  {decls := [.thm twice [] ty (.const aux []), .thm aux [] ty (.const bad []), dep, defn]}

/-- #tooth. A clean statement does not excuse a contaminated proof.
The rewrite checker excludes even Classical.choice from its smaller allowlist. -/
theorem tooth_cone :
    load (poisoned (.mkStr2 "Classical" "choice")) high.directive = .error .unsafeCone ∧
    load (poisoned (.mkSimple "assumed")) high.directive = .error .unsafeCone ∧
    load (poisoned (.mkSimple "opaqueLoop") true) high.directive = .error .unsafeCone ∧
    load {decls := [.axiomDecl twice [] ty]} high.directive = .error .theoremRequired ∧
    load {} high.directive = .error .theoremRequired :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- #tooth. Even a theorem with the right outer telescope is unusable
if one argument can be chosen freely after matching. -/
theorem tooth_unbound :
    readEquation [] (.forallE .anonymous nat (.forallE .anonymous nat
      (bareEq one nat (w (.bvar 1)) (w x)))) = .error .unboundSlot ∧
    readEquation [] (.forallE .anonymous nat
      (bareEq one nat (w x) (w (.bvar 1)))) = .error .badEquation :=
  ⟨rfl,rfl⟩

/-- #tooth. Compound level patterns preserve repeated parameters. A
monomorphic identity cannot be applied to a spurious universe either. -/
theorem tooth_universe :
    let u := KName.mkSimple "u"
    (bindLevels [] [.param u,.succ (.param u)] [one,.succ one]) = .ok [(u,one)] ∧
    (bindLevels [] [.param u,.succ (.param u)] [one,one]) = .error .universe ∧
    applyVerifiedRule .high high (.app (.const wrap [one]) (w x)) = .error .universe :=
  ⟨rfl,rfl,rfl⟩

/-- #tooth. A repeated slot cannot match two different subterms. -/
theorem tooth_repeat :
    let p := Pat.app (.app (.atom (.const (.mkStr2 "Nat" "add") [])) (.slot 0)) (.slot 0)
    let e := KExpr.app (.app (.const (.mkStr2 "Nat" "add") []) x) (.bvar 1)
    inferBindings {} p e = .error (.repeatedSlot 0) := rfl

/-- #tooth. The old overflow counterexample now computes exactly. The syntactic
rule checker still requires an admissible schema. -/
theorem tooth_overflow :
    let mul := KName.mkStr2 "Nat" "mul"
    let overflow := KExpr.app (.const (.mkStr2 "Nat" "succ") []) (.lit (.natVal (2^64-1)))
    let zero := KExpr.lit (.natVal 0)
    let lhs := Pat.app (.app (.atom (.const mul [])) (.slot 0)) (.atom zero)
    (law? {} ⟨mul, lhs, .atom zero⟩).isNone = true ∧
    evalCic 16 {} [] (lhs.inst [] (fun _ => overflow)) = some (.nat 0) ∧
    evalCic 16 {} [] zero = some (.nat 0) := ⟨rfl,rfl,rfl⟩

/-- #tooth. The forbidden dependency is hidden in the type of a
record named by a projection, outside the ordinary constant spine. -/
theorem tooth_projection :
    let bad := KName.mkSimple "assumed"
    let recName := KName.mkSimple "Record"
    let block := KDecl.indBlock [⟨recName,[],.const bad [],[recName],[],0,0,false,0⟩] [] []
    let env : KEnv := {decls := [.thm twice [] ty (.proj recName 0 x),defn,block,
      .axiomDecl bad [] nat]}
    load env high.directive = .error .unsafeCone := rfl

end Sinter.Hints.RuleChecks
