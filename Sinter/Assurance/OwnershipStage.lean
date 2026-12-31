/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OwnershipControl
import Sinter.Assurance.StageObligations

/-! Source-to-heap results stated with the same postcondition as the
whole-system theorem. The frontend supplies hygiene. The remaining
syntax restrictions refer exclusively to the source. -/
set_option autoImplicit false
namespace Sinter.Assurance
open Sinter.Perceus Sinter.Perceus.RcSound Sinter.Perceus.Production

/-- Even a single successful run rules out earlier and later heap faults.
The relation and counts must both hold on that same heap. -/
theorem Owned.of_run {m : AnfModule} {xs : List PureVal} {v : PureVal} {r : RcVal} {h : RcHeap}
    {k : Nat} (run : evalRcModule k m xs = .ok (r,h)) (val : ValRel h r v) (counts : Exact h r) :
    Owned m xs v r h := by
  refine ⟨⟨k,fun n le => ?_⟩,evalRcModule_safe run,val,counts⟩
  have ext := evalRcModule_extends m xs le
  rw [run] at ext
  exact (ext.resolve_left (by simp)).symm

theorem owned_of_sound {m : AnfModule} {xs : List PureVal} {v : PureVal}
    (ok : Production.Sound m xs v) : ∃ r h, Owned (perceusCompileModule m) xs v r h := by
  obtain ⟨r,h,⟨k,run⟩,val,counts,_⟩ := ok
  exact ⟨r,h,Owned.of_run (run k (Nat.le_refl k)) val counts⟩

theorem owned_of_checked {m rc : AnfModule} {xs : List PureVal} {v : PureVal} {k : Nat}
    (ck : checkPerceusModule m rc = true) (run : evalPureModule k m xs = some v) :
    ∃ r h, Owned rc xs v r h := by
  obtain ⟨r,h,n,ev,val,counts⟩ := RcSound.sound ck run
  exact ⟨r,h,Owned.of_run (ev n (Nat.le_refl n)) val counts⟩

/-- Only the hygienic pure syntax is inspected. The run may start from
raw input with shadowed value binders. -/
theorem freshen_control_owned {m : AnfModule} {xs : List PureVal} {v : PureVal} {k : Nat}
    (src : ∀ d ∈ (freshenModule m).funcs, Structured (freshenModule m).funcs d)
    (run : evalPureModule k m xs = some v) :
    ∃ r h, Owned (perceusCompileModule (freshenModule m)) xs v r h :=
  owned_of_sound (freshen_control src run)

theorem control_owned {m : AnfModule} {xs : List PureVal} {v : PureVal} {k : Nat}
    (src : ∀ d ∈ m.funcs, Structured m.funcs d) (clean : ∀ d ∈ m.funcs, NoShadowDecl d = true)
    (run : evalPureModule k m xs = some v) :
    ∃ r h, Owned (perceusCompileModule m) xs v r h :=
  owned_of_sound (structured_sound src clean run)

theorem atom_scope {Γ : Syntax.Scope} {a : AnfAtom} {i : AnfVar}
    (ok : Syntax.atom Γ a = true) (use : atomTouchesVar i a = true) : i ∈ Γ := by
  cases a <;> simp_all [Syntax.atom,atomTouchesVar]

theorem atoms_scope {Γ : Syntax.Scope} {xs : List AnfAtom} {i : AnfVar}
    (ok : xs.all (Syntax.atom Γ) = true) (use : xs.any (atomTouchesVar i) = true) : i ∈ Γ := by
  obtain ⟨a,m,h⟩ := List.any_eq_true.mp use
  exact atom_scope (List.all_eq_true.mp ok a m) h

theorem rhs_scope {m : AnfModule} {Γ : Syntax.Scope} {r : AnfRhs}
    {as : List AnfAtom} {i : AnfVar} (op : Op r as) (ok : Syntax.rhs m Γ r = true)
    (use : rhsTouchesVar i r = true) : i ∈ Γ := by
  cases op <;> simp only [Syntax.rhs,rhsTouchesVar,Bool.and_eq_true,Bool.or_eq_true] at ok use
  · exact atom_scope ok use
  · exact use.elim (atom_scope ok.1) (atom_scope ok.2)
  · exact atoms_scope ok use
  · exact atoms_scope ok use
  · exact atoms_scope ok.2 use
  · exact atoms_scope ok.2 use
  · exact use.elim (atom_scope ok.1) (atoms_scope ok.2)
  · exact use.elim (atom_scope ok.1.2) (atoms_scope ok.2)
  · exact atoms_scope ok use
  · contradiction
  · contradiction
  · exact atom_scope (a := .var _) ok use
  · exact atom_scope ok use
  · exact atoms_scope ok use

private theorem flow_scope {strict : Bool} {m : AnfModule} {Γ : Syntax.Scope} {e : AnfExp} {i : AnfVar}
    (src : Flow e) (ok : Syntax.body m Γ [] e strict = true)
    (use : expMentionsVar i e = true) : i ∈ Γ := by
  induction src generalizing Γ with
  | ret => exact atom_scope ok use
  | bind op _ ih =>
    rw [Syntax.body,Bool.and_eq_true] at ok
    rw [expMentionsVar,Bool.or_eq_true] at use
    rcases use with h | h
    · exact rhs_scope op ok.1 h
    split at h <;> try contradiction
    exact (List.mem_cons.mp (ih ok.2 h)).resolve_left (by intro eq; subst i; simp_all)
  | branch _ _ il ir =>
    simp only [Syntax.body,Bool.and_eq_true] at ok
    simp only [expMentionsVar,Bool.or_eq_true] at use
    exact use.elim (Or.rec (atom_scope ok.1.1) (il ok.1.2)) (ir ok.2)

/-- The raw module can contain shadowing. Its source evaluation is
preserved at identical fuel before the compiler generates any RC code. -/
theorem freshen_owned {m : AnfModule} {xs : List PureVal} {v : PureVal} {k : Nat}
    (wf : LexicalScope m) (flow : ∀ d ∈ m.funcs, Flow d.body)
    (run : evalPureModule k m xs = some v) :
    ∃ r h, Owned (perceusCompileModule (freshenModule m)) xs v r h := by
  apply owned_of_sound
  exact freshen_sound (fun d hd => ⟨flow d hd,fun _ => flow_scope (flow d hd) (wf.2 d hd).2⟩) run

/-- No target validation or target evaluation is required. Existing
direct-call, tree and join proofs can supply other declarations. -/
theorem insert_owned {m : AnfModule} {xs : List PureVal} {v : PureVal} {k : Nat}
    (wf : PureScope m)
    (flow : ∀ d ∈ m.funcs, Supported m.funcs d ∨ Flow d.body)
    (run : evalPureModule k m xs = some v) :
    ∃ r h, Owned (perceusCompileModule m) xs v r h := by
  apply owned_of_sound
  refine covered_sound (fun d hd => (flow d hd).imp_right fun src => ?_) run
  exact ⟨⟨src,fun _ => flow_scope src (wf.2 d hd).2⟩,(wf.2 d hd).1⟩

namespace Literal

/-- The fallback used before nullary literals had their own RC rules. -/
private def numericOnly (op : RuntimeOp) (h : RcHeap) (e : RcEnv) :
    Except RcFault (RcVal × RcHeap × RcEnv) := do
  let .numeric num := op | .error .typeMismatch
  let some r := num.evalSmall [] | .error .typeMismatch
  .ok (.scalar r,h,e)

def source (n : Nat) (bs : List UInt8) : AnfModule :=
  ⟨[{name := "literalPair",params := [],body :=
      .letVal 0 (.runtimeCall (.natLiteral n) []) (
      .letVal 1 (.runtimeCall (.literal bs) []) (
      .letVal 2 (.mkArray [.var 0,.var 1,.var 0]) (.ret (.var 2))))}],0⟩

/-- #tooth. Both calls used to fail even for an empty environment.
Repeating the natural also tests the second incoming edge of a large box. -/
theorem tooth_literals (n : Nat) (bs : List UInt8) :
    let v := PureVal.array [.nat n,.array (bs.map fun b => .scalar b.toUInt64),.nat n]
    numericOnly (.natLiteral n) {} {} = .error .typeMismatch ∧
    numericOnly (.literal bs) {} {} = .error .typeMismatch ∧
    evalPureModule 4 (source n bs) [] = some v ∧
    ∃ r h, Owned (perceusCompileModule (source n bs)) [] v r h := by
  refine ⟨rfl,rfl,rfl,?_⟩
  apply owned_of_sound
  refine covered_sound (m := source n bs) (fuel := 4) ?_ rfl
  intro d hd
  simp only [source,List.mem_singleton] at hd
  subst d
  refine .inr ⟨⟨.bind (.nat _) (.bind (.bytes _) (.bind (.array _) (.ret _))),?_⟩,?_⟩
  · intro i hi
    simp [expMentionsVar,rhsTouchesVar,atomTouchesVar] at hi
    grind
  · simp [NoShadowDecl,AlphaHygiene.markAll,AlphaHygiene.scan,AlphaHygiene.mark,
      BitSet.contains_empty,BitSet.contains_insert]

end Literal

open Frontend Cert

/-- Factor every successful production compilation at the eraser output.
The optimization theorem transports all terminating pure runs in both
directions, and renaming supplies the ownership pass with distinct names. -/
theorem frontend_hygiene {env : KEnv} {entry : KName} {p rc : AnfModule}
    (compiled : compileKernelToAnf env entry = .ok (p,rc)) :
    rc = perceusCompileModule p ∧ (∀ d ∈ p.funcs, NoShadowDecl d = true) ∧
    ∃ rules st, verifyAllCsimps env = .ok rules ∧ eraseCone env entry rules = .ok st ∧
      ∀ xs v, (∃ k, evalPureModule k (erasedAnf st) xs = some v) ↔
        ∃ k, evalPureModule k p xs = some v := by
  obtain ⟨rules,st,hv,he,hp,hr⟩ := frontendStages env entry p rc compiled
  refine ⟨hr,?_,rules,st,hv,he,?_⟩
  · rw [hp]
    unfold Frontend.Specialize.compileAnf
    exact freshenModule_noShadow _
  · rw [hp]
    exact Frontend.Specialize.compileAnf_pure_sound _ _

theorem frontend_owned {env : KEnv} {entry : KName} {p rc : AnfModule}
    (compiled : compileKernelToAnf env entry = .ok (p,rc))
    (wf : PureScope p) (flow : ∀ d ∈ p.funcs, Supported p.funcs d ∨ Flow d.body) :
    ∃ rules st, verifyAllCsimps env = .ok rules ∧ eraseCone env entry rules = .ok st ∧
      ∀ xs v k, evalPureModule k (erasedAnf st) xs = some v → ∃ r h, Owned rc xs v r h := by
  obtain ⟨rfl,_,rules,st,hv,he,eq⟩ := frontend_hygiene compiled
  refine ⟨rules,st,hv,he,fun xs v k run => ?_⟩
  obtain ⟨_,pureRun⟩ := (eq xs v).mp ⟨k,run⟩
  exact insert_owned wf flow pureRun

theorem frontend_control_owned {env : KEnv} {entry : KName} {p rc : AnfModule}
    (compiled : compileKernelToAnf env entry = .ok (p,rc))
    (src : ∀ d ∈ p.funcs, Structured p.funcs d) :
    ∃ rules st, verifyAllCsimps env = .ok rules ∧ eraseCone env entry rules = .ok st ∧
      ∀ xs v k, evalPureModule k (erasedAnf st) xs = some v → ∃ r h, Owned rc xs v r h := by
  obtain ⟨rfl,clean,rules,st,hv,he,eq⟩ := frontend_hygiene compiled
  refine ⟨rules,st,hv,he,fun xs v k run => ?_⟩
  obtain ⟨_,pureRun⟩ := (eq xs v).mp ⟨k,run⟩
  exact control_owned src clean pureRun

end Sinter.Assurance
