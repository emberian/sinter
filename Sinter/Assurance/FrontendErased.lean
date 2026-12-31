/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.FrontendData
import Sinter.Assurance.Pointwise

/-! Type-valued identity distinguishes masking a call from erasing the
binder in the substitution. A type occupies a source slot but cannot be
used to transmit a hidden data argument. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 350000
namespace Sinter.Assurance.Erasure.Production
open Frontend Perceus CicErasureSim

/-- On kernel values the new mathematical substitution agrees with
actual closure application, for every mixture of live and erased slots. -/
theorem mathSlots_actuals {ms : Mask} {xs : List CicVal} (len : ms.length = xs.length) :
    mathSlots ms (xs.map BoundaryValue.core) = (actuals ms xs).map BoundaryValue.core := by
  induction ms generalizing xs with
  | nil => cases xs <;> first | rfl | contradiction
  | cons z ms ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases z <;> simp [mathSlots,actuals,ih (Nat.succ.inj len)]

private def typeU := KExpr.sort (.succ .zero)
private def ty := KExpr.forallE .anonymous typeU typeU
private def identity := KExpr.lam .anonymous typeU (.bvar 0)
def typeId : KEnv := {decls := [.defn root [] ty identity none]}

theorem typeId_compiles : ConePure typeId root ∧ Accepted typeId := by
  refine ⟨⟨⟨_,_,_,rfl⟩,?_,by decide +kernel,checkRules_sound rfl⟩,accept (by decide +kernel)⟩
  intro d hd
  obtain rfl := List.mem_singleton.mp hd
  trivial

/-- The previous source rule filtered arguments at the public interface
but left a caller-selected payload in a proof or type position. -/
def RawMathSimulation :=
  ∀ {E name p rc}, ConePure E name → compileKernelToAnf E name = .ok (p,rc) →
    ∀ {ps t b xs v vs}, E.findDecl? name = some (.defn name ps t b none) →
      Invoke E [] b xs v → Arguments p.funcs (mathArgs E b xs) vs →
      ∃ w, Represents p.funcs v w ∧ ∃ k, evalPureModule k p vs = some w

theorem rawMath_obstruction : ¬ RawMathSimulation := by
  intro sim
  have call : Invoke typeId [] identity [.nat 42] (.nat 42) := .bind (.done (.var rfl))
  have decl : typeId.findDecl? root = some (.defn root [] ty identity none) := rfl
  obtain ⟨w,rep,k,run⟩ := sim typeId_compiles.1 typeId_compiles.2.2 decl call .nil
  rw [nat_unique rep] at run
  cases k with
  | zero =>
    have h : evalPureModule 0 (output typeId) [] = none := by witness_refl
    rw [h] at run
    cases run
  | succ k =>
    have h : evalPureModule (k+1) (output typeId) [] = some (.scalar 0) := by witness_refl
    rw [h] at run
    have eq : PureVal.scalar 0 = .scalar 42 := Option.some.inj run
    cases eq

theorem typeId_events (x : BoundaryValue) (y : CicVal) :
    Invoke typeId [] identity (mathSlots [true] [x]) (.core .erasedTypeOrProp) ∧
    evalCicApp 2 typeId root [y] = some .erasedTypeOrProp ∧
    CicSemantics typeId root ⟨[],.core .erasedTypeOrProp⟩ :=
  ⟨.bind (.done (.var rfl)),rfl,
    .math (xs := [x]) (ps := []) (ty := ty) (body := identity) rfl (.bind (.done (.var rfl)))⟩

theorem typeId_event {e : Event} (ev : CicSemantics typeId root e) :
    e = ⟨[],.core .erasedTypeOrProp⟩ := by
  cases ev with
  | @kernel fuel xs v us fn dec len app =>
    have hd : CicErasureSim.decode typeId (.const root us) =
        .ok ⟨.delta (.lam true (.var 0)),[true]⟩ := by
      cases us with
      | nil => rfl
      | cons => contradiction
    rw [hd] at dec
    cases dec
    match xs with
    | [] | _::_::_ => simp at len
    | [x] =>
      unfold evalCicApp evalCic at app
      rw [hd] at app
      match fuel with
      | 0 | 1 => contradiction
      | k+2 => cases app; rfl
  | @math ps t b xs v decl call =>
    have hd : typeId.findDecl? root = some (.defn root [] ty identity none) := rfl
    rw [hd] at decl
    cases decl
    have len := call.mask_length []
    rw [mathSlots_length] at len
    match xs with
    | [] | _::_::_ => contradiction
    | [x] =>
      change Invoke typeId [] (.lam .anonymous typeU (.bvar 0)) [.core .erasedTypeOrProp] v at call
      cases call with
      | bind rest =>
        cases rest with
        | done val =>
          cases val with
          | var h => cases h; rfl

/-- Every admitted invocation returns the same erased value. ANF has
an untagged zero, and the ABI applies the tag exactly once. -/
theorem typeId_realized :
    let p := output typeId
    Realized typeId root p (perceusCompileModule p) ∧
      tagScalar 0 = erasedScalarWord ∧ tagScalar erasedScalarWord ≠ erasedScalarWord := by
  intro p
  refine ⟨⟨typeId_compiles.2.1.1,rfl,?_⟩,rfl,by decide⟩
  intro e xs ev args
  cases typeId_event ev
  cases args
  exact ⟨_,.core .erased,1,by witness_refl⟩

end Sinter.Assurance.Erasure.Production
