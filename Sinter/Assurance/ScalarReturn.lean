/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.LoweringSteps

/-! The range obligation checks atoms at returns, whereas the heap
decoder sees the final RC value. The two are linked even when the
last edge releases borrowed arguments after a PAP application. -/
set_option autoImplicit false
set_option warningAsError true
namespace Sinter.Assurance.Lowering
open Perceus Perceus.RcSound

private theorem removed {x : Nat} {v : RcVal} {xs ys}
    (take : RcEnv.removeFirst x xs = some (v,ys)) :
    xs.find? (fun p => p.1 == x) = some (x,v) := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons pair xs ih =>
    obtain ⟨k,z⟩ := pair
    by_cases eq : k = x
    · subst k
      simp [RcEnv.removeFirst] at take
      simp [take.1]
    · simp only [RcEnv.removeFirst,beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,↓reduceIte] at take
      split at take <;> try contradiction
      rename_i found rest hit
      cases take
      simp [eq,ih hit]

private theorem peek {e a v r} (take : RcEnv.consumeAtom e a = .ok (v,r)) :
    RcEnv.peekAtom e a = .ok v := by
  cases a with
  | scalar x => cases take; rfl
  | var x =>
    rw [RcEnv.consumeAtom,RcEnv.consumeOwned] at take
    split at take <;> try contradiction
    rename_i y rest hit
    cases take
    simp [RcEnv.peekAtom,RcEnv.peekVar?,removed hit]

private def Returned : Point → Prop
  | .done _ (.scalar x) _ => Taggable x
  | _ => True

private theorem returns {ds p q} (path : Walk (Edge ds) p q)
    (start : Returned p) (steps : Along ds p Point.representable) : Returned q := by
  induction path with
  | refl => exact start
  | @step p t q edge _ ih =>
    apply ih _ (fun _ tail => steps _ (.step edge tail))
    have here := steps p .refl
    cases edge with
    | @ret _ _ _ _ _ v _ take =>
      cases v with
      | scalar x => exact here x (peek take)
      | ptr => trivial
    | @partialApp k h a args s rc i n cap v g cell under ev =>
      cases v with
      | ptr => trivial
      | scalar x =>
        cases k with
        | zero => contradiction
        | succ k =>
          simp only [evalRcApply,cell,under,↓reduceIte] at ev
          split at ev <;> try contradiction
          split at ev
          · cases ev
          · simp only [Bind.bind,Except.bind] at ev
            split at ev <;> cases ev
    | @cleanup _ _ v _ _ _ _ => cases v <;> split <;> first | exact start | trivial
    | _ => trivial

/-- Every successful scalar RC return on a path admitted by ScalarSteps
can be represented as a tagged result. No restriction on the program
shape, argument representations, or call and join stack is needed. -/
theorem ScalarSteps.returned {m xs k x h} (steps : ScalarSteps m xs)
    (ev : evalRcModule k m xs = .ok (.scalar x,h)) : Taggable x := by
  obtain ⟨d,atD,len,walk⟩ := module_path ev
  have init : Returned (Lowering.initial m xs d) := by
    unfold Lowering.initial
    split <;> trivial
  exact returns walk init (steps.2 d atD len)

end Sinter.Assurance.Lowering
