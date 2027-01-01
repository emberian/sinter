-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Elab.ObservationSynthesis
import Init.Data.String.Lemmas.Iterate
import Init.Data.String.Lemmas.Modify

/-!
The standard String.map implementation walks positions in a string that it
updates in place. String.Pos.set has no standalone native implementation.
Read the original characters once and push each mapped character into a
fresh result. The equation is about strings, so a character can change
its UTF-8 width. No list survives in the proposed implementation.
-/
set_option autoImplicit false
namespace Sinter.Elab.ObservationLowercase
open Lean Meta

private theorem build (f : Char → Char) (xs : List Char) (s : String) :
    xs.foldl (fun acc c => acc.push (f c)) s = s ++ String.ofList (xs.map f) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    apply String.toList_injective
    simp [List.append_assoc]

theorem map_eq : String.map = fun f s => s.foldl (fun acc c => acc.push (f c)) "" := by
  funext f s
  rw [String.foldl_eq_foldl_toList, build, String.empty_append]
  apply String.toList_injective
  simp only [String.toList_map, String.toList_ofList]

theorem lower_eq : String.toLower = fun s => s.foldl (fun acc c => acc.push c.toLower) "" :=
  congrFun map_eq Char.toLower

theorem upper_eq : String.toUpper = fun s => s.foldl (fun acc c => acc.push c.toUpper) "" :=
  congrFun map_eq Char.toUpper

private def rules := [
  (``String.toLower, ``lower_eq), (``String.toUpper, ``upper_eq), (``String.map, ``map_eq)]

private def candidate (env : Environment) (d : DefinitionVal) : Bool :=
  d.safety == .safe && d.levelParams.isEmpty && ObservationSynthesis.ordinary env d.name &&
    ObservationSynthesis.ordinary env ``String.map &&
    rules.any fun (n,_) => ObservationSynthesis.ordinary env n && (d.value.find? (·.isConstOf n)).isSome

/-- Abstract the operation itself. This transports partial applications,
    closed-over callbacks and occurrences under binders without evaluating
    or duplicating a callback during search. -/
private def plan (d : DefinitionVal) : MetaM (Expr × Expr) := do
  let env ← getEnv
  unless candidate env d do throwError "no ordinary string map"
  let mut value := d.value
  let mut proof := none
  for (n,rule) in rules do
    unless (value.find? (·.isConstOf n)).isSome && ObservationSynthesis.ordinary env n do continue
    let h := mkConst rule
    let some (_,op,rhs) := (← inferType h).eq? | unreachable!
    let replace := fun x => value.replace fun e => if e == op then some x else none
    let ctx ← withLocalDeclD `op (← inferType op) fun x => mkLambdaFVars #[x] (replace x)
    let eq ← mkCongrArg ctx h
    proof ← match proof with
      | some prior => some <$> mkEqTrans prior eq
      | none => pure (some eq)
    value := replace rhs
  let some h := proof | throwError "no string map"
  return (value,h)

def strategy : ObservationSynthesis.Strategy := ⟨"_stringMap",candidate,plan⟩

end Sinter.Elab.ObservationLowercase
