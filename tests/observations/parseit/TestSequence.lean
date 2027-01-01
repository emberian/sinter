-- SPDX-License-Identifier: AGPL-3.0-only
import SequenceRules

/-! Stress ordered choice and exercise discovery on a separate
    client. No parser-specific equations are given at the optimization site. -/
set_option autoImplicit false
set_option Elab.async false
namespace SequenceTest
open ParseIt Std

-- Both alternatives can match. Returning the longer prefix would be wrong.
example :
    ParseIt.Parser.parseString (ε := Error.Trivial) (tokenList ['β'] <|> tokenList ['β','δ'])
      (String.ofList ['β','δ','ε']) = .ok ['β'] := by rw [ParseLaws.parseChoice]; rfl

-- Retry from the original cursor after a nonempty prefix is consumed.
example :
    ParseIt.Parser.parseString (ε := Error.Trivial) (tokenList ['猫','猫'] <|> tokenList ['猫','β'])
      (String.ofList ['猫','β']) = .ok ['猫','β'] := by rw [ParseLaws.parseChoice]; rfl

example (input : List Char) :
    ParseIt.Parser.parseString (ε := Error.Trivial) (tokenList []) (String.ofList input) =
      .ok [] := by rw [ParseLaws.parseOne]; rfl

example (p : List Char) (a b : Char) :
    ParseIt.Parser.parseString (ε := Error.Trivial) (tokenList (p ++ [a]) <|> tokenList (p ++ [b]))
      (String.ofList p) = .error ⟨⟩ := by
  rw [ParseLaws.parseChoice]
  have absent (c : Char) : (p ++ [c]).isPrefixOf p = false := by
    simpa using ParseLaws.cancelPrefix p [c] []
  simp only [absent, Bool.false_eq_true, ite_false]

-- Vary the prefix length independently of the choice. Both alternatives
-- may consume the full tail. An unconsumed trailing character is allowed.
def score (n : Nat) : Nat :=
  let key := (List.range n).map fun j => Char.ofNat (256 + j % 100)
  let c := if n % 3 == 0 then 'λ' else if n % 3 == 1 then 'ζ' else 'π'
  match ParseIt.Parser.parseString (ε := Error.Trivial)
      (tokenList (key ++ ['ζ']) <|> tokenList (key ++ ['π']))
      (String.ofList (key ++ [c,'δ'])) with
  | .error _ => 5
  | .ok xs => xs.foldl (fun a x => a + x.toNat) 0

optimize_observations score as fast
example : score = fast := fast_link
#print axioms fast_link

open Lean in
run_cmd do
  let env ← getEnv
  let mut todo := #[``fast]
  let mut i := 0
  let mut found := false
  while i < todo.size do
    let n := todo[i]!
    i := i+1
    let some (.defnInfo d) := env.find? n | throwError "missing result {n}"
    for m in d.value.getUsedConstants do
      if [``ParseIt.tokenList, ``ParseIt.Parser.parseString, ``String.ofList, ``List.map].contains m then
        throwError "producer survived at {m}"
      if m == ``Sinter.Core.Observation.Spine.walk then found := true
      if (``fast).isPrefixOf m && !todo.contains m then todo := todo.push m
  unless found do throwError "no direct traversal"

end SequenceTest
