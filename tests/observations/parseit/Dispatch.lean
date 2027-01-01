-- SPDX-License-Identifier: AGPL-3.0-only
import Driver
import AutoLaws

/-! Give the optimizer only the entry, with the library's observation
    rules already in scope. Neither token answers nor caller definitions
    are supplied. The checked link quantifies over every input. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

optimize_observations zooBench as autoBench
example : zooBench = autoBench := autoBench_link
#print axioms autoBench_link
open Lean in
run_cmd do
  unless (← collectAxioms ``autoBench).isEmpty do throwError "unexpected dependencies"
  for n in [``zooBench, ``zooStep] do
    if ((Compiler.CSimp.ext.getState (← getEnv)).map.find? n).isSome then
      throwError "unexpected csimp for {n}"

namespace ParseLaws
open ParseIt Std
-- No driver-specific lemmas. Check both a multibyte prefix with a
-- nonempty unconsumed suffix and a failure at the end of the slice.
example :
    ParseIt.Parser.parseString (ε := Error.Trivial)
      ((token 'λ' *> token 'β') <|> (token 'λ' *> token 'γ')) "λγ!" = .ok 'γ' := by
  simp only [parse_after, token_view]
  rfl

example :
    ParseIt.Parser.parseString (ε := Error.Trivial)
      ((token 'λ' *> token 'β') <|> (token 'λ' *> token 'γ')) "λ" = .error ⟨⟩ := by
  simp only [parse_after, token_view]
  rfl
end ParseLaws
