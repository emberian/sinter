/- SPDX-License-Identifier: AGPL-3.0-only -/
import Lean

/-! Registration lives on the elaborator side only. The standalone reader
decodes the two names in each global scoped entry without starting Lean. -/
namespace Sinter.Elab
open Lean

initialize sinterContractExt : SimpleScopedEnvExtension (Name × Name) (List (Name × Name)) ←
  registerSimpleScopedEnvExtension { initial := [], addEntry := fun es e => e :: es }

private def installContract (attr contract : Name) : IO Unit :=
  registerBuiltinAttribute {
    name := attr
    descr := "Enforce a Sinter allocation or closure contract on compiled code"
    add := fun decl _ kind => do
      unless kind == .global do throwError "Sinter contracts must be global"
      sinterContractExt.add (decl,contract) kind
  }

initialize
  for (attr,contract) in [(`sinter_fip,`fip),(`sinter_zero_alloc,`zero_alloc),
      (`sinter_no_pap,`no_pap),(`fip,`fip),(`zero_alloc,`zero_alloc),(`no_pap,`no_pap)] do
    installContract attr contract

end Sinter.Elab
