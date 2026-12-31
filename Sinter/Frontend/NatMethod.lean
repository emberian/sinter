/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.CompileEnv

/-! A standalone module can mention the Init class projections without
including their declarations. Recover the projected function from the
actual dictionary. Full exports keep their own projection definitions. -/
set_option autoImplicit false
namespace Sinter.Frontend.NatMethod

private def nat := KExpr.const (.mkSimple "Nat") []

private def method : KName → Option (String × String)
  | .str (.str .anonymous "HAdd") "hAdd" => some ("Add","add")
  | .str (.str .anonymous "HSub") "hSub" => some ("Sub","sub")
  | .str (.str .anonymous "HMul") "hMul" => some ("Mul","mul")
  | _ => none

/-- Only standalone Init references have this fallback. -/
def sparse (env : CompileEnv) (n : KName) (a b c : KExpr) : Bool :=
  (method n).isSome && a == nat && b == nat && c == nat && (env.findDecl? n).isNone

private def field? (env : CompileEnv) (cls : KName) (us : List KLevel)
    (params : List KExpr) (inst : KExpr) : Option KExpr := do
  let ctor := KName.str cls "mk"
  guard ((env.findDecl? ctor).isNone && (env.findDecl? cls).isNone)
  let value ← match inst with
    | .const n [] => do
      let some (.defn _ [] ty val none) := env.findDecl? n | none
      guard (ty == KExpr.mkApps (.const cls us) params)
      pure val
    | _ => pure inst
  let .app f target := value | none
  guard (f == KExpr.mkApps (.const ctor us) params)
  return target

/-- The default method is available only when the homogeneous dictionary
is absent. Even a declaration with the standard name must supply its own
field. Leave the selected function as a kernel expression so the ordinary
resolver still checks declarations and levels. -/
def project? (env : CompileEnv) (n : KName) (us : List KLevel)
    (a b c inst : KExpr) : Option KExpr := do
  let (cls,op) ← method n
  guard (us == [.zero,.zero,.zero] && sparse env n a b c)
  let hc := KName.mkSimple ("H" ++ cls)
  if let .app (.app (.const adapt [.zero]) ty) dict := inst then
    if adapt == .mkSimple ("instH" ++ cls) then
      guard (ty == nat && (env.findDecl? adapt).isNone &&
        (env.findDecl? (.mkStr2 cls op)).isNone && (env.findDecl? hc).isNone &&
        (env.findDecl? (.mkSimple cls)).isNone && (env.findDecl? (.mkStr2 cls "mk")).isNone &&
        (env.findDecl? (.str hc "mk")).isNone)
      let std := KName.mkSimple ("inst" ++ cls ++ "Nat")
      if dict == .const std [] && (env.findDecl? std).isNone then
        return .const (.mkStr2 "Nat" op) []
      return ← field? env (.mkSimple cls) [.zero] [nat] dict
  field? env hc us [nat,nat,nat] inst

end Sinter.Frontend.NatMethod
