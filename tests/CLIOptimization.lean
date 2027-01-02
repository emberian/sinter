-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.Dictionary

set_option autoImplicit false
namespace CLIOptimizationTest
open Sinter.Frontend

private def names := [KName.mkStr3 "String" "Slice" "instBEq", .mkStr2 "String" "take",
    .mkStr2 "String" "toSlice", .mkStr3 "String" "Slice" "beq"]

-- A deliberately minimal dictionary view lets each dependency be masked
-- independently. Native tests use the real Init definitions.
private def env : CompileEnv := CompileEnv.indexed {
  decls := names.map fun n => .defn n [] (.sort .zero) (.sort .zero) none }

private def candidate (n : Nat) (p : String) (view := env)
    (dict := KName.mkStr3 "String" "Slice" "instBEq") :=
  let arg := KExpr.app (.const (.mkSimple "source") []) (.bvar 1)
  let l := KExpr.mkApps (.const (.mkStr2 "String" "take") []) [arg,.lit (.natVal n)]
  let r := KExpr.app (.const (.mkStr2 "String" "toSlice") []) (.lit (.strVal p))
  Dictionary.reduce? view (.mkStr2 "BEq" "beq")
    [.const (.mkStr2 "String" "Slice") [],.const dict [],l,r]

#guard (candidate 2 "--").isSome
#guard (candidate 0 "").isNone
#guard (candidate 1 "--").isNone
#guard (candidate 2 "x").isNone
#guard (candidate 17 "0123456789abcdef!").isNone
#guard (candidate 2 "--" env (.mkSimple "custom")).isNone
#guard names.all fun name =>
  (candidate 2 "--" (env.methodView {} (.single name (.mkSimple "replacement")))).isNone

-- Non-ASCII length is measured in characters, the guard in bytes.
private def shape : Bool := Id.run do
  let some (.letE _ _ src tree) := candidate 2 "λé" | return false
  let (.const op _, [.app (.const producer _) (.bvar 1)]) := src.getAppFnArgs | return false
  unless op == .mkStr2 "String" "toUTF8" && producer == .mkSimple "source" do return false
  let mut test := tree
  for i in [3,2,1,0] do
    let (.const both _, [tail,eq]) := test.getAppFnArgs | return false
    let (.const check _, [.app (.const toNat _) byte,.lit (.natVal val)]) := eq.getAppFnArgs | return false
    let (.const get _, [.bvar 0,.lit (.natVal idx)]) := byte.getAppFnArgs | return false
    unless both == .mkStr2 "Bool" "and" && check == .mkStr2 "Nat" "beq" &&
        toNat == .mkStr2 "UInt8" "toNat" && get == .mkStr2 "ByteArray" "get!" &&
        idx == i && val == "λé".toUTF8[i]!.toNat do return false
    test := tail
  let (.const le _, [.lit (.natVal 4),.app (.const size _) (.bvar 0)]) := test.getAppFnArgs | return false
  return le == .mkStr2 "Nat" "ble" && size == .mkStr2 "ByteArray" "size"

#guard shape


-- The executable Boolean interpretation must avoid reading a short
-- input, independently of the native Bool.and branch.
open Sinter.Frontend.Dictionary.LiteralPrefix in
#guard foldTests "𝄞".toUTF8 false (fun a b => a && b ())
  (fun i c => Nat.beq "".toUTF8[i]!.toNat c) == false
end CLIOptimizationTest
