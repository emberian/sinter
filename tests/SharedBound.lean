-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.LeanExpr
set_option autoImplicit false
namespace SharedBoundTest
open Sinter.Frontend Sinter.Perceus
open Sinter.Frontend.EraseM.SharedBound

private def lit (n : Nat) := KExpr.lit (.natVal n)
private def nat := KExpr.const (.mkSimple "Nat") []
private def size (xs : KExpr) :=
  KExpr.mkApps (.const (.mkStr2 "Array" "size") []) [nat,xs]
private def arr := KExpr.mkApps (.const (.mkStr2 "Array" "push") []) [nat,.bvar 1,.bvar 0]
private def hi (n : KExpr) :=
  KExpr.mkApps (.const (.mkStr2 "Nat" "sub") []) [n,.bvar 0]

#guard (plan? arr [lit 0, size arr]).isSome
#guard (plan? arr [.bvar 2,lit 0,hi (size arr)]).isSome
#guard (plan? arr [lit 0, size (.bvar 1)]).isNone
#guard (plan? arr [lit 0, size (size arr)]).isNone
#guard (plan? arr [lit 0, lit 4]).isNone
#guard (plan? arr [size arr,lit 0]).isNone
#guard (plan? arr [lit 0, hi (size (.bvar 0))]).isNone
#guard match plan? arr [lit 0, hi (size arr)] with
  | none => false
  | some p => substBVar0 0 arr p.body == hi (size arr) && p.before == [lit 0]

private def fixture (same : Bool) : KEnv :=
  let bytes := KExpr.const (.mkSimple "ByteArray") []
  let byte := KExpr.const (.mkSimple "UInt8") []
  let values := KExpr.mkApps (.const (.mkStr2 "ByteArray" "push") []) [.bvar 1, .bvar 0]
  let bound := KExpr.app (.const (.mkStr2 "ByteArray" "size") []) (if same then values else .bvar 1)
  let term := KExpr.mkApps (.const (.mkStr2 "ByteArray" "extract") []) [values,lit 0,bound]
  let ty := KExpr.forallE .anonymous bytes (.forallE .anonymous byte bytes)
  {decls := [.defn (.mkSimple "sample") [] ty (.lam .anonymous bytes (.lam .anonymous byte term)) none]}

-- The original producer is evaluated once. For an explicitly different
-- bound the length read must continue to point at the original input.
private def inspect (same : Bool) : Bool := Id.run do
  let .ok (m,_) := compileKernelToAnf (fixture same) (.mkSimple "sample") | return false
  let [f] := m.funcs | return false
  let .letVal pushed (.runtimeCall (.bytes .push) [.var input,_])
      (.letVal n (.arrayLen source) next _) _ := f.body | return false
  let .letVal out (.runtimeCall (.bytes .extract) [.var a,.scalar 0,.var hi])
      (.ret (.var result)) _ := next | return false
  return source == (if same then pushed else input) && pushed == a && n == hi && out == result

#guard inspect true
#guard inspect false

private def accepts (dict : KExpr) (state : KExpr) (input : KExpr) :=
  let ty := KExpr.const (.mkSimple "Char") []
  let monad := KExpr.app (.const (.mkSimple "Except") []) nat
  let step := KExpr.lam .anonymous state (.lam .anonymous ty
    (KExpr.mkApps (.const (.mkStr2 "Except" "ok") []) [nat,state,.bvar 1]))
  let xs := KExpr.app (.const (.mkStr2 "String" "toList") []) input
  (EraseM.charFold? ({decls := []} : KEnv) [monad,dict,state,ty,step,lit 0,xs]).isSome

private def standard := KExpr.app (.const (.mkStr2 "Except" "instMonad") []) nat
#guard accepts standard nat (.bvar 0)
#guard !accepts (.bvar 1) nat (.bvar 0)
#guard !accepts standard nat (.app (.bvar 0) (lit 1))
#guard !accepts standard (.const (.mkSimple "UInt64") []) (.bvar 0)


-- Trace and process launchers can observe repeated evaluation.
private def countPush : AnfExp → Nat
  | .letVal _ (.runtimeCall (.bytes .push) _) k _ => 1 + countPush k
  | .letVal _ _ k _ => countPush k
  | _ => 0

private def pushes (process : Bool) : Nat := Id.run do
  let .ok (m,_,_) := eraseEntriesWith (fixture true) [("sample",.mkSimple "sample")]
      512 true false {} [] process | return 0
  let [f] := m.funcs | return 0
  return countPush f.body

#guard pushes false == 1
#guard pushes true == 2

end SharedBoundTest
