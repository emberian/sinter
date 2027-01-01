-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.LeanExpr
set_option autoImplicit false
namespace SparseRecTest
open Sinter.Frontend Sinter.Assurance

private def natTy := KExpr.const (.mkSimple "Nat") []
private def arr (a b : KExpr) := KExpr.forallE .anonymous a b
private def fn := arr natTy natTy
private def cont := arr fn natTy
private def lam (a b : KExpr) := KExpr.lam .anonymous a b

private def zeroArm := lam fn (.app (.bvar 0) (.lit (.natVal 7)))
private def arg := lam natTy (.bvar 0)
private def step (body : KExpr) := lam natTy (lam cont (lam fn body))
private def pick := step (.app (.bvar 0) (.bvar 2))
private def recur := step (.app (.bvar 1) (.bvar 0))
private def detect (s : KExpr) := natCaseStep? (fun _ => false) zeroArm s [arg]

-- The predecessor moves one slot, the inner lambda's argument stays put.
#guard detect pick == some (lam natTy (lam fn (.app (.bvar 0) (.bvar 1))))
#guard (detect recur).isNone
#guard (detect (step (lam natTy (.bvar 2)))).isNone
#guard (detect (step (.letE .anonymous natTy (.bvar 1) (.bvar 0)))).isNone
#guard (detect (step (.proj (.mkSimple "Pair") 0 (.bvar 1)))).isNone
#guard (detect (lam natTy (lam cont (lam (.bvar 0) (.lit (.natVal 8)))))).isNone
#guard (natCaseStep? (fun _ => false) (.fvar .anonymous) pick [arg]).isNone
#guard (natCaseStep? (fun _ => false) zeroArm pick []).isNone
#guard (natCaseStep? (fun _ => false) zeroArm pick [arg,arg]).isNone
#guard (natCaseStep? (fun _ => false) zeroArm pick [.fvar .anonymous]).isNone
#guard (natCaseStep? (fun _ => true) zeroArm pick [arg]).isNone

private def fixture (s : KExpr) : KEnv :=
  let body := KExpr.mkApps (.const (.mkStr2 "Nat" "rec") [])
    [lam natTy cont,zeroArm,s,.bvar 0,arg]
  {decls := [.defn (.mkSimple "sample") [] fn (lam natTy body) none]}

-- Inspect the actual frontend output. On success there is no closure
-- or join loop, only a predecessor on the positive branch.
private def lowered : Bool := Id.run do
  let .ok (m,_) := compileKernelToAnf (fixture pick) (.mkSimple "sample") | return false
  let [f] := m.funcs | return false
  let .letVal t (.runtimeCall (.numeric .lt) [.scalar 0,.var x])
      (.ifScalar (.var test) yes (.ret (.scalar 7))) _ := f.body | return false
  let .letVal p (.runtimeCall (.numeric .sub) [.var y,.scalar 1]) (.ret (.var pred)) _ :=
    yes | return false
  return t == test && x == y && p == pred

#guard lowered

-- The recursive fixture still needs its loop.
#guard match compileKernelToAnf (fixture recur) (.mkSimple "sample") with
  | .ok (m,_) => m.funcs.any fun f => (f.body matches .jp ..)
  | _ => false

end SparseRecTest
