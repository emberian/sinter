/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.OleanArithmetic

set_option autoImplicit false
open Sinter Sinter.Frontend Sinter.Assurance Sinter.Perceus
open Sinter.Frontend.CicErasureSim (evalCicApp CicVal)

private def test (src : Source) (name : String) (cases : List (List Nat × Nat)) : IO Unit := do
  let entry := KName.mkSimple name
  let some pkg := Arithmetic.install src entry | throw (IO.userError s!"rejected {name}")
  for (xs,expected) in cases do
    unless pkg.checked.arity == xs.length do throw (IO.userError s!"arity mismatch for {name}")
    let some (.nat n) := evalCicApp 128 pkg.env entry (xs.map CicVal.nat)
      | throw (IO.userError s!"no source result for {name}")
    let vs := xs.map PureVal.nat
    let some v := evalPureModule 128 pkg.module vs
      | throw (IO.userError s!"no ANF result for {name}")
    let .ok (rv,h) := RcSound.evalRcModule 512 pkg.rc vs
      | throw (IO.userError s!"RC failure for {name}")
    unless n == expected && v.nat? == some expected &&
        h.payload? rv == some (NatPayload.encode expected) do
      throw (IO.userError s!"wrong result for {name} {xs}")
  IO.println s!"checked {name}, {cases.length} calls"

def main (args : List String) : IO Unit := do
  let [file,dir] := args | throw (IO.userError "expected an input module and output directory")
  let src := Source.olean (← IO.FS.readBinFile file)
  let pairs := [(0,0),(7,3),(3,7),(2^62-1,1),(2^125+99,2^63+1)]
  let calls := fun (fn : Nat → Nat → Nat) => pairs.map fun (a,b) => ([a,b],fn a b)
  test src "plus" (calls Nat.add)
  test src "minus" (calls Nat.sub)
  test src "times" (calls Nat.mul)
  test src "mixed" (calls fun x y => (x*y+7)*(x-y))
  test src "repeated" (calls fun x y => x*x+y*y)
  test src "shared" (calls fun x y => (x*y)+(x*y))
  test src "chain" [([3,4,5],126),([2^40,2^40,2^120],2^81+2^201)]
  test src "swap" (calls fun x y => y-x)
  test src "offset" [([0],2^64),([2^126],2^126+2^64)]
  test src "three" [([3,4,5],35),([2^40,2^40,2^120],2^161)]
  test src "shadow" (calls Nat.mul)
  test src "viaOther" (calls Nat.sub)
  for name in ["unrelated","missing"] do
    if (Arithmetic.install src (.mkSimple name)).isSome then
      throw (IO.userError s!"false match on {name}")
  -- A supplied declaration defeats even the usual dictionary name.
  let entry := KName.mkSimple "plus"
  let some env := src.read entry | throw (IO.userError "missing module")
  let nat := KExpr.const (.mkSimple "Nat") []
  let ty := KExpr.app (.const (.mkSimple "Add") [.zero]) nat
  let instanceName := KName.mkSimple "instAddNat"
  let value := KExpr.mkApps (.const (.mkStr2 "Add" "mk") [.zero])
    [nat,.const (.mkStr2 "Nat" "sub") []]
  let replaced := KDecl.defn instanceName [] ty value none
  test (.kernel {env with decls := replaced :: env.decls}) "plus" (calls Nat.sub)
  let hidden := KDecl.opaqueDecl instanceName [] ty none
  let bad := {env with decls := hidden :: env.decls}
  if (evalCicApp 64 bad entry [.nat 7,.nat 3]).isSome ||
      (compileKernelToAnf bad entry).toOption.isSome then
    throw (IO.userError "a hidden dictionary was replaced by addition")
  for name in ["plus","shadow","chain"] do
    let some pkg := Arithmetic.install src (.mkSimple name)
      | throw (IO.userError s!"no package for {name}")
    let some ⟨b,_⟩ := buildNumericImages (optimized pkg.rc)
      | throw (IO.userError s!"image construction failed for {name}")
    IO.FS.writeBinFile (dir ++ "/" ++ name) b.elf
  IO.println "PASS standalone arithmetic, dictionary precedence and boxed results"
