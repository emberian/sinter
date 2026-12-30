/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.LeanExpr
import Sinter.Runtime.Allocator
import Sinter.Builtins

open Sinter.Frontend Sinter.Ir Sinter.Runtime

private def wrapper (op : String) (arity : Nat) : KDecl :=
  let word := KExpr.const (KName.mkSimple "UInt64") []
  let name := KName.mkStr3 "Sinter" "Builtins" op
  let xs := (List.range arity).reverse.map KExpr.bvar
  let body := KExpr.mkApps (.const name []) xs
  let vars := (List.range arity).map (fun i => KName.mkSimple s!"x{i}")
  .defn (KName.mkSimple op) [] (vars.foldr (fun n t => .forallE n word t) word)
    (vars.foldr (fun n e => .lam n word e) body) none

private def matchesOp (name : String) : SinterSlot → Bool
  | .atomicLoad64 _ _ .acquire .. => name == "atomicLoadU64"
  | .atomicStore64 _ .release .. => name == "atomicStoreU64"
  | .atomicCas64 _ _ .acqRel .. => name == "atomicCasU64"
  | .atomicRmw64 .add64 _ _ .acqRel .. => name == "atomicFetchAddU64"
  | .atomicRmw64 .or64 _ _ .acqRel .. => name == "atomicFetchOrU64"
  | .atomicFence _ .seqCst _ => name == "atomicFenceSeqCst"
  | _ => false

def main : IO Unit := do
  let cases : List (String × Nat) := [("atomicLoadU64",1),("atomicStoreU64",2),
    ("atomicCasU64",3),("atomicFetchAddU64",2),("atomicFetchOrU64",2),("atomicFenceSeqCst",1)]
  for (name,n) in cases do
    let env : KEnv := { decls := [wrapper name n] }
    let .ok m := compileKernelToMachSsa env (KName.mkSimple name) runtimeFuncs
      | throw (IO.userError s!"cannot lower {name}")
    let f := m.funcs[m.entryFunc.toNat]!
    unless checkFuncWf m.funcs f && (f.decodeAllSlots.getD []).any (matchesOp name) do
      throw (IO.userError s!"missing hardware operation for {name}")
  IO.println "Lean frontend atomic builtins passed"
