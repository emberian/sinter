/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf

open Sinter.Perceus Sinter.Ir

private def spine (n : Nat) : AnfFunDecl :=
  let ps := List.range 24
  let tail := AnfExp.tailCall 0 (ps.map AnfAtom.var)
  let body := (List.range n).foldr (fun i b =>
    .letVal (i+24) (.prim .add (.var (i+23)) (.scalar 1)) b) tail
  {name := "spine", params := ps.map (·,BorrowMode.owned), body}

private def branches (n : Nat) : AnfFunDecl :=
  let last := AnfExp.ret (.var 0)
  let body := (List.range n).foldr (fun i b =>
    .ifScalar (.var 0) (.letVal 0 (.atom (.scalar i.toUInt64)) last) b) last
  {name := "branches", params := [(0,.borrowed)], body}

def main (args : List String) : IO Unit := do
  let [kind,n,output] := args | throw (IO.userError "expected kind, size, output")
  let some size := n.toNat? | throw (IO.userError "expected Nat")
  let d := if kind == "spine" then spine size else branches size
  let start ← IO.monoNanosNow
  let rc := perceusCompileDecl [d] d (size+16) true
  let mid ← IO.monoNanosNow
  let f := lowerAnfDecl (Array.replicate 7 default) rc (2*size+32) (decls := [d])
  let stop ← IO.monoNanosNow
  IO.println s!"{kind} n={n} rc_ns={mid-start} ssa_ns={stop-mid} regs={f.numRegs} blocks={f.blocks.size} ops={f.numOps}"
  if f.numOps == 0 then throw (IO.userError f.name)
  IO.FS.writeBinFile output (f.opsSlab ++ f.argsSlab)
  IO.FS.writeFile (output ++ ".meta") (reprStr (f.blocks,f.regTypes,f.opExt))
