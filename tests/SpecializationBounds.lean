-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.LeanExpr
import Sinter.Runtime.Allocator

/-! Boundary controls for root charging, local join choices and relays. -/
set_option autoImplicit false
open Sinter Sinter.Perceus Sinter.Perceus.Specialize

private def row (n : String) (arity : Nat) (e : AnfExp) : AnfFunDecl :=
  {name := n, params := (List.range arity).map (·,.owned), body := e}

private def pad (ds : List AnfFunDecl) (n : Nat) : AnfModule :=
  ⟨ds ++ List.replicate (n-ds.length) (row "unused" 1 (.ret (.var 0))),0⟩

private def chain (n : Nat) : AnfModule :=
  ⟨(List.range (n-1)).map (fun i => row ("pass_" ++ toString i) 1 (.tailCall (i+1) [.var 0])) ++
    [row "stop" 1 (.ret (.var 0))],0⟩

private def callback : AnfModule :=
  let caller := AnfExp.letVal 2 (.directCall 1 [.var 1])
    (.letVal 3 (.projField 2 0) (.letVal 4 (.applyN (.var 0) [.var 3]) (.ret (.var 4))))
  let body := (List.range 10).foldr (fun i next =>
    AnfExp.letVal (i+1) (.prim .add (.var i) (.scalar 1)) next)
    (.letVal 11 (.ctorBox 0 [.var 10,.scalar 88]) (.ret (.var 11)))
  pad [row "apply" 2 caller, row "pair" 1 body, row "callback" 1 (.ret (.var 0))] 385

private def nest : Nat → AnfExp → AnfExp
  | 0,b => b
  | n+1,b =>
    let j := 100+n
    .jp j [] (nest n b) (.ifScalar (.var 0) (.jmp j []) (.jmp j []))

def main : IO Unit := do
  let get := AnfExp.letVal 5 (.projField 4 0) (.ret (.var 5))
  let send := AnfExp.letVal 3 (.ctorBox 0 [.var 0,.scalar 8]) (.jmp 8 [.var 3])
  let d := row "split" 1 (nest 3 (.jp 8 [4] get send))
  for n in [383,384,385] do
    unless (count (simplify (pad [d] n))).box == 0 do
      throw (IO.userError s!"dead rows changed join specialization at {n}")
  for aliases in [382,383,384] do
    let names := (List.range aliases).map (fun i => ("alias" ++ toString i,0))
    let (m,es) := Frontend.Specialize.optimizeEntries callback names
    unless es == names && (count m).calls == 0 do
      throw (IO.userError s!"public aliases changed worker selection at {aliases}")
    let some (.scalar 27) := evalPureModule 128 m [.pap 2 1 [],.scalar 17]
      | throw (IO.userError "open callback lost its original slot")
  for limit in [384,385] do
    let (opt,names) := Frontend.Specialize.optimizeEntries (chain 385) [("entry",0)] {maxWorkers := limit}
    let art := Frontend.lowerEntries opt names false Runtime.runtimeFuncs 256 false true
    unless art.managed.length == 1 && art.ssa.funcs.size == Runtime.runtimeFuncs.size + 1 do
      throw (IO.userError s!"residual forwarding chain at {limit}")
    let some (.scalar 17) := evalPureModule 32 ⟨art.managed,0⟩ [.scalar 17]
      | throw (IO.userError "relay changed entry result")
  IO.println "PASS specialization across alias, table and worker budget boundaries"
