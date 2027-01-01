-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.ObservationFoldWorker
namespace FoldWorkerTest
open Sinter.Perceus ObservationFoldWorker
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4500000

private def word := SlotRep.rawWord 32
private def node (x : Nat) (a b : AnfAtom) : AnfExp :=
  .letVal x (.ctorBox 1 [a,b]) (.ret (.var x))

-- The children receive distinct seeds. If the last argument controls the
-- second recursion, deleting it would invalidate termination and the answer.
private def tree (influence : Bool) : AnfFunDecl :=
  {name := "build", nextFreshId := 8, params := [(0,.owned),(1,.owned)]
   signature := {slots := [(0,word,false),(1,word,false)]}
   body := .ifScalar (.var 1)
     (.letVal 2 (.prim .sub (.var 1) (.scalar 1))
       (.letVal 3 (.directCall 1 [.var 0,.var 2]) (
         .letVal 4 (.prim .add (.var 0) (.scalar 1))
           (.letVal 5 (.directCall 1 [.var 4,if influence then .var 0 else .var 2])
             (node 6 (.var 3) (.var 5))) word)) word)
     (node 7 (.scalar 0) (.scalar 0))}

private def query (g : Nat) (both : Bool) : AnfFunDecl :=
  let last := if both then
      AnfExp.letVal 5 (.directCall g [.var 2])
        (.letVal 6 (.prim .add (.var 4) (.var 5)) (.ret (.var 6)) word) word
    else .ret (.var 4)
  {name := "query", nextFreshId := 7,params := [(0,.owned)],signature := {result := word}
   body := .cases 0 [.mk 0 true [] (.ret (.scalar 0)), .mk 1 false [1,2]
     (.letVal 3 (.directCall g [.var 1])
       (.letVal 4 (.prim .add (.var 3) (.scalar 1)) last word) word)] none}

private def ask (g : Nat) (legacy := false) : AnfFunDecl :=
  {name := "client",params := []
   signature := if legacy then {} else {result := word}
   body := .letVal 0 (.directCall 1 [.scalar 10,.scalar 2])
     (.letVal 2 (.directCall g [.var 0]) (.ret (.var (if legacy then 0 else 2))) word)}
private def m : AnfModule :=
  ⟨[ask 2,tree false,query 2 true,query 3 false,ask 3,ask 2 true],0⟩
private def before (i : Nat) := evalPureModule 100 {m with entryFunc := i} []
private def after (i : Nat) := evalPureModule 100 {(run m) with entryFunc := i} []

#guard
    (let ps := (run m).funcs.drop 6
     ps.length == 2 && ps.all (fun p => p.params.map Prod.fst == [1] && (Inline.edges p.body).length == 1) &&
     match before 0, after 0, before 4, after 4 with
     | some (.scalar 7),some (.scalar 7),some (.scalar 3),some (.scalar 3) => true
     | _,_,_,_ => false)

#guard
    (match before 5,after 5 with
     | some a@(.ctor 1 _), some b => a == b && Inline.edges (run m).funcs[5]!.body == [1,2]
     | _,_ => false)

#guard
    (let ds := m.funcs.toArray.set! 1 (tree true)
     (derive? ds ⟨1,2⟩ 6).any fun p => p.inputSlots == [0,1] &&
       (Inline.edges p.worker.body).length == 2)

#guard
    (let p := tree false
     let effect := {p with body := .letVal 12 (.runtimeCall (.literal [7]) []) p.body}
     let bad := {(query 2 true) with body := .cases 0 [
       .mk 0 true [] (.ret (.scalar 0)),.mk 1 false [1,2] (.ret (.var 1))] none}
     (derive? (m.funcs.toArray.set! 1 effect) ⟨1,2⟩ 6).isNone &&
       (derive? (m.funcs.toArray.set! 2 bad) ⟨1,2⟩ 6).isNone)
-- Higher-order input can reach an arbitrary code index. A table
-- extension cannot expose a private worker to such a continuation.
#guard let openRow : AnfFunDecl := {name := "indirect", params := [(0,.owned)],
                                    body := .letVal 1 (.applyN (.var 0) []) (.ret (.var 1))}
       let openTable := {m with funcs := m.funcs ++ [openRow]}
       (run openTable).funcs.length == openTable.funcs.length

end FoldWorkerTest
