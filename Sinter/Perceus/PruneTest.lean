-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Prune

set_option autoImplicit false
namespace Sinter.Perceus.PruneTest

private def decl (b : AnfExp) (ps : List Nat := []) : AnfFunDecl :=
  {name := "f", params := ps.map (·,.owned), body := b}

private def dead := decl (.ret (.scalar 7))
private def ident := decl (.ret (.var 0)) [0]

-- Slot 2 is not reachable from the entry. Both names must keep it.
private def multi : AnfModule :=
  ⟨[dead,dead,decl (.tailCall 4 [.scalar 29]),dead,ident,
    decl (.jp 0 [] (.letVal 2 (.directCall 4 [.scalar 42]) (.ret (.var 2))) (.jmp 0 []))],5⟩

set_option maxRecDepth 16384 in
theorem roots :
    let (m,names) := pruneUnreachableAnf multi [("a",2),("b",2)]
    m.funcs.length = 3 ∧ names = [("a",0),("b",0)] ∧
    (evalPureModule 16 m [] == some (.scalar 42)) = true ∧
    (evalPureModule 16 {m with entryFunc := 0} [] == some (.scalar 29)) = true := by decide +kernel

private def closure (call : Bool) : AnfModule :=
  let use := if call then AnfExp.letVal 1 (.applyN (.var 0) [.scalar 51]) (.ret (.var 1))
    else .ret (.var 0)
  ⟨[dead,ident,dead,decl (.letVal 0 (.mkPap 1 1 []) use)],3⟩

set_option maxRecDepth 16384 in
theorem pap_only_edge :
    let m := (pruneUnreachableAnf (closure true) []).1
    let n := (pruneUnreachableAnf (closure false) []).1
    m.funcs.length = 2 ∧ (evalPureModule 16 m [] == some (.scalar 51)) = true ∧
    n.funcs.length = 2 ∧ (evalPureModule 16 n [] == some (.pap 1 1 [])) = true := by decide +kernel

-- Even without syntactic references, slot 1 is callable by this argument.
private def external : AnfModule :=
  ⟨[decl (.letVal 1 (.applyN (.var 0) [.scalar 83]) (.ret (.var 1))) [0],ident],0⟩

set_option maxRecDepth 16384 in
theorem supplied_pap :
    let m := (pruneUnreachableAnf external []).1
    m.funcs.length = 2 ∧ (evalPureModule 16 m [.pap 1 1 []] == some (.scalar 83)) = true := by decide +kernel

-- The numeric target is observable even if the caller cannot inject a PAP.
-- Moving slot 3 to slot 1 would change the interpreter's returned value.
private def escaping : AnfModule :=
  ⟨[decl (.letVal 0 (.mkPap 3 1 []) (.ret (.var 0))),dead,dead,ident],0⟩

set_option maxRecDepth 16384 in
theorem high_pap :
    (evalPureModule 16 (pruneUnreachableAnf escaping []).1 [] == some (.pap 3 1 [])) = true :=
  by decide +kernel

end Sinter.Perceus.PruneTest
