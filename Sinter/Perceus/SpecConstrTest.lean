-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Frontend.Specialize

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

namespace Sinter.Perceus.SpecConstr
open Specialize

/-- The seed arrives by direct call. The back edge goes through a let
between construction and transfer. Both the flag and pair are scrutinized. -/
def pairLoop (escape := false) (direct := false) : AnfModule :=
  let edge := if direct then
      AnfExp.letVal 9 (.directCall 1 [.var 8,.var 7,.scalar 1]) (.ret (.var 9))
    else .tailCall 1 [.var 8,.var 7,.scalar 1]
  let step := AnfExp.letVal 6 (.prim .add (.var 3) (.var 4)) (
    .letVal 7 (.ctorBox 9 [.var 6,.var 4]) (
    .letVal 8 (.prim .sub (.var 0) (.scalar 1)) edge))
  let done := AnfExp.ret (.var (if escape then 1 else 3))
  let loop := AnfExp.ifScalar (.var 2)
    (.cases 1 [.mk 9 false [3,4] (.ifScalar (.var 0) step done)] none) (.ret (.scalar 0))
  ⟨[{ name := "start", params := [(0,.owned)]
      body := .letVal 1 (.ctorBox 9 [.scalar 2,.scalar 10])
        (.letVal 2 (.directCall 1 [.var 0,.var 1,.scalar 1]) (.ret (.var 2))) },
    { name := "go", params := [(0,.owned),(1,.owned),(2,.owned)], body := loop }],0⟩

def tight (direct : Bool) : Bool :=
  let m := specConstr (pairLoop false direct)
  match m.funcs with
  | [entry,_,w] =>
    let seed := match entry.body with
      | .letVal _ (.directCall 2 [.var 0,.scalar 2,.scalar 10]) _ => true
      | _ => false
    let loop := match w.body with
      | .ifScalar (.var 0) (.letVal _ (.prim .add ..) (.letVal _ (.prim .sub ..) next)) _ =>
        match next with
        | .tailCall 2 [.var 8,.var 6,.var _] => !direct
        | .letVal _ (.directCall 2 [.var 8,.var 6,.var _]) _ => direct
        | _ => false
      | _ => false
    seed && loop && w.name == "$sc_go" && w.params.length == 3 && (count m).box == 0
  | _ => false

theorem pair_workers :
    tight false = true ∧ tight true = true ∧
    evalPureModule 64 (pairLoop false false) [.scalar 4] = some (.scalar 42) ∧
    evalPureModule 64 (specConstr (pairLoop false true)) [.scalar 4] = some (.scalar 42) ∧
    rcMeasure (specConstr (pairLoop false false)) 4 = some (42,0) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- #tooth. Returning the intact box on the cold exit requires a physical
value, even if every hot use is a case split. -/
theorem tooth_escape_refused :
    (specConstr (pairLoop true false)).funcs.length = 2 ∧
    evalPureModule 64 (specConstr (pairLoop true false)) [.scalar 4] =
      some (.ctor 9 [.scalar 42,.scalar 10]) :=
  ⟨rfl,rfl⟩

def joinLoop (mixed := false) : AnfModule :=
  let step := AnfExp.letVal 4 (.prim .add (.var 3) (.scalar 10)) (
    .letVal 5 (.ctorBox (if mixed then 2 else 1) [.var 4]) (
    .letVal 6 (.prim .sub (.var 1) (.scalar 1)) (.jmp 0 [.var 6,.var 5])))
  let body := AnfExp.cases 2 [.mk 1 false [3]
    (.ifScalar (.var 1) step (.ret (.var 3)))] (some (.ret (.scalar 7)))
  ⟨[{name := "join",params := [(0,.owned)]
     body := .letVal 7 (.ctorBox 1 [.scalar 2]) (
       .jp 0 [1,2] body (.jmp 0 [.var 0,.var 7]))}],0⟩

theorem join_worker :
    let raw := joinLoop false
    let opt := specConstr raw
    (count opt).box = 0 ∧ rcMeasure opt 4 = some (42,0) ∧
    (count (Sinter.Frontend.Specialize.compileAnf raw).1).box = 0 ∧
    (count (Sinter.Frontend.Specialize.optimizeEntries raw [("loop",0)]).1).box = 0 ∧
    (match opt.funcs[0]!.body with
     | .jp 0 [1,_] (.ifScalar (.var 1) _ _) (.jmp 0 [.var 0,.scalar 2]) => true
     | _ => false) = true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- #tooth. A differently tagged back edge cannot use the specialized join. -/
theorem tooth_mixed_join :
    (count (specConstr (joinLoop true))).box = 2 ∧
    evalPureModule 64 (specConstr (joinLoop true)) [.scalar 4] = some (.scalar 7) :=
  ⟨rfl,rfl⟩

/-- Nested constructor growth never grows the worker signature. The
inner box still has to be passed as a real value. -/
def nestedSome : AnfModule :=
  ⟨[{name := "nest", params := [(0,.owned)]
     body := .cases 0 [.mk 1 false [1] (
       .letVal 2 (.ctorBox 1 [.var 1]) (
       .letVal 3 (.ctorBox 1 [.var 2]) (.tailCall 0 [.var 3])))] none }],0⟩

theorem tooth_nested_growth :
    let m := specConstr nestedSome
    m.funcs.length = 2 ∧ m.funcs[1]!.params.length = 1 ∧
    (match m.funcs[1]!.body with
     | .letVal 2 (.ctorBox 1 [_]) (.tailCall 1 [.var 2]) => true
     | _ => false) = true :=
  ⟨rfl,rfl,rfl⟩

def flags : AnfModule :=
  let f : AnfFunDecl := {
    name := "test", params := [(0,.owned)]
    body := .ifScalar (.var 0) (.ret (.scalar 1)) (.ret (.scalar 0)) }
  ⟨f :: (List.range 10).map (fun n =>
    {name := "flag",params := [],body := .tailCall 0 [.scalar n.toUInt64]}),1⟩

/-- #tooth. The ninth distinct incoming constant retains the generic ABI. -/
theorem tooth_ninth :
    let m := specConstr flags
    m.funcs.length = 19 ∧ m.funcs[12]!.params = [] ∧
    evalPureModule 16 m [] = some (.scalar 0) ∧
    (match m.funcs[9]!.body with | .tailCall 0 [.scalar 8] => true | _ => false) = true :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- #tooth. A malformed original edge or an input closure could address a
new worker at the old table boundary. Neither table may grow. -/
theorem tooth_open_table :
    let bad : AnfFunDecl := {
      name := "indirect", params := [(0,.owned)]
      body := .letVal 1 (.applyN (.var 0) []) (.ret (.var 1))}
    let base := (pairLoop false false).funcs
    let m := specConstr ⟨base ++ [bad],2⟩
    m.funcs.length = 3 ∧ evalPureModule 32 m [.pap 3 0 []] = none ∧
    (specConstr ⟨base ++ [{bad with body := .tailCall 3 []}],2⟩).funcs.length = 3 ∧
    (specConstr ⟨base,2⟩).funcs.length = 2 :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- A second constructor travels through an ordinary parameter. The
scrutinized box is passed via an alias and a non-tail call. -/
def partialPattern : AnfModule :=
  ⟨[{name := "caller",params := []
     body := .letVal 0 (.ctorBox 2 [.scalar 1]) (
       .letVal 1 (.ctorBox 1 [.scalar 42]) (
       .letVal 2 (.atom (.var 1)) (
       .letVal 3 (.directCall 1 [.var 0,.var 2]) (.ret (.var 3)))))},
    {name := "callee",params := [(0,.owned),(1,.owned)]
     body := .cases 1 [.mk 1 false [2] (.ret (.var 0))] none}],0⟩

theorem tooth_keep_ordinary :
    let m := specConstr partialPattern
    m.funcs.length = 3 ∧ (count m).box = 1 ∧
    evalPureModule 32 m [] = some (.ctor 2 [.scalar 1]) ∧
    (match m.funcs[0]!.body with
     | .letVal 0 (.ctorBox 2 _) (.letVal _ (.directCall 2 [.var 0,.scalar 42]) _) => true
     | _ => false) = true :=
  ⟨rfl,rfl,rfl,rfl⟩

/-- #tooth. A scalar arm with fields is not a match. The default must
be selected when the only other tag is boxed. -/
def scalarCases : AnfModule :=
  ⟨[{name := "caller",params := [],body := .tailCall 1 [.scalar 2]},
    {name := "scalar",params := [(0,.owned)]
     body := .cases 0 [.mk 2 true [1] (.ret (.scalar 0)),.mk 2 false [] (.ret (.scalar 1))]
       (some (.ret (.scalar 42)))}],0⟩

theorem tooth_scalar_default :
    let m := specConstr scalarCases
    m.funcs[2]!.params = [] ∧
    (match m.funcs[2]!.body with | .ret (.scalar 42) => true | _ => false) = true ∧
    evalPureModule 16 m [] = some (.scalar 42) :=
  ⟨rfl,rfl,rfl⟩

/-- #tooth. A duplicate formal would overwrite the first field at entry.
An outer captured atom cannot be overwritten by a new field either. -/
theorem tooth_capture :
    ready [] [1] [.box 1 [5,6]] = true ∧
    ready [] [1] [.box 1 [5,5]] = false ∧
    ready [(0,.atom (.var 6))] [1] [.box 1 [5,6]] = false ∧
    flatten [(0,.box 1 [.var 6])] [.box 1 [5,6]] [.var 0] = none :=
  ⟨rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms tooth_keep_ordinary
#trjitt_verify_axioms tooth_scalar_default
#trjitt_verify_axioms tooth_capture
#trjitt_verify_axioms pair_workers
#trjitt_verify_axioms tooth_escape_refused
#trjitt_verify_axioms join_worker
#trjitt_verify_axioms tooth_mixed_join
#trjitt_verify_axioms tooth_nested_growth
#trjitt_verify_axioms tooth_ninth
#trjitt_verify_axioms tooth_open_table

end Sinter.Perceus.SpecConstr
