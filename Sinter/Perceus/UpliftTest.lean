/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Frontend.Specialize
import Sinter.Perceus.Uplift

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
namespace Sinter.Perceus.Uplift.Test
open Sinter.Perceus.Specialize

def decl (name : String) (ps : List Nat) (body : AnfExp) : AnfFunDecl :=
  { name, params := ps.map (·,.owned), body }

def catDecl := decl "append" [0,1] (appendBody 1)
def assocM : AnfModule := ⟨[decl "assoc" [0,1,2] (assocBody 1 false),catDecl],0⟩
def buildM : AnfModule := ⟨[decl "build" [0,1] (buildBody 0 1),catDecl],0⟩

theorem chunk_example :
    let m := AnfModule.mk [decl "build" [0,1,7] (chunkBody 0 1),catDecl] 0
    let args := [PureVal.scalar 3,encode [3],encode [1,2]]
    (append? m.funcs 0).isSome = true ∧
    evalPureModule 128 m args = some (encode [3,1,2,1,2,1,2]) ∧
    evalPureModule 128 (upliftModule m) args = some (encode [3,1,2,1,2,1,2]) := ⟨rfl,rfl,rfl⟩

#trjitt_verify_axioms chunk_example

theorem append_examples :
    let x := encode [8,9]
    let y := encode [3,4]
    let vs := [x,y,encode [1]]
    let out := upliftModule buildM
    (append? assocM.funcs 0).isSome = true ∧
    (append? buildM.funcs 0).isSome = true ∧
    evalPureModule 64 (upliftModule assocM) vs = some (encode [8,9,3,4,1]) ∧
    evalPureModule 128 buildM [.scalar 4,x] = some (encode [8,9,3,2,1,0]) ∧
    evalPureModule 128 out [.scalar 4,x] = some (encode [8,9,3,2,1,0]) ∧
    evalPureModule 16 out [.scalar 0,.array []] = some (.array []) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- #tooth. Even an append-named helper with the right arity can
    return a different value. Neither rewrite may assume its semantics. -/
theorem tooth_append :
    let bogus := decl "append" [0,1] (.ret (.var 0))
    (append? (assocM.funcs.set 1 bogus) 0).isSome = false ∧
    (append? (buildM.funcs.set 1 bogus) 0).isSome = false := ⟨rfl,rfl⟩

def stages : Stages := [(2,.map .add 1),(3,.filter .mod 2 0),(4,.map .mul 3)]
def streamM (s : Sink := .fold .add) : AnfModule :=
  ⟨[decl "chain" [0,1,2] (pipeline 1 5 stages),decl "count" [0,1] (sourceBody 1 1)] ++
    stages.map (fun p => decl "stage" [0] (stageBody p.1 p.2)) ++
    [decl "consume" [0,1] (sinkBody 5 s)],0⟩

theorem scan_example :
    let m := streamM .length
    let src := decl "scan" [0,4,2] (fromList 2 5 stages.tail)
    let raw := AnfModule.mk (m.funcs.set 0 src) 0
    let args := [encode [1,2,3,4,5],nilV,nilV]
    (scan? raw.funcs 0).isSome = true ∧
    evalPureModule 128 raw args = some (.scalar 3) ∧
    evalPureModule 128 (upliftModule raw) args = some (.scalar 3) ∧
    evalPureModule 64 (upliftModule raw) [consV (.scalar 1) (.scalar 42),nilV,nilV] = none :=
  ⟨rfl,rfl,rfl,rfl⟩

#trjitt_verify_axioms scan_example

theorem stream_example :
    let m := streamM (.fold .add)
    let args := [PureVal.scalar 5,.scalar 0,.scalar 1]
    let out := upliftModule m
    (fuse? m.funcs 0).isSome = true ∧
    out.funcs[0]!.body = fused 0 1 stages (.fold .add) ∧
    evalPureModule 128 m args = some (.scalar 19) ∧
    evalPureModule 128 out args = some (.scalar 19) ∧
    evalPureModule 128 (upliftModule (streamM .collect)) [.scalar 5,.scalar 0,.scalar 0] =
      some (encode [6,12]) ∧
    evalPureModule 64 (upliftModule (streamM .length)) [.scalar 5,.scalar 0,.scalar 0] =
      some (.scalar 2) := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- #tooth. Reuse the first list as the final accumulator. All callees
    still match, but the first result escapes the chain. -/
def shared : AnfModule :=
  let m := streamM .collect
  let b := AnfExp.letVal 3 (.directCall 1 [.var 0,.var 1]) (
    .letVal 4 (.directCall 2 [.var 3]) (.tailCall 5 [.var 4,.var 3]))
  { m with funcs := m.funcs.set 0 (decl "chain" [0,1,2] b) }

theorem tooth_shared :
    (fuse? shared.funcs 0).isSome = false ∧
    (upliftModule shared).funcs[0]!.body = shared.funcs[0]!.body ∧
    evalPureModule 64 (upliftModule shared) [.scalar 2,.scalar 0,.scalar 0] =
      some (encode [1,2,0,1]) := ⟨rfl,rfl,rfl⟩

def spine (op : AnfPrimOp) (tree flip : Bool) : AnfModule :=
  let a := if flip then AnfAtom.var 3 else .var 1
  let b := if flip then AnfAtom.var 1 else .var 3
  let ps := if tree then [1,5,2] else [1,2]
  let body := AnfExp.cases 0 [.mk 0 true [] (.ret (.scalar 1)),
    .mk 1 false ps (.letVal 3 (.directCall 0 [.var 2]) (
      .letVal 4 (.prim op a b) (.ret (.var 4))))] none
  ⟨[decl "spine" [0] body],0⟩

def tree : PureVal := .ctor 1 [.scalar 3,encode [90],.ctor 1 [.scalar 5,nilV,nilV]]

theorem promoted :
    let m := spine .mul true true
    let out := upliftModule m
    out.funcs.length = 2 ∧ evalPureModule 64 m [tree] = some (.scalar 15) ∧
    evalPureModule 64 out [tree] = some (.scalar 15) ∧
    (upliftModule (spine .add false false)).funcs.length = 2 ∧
    (upliftModule (spine .bitAnd false true)).funcs.length = 2 ∧
    (upliftModule (spine .bitOr true false)).funcs.length = 2 ∧
    (upliftModule (spine .bitXor true true)).funcs.length = 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- #tooth. 10 - (4 - 1) = 7 whereas (10 - 4) - 1 = 5. -/
theorem tooth_subtraction :
    let m := spine .sub false false
    upliftModule m = m ∧
    evalPureModule 64 (upliftModule m) [encode [10,4]] = some (.scalar 7) ∧
    evalAnfPrim .sub (evalAnfPrim .sub 10 4) 1 = 5 ∧
    (upliftModule (spine .sub64 true true)).funcs.length = 1 := ⟨rfl,rfl,rfl,rfl⟩

/-- #tooth. A final worker combine costs an extra unit of depth. -/
theorem tooth_same_fuel :
    let m := spine .add false false
    let args := [encode [2]]
    evalPureModule 5 m args = some (.scalar 3) ∧
    evalPureModule 5 (upliftModule m) args = none ∧
    evalPureModule 6 (upliftModule m) args = some (.scalar 3) := ⟨rfl,rfl,rfl⟩

#trjitt_verify_axioms append_examples
#trjitt_verify_axioms tooth_append
#trjitt_verify_axioms stream_example
#trjitt_verify_axioms tooth_shared
#trjitt_verify_axioms promoted
#trjitt_verify_axioms tooth_subtraction
#trjitt_verify_axioms tooth_same_fuel
end Sinter.Perceus.Uplift.Test
