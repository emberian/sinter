-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Structured
import Sinter.Perceus.Optimize

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

namespace Sinter.Perceus.Structured.Test
open Sinter.Core Specialize GaloisFixpoint.Demand

private def exampleModule (body : AnfExp) : AnfModule :=
  ⟨[{name := "entry",params := [(0,.owned)],body}],0⟩

private def edge (t : UInt16) (args : List AnfAtom) : AnfExp :=
  .letVal 8 (.ctorBox t args) (.jmp 7 [.var 8])

private def pair := exampleModule (.jp 7 [1]
  (.cases 1 [.mk 0 false [2,3] (.letVal 4 (.prim .add (.var 2) (.var 3)) (.ret (.var 4)))] none)
  (.ifScalar (.var 0) (edge 0 [.var 0,.scalar 2]) (edge 0 [.scalar 10,.scalar 32])))

private def opt := exampleModule (.jp 7 [1]
  (.cases 1 [.mk 0 true [] (.ret (.scalar 9)),.mk 1 false [2] (.ret (.var 2))] none)
  (.ifScalar (.var 0) (edge 1 [.var 0]) (.jmp 7 [.scalar 0])))

private def two := exampleModule (.jp 7 [1]
  (.cases 1 [.mk 0 false [2] (.ret (.var 2)),.mk 1 false [3] (.ret (.var 3))] none)
  (.ifScalar (.var 0) (edge 1 [.var 0]) (edge 0 [.scalar 9])))

theorem join_allocations :
    (count (run pair)).box = 0 ∧ rcMeasure pair 40 = some (42,1) ∧
    rcMeasure (run pair) 40 = some (42,0) ∧ rcMeasure (run pair) 0 = some (42,0) ∧
    rcMeasure opt 42 = some (42,1) ∧ rcMeasure (run opt) 42 = some (42,0) ∧
    rcMeasure (run opt) 0 = some (9,0) ∧ rcMeasure (run two) 42 = some (42,0) ∧
    rcMeasure (run two) 0 = some (9,0) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def mixed := exampleModule (.jp 7 [1]
  (.cases 1 [.mk 0 false [2] (.ret (.var 2))] (some (.ret (.scalar 99))))
  (.ifScalar (.var 0) (edge 0 [.var 0]) (edge 1 [.scalar 9])))

private def escape := exampleModule (.jp 7 [1]
  (.cases 1 [.mk 0 false [2] (.ret (.var 1))] none) (edge 0 [.var 0]))

theorem refusal :
    (count (run mixed)).box = 2 ∧ (count (run escape)).box = 1 ∧
    evalPureModule 32 (run mixed) [.scalar 0] = some (.scalar 99) :=
  ⟨rfl,rfl,rfl⟩

private def cross := exampleModule (.letVal 1 (.ctorBox 3 [.var 0])
  (.letVal 2 (.atom (.scalar 7)) (.ifScalar (.var 0)
    (.ifScalar (.var 0) (.letVal 3 (.projField 1 0) (.ret (.var 3))) (.ret (.scalar 99)))
    (.cases 1 [.mk 3 false [4] (.ret (.var 4))] none))))

private def shadow := exampleModule (.letVal 1 (.ctorBox 3 [.var 0])
  (.letVal 0 (.atom (.scalar 9)) (.letVal 2 (.projField 1 0) (.ret (.var 2)))))

theorem path_facts :
    (count (run cross)).box = 0 ∧ rcMeasure (run cross) 42 = some (42,0) ∧
    evalPureModule 32 (run shadow) [.scalar 42] = some (.scalar 42) :=
  ⟨rfl,rfl,rfl⟩

private def dead := exampleModule (.letVal 31 (.atom (.var 0)) (
  .letVal 32 (.ctorBox 0 [.var 31]) (
  .letVal 33 (.projField 32 0) (
  .letVal 63 (.mkPap 0 2 [.var 33]) (
  .letVal 64 (.prim .add (.scalar 2) (.scalar 5)) (.ret (.var 0)))))))

private def fault := exampleModule (.letVal 1 (.prim .mul (.var 0) (.scalar 1))
  (.ret (.scalar 42)))

theorem dead_chain :
    (run dead).funcs[0]!.body = .ret (.var 0) ∧
    evalPureModule 32 (run fault) [.ctor 0 []] = none ∧
    evalPureModule 32 (run fault) [.scalar 0] = some (.scalar 42) :=
  ⟨rfl,rfl,rfl⟩

private def fused := exampleModule (.letVal 1 (.ctorBox 1 [.var 0]) (
  .cases 1 [.mk 0 true [] (.ret (.scalar 0)), .mk 1 false [2] (.ret (.var 2))] none))

theorem fusion_alone :
    let m := (Pass.build {pre := deforest}).run fused
    (count m).box = 0 ∧ rcMeasure m 42 = some (42,0) :=
  ⟨rfl,rfl⟩

theorem lanes :
    let w := add #[] [0,31,31,32,63,64]
    w.size = 3 ∧ get w 0 = .once ∧ get w 31 = .many ∧ get w 32 = .once ∧
    get (erase w 63) 63 = .absent ∧ get (erase w 63) 64 = .once ∧
    get (union false w w) 32 = .once ∧ get (union true w w) 32 = .many ∧
    get (backEdge w) 64 = .many := by decide +kernel

private def loop : AnfExp := .jp 7 [2]
  (.ifScalar (.var 2) (.jmp 7 [.scalar 0]) (.ret (.var 0))) (.jmp 7 [.scalar 1])

theorem loop_demand :
    let a := (Pass.walk {demand := true} 10 {} loop).uses
    a.map (fun w => (get w.1 0,get w.1 2)) = some (.many,.absent) := by decide +kernel

private def words := exampleModule (.letVal 1 (.prim .mul (.var 0) (.scalar 8))
  (.letVal 2 (.prim .div (.var 1) (.scalar 4))
  (.letVal 3 (.prim .mod (.var 2) (.scalar 16)) (.ret (.var 3)))))

theorem exact_words : (run words).funcs[0]!.body =
    .letVal 1 (.prim .shl (.var 0) (.scalar 3)) (
    .letVal 2 (.prim .lshr (.var 1) (.scalar 2)) (
    .letVal 3 (.prim .bitAnd (.var 2) (.scalar 15)) (.ret (.var 3)))) := rfl

private def masks := exampleModule (
  .letVal 1 (.prim .mask8 (.var 0) (.scalar 0)) (
  .letVal 2 (.prim .mask8 (.var 0) (.scalar 0)) (
  .letVal 3 (.prim .bitXor (.var 1) (.var 2)) (
  .letVal 4 (.prim .mask8 (.var 3) (.scalar 0)) (.ret (.var 4))))))

theorem common_range : (run masks).funcs[0]!.body =
    .letVal 1 (.prim .mask8 (.var 0) (.scalar 0)) (
    .letVal 2 (.prim .mask8 (.var 0) (.scalar 0)) (
    .letVal 3 (.prim .bitXor (.var 1) (.var 2)) (
    .letVal 4 (.atom (.var 3)) (.ret (.var 4))))) := rfl

private def branch (Γ : FactCtx) : AnfExp → Option AnfExp
  | .ifScalar (.scalar 0) _ b => some b
  | _ => none

private theorem branch_ok : Pass.Sound branch := by
  intro Γ e o he ds ρ js _ n
  unfold branch at he
  split at he <;> try contradiction
  cases he
  rw [CallArity.eIf,evalPureAtom]
  exact (Pass.refl _ _ _ _ n).left

private def composed :=
  let top := Pass.contextualTopDown branch branch_ok
  let bottom := Pass.contextualBottomUp branch branch_ok
  Pass.iter 2 (top >>> bottom)

private def wide : AnfFunDecl := {
  name := "wide", params := (List.range 6).map (·,BorrowMode.owned)
  body := .ifScalar (.scalar 0) (.ret (.scalar 0)) (.ret (.var 4))
  signature := {slots := [(4,.rawWord 64,false),(7,.scannedPtr 1,false),(0,.tagged63,false)]}
  nextFreshId := 42 }

theorem compose_and_preserve_layout :
    (composed.run ⟨[wide],0⟩).funcs = [{wide with body := .ret (.var 4)}] := rfl

private def missing := exampleModule (
  .letVal 1 (.ctorBox 0 [.var 0]) (
  .letVal 2 (.projField 1 3) (.ret (.var 0))))

theorem invalid_projection_still_fails :
    evalPureModule 32 (run missing) [.scalar 42] = none := rfl

theorem mixed_payload_abi :
    let m := {two with funcs := two.funcs.map fun d =>
      {d with signature := {slots := [(3,.rawWord 64,true)]}}}
    (count (run m)).box = 2 := rfl

end Sinter.Perceus.Structured.Test
