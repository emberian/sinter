-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Structured
import Sinter.Perceus.Optimize
import Sinter.Perceus.Prune

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

namespace Sinter.Perceus.Structured.Test
open Sinter.Core Specialize GaloisFixpoint.Demand

-- Preserve the foundation's exact intermediate shapes. Full pipeline
-- regressions follow below, including the mixed edge it used to decline.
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
    (count (basic.run pair)).box = 0 ∧ rcMeasure pair 40 = some (42,1) ∧
    rcMeasure (basic.run pair) 40 = some (42,0) ∧ rcMeasure (basic.run pair) 0 = some (42,0) ∧
    rcMeasure opt 42 = some (42,1) ∧ rcMeasure (basic.run opt) 42 = some (42,0) ∧
    rcMeasure (basic.run opt) 0 = some (9,0) ∧ rcMeasure (basic.run two) 42 = some (42,0) ∧
    rcMeasure (basic.run two) 0 = some (9,0) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def mixed := exampleModule (.jp 7 [1]
  (.cases 1 [.mk 0 false [2] (.ret (.var 2))] (some (.ret (.scalar 99))))
  (.ifScalar (.var 0) (edge 0 [.var 0]) (edge 1 [.scalar 9])))

private def escape := exampleModule (.jp 7 [1]
  (.cases 1 [.mk 0 false [2] (.ret (.var 1))] none) (edge 0 [.var 0]))

theorem refusal :
    (count (basic.run mixed)).box = 2 ∧ (count (basic.run escape)).box = 1 ∧
    evalPureModule 32 (basic.run mixed) [.scalar 0] = some (.scalar 99) :=
  ⟨rfl,rfl,rfl⟩

private def cross := exampleModule (.letVal 1 (.ctorBox 3 [.var 0])
  (.letVal 2 (.atom (.scalar 7)) (.ifScalar (.var 0)
    (.ifScalar (.var 0) (.letVal 3 (.projField 1 0) (.ret (.var 3))) (.ret (.scalar 99)))
    (.cases 1 [.mk 3 false [4] (.ret (.var 4))] none))))

private def shadow := exampleModule (.letVal 1 (.ctorBox 3 [.var 0])
  (.letVal 0 (.atom (.scalar 9)) (.letVal 2 (.projField 1 0) (.ret (.var 2)))))

theorem path_facts :
    (count (run cross)).box = 0 ∧ rcMeasure (run cross) 42 = some (42,0) ∧
    (∃ n, evalPureModule n (run shadow) [.scalar 42] = some (.scalar 42)) :=
  ⟨rfl,rfl,(sound shadow _ _).mp ⟨32,rfl⟩⟩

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
    let w := add {} [0,31,31,32,63,64]
    w.size = 3 ∧ get w 0 = .once ∧ get w 31 = .many ∧ get w 32 = .once ∧
    get (erase w 63) 63 = .absent ∧ get (erase w 63) 64 = .once ∧
    get (union false w w) 32 = .once ∧ get (union true w w) 32 = .many ∧
    get (backEdge w) 64 = .many := by decide +kernel

theorem distant_lanes :
    let w := add {} [0,2^70,2^70+1]
    w.size = 2 ∧ get (union true w w) (2^70) = .many ∧
    get (erase w (2^70)) (2^70+1) = .once := by decide +kernel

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

theorem common_range : (basic.run masks).funcs[0]!.body =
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
    (count (basic.run m)).box = 2 := rfl

#guard match evalPureModule 32 (run shadow) [.scalar 42] with
  | some (.scalar 42) => true
  | _ => false

private def deferred := exampleModule (
  .letVal 1 (.ctorBox 3 [.var 0]) (
  .letVal 2 (.projField 1 0) (
  .ifScalar (.var 0) (.ret (.var 2)) (.ret (.var 1)))))

private def viaJoin := exampleModule (
  .jp 7 [1] (.ifScalar (.var 0) (.letVal 2 (.projField 1 0) (.ret (.var 2)))
    (.ret (.var 1))) (edge 3 [.var 0]))

-- The header argument has no useful fact. The box stays captured across
-- this join, with its sole materialization on the zero branch.
private def captured := exampleModule (
  .letVal 1 (.ctorBox 3 [.var 0]) (
  .jp 7 [2] (.ifScalar (.var 2) (.letVal 3 (.projField 1 0) (.ret (.var 3)))
    (.ret (.var 1))) (.jmp 7 [.var 0])))

private def phases := exampleModule (
  .jp 7 [1] (.cases 1 [
    .mk 0 false [2] (.letVal 3 (.ctorBox 1 [.var 2]) (.jmp 7 [.var 3])),
    .mk 1 false [4] (.ret (.var 4))] none) (edge 0 [.var 0]))

private def residual := exampleModule (
  .jp 7 [1] (.ifScalar (.var 1) (.ifScalar (.var 0) (.jmp 7 [.scalar 2]) (.ret (.scalar 42)))
    (.jmp 7 [.scalar 1])) (.jmp 7 [.scalar 0]))

private def commuted := exampleModule (
  .letVal 1 (.prim .add (.var 0) (.scalar 3)) (
  .letVal 2 (.prim .add (.scalar 3) (.var 0)) (
  .letVal 3 (.prim .bitXor (.var 1) (.var 2)) (.ret (.var 3)))))

private def reuse (n : Nat) : AnfFunDecl := {
  name := "reuse", params := [(0,.owned)]
  body := .cases 0 [.mk 7 false [1] (.letVal 2 (.ctorBox 0 (List.replicate n (.var 1)))
    (.ret (.var 2)))] none }

#guard (analyzeFip (reuse 1)).isFip
#guard (analyzeFip (reuse 2)).blame = some (.creditDeficit 1 (some 7))
#guard (analyzeFip {reuse 1 with body := .letVal 2 (.mkPap 0 2 [.var 0]) (.ret (.var 2))}).blame =
  some (.closureCapture 0)
#guard (List.range 9).all fun i => (slabClass (2^i)).map Fin.val == some i
#guard slabClass 512 = none
#guard (analyzeFip {reuse 1 with params := [(0,.borrowed)]}).blame =
  some (.creditDeficit 0 (some 7))
#guard (analyzeFip {reuse 1 with body := .jp 7 [] (.ret (.var 0)) (reuse 1).body}).blame =
  some (.creditDeficit 0 (some 7))
#guard (analyzeFip {reuse 1 with body := .cases 0 [
    .mk 7 false [1] (.ifScalar (.var 1) (.ret (.scalar 0))
      (.letVal 2 (.ctorBox 0 [.var 1]) (.ret (.var 2))))] none}).credits.get 0 = 0
#guard (analyzeFip {reuse 1 with body := (.ifScalar (.var 0)
    (.ret (.scalar 0)) (.letVal 1 (.ctorBox 0 []) (.ret (.var 1))))}).blame =
  some (.creditDeficit 0 (some 0))

private def cold (m : AnfModule) : Bool :=
  match evalPureModule 64 (run m) [.scalar 0] with
  | some (.ctor 3 [.scalar 0]) => true
  | _ => false

-- Check both representations. An escaping return must remain boxed.
#guard [deferred,viaJoin,captured].all cold
#guard [deferred,viaJoin,captured,phases,opt,two,mixed].all fun m =>
  rcMeasure m 42 == some (42,1) && rcMeasure (run m) 42 == some (42,0)
#guard rcMeasure (run pair) 40 = some (42,0)
#guard rcMeasure (run pair) 0 = some (42,0)
#guard rcMeasure (run opt) 0 = some (9,0)
#guard rcMeasure (run two) 0 = some (9,0)
#guard rcMeasure (run mixed) 0 = some (99,0)
#guard (count (run phases)).box = 0
#guard (count (run escape)).box = 1
#guard match (run residual).funcs[0]!.body with | .jp .. => true | _ => false
#guard rcMeasure (run residual) 0 = some (42,0)
#guard (evalPureModule 100 (run residual) [.scalar 1]).isNone

-- The first primitive is still a strict scalar test. The swapped copy
-- and xor collapse to a literal after the two classes merge.
#guard match (run commuted).funcs[0]!.body with
  | .letVal _ (.prim .add ..) (.letVal _ (.atom (.scalar 0)) (.ret _) _) _ => true
  | _ => false
#guard (evalPureModule 32 (run commuted) [.ctor 0 []]).isNone
#guard rcMeasure (run masks) 42 = some (0,0)

private def papLoop : AnfModule :=
  let main := exampleModule (.letVal 1 (.mkPap 1 2 [.var 0]) (
    .jp 7 [2] (.letVal 3 (.applyN (.var 2) [.scalar 2]) (.ret (.var 3))) (.jmp 7 [.var 1])))
  let add : AnfFunDecl := {
    name := "add", params := [(0,.owned),(1,.owned)]
    body := .letVal 2 (.prim .add (.var 0) (.var 1)) (.ret (.var 2))}
  {main with funcs := main.funcs ++ [add]}

#guard (count (run papLoop)).apply = 0
#guard (count (run papLoop)).pap = 0
#guard rcMeasure (run papLoop) 40 = some (42,0)

private def splitCase := exampleModule (
  .letVal 1 (.ctorBox 3 [.var 0]) (
  .cases 0 [.mk 0 true [] (.ret (.var 1)), .mk 42 true []
    (.letVal 2 (.projField 1 0) (.ret (.var 2)))] (some (.ret (.scalar 9)))))

#guard cold splitCase
#guard rcMeasure (run splitCase) 42 = some (42,0)
#guard rcMeasure (run splitCase) 7 = some (9,0)

private def guardedRead := exampleModule (
  .ifScalar (.var 0) (.letVal 1 (.prim .div (.scalar 84) (.var 0)) (.ret (.var 1)))
    (.letVal 1 (.projField 0 0) (.ret (.var 1))))

#guard rcMeasure (run guardedRead) 2 = some (42,0)
#guard (evalPureModule 32 (run guardedRead) [.scalar 0]).isNone
#guard match (run guardedRead).funcs[0]!.body with
  | .ifScalar _ (.letVal _ (.prim .div ..) _ _) (.letVal _ (.projField ..) _ _) => true
  | _ => false

-- Two distinct variables with identical packed keys must never merge.
open SlottedEgglog in
#guard
  let g := Graph.intern {} 2 (.atom (.var 0))
  g.packed.size == 1088 && (g.probe (.atom (.var 0))).isSome &&
    (g.probe (.atom (.var (2^63)))).isNone

#guard (CamSummary64.pack 65536 70000 0x80000000).nodeCount16 = 65535
#guard !(CamSummary64.pack 1 1 2).possible (.pack 2 3 1)
#guard !(CamSummary64.pack 2 3 1).possible (.pack 1 4 1)
#guard !(CamSummary64.pack 1 3 1).possible (.pack 2 2 1)

open Supercompile in
#guard
  let f := Fact.knownCtor 7 #[.scalar 4]
  let Γ := (({} : FactCtx).store 1 f).store 2 f
  foldArgs Γ [1,3] [f,.knownScalar 9] [.var 2,.scalar 10] == [.var 1,.scalar 10]

-- No incompatible payloads share a binder. The driver may instead
-- specialize the two incoming arms independently.
#guard
  let m := {two with funcs := two.funcs.map fun d =>
    {d with signature := {slots := [(3,.rawWord 64,true)]}}}
  rcMeasure (run m) 42 == some (42,0) && rcMeasure (run m) 0 == some (9,0)

end Sinter.Perceus.Structured.Test

namespace Sinter.Perceus

/-- Any number of retains of tagged values leaves the RC heap untouched.
    This includes two references to the same argument. -/
theorem retain_scalars (h : RcHeap) (ws : List UInt64) :
    h.dupVals (ws.map RcVal.scalar) = .ok h := by
  induction ws with
  | nil => rfl
  | cons w ws ih => exact ih

theorem tooth_numeric_guard :
    let k := AnfExp.ret (.var 3)
    let add := AnfExp.letVal 3 (.runtimeCall (.numeric .add) [.var 1,.var 1]) k
    let raw := AnfExp.letVal 3 (.runtimeCall (.numeric .fromWord) [.var 1]) k
    (LowerM.guardedNumeric? (.dup 1 (.dup 1 add))).map Prod.fst = some [1,1] ∧
    LowerM.guardedNumeric? (.dup 2 add) = none ∧
    LowerM.guardedNumeric? (.dup 1 raw) = none := by
  exact ⟨rfl,rfl,rfl⟩

end Sinter.Perceus

namespace Sinter.Perceus.Structured.Test

theorem raw_read :
    let k := AnfExp.ret (.var 2)
    let e := fun r => AnfExp.dup 1 (.letVal 2 (.projField 1 0) (.dup 2 (.drop 1 k)) r)
    let clean := fun r => rawLoads.edit {name := "read", params := [(1,.owned)],body := e r}
    clean .f64 = .letVal 2 (.projField 1 0) k .f64 ∧
    clean (.rawWord 64) = .letVal 2 (.projField 1 0) k (.rawWord 64) ∧
    clean (.scannedPtr 0) = e (.scannedPtr 0) := ⟨rfl,rfl,rfl⟩

private def witness : AnfModule :=
  let arm := AnfAlt.mk 2 false [7] (.ret (.var 7))
  let edge := fun a => AnfExp.letVal 4 (.ctorBox 2 [a]) (.jmp 8 [.var 4])
  let choice := AnfExp.ifScalar (.var 1) (edge (.var 11)) (edge (.var 13))
  ⟨[{name := "test", params := [(1,.owned),(11,.owned),(13,.owned)],
     body := .jp 8 [2] (.cases 2 [arm] none) choice, nextFreshId := 14}],0⟩

#guard (Specialize.count (run witness)).box == 0
#guard [0,1].all fun c =>
  let args := [PureVal.scalar c,.scalar 11,.scalar 13]
  evalPureModule 32 (run witness) args == evalPureModule 32 witness args

open Sinter.Core

private def sample (eff : Bool) : AnfModule :=
  let next := AnfExp.letVal 7 (.runtimeCall (.numeric .sub) [.var 0,.scalar 1])
    (.tailCall 0 [.var 7,.var 6])
  let step := AnfExp.letVal 3 (.runtimeCall (.literal [42]) [])
    (.letVal 4 (.directCall 1 [.var 3]) (.cases 4 [.mk 0 false [5,6] next] none))
  let loop := AnfExp.letVal 2 (.runtimeCall (.numeric .eq) [.var 0,.scalar 0])
    (.ifScalar (.var 2) (.ret (.var 1)) step)
  let pair := AnfExp.letVal 2 (.ctorBox 0 [.var 0,.scalar 42]) (.ret (.var 2))
  let prod := if eff then AnfExp.letVal 1 (.runtimeCall (.ref .ptrEq) [.var 0,.var 0]) pair else pair
  ⟨[{name := "loop", params := [(0,.owned),(1,.owned)], body := loop, nextFreshId := 10},
    {name := "prod", params := [(0,.owned)], body := prod, nextFreshId := 4}],0⟩

-- Count producer calls syntactically only on the loop back edge.
#guard match (LoopInvariant.run (sample false)).funcs[0]!.body with
  | .jp _ _ (.letVal _ _ (.ifScalar _ (.ret _)
      (.letVal _ _ (.letVal _ _ (.cases _ [.mk _ _ _ (.jp _ _ worker _)] _) _) _)) _) _ =>
    !(Inline.edges worker).contains 1
  | _ => false
#guard match (LoopInvariant.run (sample true)).funcs[0]!.body with
  | .letVal .. => true
  | _ => false
#guard [0,2].all fun i =>
  let args := [PureVal.scalar i,.scalar 9]
  evalPureModule 64 (LoopInvariant.run (sample false)) args ==
    some (.scalar (if i == 0 then 9 else 42))

-- A case binder becomes a copy with its own slot. The escaping branch
-- must still allocate the original two-field object with one raw lane.
private def payload (rep : SlotRep) : AnfModule :=
  let d : AnfFunDecl := {
    name := "payload", params := [(0,.owned),(1,.owned)]
    signature := {slots := [(1,rep,false),(4,rep,true)]}
    body := .letVal 2 (.ctorBox 3 [.var 0,.var 1])
      (.ifScalar (.var 0) (.cases 2 [.mk 3 false [3,4] (.ret (.var 4))] none)
        (.ret (.var 2))) (.scannedPtr 1) }
  ⟨[d],0⟩

#guard [SlotRep.f64,.rawWord 64,.rawWord 32,.tagged63,.scannedPtr 2].all fun rep =>
  match (run (payload rep)).funcs[0]!.body with
  | .ifScalar _ (.letVal 4 (.atom (.var 1)) (.ret _) r)
      (.letVal 2 (.ctorBox 3 _) (.ret _) (.scannedPtr 1)) => r == rep
  | _ => false

#guard match (run (exampleModule
    (.letVal 1 (.prim .mul (.var 0) (.scalar 8)) (.ret (.var 1)) (.rawWord 64)))).funcs[0]!.body with
  | .letVal 1 (.prim .shl ..) _ (.rawWord 64) => true
  | _ => false

#guard match (run (exampleModule
    (.letVal 1 (.prim (.fp .add) (.var 0) (.var 0)) (.ret (.var 1)) .f64))).funcs[0]!.body with
  | .letVal 1 (.prim (.fp .add) ..) _ .f64 => true
  | _ => false

#guard
  let m := {two with funcs := two.funcs.map fun d =>
    {d with signature := {slots := [(2,.f64,true),(3,.rawWord 64,true)]}}}
  (Specialize.count (basic.run m)).box == 2

#guard
  let m := {two with funcs := two.funcs.map fun d =>
    {d with signature := {slots := [(2,.f64,true),(3,.f64,true)]}}}
  match (basic.run m).funcs[0]!.body with
  | .jp _ _ (.ifScalar _ (.letVal 3 _ _ .f64) _) _ => true
  | _ => false


-- Exercise driving and rematerialization together. Neither shell nor
-- field may inherit the default slot from a freshly introduced let.
private def carried (r : SlotRep) : AnfModule :=
  let d : AnfFunDecl := {
    name := "carried", params := [(0,.owned),(1,.owned)]
    signature := {slots := [(1,r,false),(2,.scannedPtr 1,false)]}
    body := .jp 8 [2]
      (.ifScalar (.var 0) (.letVal 4 (.projField 2 1) (.ret (.var 4)) r) (.ret (.var 2)))
      (.letVal 3 (.ctorBox 3 [.var 0,.var 1]) (.jmp 8 [.var 3]) (.scannedPtr 1)) }
  ⟨[d],0⟩

#guard [SlotRep.f64,.rawWord 64,.rawWord 32,.tagged63,.scannedPtr 2].all fun rep =>
  let m := run (carried rep)
  (match m.funcs[0]!.body with
    | .ifScalar _ (.letVal 4 (.atom (.var 1)) _ r)
        (.letVal 3 (.ctorBox 3 _) (.letVal 2 _ _ (.scannedPtr 1)) (.scannedPtr 1)) => r == rep
    | _ => false) &&
    evalPureModule 64 m [.scalar 1,.scalar 42] == some (.scalar 42) &&
    evalPureModule 64 m [.scalar 0,.scalar 42] == some (.ctor 3 [.scalar 0,.scalar 42])

-- Equal operands with different representations must stay in separate slots.
#guard match (run (exampleModule
    (.letVal 1 (.prim .add (.var 0) (.scalar 1))
      (.letVal 2 (.prim .add (.var 0) (.scalar 1)) (.ret (.var 2)) (.rawWord 64)) .tagged63))).funcs[0]!.body with
  | .letVal 1 _ (.letVal 2 (.prim .add ..) _ (.rawWord 64)) .tagged63 => true
  | _ => false

-- A nonuniform result tag prevents ordinary product unboxing. The
-- consumer must remain in scope under the inner scalar join.
private def nested := exampleModule (
  .jp 8 [2] (.cases 2 [.mk 0 true [] (.ret (.scalar 9)), .mk 1 false [3] (.ret (.var 3))] none)
    (.jp 9 [4] (.ifScalar (.var 4)
        (.letVal 5 (.ctorBox 1 [.scalar 42]) (.jmp 8 [.var 5]) (.scannedPtr 0))
        (.jmp 8 [.scalar 0])) (.jmp 9 [.var 0])))

#guard (Specialize.count (prepare nested)).box == 0
#guard [0,1].all fun c =>
  evalPureModule 64 (prepare nested) [.scalar c] == some (.scalar (if c == 0 then 9 else 42))

-- Opening the same wide record in both branches adds many field
-- binders. The two returned products still have a single consumer.
private def openedProduct : AnfModule :=
  let params := [(0,BorrowMode.owned),(1,.owned)]
  let arm := fun x => AnfExp.cases 1 [.mk 0 false (List.range' 2 12)
    (.letVal 14 (.ctorBox 0 [.var x,.var 3])
      (.letVal 15 (.ctorBox 1 [.var 14]) (.ret (.var 15))))] none
  let body := AnfExp.letVal 2 (.directCall 1 [.var 0,.var 1])
    (.cases 2 [.mk 1 false [3] (.cases 3 [.mk 0 false [4,5] (.ret (.var 4))] none)] none)
  ⟨[{name := "entry",params,body},
    {name := "produce",params,body := .ifScalar (.var 0) (arm 2) (arm 13)}],0⟩

#guard
  let m := prepare openedProduct
  let stats := Specialize.count ⟨[m.funcs[0]!],0⟩
  stats.calls == 0 && stats.box == 0 && [0,1].all fun c =>
    let args := [PureVal.scalar c,.ctor 0 ((List.range 12).map fun i => .scalar i.toUInt64)]
    evalPureModule 64 m args == some (.scalar (if c == 0 then 11 else 0))

-- A parser-like worker returns a boxed success or a boxed error after
-- calling a helper. Opening its caller's case can remove either shell.
private def checkedResult (unboxedError : Bool) : AnfModule :=
  let params := [(0,BorrowMode.owned)]
  let consumer := AnfExp.letVal 1 (.directCall 1 [.var 0])
    (.cases 1 [.mk 0 false [2,3] (.ret (.var 3)),
      .mk 1 false [4] (.ret (.var 4))] none)
  let error := if unboxedError then AnfExp.ret (.scalar 1)
    else .letVal 3 (.ctorBox 1 [.scalar 37]) (.ret (.var 3))
  let producer := AnfExp.letVal 1 (.directCall 2 [.var 0]) <|
    .ifScalar (.var 0) (.letVal 2 (.ctorBox 0 [.var 0,.var 1]) (.ret (.var 2))) error
  ⟨[{name := "consume",params,body := consumer},
    {name := "parse",params,body := producer},
    {name := "advance",params,body := .letVal 1 (.prim .add (.var 0) (.scalar 1)) (.ret (.var 1))}],0⟩

#guard
  let src := checkedResult false
  let dst := prepare src
  constructed src.funcs[1]!.body &&
    !(constructed (checkedResult true).funcs[1]!.body) &&
    Specialize.rcMeasure src 0 == some (37,1) && Specialize.rcMeasure dst 0 == some (37,0) &&
    Specialize.rcMeasure src 41 == some (42,1) && Specialize.rcMeasure dst 41 == some (42,0)

-- A raw copy can disappear only when its source has the same ABI.
private def copySlot (src : SlotRep) : AnfExp :=
  let d : AnfFunDecl := {
    name := "copy", params := [(0,.owned)], signature := {slots := [(0,src,false)], result := .f64}
    body := .letVal 1 (.atom (.var 0)) (.ret (.var 1)) .f64 }
  (Specialize.simplifyDecl [d] {} d).closeSlots.body

#guard match copySlot .f64, copySlot (.rawWord 64) with
  | .ret (.var 0), .letVal 1 (.atom (.var 0)) (.ret (.var 1)) .f64 => true
  | _,_ => false

-- A closed process can share two equal dictionaries. An open producer
-- returns both identities to a client which may compare them later.
private def dictionaries (observe : Bool) : AnfModule :=
  let r := SlotRep.scannedPtr 0
  let body := if observe then
      AnfExp.letVal 5 (.runtimeCall (.ref .ptrEq) [.var 2,.var 4]) (.ret (.var 5)) .tagged63
    else .letVal 5 (.ctorBox 1 [.var 2,.var 4]) (.ret (.var 5)) r
  exampleModule (.letVal 1 (.mkPap 0 2 [.var 0])
    (.letVal 2 (.ctorBox 0 [.var 1])
      (.letVal 3 (.mkPap 0 2 [.var 0])
        (.letVal 4 (.ctorBox 0 [.var 3]) body r) r) r) r)

#guard
  let (middle,last) := plan List.map (dictionaries false) true
  let out := Specialize.count (last.run middle)
  out.box == 2 && out.pap == 1
#guard
  let out := Specialize.count (run (dictionaries false))
  out.box == 3 && out.pap == 2
#guard
  let out := Specialize.count (run (dictionaries true))
  out.box == 2 && out.pap == 2

-- A branching helper with six arguments cannot use the straight spine.
-- Both exits must reach the caller's single result continuation.
private def lifted : AnfFunDecl :=
  { name := "_lam_7", params := (List.range 6).map (·, .owned)
    body := .ifScalar (.var 0) (.ret (.var 1)) (.ret (.var 5)) }

private def actuals : List AnfAtom :=
  [.var 0,.scalar 40,.scalar 3,.scalar 4,.scalar 5,.scalar 10]

private def site := AnfExp.letVal 1 (.directCall 1 actuals)
  (.letVal 2 (.prim .add (.var 1) (.scalar 2)) (.ret (.var 2)))

private def withHelper (b : AnfExp) (d : AnfFunDecl := lifted) : AnfModule :=
  ⟨[{name := "entry", params := [(0,.owned)], body := b},d],0⟩

theorem one_shot_join :
    let m := contifyLifted (withHelper site) []
    (match m.funcs[0]!.body with | .jp _ [_] _ _ => true | _ => false) = true ∧
    Inline.edges m.funcs[0]!.body = [] ∧
    (evalPureModule 64 m [.scalar 1] == some (.scalar 42)) = true ∧
    (evalPureModule 64 m [.scalar 0] == some (.scalar 12)) = true := by
  decide +kernel

-- Call arity turns a saturated closure into a tail call inside a join.
-- Dropping its last edge must let the checked pruner remove the slot.
#guard
  let b := AnfExp.letVal 7 (.mkPap 1 6 (actuals.take 5))
    (.letVal 8 (.applyN (.var 7) [.scalar 10]) (.ret (.var 8)))
  let m := callArityExitify (withHelper b)
  let reduced := (pruneUnreachableAnf (contifyLifted m []) []).1
  reduced.funcs.length == 1 && (Inline.edges reduced.funcs[0]!.body).isEmpty &&
    [0,1].all (fun c => evalPureModule 64 reduced [.scalar c] ==
      some (.scalar (if c == 0 then 10 else 40)))

-- A tail helper left inside an existing join should disappear too.
#guard
  let b := AnfExp.jp 8 [0] (.tailCall 1 actuals) (.jmp 8 [.var 0])
  let m := contifyLifted (withHelper b) []
  (Inline.edges m.funcs[0]!.body).isEmpty &&
    evalPureModule 64 m [.scalar 1] == some (.scalar 40)

#guard
  let kept := fun m roots => (Inline.edges (contifyLifted m roots).funcs[0]!.body).contains 1
  let escapes := AnfExp.letVal 7 (.mkPap 1 6 [.var 0]) site
  let twice := AnfExp.ifScalar (.var 0) site site
  let full := AnfExp.jp 9 (List.range 249) (.ret (.scalar 0)) site
  kept (withHelper site) [1] && kept (withHelper escapes) [] && kept (withHelper twice) [] &&
    kept (withHelper site {lifted with body := .tailCall 0 [.var 0]}) [] &&
    kept (withHelper (.tailCall 1 [.var 0])) [] && kept (withHelper full) []

end Sinter.Perceus.Structured.Test

namespace Sinter.Perceus.Structured.Test.ArrayRows
open Sinter.Core

private def entry (b : AnfExp) : AnfFunDecl :=
  {name := "entry", params := [(0,.owned)], body := b}

private def make (k : Nat) (last : AnfAtom) (tail : AnfExp) : AnfExp :=
  .letVal 1 (.arrayReserve (.scalar 8))
    (.letVal 2 (.ctorBox 0 (List.replicate (k-1) (.scalar 3) ++ [last]))
      (.letVal 3 (.arrayPushCow 1 (.var 2)) tail))

private def read (k : Nat) (fallback : Option UInt64 := none) :=
  AnfExp.letVal 4 (.arrayGet 3 (.var 0) fallback)
    (.letVal 5 (.projField 4 (k-1)) (.ret (.var 5)))

private def localRow (k : Nat) (last : AnfAtom := .scalar 42) (d : Option UInt64 := none) :=
  AnfModule.mk [entry (make k last (read k d))] 0

private def converted (m : AnfModule) (k : Nat) : Bool :=
  match m.funcs[0]!.body with
  | .letVal _ (.runtimeCall (.flat w .reserve) _)
      (.letVal _ (.runtimeCall (.flat p .push) (_::fs))
        (.letVal _ (.runtimeCall (.flat r (.read j none)) _) _ _) _) _ =>
    w == k && p == k && r == k && fs.length == k && j+1 == k
  | _ => false

#guard (List.range 8).all fun j =>
  let m := FlatArrayRep.transform (localRow (j+1))
  converted m (j+1) && evalPureModule 32 m [.scalar 0] == some (.scalar 42) &&
    (evalPureModule 32 m [.scalar 1]).isNone

#guard converted (run (localRow 2)) 2
#guard converted (contifyLifted (localRow 8) []) 8

private def unchanged (m : AnfModule) : Bool :=
  match (FlatArrayRep.transform m).funcs[0]!.body with
  | .letVal _ (.arrayReserve _) _ _ => true
  | _ => false

#guard unchanged (localRow 9) && unchanged (localRow 2 (.var 0)) &&
  unchanged (localRow 2 (.scalar 42) (some 7)) &&
  unchanged ⟨[entry (make 2 (.scalar 42) (.ret (.var 3)))],0⟩ &&
  unchanged ⟨[entry (make 2 (.scalar 42) (.letVal 4 (.arrayGet 3 (.scalar 0)) (.ret (.var 4))))],0⟩ &&
  unchanged ⟨[entry (make 2 (.scalar 42) (read 3))],0⟩

private def worker : AnfFunDecl :=
  {name := "worker",params := [(0,.owned),(1,.owned)]
   body := .ifScalar (.var 1)
     (.letVal 2 (.ctorBox 0 [.scalar 20,.scalar 22])
       (.letVal 3 (.arrayPushCow 0 (.var 2)) (.tailCall 1 [.var 3,.scalar 0])))
     (.ret (.var 0))}

private def across : AnfModule :=
  ⟨[entry (.letVal 1 (.mkArray [])
    (.letVal 2 (.directCall 1 [.var 1,.scalar 1])
      (.jp 0 [3]
        (.letVal 4 (.arrayGet 3 (.scalar 0))
          (.letVal 5 (.projField 4 1)
            (.letVal 6 (.projField 4 0)
              (.letVal 7 (.prim .add (.var 5) (.var 6)) (.ret (.var 7)))))) (.jmp 0 [.var 2])))),
    worker],0⟩

#guard
  let m := contifyLifted across []
  (Specialize.count m).box == 0 && evalPureModule 64 m [.scalar 0] == some (.scalar 42) &&
    (Specialize.count (contifyLifted across [1])).box == 1

private def edited : AnfModule :=
  ⟨[entry (.letVal 1 (.ctorBox 0 [.scalar 11,.scalar 12])
    (.letVal 2 (.ctorBox 0 [.scalar 41,.scalar 42])
      (.letVal 3 (.mkArray [.var 1,.var 2])
        (.letVal 4 (.arraySwapCow 3 (.scalar 0) (.scalar 1))
          (.letVal 5 (.arraySetCow 4 (.var 0) (.var 1))
            (.letVal 6 (.arrayGet 5 (.scalar 0))
              (.letVal 7 (.projField 6 1) (.ret (.var 7)))))))))],0⟩

#guard
  let m := FlatArrayRep.transform edited
  (Specialize.count m).box == 0 && evalPureModule 32 m [.scalar 0] == some (.scalar 12) &&
    evalPureModule 32 m [.scalar 3] == some (.scalar 42)

private def repeated (r : SlotRep) : AnfModule :=
  let d := entry (.letVal 1 (.ctorBox 0 [.var 0,.scalar 22])
    (.letVal 2 (.atom (.var 1))
      (.letVal 3 (.arrayReplicate (.scalar 5) (.var 2))
        (.letVal 4 (.atom (.var 3))
          (.letVal 5 (.arrayLen 4)
            (.letVal 6 (.arrayGet 4 (.scalar 4))
              (.letVal 7 (.projField 6 0) (.ret (.var 7)) r)))))))
  ⟨[{d with signature := {slots := [(0,r,false)], result := r}}],0⟩

#guard [SlotRep.rawWord 64, .f64, .tagged63].all fun r =>
  let m := FlatArrayRep.transform (repeated r)
  let u := if r.wide then 0xfff8000000000042 else 42
  (Specialize.count m).box == 0 && evalPureModule 32 m [.scalar u] == some (.scalar u)

#guard
  let mixed := make 2 (.scalar 42)
    (.letVal 4 (.ctorBox 0 [.scalar 1])
      (.letVal 5 (.arrayPushCow 3 (.var 4))
        (.letVal 6 (.arrayLen 5) (.ret (.var 6)))))
  let identity := make 2 (.scalar 42)
    (.letVal 4 (.runtimeCall (.ref .ptrEq) [.var 2,.var 2])
      (.letVal 5 (.arrayLen 3) (.ret (.var 5))))
  unchanged ⟨[entry mixed],0⟩ && unchanged ⟨[entry identity],0⟩

end Sinter.Perceus.Structured.Test.ArrayRows
