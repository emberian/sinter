/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf
import Sinter.Runtime.Allocator

set_option autoImplicit false
namespace Sinter.Perceus.DispatchTests
open Sinter.Ir

-- Procedure 0 has a compatible arity but is never materialized as a
-- closure. Two different widths reach procedure 1 through the same PAP ABI.
def add3 : AnfFunDecl := {
  name := "add3", params := [(0,.owned),(1,.owned),(2,.owned)]
  body := .letVal 3 (.prim .add (.var 0) (.var 1))
    (.letVal 4 (.prim .add (.var 3) (.var 2)) (.ret (.var 4))) }

def source : AnfModule :=
  let entry : AnfFunDecl := {
    name := "entry", params := []
    body := .letVal 0 (.mkPap 1 3 [.scalar 1])
      (.letVal 1 (.applyN (.var 0) [.scalar 2,.scalar 3])
       (.letVal 2 (.mkPap 1 3 [])
        (.letVal 3 (.applyN (.var 2) [.scalar 4,.scalar 5,.scalar 6])
         (.letVal 4 (.prim .add (.var 1) (.var 3)) (.ret (.var 4)))))) }
  ⟨[{ add3 with name := "unreachable" },add3,entry],2⟩

private def stubs : Array SinterFunc := Array.replicate 7 default
private def emitted := lowerAnfToSinterModule source stubs

private def direct (fn : SinterFunc) (id : UInt16) : Bool :=
  (fn.decodeAllSlots.getD []).any fun
    | .call _ _ _ c .. | .tailCall c .. => id == c
    | _ => false

set_option maxRecDepth 65536 in
theorem pruned :
    let e := emitted.funcs[9]!
    let a := emitted.funcs[11]!
    let b := emitted.funcs[12]!
    emitted.funcs.size == 13 && direct e 11 && direct e 12 && !direct e 10 &&
      a.name == "__sinter_apply_2" && b.name == "__sinter_apply_3" &&
      [a,b].all fun f => direct f 8 && !direct f 7 && !direct f runtimeAllocIdx && direct f 10 :=
  by decide +kernel

private def reuse : AnfFunDecl := {
  name := "diff", params := [(0,.owned)]
  body := .reset 1 0 2 [2,3]
    (.letVal 4 (.reuseCtor 1 9 [.var 2,.scalar 17]) (.ret (.var 4))) }

private def stores (slots : List SinterSlot) (d : UInt32) : Nat :=
  (slots.filter fun
    | .sliceStore _ _ _ _ _ _ off => d == off
    | _ => false).length

-- First field on the slow edge only. Second once after the join. The only other
-- store increments the reuse counter, with no inline RC/header store.
set_option maxRecDepth 65536 in
theorem diffStores :
    let f := lowerAnfDecl stubs reuse
    let slots := f.decodeAllSlots.getD []
    stores slots 8 == 1 && stores slots 16 == 1 && stores slots 0 == 0 &&
      stores slots 32 == 1 && direct f runtimeReuseAllocIdx := by decide +kernel

#trjitt_verify_axioms pruned
#trjitt_verify_axioms diffStores

open Sinter.Runtime

private def word (bs : List UInt8) (off : Nat) : UInt64 :=
  ((bs.drop off).take 8).foldr (fun b n => (n <<< 8) ||| b.toUInt64) 0

set_option maxRecDepth 131072 in
set_option maxHeartbeats 6400000 in
/-- Only the two original closure allocations. Supplying the remaining
two or three arguments must not allocate an intermediate closure. -/
theorem saturated :
    let m := lowerAnfToSinterModule source runtimeFuncs
    checkModuleWf m &&
      match evalModulePredecoded 1500 m [] (mkFreshHeapArenas 1024 64) with
      | some (rv,h :: _) => rv == tagScalar 21 && word h 24 == 2
      | _ => false := by decide +kernel

private def recycle (oldTag : UInt16) : Bool :=
  let d := { reuse with
    params := []
    body := .letVal 0 (.ctorBox oldTag [.scalar 5,.scalar 7]) reuse.body }
  let m := lowerAnfToSinterModule ⟨[d],0⟩ runtimeFuncs
  checkModuleWf m &&
    match evalModulePredecoded 1200 m [] (mkFreshHeapArenas 1024 64) with
    | some (p,h :: _) =>
      word h 24 == 1 && word h 32 == 1 &&
      word h p.toNat == packSplitObjHdr 1 9 2 0 &&
      word h (p.toNat+8) == tagScalar 5 && word h (p.toNat+16) == tagScalar 17
    | _ => false

set_option maxRecDepth 131072 in
set_option maxHeartbeats 6400000 in
/-- #tooth. Always keeping the old header fails the second case.
Both executions consume a unique shell and return one live object. -/
theorem tooth_crossTag : recycle 9 && recycle 8 := by decide +kernel

#trjitt_verify_axioms saturated
#trjitt_verify_axioms tooth_crossTag

end Sinter.Perceus.DispatchTests
