-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.Anf

set_option autoImplicit false
namespace SlotForward
open Sinter.Perceus

-- The runtime path checks the tag separately. The masked comparison
-- fixes the entire RC and both layout bytes, including the raw suffix.
theorem counts (a b : UInt64) (h : a &&& 0xffff0000ffffffff = b) :
    unpackObjRc a = unpackObjRc b ∧ unpackObjNFields a = unpackObjNFields b := by
  unfold unpackObjRc unpackObjNFields
  subst b
  constructor
  · rw [UInt64.and_assoc];rfl
  · rw [UInt64.shiftRight_and,UInt64.and_assoc];rfl

theorem header (h : UInt64) (n : UInt8)
    (ok : h &&& 0xffff0000ffffffff = packSplitObjHdr 1 0 n 0) :
    unpackObjRc h = 1 ∧ unpackObjNumScanFields h = n ∧ unpackObjNumRawWords h = 0 := by
  obtain ⟨hr,hc⟩ := counts _ _ ok
  obtain ⟨r,_,s,w,_⟩ := unpack_packSplitObjHdr 1 0 n 0
  unfold unpackObjNumScanFields unpackObjNumRawWords at *
  rw [hr,hc]
  exact ⟨r,s,w⟩

private def read (which : Nat) : AnfExp :=
  .letVal 6 (.projField 0 which) <|
  .letVal 7 (.projField 0 1) <|
  .letVal 8 (.runtimeCall (.numeric .add) [.var 7,.var 2]) <|
  .letVal 21 (.arrayLen 6) <|
  .letVal 22 (.runtimeCall (.numeric .sub) [.var 21,.scalar 1]) <|
  .letVal 23 (.runtimeCall (.numeric .band) [.var 8,.var 22]) <|
  .letVal 9 (.arrayGet 6 (.var 23)) (.jmp 1 [.var 9])

private def clear (delta : UInt64) (effect : Bool) (after : AnfExp) :=
  let k := AnfExp.letVal 14 (.runtimeCall (.numeric .add) [.var 12,.var 13]) <|
    .letVal 15 (.runtimeCall (.numeric .sub) [.var 14,.scalar delta]) <|
    .letVal 24 (.arrayLen 11) <|
    .letVal 25 (.runtimeCall (.numeric .sub) [.var 24,.scalar 1]) <|
    .letVal 26 (.runtimeCall (.numeric .band) [.var 15,.var 25]) <|
    .letVal 16 (.arrayGet 11 (.var 26)) <|
    .cases 16 [.mk 0 true [] (.ret (.var 0)),.mk 1 false [17]
      (.letVal 18 (.arraySetCow 11 (.var 26) (.scalar 0)) after)] none
  AnfExp.cases 0 [.mk 0 false [11,12,13] <|
    if effect then .letVal 19 (.directCall 2 [.var 11]) k else k] none

private def result : AnfExp :=
  .letVal 20 (.ctorBox 0 [.var 18,.var 12,.var 13]) (.ret (.var 20))

private def body (idx : Nat) (consumer : AnfExp) : AnfExp :=
  .letVal 2 (.runtimeCall (.numeric .sub) [.var 1,.scalar 1]) <|
  .jp 1 [3] (.cases 3 [.mk 0 true [] (.ret (.var 0)),.mk 1 false [10] consumer] none) <|
    .letVal 4 (.projField 0 2) <|
    .letVal 5 (.runtimeCall (.numeric .lt) [.var 2,.var 4]) <|
    .ifScalar (.var 5) (read idx) (.jmp 1 [.scalar 0])

private def original := body 0 (clear 1 false result)
private def edit := SlotIndex.forward {} 0 2 1 32
#guard (edit original).isSome
#guard (edit (body 1 (clear 1 false result))).isNone
#guard (edit (body 0 (clear 2 false result))).isNone
#guard (edit (body 0 (clear 1 true result))).isNone
#guard (edit (body 0 (clear 1 false (.ret (.var 17))))).isNone
#guard (edit (body 0 (clear 1 false (.ret (.var 14))))).isNone
#guard (SlotIndex.forward {} 0 2 1 11 original).isNone
#guard (SlotIndex.forward {} 0 1 1 32 original).isNone

private def program (b : AnfExp) : AnfModule := ⟨[{
  name := "step",params := [(0,.owned)],nextFreshId := 32
  body := .letVal 1 (.projField 0 2) b}],0⟩

-- Both decisions and an empty record. Positive counts can address a
-- hole, in which case the retained failure continuation still runs.
#guard (List.range 9).all fun base => (List.range 9).all fun n =>
  let a := (List.range 8).map fun i =>
    if i % 2 == 0 then PureVal.scalar 0 else .ctor 1 [.scalar i.toUInt64]
  let args := [PureVal.ctor 0 [.array a,.scalar base.toUInt64,.scalar n.toUInt64]]
  let old := evalPureModule 128 (program original) args
  old.isSome && evalPureModule 128 (program (edit original).get!) args == old

end SlotForward

#print axioms SlotForward.header
#print axioms Sinter.Perceus.SlotIndex.add_value
