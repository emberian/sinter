/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.AllocatorProofs
import Sinter.Runtime.Utf8Length

set_option Elab.async false
namespace Sinter.Runtime
open Sinter.Perceus Sinter.Ir

/-- The exact 32-bit comparison in bytes_prepare recognizes only a
    single owner. Neither drop path can scan bytes, for any RC or index. -/
theorem packed_header_guards (rc : UInt32) (i : UInt64) :
    let h := packObjHdr rc byteArrayTag 0
    (evalCmp .eq true h 1 = 1 ↔ rc = 1) ∧
    evalCmp .eq false (h >>> 32) arrayObjTag.toUInt64 = 0 ∧
    evalCmp .ult false i (scanLimit h) ≠ 1 := by
  dsimp only
  obtain ⟨hr,ht,_⟩ := unpack_packObjHdr rc byteArrayTag 0
  have lo (x : UInt64) : unpackObjRc x = x.toUInt32 := by
    apply UInt32.toNat_inj.mp
    unfold unpackObjRc
    rw [UInt64.toNat_toUInt32, UInt64.toNat_and, UInt64.toNat_toUInt32,
      show (0xffffffff : UInt64).toNat = 2^32-1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [lo] at hr
  have ne : packObjHdr rc byteArrayTag 0 >>> 32 ≠ arrayObjTag.toUInt64 := by
    intro bad
    unfold unpackObjTag at ht
    rw [bad] at ht
    exact (by decide : (arrayObjTag.toUInt64 &&& 0xffff).toUInt16 ≠ byteArrayTag) ht
  refine ⟨?_,?_,?_⟩
  · simp [evalCmp,hr]
  · simp [evalCmp,ne]
  · exact fun bad => (Nat.not_lt_zero i.toNat) ((scan_guard_excludes_raw rc byteArrayTag 0 0 i).mp bad)

/-- Retain both sides of a shared update. A subsequent unique update must
    leave the allocation counter unchanged. Run actual SSA including the
    byte-width stores and the allocator, with input and result in Arena 0. -/
private def driver (push : Bool) : AnfFunDecl := {
  name := "test_bytes", params := []
  body := .letVal 0 (.runtimeCall (.bytes .reserve) [.scalar 8]) <|
    .letVal 1 (.runtimeCall (.bytes .push) [.var 0,.scalar 0x80]) <|
    .dup 1 <|
    .letVal 2 (if push then .runtimeCall (.bytes .push) [.var 1,.scalar 0xfe]
      else .runtimeCall (.bytes .set) [.var 1,.scalar 0,.scalar 0xfe]) <|
    .letVal 3 (if push then .runtimeCall (.bytes .push) [.var 2,.scalar 0x42]
      else .runtimeCall (.bytes .set) [.var 2,.scalar 0,.scalar 0x42]) <|
    .letVal 4 (.ctorBox 0 [.var 1,.var 3]) (.ret (.var 4)) }

private def runBytes (push mutate : Bool) : Option Bool :=
  let broken := SinterFunc.ofSlots "ignore_alias" 2 .i64 #[.i64,.i64,.tok]
    #[{ startOp := 0, endOp := 1, paramsOff := 0, paramsCnt := 2, tokParam := 2 }]
    #[.ret .i64 0 2] #[0,1]
  let rt := if mutate then runtimeFuncs.set! ByteOp.prepare.toNat broken else runtimeFuncs
  let m := lowerAnfToSinterModule ⟨[driver push],0⟩ rt
  match evalModulePredecoded 3000 m [] (mkFreshHeapArenas 2048 64) with
  | some (p,heap :: _) =>
    let word := fun (i : Nat) => Sinter.Ir.Slab.baReadU64LE ⟨⟨(heap.drop i).take 8⟩⟩ 0
    let x := (word (p.toNat+8)).toNat
    let y := (word (p.toNat+16)).toNat
    let hdr := packObjHdr 1 byteArrayTag 0
    let written := if push then 0x42fe80 else 0x42
    let len := if push then 3 else 1
    if word (y+24) != written || word (y+8) != len then none
    else if x == y && word (x+24) != 0x80 then some false
    else if word (x+24) == 0x80 && word (x+8) == 1 && x != y &&
        word x == hdr && word y == hdr && word (x+16) == 8 && word (y+16) == 8 && word 24 == 3
      then some true
    else none
  | _ => none

set_option maxRecDepth 131072
set_option maxHeartbeats 8000000

theorem packed_push_cow : runBytes true false = some true := by
  unfold runBytes
  dsimp only
  rw [eval_runtime _ _ (by witness_refl)]
  decide +kernel
theorem packed_set_cow : runBytes false false = some true := by
  unfold runBytes
  dsimp only
  rw [eval_runtime _ _ (by witness_refl)]
  decide +kernel

/-- #tooth. Ignoring the refcount must corrupt the live original. -/
theorem tooth_packed_alias :
    runBytes true true = some false ∧ runBytes false true = some false := by
  constructor <;> unfold runBytes <;> dsimp only <;>
    rw [eval_ready _ _ (by decide +kernel)] <;> decide +kernel

end Sinter.Runtime
