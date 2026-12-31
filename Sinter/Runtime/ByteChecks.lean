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

/-- All eight lanes participate in a successful word comparison,
    including high bytes, embedded zeroes and UTF-8 continuation bytes. -/
theorem equal_word_iff (x y : UInt64) :
    evalCmp .eq false x y = 1 ↔
    ∀ i : Fin 8, (x.toBitVec >>> (8*i.val)).setWidth 8 =
      (y.toBitVec >>> (8*i.val)).setWidth 8 := by
  simp only [evalCmp, Bool.false_eq_true, ite_false]
  constructor
  · intro h
    have : x = y := by simpa using h
    subst y
    exact fun _ => rfl
  · intro h
    have same : x = y := by
      apply UInt64.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      have lane := congrArg (fun w : BitVec 8 => w.getLsbD (i % 8)) (h ⟨i/8,by omega⟩)
      simpa only [BitVec.getLsbD_setWidth, decide_eq_true (show i % 8 < 8 by omega),
        Bool.true_and, BitVec.getLsbD_ushiftRight, show 8*(i/8) + i%8 = i by omega,
        show i%8 + 8*(i/8) = i by omega] using lane
    simp [same]

open Sinter.Ir.Slab in
private def compareBytes (x y : String) : Option UInt64 := do
  let a := (mkFreshHeapArenas 256 64)[0]!
  let buf := fun (s : String) (pad : UInt8) =>
    let bs := s.toUTF8
    let hdr := baWriteU64LE (Array.replicate 24 0 |> ByteArray.mk) 8 bs.size.toUInt64
    hdr ++ bs ++ ByteArray.mk (Array.replicate (40-bs.size) pad)
  let bytes := a.bytes.extract 0 128 ++ buf x 0x55 ++ buf y 0xaa
  let m : SinterModule := {funcs := #[runtimeFuncs[ByteOp.equal.idx.toNat]!], entryFunc := 0}
  let .returned result .. ← evalIndexed 256 m [128,192] #[{a with bytes}] | none
  return result

/-- #tooth Exercise the linked procedure with unequal padding, both sides
    of a word boundary, an early mismatch and a mismatch after a full word. -/
theorem packed_equality :
    compareBytes "" "" = some 1 ∧ compareBytes "abc" "abcd" = some 0 ∧
    compareBytes "1234567" "1234567" = some 1 ∧
    compareBytes "12345678" "12345679" = some 0 ∧
    compareBytes "1234567λ" "1234567λ" = some 1 ∧
    compareBytes "1234567λ" "1234567μ" = some 0 ∧
    compareBytes "X2345678abcdefgh" "12345678abcdefgh" = some 0 ∧
    compareBytes "12345678abcdefgh" "12345678abcdefgh" = some 1 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

/-- The entire header, length, capacity and raw payload must fit in a
    single reserved row. The last storage word is rounded up. -/
theorem packed_row_bounds (i n : Nat) (hi : i < 113) (hn : n ≤ 48) :
    staticOffset i + 24 + 8 * ((n+7)/8) ≤ staticOffset (i+1) ∧
    staticOffset (i+1) ≤ 24576 := by
  have h := staticOffset_bounds i hi
  omega

/-- #tooth Two strings with identical zero-padded words but different
    lengths require distinct rows. A repeated literal gets the first
    address, and a closed parent may publish both children. -/
theorem packed_rows :
    let lit := fun bs => AnfRhs.runtimeCall (.literal bs) []
    let d : AnfFunDecl := {
      name := "literals", params := []
      body := .letVal 0 (lit [97]) <| .letVal 1 (lit [97,0]) <| .letVal 2 (lit [97]) <|
        .letVal 3 (.ctorBox 0 [.var 2,.var 1]) (.ret (.var 3)) }
    let rows := fun enabled => (LowerM.lowerWithConstants enabled [] (ByteOp.prepare.toNat+1) d).2
    let hdr := packObjHdr 0 byteArrayTag 0
    rows true = [([packObjHdr 0 0 2,16384,16456],16528),
      ([hdr,2,2,97],16456),([hdr,1,1,97],16384)] ∧ rows false = [] := by
  decide +kernel

private def loadLiteral (bs : List UInt8) (heap : Array ArenaView) (mutate := false) :
    Option (UInt64 × Array ArenaView) := do
  let ret := if mutate then AnfExp.letVal 1
      (.runtimeCall (.bytes .set) [.var 0,.scalar 0,.scalar 0x2a]) (.ret (.var 1))
    else .ret (.var 0)
  let d : AnfFunDecl := {
    name := "literal", params := []
    body := .letVal 0 (.runtimeCall (.literal bs) []) ret }
  let m := lowerAnfToSinterModule ⟨[d],0⟩ runtimeFuncs
  let .returned p a _ ← evalIndexed 4096 m [] heap | none
  return (p,a)

/-- Replay a full row across images, including mutation of an unaliased
    reference to a constant. A conflicting row, a compact arena, and a
    49-byte input must each fall back to dynamic allocation. -/
private def replayLiterals : Option Bool := do
  let input := "abcdefgh12345678abcdefgh12345678abcdefgh12345678".toUTF8.toList
  let (p,a) ← loadLiteral input (mkFreshHeapArenas 131072 512)
  let (q,b) ← loadLiteral input a
  let (r,c) ← loadLiteral input b true
  let (s,d) ← loadLiteral [0xff] c
  let (t,e) ← loadLiteral [0xff] (mkFreshHeapArenas 4096 512)
  let (u,f) ← loadLiteral (input ++ [1]) (mkFreshHeapArenas 131072 512)
  let data := fun (h : Array ArenaView) (v : UInt64) (i : Nat) =>
    h[0]!.bytes[v.toNat+24+i]!
  return p == 16384 && q == p && r != p && s != p && t < 4096 && u != p &&
    data d p 0 == 97 && data d p 47 == 56 && data d r 0 == 42 &&
    data d s 0 == 255 && data e t 0 == 255 && data f u 48 == 1

#guard replayLiterals == some true

end Sinter.Runtime
