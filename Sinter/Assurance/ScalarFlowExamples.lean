/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.ScalarLoopStride

/-! Instantiations on the production ownership pass and linker. The
recursive join transports two words on every backedge. Its accumulator
survives arbitrarily many updates and is the actual return value. -/
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1800000
namespace Sinter.Assurance.Lowering.ScalarFlow
open Ir Perceus Perceus.RcSound Cert Cert.LogicalRelation

private def binary (body : AnfExp) : AnfModule := ⟨[{
  name := "scalar",params := [(0,.owned),(1,.owned)],
  signature := .scalars [0,1,2,3,4,5] true,body}],0⟩

private theorem fits {e : RcEnv} {a : AnfAtom} {x : UInt64}
    (read : e.peekAtom a = .ok (.scalar x)) (bound : x.toNat < 2^63) : FitsAtom e a := by
  intro y h
  rw [read] at h
  cases h
  exact .inl bound

namespace Transfer

private def step := AnfExp.ifScalar (.var 2)
    (.letVal 4 (.prim .sub64 (.var 2) (.scalar 1))
      (.letVal 5 (.prim .add (.var 3) (.scalar 1)) (.jmp 5 [.var 4,.var 5])))
    (.ret (.var 3))

def source := binary (.jp 5 [2,3] step (.jmp 5 [.var 0,.var 1]))

def rc := perceusCompileModule source

/-- Compute the recurrence from the actual declarations and linked
slots. The generated proof is reused for every trip count. -/
theorem generated : (Loop.stride 48 source).map Subtype.val = some 1 := by witness_refl

private theorem correct (x y : UInt64) (small : x.toNat + y.toNat < 2^63) :
    Entry rc [x,y] (x+y) ∧ Verified source [x,y] (x+y) := by
  have proof := Loop.stride_sound generated x y (by omega)
    (by change x.toNat * 1 + y.toNat < 2^63; simpa using small)
  rw [UInt64.mul_one] at proof
  exact proof

theorem entry (x y : UInt64) (small : x.toNat + y.toNat < 2^63) :
    Entry rc [x,y] (x+y) := (correct x y small).1

theorem verified (x y : UInt64) (small : x.toNat + y.toNat < 2^63) :
    Verified source [x,y] (x+y) := (correct x y small).2

/-- The program works at any entry ordinal, with arbitrary other
declarations. The table may require generated auxiliary functions. -/
theorem in_table {p : AnfModule} (atEntry : p.funcs[p.entryFunc]? = some source.funcs[0]!)
    (fit : TableFits (perceusCompileModule p)) (x y : UInt64)
    (small : x.toNat + y.toNat < 2^63) :
    Entry (perceusCompileModule p) [x,y] (x+y) := by
  apply (entry x y small).relocate fit
  · simp only [perceusCompileModule,compileDeclsIndexed_eq,List.getElem?_map,atEntry]
    witness_refl
  · intro d get
    obtain rfl := Option.some.inj get
    rfl
  · intro d f get em
    obtain rfl := Option.some.inj get
    obtain ⟨⟨enabled,table,size,fuel,one,self,two,three,drop⟩,base,_,budget,rfl⟩ := em
    dsimp only at base budget
    subst size fuel
    witness_refl

end Transfer

namespace Product

/-- The fallback may even be outside the immediate domain provided the
product is nonzero. The dead arm is validated but never materialized. -/
def source (fallback : UInt64) := binary (
  .letVal 2 (.prim .mul (.var 0) (.var 1))
    (.ifScalar (.var 2)
      (.letVal 3 (.prim .add (.var 2) (.scalar 3)) (.ret (.var 3)))
      (.ret (.scalar fallback))))

def result (x y fallback : UInt64) := if x*y != 0 then x*y+3 else fallback

private def ops (fallback : UInt64) : List SinterSlot := [
  .observePt 100 2,.aluImm .lshr64 3 0 1,.aluImm .lshr64 4 1 1,.alu .mul64 5 3 4,
  .const64 .i64 6 0x7fffffffffffffff,.alu .and64 7 5 6,
  .aluImm .shl64 8 5 1,.aluImm .or64 9 8 1,.brCond 7 1 2 0 2 2 0 2,
  .aluImm .lshr64 12 9 1,.aluImm .add64 13 12 3,.aluImm .shl64 14 13 1,
  .aluImm .or64 15 14 1,.ret .i64 15 10,.const64 .i64 16 (tagScalar fallback),.ret .i64 16 11]

private def fn (fallback : UInt64) :=
  let m := image (source fallback)
  m.funcs[m.entryFunc.toNat]!

private theorem decode (z : UInt64) : (fn z).decodeAllSlots = some (ops z) := by witness_refl

theorem entry (x y z : UInt64) (sx : x.toNat < 2^63) (sy : y.toNat < 2^63)
    (room : (x*y).toNat + 3 < 2^63) (fallback : x*y = 0 → Taggable z) :
    Entry (perceusCompileModule (source z)) [x,y] (result x y z) := by
  let d := (perceusCompileModule (source z)).funcs[0]!
  have sp : (x*y).toNat < 2^63 := by omega
  have sa : (x*y+3).toNat < 2^63 := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by change (x*y).toNat + 3 < 2^64; omega)]
    exact room
  have shift := congrArg some (untagScalar_tagScalar (x*y) sp)
  have mask : (x*y &&& 0x7fffffffffffffff) = x*y :=
    (Scalar.untag_tag_mask _).symm.trans (untagScalar_tagScalar _ sp)
  refine ⟨?_,d,fn z,⟨0,9,0,2,2⟩,[0,1],rfl,rfl,by witness_refl,by witness_refl,by witness_refl,rfl,?_⟩
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl | rfl
    · exact .inl sx
    · exact .inl sy
  have size : (fn z).numRegs = 17 := by witness_refl
  have left : (fn z).blocks[1]? = some ⟨9,14,2,0,10⟩ := by witness_refl
  have right : (fn z).blocks[2]? = some ⟨14,16,2,0,11⟩ := by witness_refl
  have empty : (fn z).getArgs 2 0 = some [] := by witness_refl
  have code := decode z
  rw [size]
  refine .prim (x := x) (y := y) rfl rfl (fun _ => ⟨sx,sy,sp⟩) ?_
  refine .drop (u := x) (rest := {owned := [(2,.scalar (x*y)),(1,.scalar y)]}) rfl ?_
  refine .drop (u := y) (rest := {owned := [(2,.scalar (x*y))]}) rfl ?_
  refine .emit (i := .observePt 100 2) (Slot.of_decode code rfl) .observe ?_
  refine .emit (i := .aluImm .lshr64 3 0 1) (Slot.of_decode code rfl)
    (.imm (x := x) (congrArg some (untagScalar_tagScalar x sx))) ?_
  refine .emit (i := .aluImm .lshr64 4 1 1) (Slot.of_decode code rfl)
    (.imm (x := y) (congrArg some (untagScalar_tagScalar y sy))) ?_
  refine Plan.cut ⟨0,3,#[tagScalar x,tagScalar y,0,x,y,0,0,0,0,0,0,0,0,0,0,0,0]⟩ (by witness_refl) ?_
  refine .emit (i := .alu .mul64 5 3 4) (Slot.of_decode code rfl) (.alu (x := x*y) rfl) ?_
  refine .emit (i := .const64 .i64 6 0x7fffffffffffffff) (Slot.of_decode code rfl) .const ?_
  refine .emit (i := .alu .and64 7 5 6) (Slot.of_decode code rfl) (.alu (x := x*y) (congrArg some mask)) ?_
  refine Plan.cut ⟨0,6,#[tagScalar x,tagScalar y,0,x,y,x*y,0x7fffffffffffffff,x*y,
    0,0,0,0,0,0,0,0,0]⟩ (by witness_refl) ?_
  refine .emit (i := .aluImm .shl64 8 5 1) (Slot.of_decode code rfl) (.imm (x := (x*y) <<< 1) rfl) ?_
  refine .emit (i := .aluImm .or64 9 8 1) (Slot.of_decode code rfl) (.imm (x := tagScalar (x*y)) rfl) ?_
  refine .branch (x := x*y) (r := 7) (tok := 2) rfl (fits rfl sp)
    (Slot.of_decode code rfl) Iff.rfl (.bind left empty empty) (.bind right empty empty) ?_ ?_
  · intro nz
    rw [result,ite_eq_left (by simpa using nz : (x*y != 0) = true)]
    refine .prim (x := x*y) (y := 3) rfl rfl (fun _ => ⟨sp,by decide,sa⟩) ?_
    refine .drop (u := x*y) (rest := {owned := [(3,.scalar (x*y+3))]}) rfl ?_
    refine Plan.cut ⟨1,9,#[tagScalar x,tagScalar y,0,x,y,x*y,0x7fffffffffffffff,x*y,
      (x*y) <<< 1,tagScalar (x*y),0,0,0,0,0,0,0]⟩ (by witness_refl) ?_
    refine .emit (i := .aluImm .lshr64 12 9 1) (Slot.of_decode code rfl) (.imm (x := x*y) shift) ?_
    refine .emit (i := .aluImm .add64 13 12 3) (Slot.of_decode code rfl) (.imm (x := x*y+3) rfl) ?_
    refine .emit (i := .aluImm .shl64 14 13 1) (Slot.of_decode code rfl) (.imm (x := (x*y+3) <<< 1) rfl) ?_
    refine .emit (i := .aluImm .or64 15 14 1) (Slot.of_decode code rfl)
      (.imm (x := tagScalar (x*y+3)) rfl) ?_
    refine Plan.cut ⟨1,13,#[tagScalar x,tagScalar y,0,x,y,x*y,0x7fffffffffffffff,x*y,
      (x*y) <<< 1,tagScalar (x*y),0,0,x*y,x*y+3,(x*y+3) <<< 1,tagScalar (x*y+3),0]⟩
      (by witness_refl) ?_
    exact .ret (ty := .i64) (r := 15) (tok := 10) (rest := {}) rfl (fits rfl sa)
      (.inl sa) (Slot.of_decode code rfl) rfl
  · intro zero
    rw [result,ite_eq_right (by simp [zero] : ¬ (x*y != 0) = true)]
    refine .drop (u := x*y) (rest := {}) rfl ?_
    refine .emit (i := .const64 .i64 16 (tagScalar z)) (Slot.of_decode code rfl) .const ?_
    exact .ret (ty := .i64) (r := 16) (tok := 11) (rest := {}) rfl
      (FitsAtom.literal (fallback zero)) (fallback zero) (Slot.of_decode code rfl) rfl

theorem verified (x y z : UInt64) (sx : x.toNat < 2^63) (sy : y.toNat < 2^63)
    (room : (x*y).toNat + 3 < 2^63) (fallback : x*y = 0 → Taggable z) :
    Verified (source z) [x,y] (result x y z) := by
  refine Entry.verified (entry x y z sx sy room fallback) ?_ ?_ ?_
  · refine ⟨⟨Nat.zero_lt_succ _,?_⟩,rfl⟩
    intro d hd
    obtain rfl := List.mem_singleton.mp hd
    refine ⟨?_,rfl⟩
    simp [NoShadowDecl,source,binary,AlphaHygiene.markAll,AlphaHygiene.scan,
      AlphaHygiene.mark,BitSet.contains_empty,BitSet.contains_insert]
  · rw [image,linked_wf_suffix]; witness_refl
  · refine ⟨4,?_⟩
    change evalPureExp 2 (source z).funcs [(2,.scalar (x*y)),(1,.scalar y),(0,.scalar x)] []
      (if x*y != 0 then .letVal 3 (.prim .add (.var 2) (.scalar 3)) (.ret (.var 3))
       else .ret (.scalar z)) = some (.scalar (result x y z))
    unfold result
    split <;> rfl

/-- The fallback needs a valid representation precisely on the zero arm. -/
theorem entry_iff (x y z : UInt64) (sx : x.toNat < 2^63) (sy : y.toNat < 2^63)
    (room : (x*y).toNat + 3 < 2^63) :
    Entry (perceusCompileModule (source z)) [x,y] (result x y z) ↔ (x*y = 0 → Taggable z) := by
  refine ⟨fun cert zero => ?_,entry x y z sx sy room⟩
  simpa [result,zero] using cert.taggable

end Product

end Sinter.Assurance.Lowering.ScalarFlow
