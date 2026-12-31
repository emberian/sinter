/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.AutoVectorize
import Sinter.Perceus.ArrayLayout

/-! Materialize the unary-key slice ABI. The caller supplies a valid view
covering the prefix and n whole payload words without mask wrap, n in v0 and the key in v1.
Both the unrolled main loop and the scalar tail thread the linear token. -/
set_option autoImplicit false
namespace Sinter.Foundry.ExoSchedule
open Sinter.Core Sinter.Core.Counted Sinter.Ir Sinter.Isa.FloatSimd

def scalarKernel (op : Op) (view : UInt16 := 0) (offset : UInt32 := 0) : SRegion :=
  .counted { view, count := 0, op, operands := #[1], offset }

def alu : Op → AluOp
  | .xor => .xor64
  | .and => .and64
  | .or => .or64
  | .add => .add64
  | .sub => .sub64

theorem alu_ok (op : Op) (x k : UInt64) :
    evalAlu (alu op) x k = some (op.scalar x k) := by cases op <;> rfl

def scalarAt (op : Op) (base key : UInt64) (disp : UInt32) (v : ArenaView) : Option ArenaView :=
  (evalAlu (alu op) (v.readMasked .w64 true base disp) key).map
    (v.writeMasked .w64 base disp)

def packedAt (op : Op) (base key : UInt64) (disp : UInt32) (v : ArenaView) : Option ArenaView :=
  let xy := v.readMasked128 base disp
  (evalFpSimdCode op.vector.code xy.1 xy.2 key key 0 0 0).map fun p =>
    v.writeMasked128 base disp p.1 p.2

/-- Masking the two addresses separately can wrap the second word back
to zero. Only fuse an adjacent pair. The first scalar store cannot alter
the second scalar load, even though both use the same mutable view. -/
theorem packedAt_ok (op : Op) (base key : UInt64) (d : UInt32) (v : ArenaView)
    (adjacent : v.maskedOff base (d+8) = v.maskedOff base d + 8) :
    packedAt op base key d v =
      (scalarAt op base key d v).bind (scalarAt op base key (d+8)) := by
  have addr (b : ByteArray) :
      ({v with bytes := b} : ArenaView).maskedOff base (d+8) = v.maskedOff base d + 8 := adjacent
  simp only [packedAt,scalarAt,packed_op,alu_ok,Option.map_some,Option.bind_some,
    ArenaView.readMasked128,ArenaView.writeMasked128,ArenaView.readMasked,ArenaView.writeMasked,addr]
  rw [Slab.baReadU64LE_write_disjoint _ _ _ _ (Or.inl (Nat.le_refl _))]

def lower (name : String) (region : SRegion) : Option SinterFunc := do
  let .counted l := region | none
  guard (l.count == 0 && l.operands == #[1] && [1,2,4,8].contains l.width)
  guard (!l.packed || l.width % 2 == 0)
  guard (l.offset.toNat + 8*l.width ≤ 2^31)
  let stride := (8*l.width).toUInt32
  let lanes := if l.packed then 2 else 1
  let w := if l.packed then MemWidth.w128 else .w64
  let ty := if l.packed then ValTy.v128 else .i64
  let mut regs : Array ValTy := #[.i64,.i64,.tok,.i64,.i64,.i64,ty,.i64,.tok,.i64,.tok,
                                 .i64,.i64,.tok,.i64,.tok]
  let key := if l.packed then SinterSlot.fpSimd FpSimdOp.v128FromPair64.code 6 1 1 noReg 0
             else .mov .i64 6 1
  let mut slots : Array SinterSlot := #[
    .const64 .i64 3 0, .aluImm .shl64 4 0 3, .aluImm .and64 5 4 (0-stride), key, .br 1 2 1 2,
    .observePt 0 8, .cmp .ult false 9 7 5, .brCond 9 2 0 0 3 4 1 8]
  let mut tok : VReg := 10
  for i in [:l.width / lanes] do
    let disp := l.offset + (8*i*lanes).toUInt32
    let v := regs.size.toUInt16
    regs := regs ++ #[ty,ty,.tok]
    let op := if l.packed then SinterSlot.fpSimd l.op.vector.code (v+1) v 6 noReg 0
              else .alu (alu l.op) (v+1) v 6
    slots := slots ++ #[.sliceLoad w true v l.view 7 tok disp,op,
                       .sliceStore w (v+2) l.view 7 (v+1) tok disp]
    tok := v+2
  let ep := slots.size.toUInt32 + 2
  let v := regs.size.toUInt16
  regs := regs ++ #[.i64,.i64,.tok,.i64,.tok]
  slots := slots ++ #[
    .aluImm .add64 11 7 stride, .br 1 5 1 tok,
    .observePt 1 13, .cmp .ult false 14 12 4, .brCond 14 4 0 0 5 0 0 13,
    .sliceLoad .w64 true v l.view 12 15 l.offset, .alu (alu l.op) (v+1) v 1,
    .sliceStore .w64 (v+2) l.view 12 (v+1) 15 l.offset,
    .aluImm .add64 (v+3) 12 8, .br 3 6 1 (v+2),
    .ret .i64 0 (v+4)]
  return SinterFunc.ofSlots name 2 .i64 regs
    #[⟨0,5,0,2,2⟩,⟨5,8,3,1,8⟩,⟨8,ep,0,0,10⟩,⟨ep,ep+3,7,1,13⟩,
      ⟨ep+3,ep+8,0,0,15⟩,⟨ep+8,ep+9,0,0,v+4⟩]
    slots #[0,1,3,7,7,11,v+3,12]

/-- The slice ABI accepts a scalar map and selects the packed schedule
before assigning the loop labels, registers and observation PCs. -/
def compileMap (name : String) (op : Op) (view : UInt16 := 0) (offset : UInt32 := 0) :
    Option SinterFunc :=
  lower name (autoVectorizeRegion (scalarKernel op view offset))

/-- A unique raw array (tag 0xfff8) at the view base. The caller passes
the initialized word count, excluding spare capacity and the header. -/
def compileFlatMap (name : String) (op : Op) (view : UInt16 := 0) : Option SinterFunc :=
  compileMap name op view Sinter.Perceus.ArrayLayout.dataOff

end Sinter.Foundry.ExoSchedule
