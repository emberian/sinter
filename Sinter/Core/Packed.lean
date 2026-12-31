/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.Sem

/-! A two-result SIMD operation. Both arguments are gathered from the
incoming bank. The two scalar destinations remain the public interface,
so a pack needs no fresh SSA names or observable temporary registers. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Sinter.Core
open Sinter.Ir Sinter.Isa.FloatSimd

namespace Packed

inductive Op where
  | add | sub | xor | and | or
  | fadd (raw : Bool) | fsub (raw : Bool) | fmul (raw : Bool) | fdiv (raw : Bool)
  deriving DecidableEq, Repr, Inhabited

def Op.vector : Op → FpSimdOp
  | .add => .i64x2Add
  | .sub => .i64x2Sub
  | .xor => .v128Xor
  | .and => .v128And
  | .or => .v128Or
  | .fadd _ => .f64x2Add
  | .fsub _ => .f64x2Sub
  | .fmul _ => .f64x2Mul
  | .fdiv _ => .f64x2Div

def Op.raw : Op → Bool
  | .fadd r | .fsub r | .fmul r | .fdiv r => r
  | _ => false

def Op.floating : Op → Bool
  | .fadd _ | .fsub _ | .fmul _ | .fdiv _ => true
  | _ => false

def Op.scalar : Op → UInt64 → UInt64 → UInt64
  | .add => (· + ·)
  | .sub => (· - ·)
  | .xor => (· ^^^ ·)
  | .and => (· &&& ·)
  | .or => (· ||| ·)
  | .fadd false => evalF64Bin .add
  | .fsub false => evalF64Bin .sub
  | .fmul false => evalF64Bin .mul
  | .fdiv false => evalF64Bin .div
  | .fadd true => fun a b => (Float.ofBits a + Float.ofBits b).toBits
  | .fsub true => fun a b => (Float.ofBits a - Float.ofBits b).toBits
  | .fmul true => fun a b => (Float.ofBits a * Float.ofBits b).toBits
  | .fdiv true => fun a b => (Float.ofBits a / Float.ofBits b).toBits

/-- Raw Lean arithmetic keeps native NaN payloads. Applying the canonical
Wasm operation to these pairs would change observable bits. -/
def zip64 (f : UInt64 → UInt64 → UInt64) (a b : V128) : V128 :=
  packLanes 64 2 fun i =>
    (f (UInt64.ofBitVec (getLane a 64 i)) (UInt64.ofBitVec (getLane b 64 i))).toBitVec

def Op.eval (op : Op) (a b c d : UInt64) : Option (UInt64 × UInt64) :=
  if op.raw then some (unpackV128 (zip64 op.scalar (packV128 a b) (packV128 c d)))
  else evalFpSimdCode op.vector.code a b c d 0 0 0

private theorem pack (x y : UInt64) : packV128 x y = y.toBitVec ++ x.toBitVec := by
  unfold packV128
  rw [BitVec.or_comm, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  rfl

private theorem unpack (x y : UInt64) : unpackV128 (packV128 x y) = (x,y) := by
  rw [pack]
  exact Prod.ext (congrArg UInt64.ofBitVec BitVec.extractLsb'_append_eq_right)
    (congrArg UInt64.ofBitVec BitVec.extractLsb'_append_eq_left)

theorem zip64_ok (f : UInt64 → UInt64 → UInt64) (a b c d : UInt64) :
    unpackV128 (zip64 f (packV128 a b) (packV128 c d)) = (f a c, f b d) := by
  have join (g : Nat → BitVec 64) :
      packLanes 64 2 g = packV128 (UInt64.ofBitVec (g 0)) (UInt64.ofBitVec (g 1)) := by
    change (0#128 ||| ((g 0).setWidth 128 <<< 0)) ||| ((g 1).setWidth 128 <<< 64) = _
    rw [BitVec.zero_or,BitVec.shiftLeft_zero]
    rfl
  unfold zip64
  rw [join,unpack,pack,pack]
  simp only [getLane,Nat.zero_mul,Nat.one_mul,BitVec.extractLsb'_append_eq_right,
    BitVec.extractLsb'_append_eq_left]

/-- The actual packed opcode agrees with two scalar operations on all
input bit patterns. In particular no finite-number premise is needed. -/
theorem Op.lanes (op : Op) (a b c d : UInt64) :
    op.eval a b c d = some (op.scalar a c, op.scalar b d) := by
  cases op
  case xor =>
    change some (unpackV128 (packV128 a b ^^^ packV128 c d)) = some (a ^^^ c,b ^^^ d)
    rw [← unpack (a ^^^ c) (b ^^^ d),pack,pack,pack,BitVec.xor_append]
    rfl
  case and =>
    change some (unpackV128 (packV128 a b &&& packV128 c d)) = some (a &&& c,b &&& d)
    rw [← unpack (a &&& c) (b &&& d),pack,pack,pack,BitVec.and_append]
    rfl
  case or =>
    change some (unpackV128 (packV128 a b ||| packV128 c d)) = some (a ||| c,b ||| d)
    rw [← unpack (a ||| c) (b ||| d),pack,pack,pack,BitVec.or_append]
    rfl
  case add => exact congrArg some (zip64_ok Op.add.scalar a b c d)
  case sub => exact congrArg some (zip64_ok Op.sub.scalar a b c d)
  case fadd r =>
    cases r
    · exact congrArg some (zip64_ok (Op.fadd false).scalar a b c d)
    · exact congrArg some (zip64_ok (Op.fadd true).scalar a b c d)
  case fsub r =>
    cases r
    · exact congrArg some (zip64_ok (Op.fsub false).scalar a b c d)
    · exact congrArg some (zip64_ok (Op.fsub true).scalar a b c d)
  case fmul r =>
    cases r
    · exact congrArg some (zip64_ok (Op.fmul false).scalar a b c d)
    · exact congrArg some (zip64_ok (Op.fmul true).scalar a b c d)
  case fdiv r =>
    cases r
    · exact congrArg some (zip64_ok (Op.fdiv false).scalar a b c d)
    · exact congrArg some (zip64_ok (Op.fdiv true).scalar a b c d)

structure Lane where
  dst : VReg
  x : VReg
  y : VReg
  deriving DecidableEq, Repr, Inhabited

def Op.slot (op : Op) (l : Lane) : SinterSlot :=
  let fp := fun f : FpSimdOp => SinterSlot.fpSimd f.code l.dst l.x l.y noReg 0
  match op with
  | .add => .alu .add64 l.dst l.x l.y
  | .sub => .alu .sub64 l.dst l.x l.y
  | .xor => .alu .xor64 l.dst l.x l.y
  | .and => .alu .and64 l.dst l.x l.y
  | .or => .alu .or64 l.dst l.x l.y
  | .fadd r => fp (if r then .f64AddRaw else .f64Add)
  | .fsub r => fp (if r then .f64SubRaw else .f64Sub)
  | .fmul r => fp (if r then .f64MulRaw else .f64Mul)
  | .fdiv r => fp (if r then .f64DivRaw else .f64Div)

structure Pair where
  op : Op
  lo : Lane
  hi : Lane
  deriving DecidableEq, Repr, Inhabited

def Pair.independent (p : Pair) : Bool :=
  p.lo.dst != p.hi.dst && p.hi.x != p.lo.dst && p.hi.y != p.lo.dst &&
  p.lo.x != p.hi.dst && p.lo.y != p.hi.dst && p.lo.y != noReg && p.hi.y != noReg

private def candidate : SinterSlot → Option (Op × Lane)
  | .alu op d x y => do
    let k ← match op with
      | .add64 => some Op.add | .sub64 => some .sub | .xor64 => some .xor
      | .and64 => some .and | .or64 => some .or | _ => none
    return (k,⟨d,x,y⟩)
  | .fpSimd code d x y _ _ => do
    let k ← match ← FpSimdOp.ofCode? code with
      | .f64Add => some (Op.fadd false) | .f64AddRaw => some (.fadd true)
      | .f64Sub => some (.fsub false) | .f64SubRaw => some (.fsub true)
      | .f64Mul => some (.fmul false) | .f64MulRaw => some (.fmul true)
      | .f64Div => some (.fdiv false) | .f64DivRaw => some (.fdiv true)
      | _ => none
    return (k,⟨d,x,y⟩)
  | _ => none

/-- Replay the proposal against both complete slots, including unused
fields. A future change in the proposer cannot widen the proof boundary. -/
def recognize? (a b : SinterSlot) : Option Pair := do
  let (op,l) ← candidate a
  let (k,h) ← candidate b
  let p := Pair.mk op l h
  if op == k && p.independent && op.slot l == a && op.slot h == b then some p else none

/-- Straight-line instruction estimates (scalar pair, packed pair), assuming
register inputs and distinct result homes. A repeated operand vector needs
only one gather. Both native templates immediately extract both results.
Only canonical FP saves a second NaN check. Count its ordered path on x86
and the branchless mask, constant, broadcast, select and copy on ARM. -/
def Pair.cost (p : Pair) (arm : Bool) : Nat × Nat :=
  let gathers := if p.lo.x == p.lo.y && p.hi.x == p.hi.y then 1 else 2
  let canonical := p.op.floating && !p.op.raw
  let check := if canonical then (if arm then 5 else 4) else 0
  -- ARM raw FP has three-address scalar operations. Canonical FP uses
  -- two input copies and one output copy. SSE uses a destructive lhs.
  let copies := if !p.op.floating then 0 else if arm then (if canonical then 3 else 0) else 1
  let scalar := 2 * (copies + 1 + check)
  -- ZIP1 or MOV + PUNPCK. Integer inputs also cross register banks.
  let gather := (if arm then 1 else 2) + (if p.op.floating then 0 else if arm then 2 else 1)
  let extract := if arm then (if p.op.floating then 2 else 4) else 3
  (scalar, gathers * gather + 1 + check + extract)

/-- Do not spend the savings on an operand used in opposite lanes, or
pack an in-place recurrence. Dependencies between the two slots are
checked separately by recognition. Leave ties scalar. -/
def Pair.profitable (p : Pair) (arm : Bool) : Bool :=
  let fresh := fun (l : Lane) => l.dst != l.x && l.dst != l.y
  let (scalar,vector) := p.cost arm
  fresh p.lo && fresh p.hi && p.lo.x != p.hi.y && p.lo.y != p.hi.x && vector < scalar

/-- Use the more conservative SSE estimate for target-independent regions.
Filtering can only narrow the set of replayed proposals. -/
def select? (a b : SinterSlot) (arm := false) : Option Pair :=
  (recognize? a b).filter (·.profitable arm)

/-- Strict savings in the model, independently of the semantic proof. -/
theorem select_cheaper {a b : SinterSlot} {p : Pair} {arm : Bool}
    (e : select? a b arm = some p) : (p.cost arm).2 < (p.cost arm).1 := by
  have h : p.profitable arm := (Option.filter_eq_some_iff.mp e).2
  unfold Pair.profitable at h
  cases hc : p.cost arm with
  | mk scalar vector =>
    rw [hc] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.2

theorem select_ok {a b : SinterSlot} {p : Pair} {arm : Bool} (e : select? a b arm = some p) :
    p.independent ∧ p.op.slot p.lo = a ∧ p.op.slot p.hi = b := by
  have e := (Option.filter_eq_some_iff.mp e).1
  obtain ⟨⟨op,l⟩,_,h⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨⟨k,r⟩,_,e⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at e
  split at e <;> try contradiction
  next hit =>
    cases e
    simp only [Bool.and_eq_true,beq_iff_eq] at hit
    exact ⟨hit.1.1.2,hit.1.2,hit.2⟩

end Packed
end Sinter.Core
