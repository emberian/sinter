-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Runtime.BigNatProof

set_option autoImplicit false
namespace Sinter.Runtime.BigNat
open Perceus Sinter.Ir

private abbrev Bank := List (VReg × UInt64)

private def write (rs : Bank) (r : VReg) (v : UInt64) : Bank := (r,v) :: rs

/-- Semantics of a straight-line register prefix ending at the numeric
    branch. Decode the return register from the edge argument slab. -/
private def runPrefix (args : Array VReg) (rs : Bank) :
    List SinterSlot → Option (UInt64 × UInt64)
  | [] => none
  | sl :: rest => do
    let rd := fun i => (rs.lookup i).getD 0
    match sl with
    | .observePt .. => runPrefix args rs rest
    | .const64 _ d k => runPrefix args (write rs d k) rest
    | .aluImm op d x imm =>
      let k := UInt64.ofBitVec (imm.toBitVec.signExtend 64)
      runPrefix args (write rs d (← evalAlu op (rd x) k)) rest
    | .alu op d x y => runPrefix args (write rs d (← evalAlu op (rd x) (rd y))) rest
    | .cmp cc w d x y => runPrefix args (write rs d (evalCmp cc w (rd x) (rd y))) rest
    | .select _ d c x y => runPrefix args (write rs d (if rd c != 0 then rd x else rd y)) rest
    | .wide op lo hi x y z =>
      let p := evalWide op (rd x) (rd y) (if z == noReg then 0 else rd z)
      runPrefix args (write (write rs lo p.1) hi p.2) rest
    | .brCond flag _ off cnt _ _ _ _ =>
      guard (cnt == 1)
      let r ← args[off.toNat]?
      return (rd flag,rd r)
    | _ => none

def code (op : NumOp) : Option (Nat × Array VReg × List SinterSlot) := do
  let f := inlineDecl op
  let b ← f.blocks[0]?
  let slots ← f.decodeAllSlots
  return (f.numRegs.toNat,(← f.getArgs 0 7).toArray,slots.take b.endOp.toNat)

def branchResult (op : NumOp) (a b : UInt64) : Option (UInt64 × UInt64) := do
  let (_,args,slots) ← code op
  runPrefix args [(0,a),(1,b)] slots

set_option maxRecDepth 32768
set_option maxHeartbeats 300000
private def tags : List SinterSlot :=
  [.observePt 100 2, .alu .and64 3 0 1, .aluImm .and64 4 3 1]

theorem code_add :
    code .add = some (15,#[0,1,11,6,0,1,13],tags ++
      [.aluImm .sub64 5 0 1, .alu .add64 6 5 1, .const64 .i64 7 0,
       .cmp .sge false 8 6 7, .alu .and64 9 4 8, .brCond 9 2 3 1 1 0 0 2]) :=
  by decide +kernel

theorem code_sub :
    code .sub = some (16,#[0,1,12,7,0,1,14],tags ++
      [.alu .sub64 5 0 1, .aluImm .add64 6 5 1, .const64 .i64 8 0,
       .cmp .slt false 9 6 8, .const64 .i64 10 1, .select .i64 7 9 10 6,
       .brCond 4 2 3 1 1 0 0 2]) := by decide +kernel

theorem code_mul :
    code .mul = some (21,#[0,1,17,12,0,1,19],tags ++
      [.aluImm .lshr64 7 0 1, .aluImm .lshr64 8 1 1, .wide .umulWide64 5 6 7 8 noReg,
       .aluImm .lshr64 9 5 62, .alu .or64 10 6 9, .aluImm .shl64 11 5 1,
       .aluImm .or64 12 11 1, .const64 .i64 13 0, .cmp .eq false 14 10 13,
       .alu .and64 15 4 14, .brCond 15 2 3 1 1 0 0 2]) := by decide +kernel

theorem emit_add (a b : UInt64) :
    branchResult .add a b =
      some (((a &&& b) &&& (1 : UInt64)) &&& evalCmp .sge false (addCandidate a b) 0,
        addCandidate a b) := by rw [branchResult,code_add]; rfl

theorem emit_sub (a b : UInt64) :
    branchResult .sub a b =
      some ((a &&& b) &&& (1 : UInt64),
        if evalCmp .slt false (subCandidate a b) 0 != 0 then 1 else subCandidate a b) := by
  rw [branchResult,code_sub]; rfl

theorem emit_mul (a b : UInt64) :
    let p := evalWide .umulWide64 (untagScalar a) (untagScalar b) 0
    branchResult .mul a b =
      some (((a &&& b) &&& (1 : UInt64)) &&& evalCmp .eq false (p.2 ||| (p.1 >>> (62 : UInt64))) 0,
        tagScalar p.1) := by dsimp only; rw [branchResult,code_mul]; rfl


end Sinter.Runtime.BigNat
namespace Sinter.Runtime.BigNat
open Perceus Sinter.Ir

private def contiguous (bs : List SinterBlock) (start stop : Nat) : Bool :=
  match bs with
  | [] => start == stop
  | b :: tail => start == b.startOp.toNat && contiguous tail b.endOp.toNat stop

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1800000 in
/-- The native layout consumes blocks in index order. Cover every helper,
    including the unreachable-by-small-input shift-count trap. -/
theorem helpers_contiguous :
    SSA.funcs.toList.all (fun f => contiguous f.blocks.toList 0 f.numOps.toNat) = true :=
  by decide +kernel

/-- #tooth. Reserving the success block before the two early exits but
    emitting it afterwards breaks the certificate's ordered partition. -/
theorem tooth_shift_layout :
    let f := SSA.proc .shl
    contiguous (f.blocks.swapIfInBounds 3 5).toList 0 f.numOps.toNat = false :=
  by decide +kernel

theorem both_small (x y : UInt64) :
    (tagScalar x &&& tagScalar y) &&& (1 : UInt64) = 1 := by
  have hx : tagScalar x &&& 1 = 1 := beq_iff_eq.mp (isTaggedScalar_tagScalar _)
  have hy : tagScalar y &&& 1 = 1 := beq_iff_eq.mp (isTaggedScalar_tagScalar _)
  rw [UInt64.and_assoc,hy,hx]

theorem sign_bit (w : UInt64) :
    (0 ≤ w.toBitVec.toInt ↔ w.toNat < 2^63) := by
  have h := w.toNat_lt
  rw [BitVec.toInt_eq_toNat_cond]
  change (0 ≤ if 2 * w.toNat < 2^64 then (w.toNat : Int) else w.toNat - (2^64 : Int)) ↔ _
  split <;> omega

theorem promote_add (x y : Nat) (hx : x < 2^62) (hy : y < 2^62) :
    let a := tagScalar x.toUInt64
    let b := tagScalar y.toUInt64
    (branchResult .add a b).map (fun (ok,w) =>
      if ok = 1 then Value.small w else .boxed (add (digits x) (digits y))) =
        some (encode (x+y)) := by
  dsimp only
  rw [emit_add,both_small]
  have sign (w : UInt64) : evalCmp .sge false w 0 =
      if w.toNat < 2^63 then 1 else 0 := by
    change (if decide (0 ≤ w.toBitVec.toInt) then (1 : UInt64) else 0) = _
    simp [sign_bit]
  rw [sign, ← (small_add x y hx hy).2.2]
  split <;> rfl

theorem promote_sub (x y : Nat) (hx : x < 2^62) (hy : y < 2^62) :
    (branchResult .sub (tagScalar x.toUInt64) (tagScalar y.toUInt64)).map
      (fun (ok,w) => (ok,Value.small w)) = some (1,encode (x-y)) := by
  rw [emit_sub,both_small]
  have sign (w : UInt64) : evalCmp .slt false w 0 =
      if w.toNat ≥ 2^63 then 1 else 0 := by
    change (if decide (w.toBitVec.toInt < 0) then (1 : UInt64) else 0) = _
    have h : w.toBitVec.toInt < 0 ↔ w.toNat ≥ 2^63 := by have := sign_bit w; omega
    simp [h]
  rw [sign, ← (small_sub x y hx hy).2]
  split <;> rfl

theorem product_test (p : UInt64 × UInt64) :
    evalCmp .eq false (p.2 ||| (p.1 >>> (62 : UInt64))) 0 =
      if p.2 = 0 ∧ p.1.toNat < 2^62 then 1 else 0 := by
  have h : (p.2 ||| (p.1 >>> (62 : UInt64))) = 0 ↔ p.2 = 0 ∧ p.1.toNat < 2^62 := by
    have zero (x y : Nat) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
      constructor
      · intro h
        have hx : x = 0 := by
          calc
            x = x ||| (x ||| y) := by rw [h,Nat.or_zero]
            _ = 0 := by rw [← Nat.or_assoc,Nat.or_self,h]
        rw [hx,Nat.zero_or] at h
        exact ⟨hx,h⟩
      · rintro ⟨rfl,rfl⟩; rfl
    simp only [← UInt64.toNat_inj,UInt64.toNat_or,UInt64.toNat_zero,UInt64.toNat_shiftRight,
      show (62 : UInt64).toNat % 64 = 62 from rfl,Nat.shiftRight_eq_div_pow,zero]
    omega
  simp [evalCmp,h]

theorem promote_mul (x y : UInt64) (hx : x.toNat < 2^62) (hy : y.toNat < 2^62) :
    (branchResult .mul (tagScalar x) (tagScalar y)).map (fun (ok,w) =>
      if ok = 1 then Value.small w else .boxed (mul (digits x.toNat) (digits y.toNat))) =
        some (encode (x.toNat*y.toNat)) := by
  rw [emit_mul,both_small,untagScalar_tagScalar _ (by omega),untagScalar_tagScalar _ (by omega),
      product_test, ← (small_mul x y).2]
  split <;> rfl


end Sinter.Runtime.BigNat
