/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.IsleRules

/-! Register-parametric ISLE windows. The inverse reconstructs the actual
    SSA slots, including intermediate names, widths and operand order.
    Machine layout and replay use the same forward rule. -/
set_option autoImplicit false
namespace Sinter.Core.Isle
open Sinter.Ir

def sext (k : UInt32) := UInt64.ofBitVec (k.toBitVec.signExtend 64)

def cmpImm (arch : Arch) (small : Bool) (n : UInt64) : Bool :=
  match arch with
  | .x64 => small || sext n.toUInt32 == n
  | .arm64 => n < 4096

theorem cmpImm_x64 {n : UInt64} (h : cmpImm .x64 false n) : sext n.toUInt32 = n :=
  beq_iff_eq.mp h

theorem cmpImm_arm64 {n : UInt64} {small} (h : cmpImm .arm64 small n) : n < 4096 :=
  of_decide_eq_true h

inductive Combine where
  | add | swapped | sub
  deriving DecidableEq

def Combine.slot (d a t : VReg) : Combine → SinterSlot
  | .add => .alu .add64 d a t
  | .swapped => .alu .add64 d t a
  | .sub => .alu .sub64 d a t

inductive Mask where
  | reg (y : VReg)
  | imm (k : UInt32)
  deriving DecidableEq

def Mask.slot (d x : VReg) : Mask → SinterSlot
  | .reg y => .alu .and64 d x y
  | .imm k => .aluImm .and64 d x k

inductive Fusion where
  | shift (op : Combine) (a b t d : VReg) (k : UInt32) (disp : Option (VReg × UInt32))
  | offset (a b t d : VReg) (disp : UInt32)
  | mac (op : Combine) (a b c t d : VReg)
  | test (x : VReg) (mask : Mask) (t z d : VReg) (cc : CmpCond)
  | compare (n : UInt64) (ty : ValTy) (x t d : VReg) (small : Bool) (cc : CmpCond)
  | extract (x t d : VReg) (k width : UInt32)
  deriving DecidableEq

namespace Fusion

def slots : Fusion → List SinterSlot
  | .shift op a b t d k disp =>
    [.aluImm .shl64 t b k,op.slot d a t] ++
      (match disp with | some (r,n) => [.aluImm .add64 r d n] | none => [])
  | .offset a b t d n => [.alu .add64 t a b,.aluImm .add64 d t n]
  | .mac op a b c t d => [.alu .mul64 t b c,op.slot d a t]
  | .test x mask t z d cc => [mask.slot t x,.const64 .i64 z 0,.cmp cc false d t z]
  | .compare n ty x t d small cc => [.const64 ty t n,.cmp cc small d x t]
  | .extract x t d k w => [.aluImm .lshr64 t x k,.aluImm .and64 d t ((1 <<< w)-1)]

def operands (t : VReg) : SinterSlot → Option (Combine × VReg × VReg)
  | .alu .add64 d a b =>
    if t == b then some (.add,a,d) else if t == a then some (.swapped,b,d) else none
  | .alu .sub64 d a b => if t == b then some (.sub,a,d) else none
  | _ => none

/-- AArch64 can test a low contiguous mask as a logical immediate. -/
def lowWidth (n : UInt32) : Option UInt32 :=
  if n > 0 && n < 0x80000000 && n &&& (n+1) == 0 then
    some (n.toNat.log2+1).toUInt32
  else none

def mask? : SinterSlot → Option (VReg × VReg × Mask)
  | .alu .and64 t x y => some (t,x,.reg y)
  | .aluImm .and64 t x k => some (t,x,.imm k)
  | _ => none

def propose (arch : Arch) : List SinterSlot → Option Fusion
  | [.aluImm .shl64 t b k,op,.aluImm .add64 r _ n] => do
    let (tag,a,d) ← operands t op
    guard (arch == .x64 && k ≤ 3 && tag != .sub)
    return .shift tag a b t d k (some (r,n))
  | [m,.const64 .i64 z 0,.cmp cc false d _ _] => do
    let (t,x,mask) ← mask? m
    guard (cc == .eq || cc == .ne)
    if let .imm n := mask then guard (arch == .x64 || (lowWidth n).isSome)
    return .test x mask t z d cc
  | [.aluImm .shl64 t b k,op] => do
    let (tag,a,d) ← operands t op
    guard (if arch == .arm64 then decide (k < 64) else k ≤ 3 && tag != .sub)
    return .shift tag a b t d k none
  | [.alu .add64 t a b,.aluImm .add64 d _ n] =>
    if arch == .x64 then some (.offset a b t d n) else none
  | [.alu .mul64 t b c,op] => do
    guard (arch == .arm64)
    let (tag,a,d) ← operands t op
    return .mac tag a b c t d
  | [.const64 ty t n,.cmp cc small d x _] => do
    guard (cmpImm arch small n)
    return .compare n ty x t d small cc
  | [.aluImm .lshr64 t x k,.aluImm .and64 d _ n] => do
    let w ← lowWidth n
    guard (arch == .arm64 && k < 64 && k+w ≤ 64)
    return .extract x t d k w
  | _ => none

def separate : Fusion → Bool
  | .shift _ a _ t .. | .mac _ a _ _ t _ => a != t
  | .test _ _ t z .. => t != z
  | .compare _ _ x t .. => x != t
  | _ => true

def rule (a : Arch) : IsleRule (fun xs out => xs = out) (fun f out => slots f = out) where
  apply? xs := (propose a xs).filter fun f => decide (slots f = xs) && f.separate
  sound := by
    rintro xs f h _ rfl
    cases e : propose a xs <;> simp [e,Option.filter] at h
    obtain ⟨⟨eq,_⟩,rfl⟩ := h
    exact eq.symm

theorem replay {a xs f} (h : (rule a).apply? xs = some f) : xs = f.slots :=
  (rule a).sound h _ rfl

/-- Interpret a window over low words. The intermediate definitions are
    private to the window. The allocator checks their global use counts. -/
abbrev Bank := VReg → UInt64

def execute (r : Bank) : List SinterSlot → Option UInt64
  | [.alu op _ x y] => evalAlu op (r x) (r y)
  | [.aluImm op _ x n] => evalAlu op (r x) (sext n)
  | [.cmp cc w _ x y] => some (evalCmp cc w (r x) (r y))
  | .alu op d x y :: rest => do
    let v ← evalAlu op (r x) (r y)
    execute (fun i => if i = d then v else r i) rest
  | .aluImm op d x n :: rest => do
    let v ← evalAlu op (r x) (sext n)
    execute (fun i => if i = d then v else r i) rest
  | .const64 _ d n :: rest => execute (fun i => if i = d then n else r i) rest
  | _ => none

def combine (op : Combine) (x y : UInt64) := if op == .sub then x - y else x + y

def value (r : Bank) : Fusion → UInt64
  | .shift op a b _ _ k off =>
    combine op (r a) (r b <<< (sext k &&& 63)) + (off.map fun p => sext p.2).getD 0
  | .offset a b _ _ n => r a + r b + sext n
  | .mac op a b c .. => combine op (r a) (r b * r c)
  | .test x mask _ _ _ cc =>
    evalCmp cc false (r x &&& (match mask with | .reg y => r y | .imm k => sext k)) 0
  | .compare n _ x _ _ w cc => evalCmp cc w (r x) n
  | .extract x _ _ k w => (r x >>> (sext k &&& 63)) &&& sext ((1 <<< w)-1)

theorem sound {a xs f} (h : (rule a).apply? xs = some f) (r : Bank) :
    execute r xs = some (f.value r) := by
  have ok : f.separate := by
    cases e : propose a xs <;> simp [rule,e,Option.filter] at h
    obtain ⟨⟨_,ok⟩,rfl⟩ := h
    exact ok
  rw [replay h]
  cases f with
  | shift op a b t d k disp =>
    cases op <;> cases disp <;> simp [separate] at ok <;>
      simp [slots,Combine.slot,execute,evalAlu,ok,value,combine,UInt64.add_comm]
  | mac op =>
    cases op <;> simp [separate] at ok <;>
      simp [slots,Combine.slot,execute,evalAlu,ok,value,combine,UInt64.add_comm]
  | test x mask =>
    cases mask <;> simp [separate] at ok <;>
      simp [slots,Mask.slot,execute,evalAlu,ok,value]
  | compare => simp [separate] at ok; simp [slots,execute,ok,value]
  | _ => simp [slots,execute,evalAlu,value]

end Fusion
end Sinter.Core.Isle
