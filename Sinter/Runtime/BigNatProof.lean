-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Perceus.TaggedWord
import Sinter.Runtime.BigNat

set_option autoImplicit false
namespace Sinter.Runtime.BigNat
open Perceus Sinter.Ir

/-- A heap-independent view of one runtime result. -/
inductive Value where
  | small (word : UInt64)
  | boxed (limbs : Limbs)
  deriving DecidableEq, Repr

def encode (n : Nat) : Value :=
  if n < 2^62 then .small (tagScalar n.toUInt64) else .boxed (digits n)

def Value.decode : Value → Nat
  | .small w => (untagScalar w).toNat
  | .boxed ds => toNat ds

def Value.valid : Value → Prop
  | .small w => isTaggedScalar w ∧ w.toNat < 2^63
  | .boxed ds => canonical ds ∧ 2^62 ≤ toNat ds

theorem small_word (x : Nat) (h : x < 2^63) :
    (tagScalar x.toUInt64).toNat = x * 2 + 1 := by
  rw [tagged_nat, Nat.toUInt64_eq, UInt64.toNat_ofNat']
  omega

theorem decode_encode (n : Nat) : (encode n).decode = n := by
  unfold encode
  split
  · rw [Value.decode, untagScalar_tagScalar _ (by rw [Nat.toUInt64_eq,UInt64.toNat_ofNat']; omega),
        Nat.toUInt64_eq,UInt64.toNat_ofNat']
    omega
  · exact toNat_digits n

theorem encode_valid (n : Nat) : (encode n).valid := by
  unfold encode
  split
  · exact ⟨isTaggedScalar_tagScalar _,by rw [small_word n (by omega)]; omega⟩
  · exact ⟨canonical_digits _,by rw [toNat_digits]; omega⟩

theorem encode_decode (v : Value) (h : v.valid) : encode v.decode = v := by
  cases v with
  | small w =>
    obtain ⟨odd,lt⟩ := h
    have bit : w.toNat % 2 = 1 := by
      have eq := congrArg UInt64.toNat (beq_iff_eq.mp odd : w &&& (1 : UInt64) = 1)
      rw [UInt64.toNat_and] at eq
      change w.toNat &&& (2^1 - 1) = 1 at eq
      exact (Nat.and_two_pow_sub_one_eq_mod _ 1).symm.trans eq
    have hw : (Value.small w).decode = w.toNat / 2 := by
      rw [Value.decode, untagScalar, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
      rfl
    rw [encode,hw,ite_eq_left (by omega)]
    congr 1
    apply UInt64.toNat_inj.mp
    rw [small_word _ (by omega)]
    omega
  | boxed ds =>
    obtain ⟨can,large⟩ := h
    rw [encode,Value.decode,ite_eq_right (by omega)]
    exact congrArg Value.boxed (canonical_unique (canonical_digits _) can (toNat_digits _))

theorem value_unique (x y : Value) (hx : x.valid) (hy : y.valid) (h : x.decode = y.decode) :
    x = y := (encode_decode x hx).symm.trans ((congrArg encode h).trans (encode_decode y hy))

/-- These are the payload and sign-bit tests of the inline SSA prefix. -/
def addCandidate (a b : UInt64) := a - 1 + b
def subCandidate (a b : UInt64) := a - b + 1

theorem small_add (x y : Nat) (hx : x < 2^62) (hy : y < 2^62) :
    let w := addCandidate (tagScalar x.toUInt64) (tagScalar y.toUInt64)
    w.toNat = (x+y)*2+1 ∧ (w.toNat < 2^63 ↔ x+y < 2^62) ∧
    (if w.toNat < 2^63 then Value.small w else .boxed (add (digits x) (digits y))) =
      encode (x+y) := by
  let w := addCandidate (tagScalar x.toUInt64) (tagScalar y.toUInt64)
  have hw : w.toNat = (x+y)*2+1 := by
    rw [show w = tagScalar (x.toUInt64 + y.toUInt64) from tagged_add ..,
        tagged_nat, UInt64.toNat_add]
    simp only [Nat.toUInt64_eq,UInt64.toNat_ofNat']
    omega
  have bound : w.toNat < 2^63 ↔ x+y < 2^62 := by omega
  refine ⟨hw,bound,?_⟩
  rw [encode]
  split
  · rename_i h
    rw [ite_eq_left (bound.mp h)]
    exact congrArg Value.small (UInt64.toNat_inj.mp
      (hw.trans (small_word _ (by omega)).symm))
  · rename_i h
    rw [ite_eq_right (mt bound.mpr h)]
    apply congrArg Value.boxed
    apply canonical_unique (canonical_trim _) (canonical_digits _)
    change toNat (add (digits x) (digits y)) = _
    rw [toNat_add,toNat_digits,toNat_digits,toNat_digits]

theorem small_sub (x y : Nat) (hx : x < 2^62) (hy : y < 2^62) :
    let w := subCandidate (tagScalar x.toUInt64) (tagScalar y.toUInt64)
    (w.toNat ≥ 2^63 ↔ x < y) ∧
    Value.small (if w.toNat ≥ 2^63 then 1 else w) = encode (x-y) := by
  let w := subCandidate (tagScalar x.toUInt64) (tagScalar y.toUInt64)
  have hw : w.toNat = (2^64 - (y*2+1) + (x*2+1) + 1) % 2^64 := by
    unfold w subCandidate
    rw [UInt64.toNat_add,UInt64.toNat_sub,small_word x (by omega),small_word y (by omega),
        UInt64.toNat_one]; omega
  have bound : w.toNat ≥ 2^63 ↔ x < y := by omega
  refine ⟨bound,?_⟩
  rw [encode,ite_eq_left (show x-y < 2^62 by omega)]
  change Value.small (if w.toNat ≥ 2^63 then 1 else w) = _
  by_cases h : w.toNat ≥ 2^63
  · rw [ite_eq_left h]
    rw [Nat.sub_eq_zero_of_le (by omega : x ≤ y)]
    rfl
  · rw [ite_eq_right h]
    apply congrArg Value.small
    apply UInt64.toNat_inj.mp
    rw [small_word (x-y) (by omega)]
    omega

theorem small_mul (x y : UInt64) :
    let p := evalWide .umulWide64 x y 0
    (p.2 = 0 ∧ p.1.toNat < 2^62 ↔ x.toNat * y.toNat < 2^62) ∧
    (if p.2 = 0 ∧ p.1.toNat < 2^62 then Value.small (tagScalar p.1)
     else .boxed (mul (digits x.toNat) (digits y.toNat))) = encode (x.toNat * y.toNat) := by
  let p := evalWide .umulWide64 x y 0
  have eq : p.1.toNat + 2^64 * p.2.toNat = x.toNat * y.toNat := wide_product x y
  have ok : p.2 = 0 ∧ p.1.toNat < 2^62 ↔ x.toNat * y.toNat < 2^62 := by
    rw [← UInt64.toNat_inj,UInt64.toNat_zero]; omega
  refine ⟨ok,?_⟩
  rw [encode]
  split
  · rename_i h
    rw [ite_eq_left (ok.mp h)]
    rfl
  · rename_i h
    rw [ite_eq_right (mt ok.mpr h)]
    apply congrArg Value.boxed
    apply canonical_unique (canonical_trim _) (canonical_digits _)
    change toNat (mul (digits x.toNat) (digits y.toNat)) = _
    rw [toNat_mul,toNat_digits,toNat_digits,toNat_digits]

theorem numeric_boundaries :
    encode (2^62-1) = .small 0x7fffffffffffffff ∧
    encode (2^62-1+1) = .boxed [2^62] ∧ encode (2^128) = .boxed [0,0,1] ∧
    add [0xffffffffffffffff,0xffffffffffffffff] [1] = [0,0,1] ∧
    sub [0,0,1] [1] = [0xffffffffffffffff,0xffffffffffffffff] ∧
    mul [0,1] [0,1] = [0,0,1] ∧ cmp [0,1] [0xffffffffffffffff] = .gt := by
  decide +kernel

/-- #tooth. Reject duplicate representations, negative zero, a missing
    carry, a truncated product, a low-word comparison and unsigned wrap. -/
theorem tooth_numeric_boundaries :
    ¬ (Value.boxed [0,0,1,0]).valid ∧ ¬ (Value.boxed [1]).valid ∧
    ¬ (Value.small 0x8000000000000001).valid ∧
    encode (2^63) ≠ .small 1 ∧ encode (2^128) ≠ .small 1 ∧
    add [0xffffffffffffffff] [1] ≠ [] ∧ sub [0] [1] ≠ [0xffffffffffffffff] ∧
    mul [0,1] [0,1] ≠ [] ∧ cmp [0,1] [1] ≠ .lt := by
  simp only [Value.valid, canonical]
  decide +kernel


end Sinter.Runtime.BigNat
namespace Sinter.Runtime.BigNat
open Perceus Sinter.Ir

/-- Stop immediately before dispatch. The runtime prefix supplies only
    the callee numbers. No slow call or translation validator runs here. -/
def inlineDecl (op : NumOp) : SinterFunc :=
  lowerAnfDecl (Array.replicate NumLayout.count default)
    { name := "binary", params := [(0,.owned),(1,.owned)]
      body := .letVal 2 (.runtimeCall (.numeric op) [.var 0,.var 1]) (.ret (.var 2)) }

def advance (m : SinterModule) : Nat → ExecState → Option ExecState
  | 0,st => some st
  | n+1,st => do
    let .next next ← stepState m st | none
    advance m n next

/-- Read the branch's real flag, the register passed to the return block
    and the callee on the other edge. -/
def dispatch (op : NumOp) (x y : UInt64) : Option (UInt64 × UInt64 × UInt16) := do
  let f := inlineDecl op
  let b ← f.blocks[0]?
  let args ← f.getArgs b.paramsOff b.paramsCnt
  let regs := bindParams (Array.replicate f.numRegs.toNat 0) args [x,y]
  let st ← advance { funcs := #[f], entryFunc := 0 } (b.endOp.toNat - 1)
    { funcId := 0, blkId := 0, pc := 0, regs, frames := [], arenas := #[], snaps := [] }
  let .brCond flag yes off cnt no _ _ _ ← f.getSlot? st.pc.toNat | none
  let [r] ← f.getArgs off cnt | none
  let target ← f.blocks[yes.toNat]?
  let [formal] ← f.getArgs target.paramsOff target.paramsCnt | none
  let .ret .i64 ret _ ← f.getSlot? target.startOp.toNat | none
  guard (ret == formal)
  let cold ← f.blocks[no.toNat]?
  let .call _ _ _ fn argOff argCount _ ← f.getSlot? cold.startOp.toNat | none
  guard ((← f.getArgs argOff argCount) == args)
  return (rdReg st.regs flag,rdReg st.regs r,fn)

set_option maxRecDepth 131072
set_option maxHeartbeats 1200000

theorem tooth_dispatch :
    (dispatch .add 3 5).map Prod.fst = some 1 ∧
    (dispatch .add 0x7fffffffffffffff 3).map Prod.fst = some 0 ∧
    (dispatch .sub 3 5).map (·.2.1) = some 1 ∧
    (dispatch .mul 0x200000001 0x200000001).map Prod.fst = some 0 ∧
    (dispatch .mul 3 128).map Prod.fst = some 0 := by decide +kernel


end Sinter.Runtime.BigNat

namespace Sinter.Runtime.BigNat
open Sinter.Perceus

def realize : NatPayload → Value
  | .small w => .small (tagScalar w)
  | .boxed ds => .boxed ds

theorem realize_payload (n : Nat) : realize (NatPayload.encode n) = encode n := by
  unfold NatPayload.encode encode limit
  split <;> rfl

theorem exact_arithmetic (op : NatArith) (a b : Nat) :
    let v := realize (NatPayload.encode (toNat (op.limbs a b)))
    v.valid ∧ v.decode = op.compute a b := by
  simp only [realize_payload, NatArith.correct]
  exact ⟨encode_valid _, decode_encode _⟩

end Sinter.Runtime.BigNat
