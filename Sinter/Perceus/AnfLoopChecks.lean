/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.NatScalar
import Sinter.Perceus.TaggedWord

/-! Correctness of the literal divider and regression checks for native RC lowering. -/
set_option autoImplicit false
set_option warningAsError true

namespace Sinter.Perceus.AnfLoopChecks
open Sinter.Ir LowerM

/-- #tooth. A zero target is a value, oversized keys still use the supplied
    association list and a later duplicate cannot change either answer. -/
theorem dense_lookup :
    let rows := [(1,0),(9,2),(1,4),(9,7)]
    let idx := DenseIndex.ofList 3 rows
    idx.lookup 0 = none ∧ idx.lookup 1 = some 0 ∧ idx.lookup 3 = none ∧
      idx.lookup 9 = some 2 ∧ (DenseIndex.ofList 0 rows).lookup 1 = some 0 := by
  decide +kernel

private theorem reciprocal_floor (x d m w err : Nat) (budget : x * err < 2^64 * w) (hd : 0 < d)
    (lo : 2^64 * w ≤ d * m) (hi : d * m < 2^64 * w + err) :
    x * m / (2^64 * w) = x / d := by
  apply Nat.div_eq_of_lt_le
  · calc
      _ ≤ x / d * (d * m) := Nat.mul_le_mul_left _ lo
      _ = x / d * d * m := (Nat.mul_assoc ..).symm
      _ ≤ x * m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
  · apply Nat.lt_of_mul_lt_mul_right (a := d)
    calc
      x * m * d = x * (d * m) := by ac_rfl
      _ ≤ x * (2^64 * w + err) := Nat.mul_le_mul_left _ (Nat.le_of_lt hi)
      _ = x * (2^64 * w) + x * err := Nat.mul_add ..
      _ < x * (2^64 * w) + 2^64 * w := Nat.add_lt_add_left budget _
      _ = (x + 1) * (2^64 * w) := (Nat.succ_mul ..).symm
      _ ≤ (d * (x / d + 1)) * (2^64 * w) :=
        Nat.mul_le_mul_right _ (Nat.lt_mul_div_succ x hd)
      _ = _ := by ac_rfl

private theorem remainder_eq (x d : UInt64) : x - x / d * d = x % d := by
  have hx := x.toNat_lt
  have bound := Nat.div_mul_le_self x.toNat d.toNat
  have prod : (x / d * d).toNat = x.toNat / d.toNat * d.toNat := by
    rw [UInt64.toNat_mul, UInt64.toNat_div, Nat.mod_eq_of_lt (by omega)]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub_of_le _ _ (by change (x / d * d).toNat ≤ x.toNat; omega), prod, UInt64.toNat_mod, Nat.mod_eq_sub_div_mul]

/-- High multiply followed by the overflow-free average and shift.
    This covers the entire UInt64 range, including bit 63. -/
def magicQuot (x m : UInt64) (k : Nat) : UInt64 :=
  let hi := (evalWide .umulWide64 x m 0).2
  (hi + ((x - hi) >>> 1)) >>> k.toUInt64

theorem reciprocal_correct (x d m : UInt64) (k : Nat)
    (valid : validReciprocal d.toNat m k = true) :
    magicQuot x m k = x / d ∧ x - magicQuot x m k * d = x % d := by
  unfold validReciprocal at valid
  obtain ⟨hd,hk,lo,hi⟩ := of_decide_eq_true valid
  have hx := x.toNat_lt
  have h := reciprocal_floor x.toNat _ _ _ _
    (Nat.mul_lt_mul_of_pos_right hx (Nat.mul_pos (by decide : 0 < 2) (Nat.two_pow_pos k))) hd lo hi
  rw [Nat.mul_add, Nat.mul_comm x.toNat (2^64), ← Nat.div_div_eq_div_mul,
      Nat.mul_add_div (by decide : 0 < 2^64), ← Nat.div_div_eq_div_mul] at h
  have high : x.toNat * m.toNat / 2^64 ≤ x.toNat := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < 2^64)
    exact Nat.le_trans (Nat.div_mul_le_self ..) (Nat.mul_le_mul_left _ (Nat.le_of_lt m.toNat_lt))
  let u := (evalWide .umulWide64 x m 0).2
  have hu : u.toNat = x.toNat * m.toNat / 2^64 := by
    change (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have le : u ≤ x := by change u.toNat ≤ x.toNat; omega
  have q : magicQuot x m k = x / d := by
    apply UInt64.toNat_inj.mp
    change ((u + ((x - u) >>> 1)) >>> k.toUInt64).toNat = _
    rw [UInt64.toNat_div, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      show k.toUInt64.toNat % 64 = k by simp [Nat.toUInt64, UInt64.toNat_ofNat',
        Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (show k < 2^64 by omega)],
      UInt64.toNat_add, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      show (1 : UInt64).toNat % 64 = 1 from rfl, UInt64.toNat_sub_of_le _ _ le, ← h]
    congr 1
    omega
  refine ⟨q, ?_⟩
  rw [q]
  exact remainder_eq x d

/-- Each step doubles the numerator, moving the quotient bit into q.
    The upper bound guarantees room for the final upward rounding. -/
private theorem bits_bound (d : UInt64) (n : Nat) (r q : UInt64)
    (hr : r.toNat < d.toNat)
    (room : (q.toNat * d.toNat + r.toNat) * 2^n ≤ (2^64-1) * d.toNat) :
    let a := (q.toNat * d.toNat + r.toNat) * 2^n
    let product := (reciprocalBits d n r q).toNat * d.toNat
    a ≤ product ∧ product < a + d.toNat := by
  dsimp only
  induction n generalizing r q with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one, reciprocalBits] at room ⊢
    split
    · next h =>
        have : r.toNat = 0 := by rw [beq_iff_eq.mp h]; rfl
        omega
    · next h =>
        have hn : r.toNat ≠ 0 := fun e => h (beq_iff_eq.mpr (UInt64.toNat_inj.mp e))
        have lt : q.toNat * d.toNat < (2^64-1) * d.toNat := by omega
        have hq := Nat.lt_of_mul_lt_mul_right lt
        rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.add_mul, Nat.one_mul]
        omega
  | succ n ih =>
    rw [Nat.pow_succ', ← Nat.mul_assoc] at room ⊢
    have fits := Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos n)) room
    have down : (d-r).toNat = d.toNat - r.toNat :=
      UInt64.toNat_sub_of_le _ _ (by change r.toNat ≤ d.toNat; omega)
    rw [reciprocalBits]
    dsimp only
    split
    · next h =>
        have sub := UInt64.toNat_sub_of_le _ _ h
        change (d-r).toNat ≤ r.toNat at h
        have bound : (q.toNat + q.toNat + 1) * d.toNat ≤ (2^64-1) * d.toNat := by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
          omega
        have hq := Nat.le_of_mul_le_mul_right bound (by omega)
        have eq : (q+q+1).toNat * d.toNat + (r-(d-r)).toNat =
            (q.toNat * d.toNat + r.toNat) * 2 := by
          rw [UInt64.toNat_add, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (show q.toNat + q.toNat < 2^64 by omega),
            Nat.mod_eq_of_lt (by omega), Nat.add_mul, Nat.add_mul, Nat.one_mul]
          omega
        rw [← eq] at room ⊢
        exact ih _ _ (by omega) room
    · next h =>
        change ¬(d-r).toNat ≤ r.toNat at h
        have bound : (q.toNat + q.toNat) * d.toNat ≤ (2^64-1) * d.toNat := by
          rw [Nat.add_mul]
          omega
        have hq := Nat.le_of_mul_le_mul_right bound (by omega)
        have small : (r+r).toNat = r.toNat + r.toNat := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by have := d.toNat_lt; omega)]
        have eq : (q+q).toNat * d.toNat + (r+r).toNat =
            (q.toNat * d.toNat + r.toNat) * 2 := by
          rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega), Nat.add_mul]
          omega
        rw [← eq] at room ⊢
        exact ih _ _ (by omega) room

/-- Specialization of the same long division to the upper half of a
    product. The input bound pays for up to twice the rounding error. -/
theorem narrow_correct (x d m : UInt64) (k : Nat) (small : x.toNat < 2^63)
    (hit : Core.NatScalar.multiplier d k = some m) :
    let hi := (evalWide .umulWide64 x m 0).2
    let q := hi >>> k.toUInt64
    q = x / d ∧ x - q * d = x % d := by
  let h := (1 : UInt64) <<< k.toUInt64
  by_cases hk : k < 64
  case neg =>
    simp [Core.NatScalar.multiplier,hk,guard] at hit
    cases hit
  by_cases bounds : h < d ∧ d - h < h
  case neg =>
    unfold h at bounds
    simp [Core.NatScalar.multiplier,hk,guard,bounds] at hit
    cases hit
  have hm : reciprocalBits d 64 h 0 = m := by
    unfold h at bounds ⊢
    simpa [Core.NatScalar.multiplier,hk,guard,bounds.1,bounds.2] using hit
  have shift : k.toUInt64.toNat % 64 = k := by
    simp [Nat.toUInt64,UInt64.toNat_ofNat',Nat.mod_eq_of_lt hk,
      Nat.mod_eq_of_lt (show k < 2^64 by omega)]
  have hp : h.toNat = 2^k := by
    unfold h
    rw [UInt64.toNat_shiftLeft,shift,Nat.shiftLeft_eq,UInt64.toNat_one,Nat.one_mul,
      Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)]
  have hl := UInt64.lt_iff_toNat_lt.mp bounds.1
  have hu := UInt64.lt_iff_toNat_lt.mp bounds.2
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt bounds.1)] at hu
  have room : h.toNat * 2^64 ≤ (2^64-1)*d.toNat := by
    have := d.toNat_lt
    rw [Nat.sub_mul,Nat.one_mul]
    omega
  have cert := bits_bound d 64 h 0 hl (by simpa using room)
  simp only [hm,UInt64.toNat_zero,Nat.zero_mul,Nat.zero_add,hp] at cert
  rw [Nat.mul_comm (2^k) (2^64), Nat.mul_comm m.toNat d.toNat] at cert
  have budget : x.toNat * (2 * 2^k) < 2^64 * 2^k := by
    rw [← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos k)
  have eq := reciprocal_floor x.toNat d.toNat m.toNat (2^k) _ budget
    (by omega) cert.1 (by omega)
  let u := (evalWide .umulWide64 x m 0).2
  have high : u.toNat = x.toNat * m.toNat / 2^64 := by
    change (UInt64.ofNat _).toNat = _
    have bound : x.toNat * m.toNat / 2^64 ≤ x.toNat :=
      Nat.le_of_mul_le_mul_right
        (Nat.le_trans (Nat.div_mul_le_self ..) (Nat.mul_le_mul_left _ (Nat.le_of_lt m.toNat_lt)))
        (by decide : 0 < 2^64)
    rw [UInt64.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  have q : u >>> k.toUInt64 = x / d := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_div,UInt64.toNat_shiftRight,shift,Nat.shiftRight_eq_div_pow,high,
      Nat.div_div_eq_div_mul,eq]
  refine ⟨q,?_⟩
  change x - (u >>> k.toUInt64) * d = _
  rw [q,remainder_eq]

/-- The two inputs are small independently. Their sum need not be a
    small Nat. Only the residue crosses the tagged calling convention. -/
theorem reduced_sum (x y d : UInt64) (a : x.toNat < 2^62) (b : y.toNat < 2^62)
    (pos : 0 < d.toNat) (bound : d.toNat < 2^62) :
    (x + y).toNat < 2^63 ∧
    NumOp.addMod.evalSmall [x,y,d] = some ((x+y) % d) := by
  have room : (x + y).toNat = x.toNat + y.toNat := by
    rw [UInt64.toNat_add,Nat.mod_eq_of_lt (by omega)]
  have small := Nat.lt_trans (Nat.mod_lt (x.toNat + y.toNat) pos) bound
  refine ⟨by omega,?_⟩
  simp only [NumOp.evalSmall,NumOp.arity,List.length_cons,List.length_nil,guard,
    List.headD_cons,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
  simp [small,← UInt64.toNat_inj,UInt64.toNat_mod,room,Nat.toUInt64,UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show (x.toNat+y.toNat)%d.toNat < 2^64 by omega)]

/-- Literal addMod may consume two small operands whose sum would have
    required promotion. The tagged addition is decoded before reduction.
    This is the arithmetic used on the successful tag-test edge. -/
theorem tagged_sum_remainder (x y d : UInt64) (a : x.toNat < 2^62) (b : y.toNat < 2^62)
    (pos : 0 < d.toNat) (bound : d.toNat < 2^62) :
    let raw := untagScalar (tagScalar x - 1 + tagScalar y)
    raw.toNat = x.toNat + y.toNat ∧
    NumOp.addMod.evalSmall [x,y,d] = some (raw % d) := by
  obtain ⟨room, val⟩ := reduced_sum x y d a b pos bound
  dsimp only
  rw [tagged_add, untagScalar_tagScalar _ room]
  exact ⟨by rw [UInt64.toNat_add, Nat.mod_eq_of_lt (by omega)], val⟩

/-- The tagged predecessor is only observed on the positive edge. -/
theorem countdown_word (x : UInt64) (small : x.toNat < 2^62) :
    (1 < tagScalar x ↔ 0 < x.toNat) ∧
    (0 < x.toNat → tagScalar x - 2 = tagScalar (x-1)) := by
  constructor
  · rw [UInt64.lt_iff_toNat_lt,tagged_nat,UInt64.toNat_one]
    omega
  · intro pos
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_sub,tagged_nat,tagged_nat,UInt64.toNat_sub,UInt64.toNat_one,
      show (2 : UInt64).toNat = 2 from rfl]
    omega

/-- Equality with zero selects the opposite arm of the positive test. -/
theorem flip_zero (x : Nat) :
    (tagScalar (if x = 0 then 1 else 0) ^^^ 2) =
      tagScalar (if 0 < x then 1 else 0) := by
  cases x with
  | zero => rfl
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n),ite_eq_left (Nat.succ_pos n)]
    rfl

theorem compare_words (x y : UInt64) (a : x.toNat < 2^62) (b : y.toNat < 2^62) :
    evalCmp .ult false (tagScalar x) (tagScalar y) = evalCmp .ult false x y ∧
    evalCmp .ule false (tagScalar x) (tagScalar y) = evalCmp .ule false x y ∧
    evalCmp .eq false (tagScalar x) (tagScalar y) = evalCmp .eq false x y := by
  obtain ⟨he,hl,hu⟩ := tagged_order x y (by omega) (by omega)
  simp [evalCmp,he,hl,hu]

theorem compare_runtime (b : Bool) :
    let r : UInt64 := if b then 1 else 0
    evalCmp .ult false 1 (tagScalar r) = r ∧ evalCmp .ule false 3 (tagScalar r) = r ∧
    evalCmp .eq false 3 (tagScalar r) = r := by
  cases b <;> exact ⟨rfl,rfl,rfl⟩

theorem tagged_remainder (x d : UInt64) (k : Nat) (h : pow2Shift? d = some k)
    (bound : d.toNat < 2^62) :
    tagScalar x &&& (2^(k+1)-1 : Nat).toUInt64 = tagScalar (x % d) := by
  rw [(pow2_div_mod x d k h).2]
  have e : d.toNat = 2^k := by
    simp only [pow2Shift?] at h
    split at h
    · rename_i ok
      cases h
      exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2
    · contradiction
  have mask : (2^(k+1)-1 : Nat).toUInt64 = tagScalar (d-1) := by
    apply UInt64.toNat_inj.mp
    rw [Nat.toUInt64,UInt64.toNat_ofNat',Nat.pow_succ,tagged_nat,UInt64.toNat_sub,UInt64.toNat_one]
    have := Nat.two_pow_pos k
    omega
  rw [mask,(tagged_bits x (d-1)).1]

/-- The multiplier computed using only machine words satisfies the same
    integer inequalities as the original unbounded specification. -/
theorem wordReciprocal_valid (d m : UInt64) (k : Nat)
    (hit : wordReciprocal d k = some m) : validReciprocal d.toNat m k = true := by
  let high := (1 : UInt64) <<< k.toUInt64
  by_cases hk : k < 64
  case neg =>
    simp [wordReciprocal, hk, guard] at hit
    cases hit
  by_cases bounds : high < d ∧ d - high < high
  case neg =>
    unfold high at bounds
    simp [wordReciprocal, hk, guard, bounds] at hit
    cases hit
  have he : reciprocalBits d 64 (high - (d - high)) 0 = m := by
    unfold high at bounds ⊢
    simpa [wordReciprocal, hk, guard, bounds.1, bounds.2] using hit
  have hn : high.toNat = 2^k := by
    rw [show high = (1 : UInt64) <<< k.toUInt64 from rfl, UInt64.toNat_shiftLeft,
        Nat.shiftLeft_eq, show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul,
        show k.toUInt64.toNat % 64 = k by simp [Nat.toUInt64, UInt64.toNat_ofNat',
          Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt (show k < 2^64 by omega)],
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hk)]
  have hh := UInt64.toNat_sub_of_le d high (UInt64.le_of_lt bounds.1)
  have hr := UInt64.toNat_sub_of_le high (d-high) (UInt64.le_of_lt bounds.2)
  have h1 := UInt64.lt_iff_toNat_lt.mp bounds.1
  have h2 := UInt64.lt_iff_toNat_lt.mp bounds.2
  let r := high - (d-high)
  have lt : r.toNat < d.toNat := by unfold r; omega
  have room : r.toNat * 2^64 ≤ (2^64-1)*d.toNat := by
    have := d.toNat_lt
    rw [Nat.sub_mul, Nat.one_mul]
    omega
  have cert := bits_bound d 64 r 0 lt (by simpa using room)
  simp only [r, he, UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add] at cert
  unfold validReciprocal
  apply decide_eq_true
  rw [Nat.mul_add, Nat.mul_comm d.toNat m.toNat, Nat.mul_comm d.toNat (2^64)]
  omega

theorem wordReciprocal_correct (x d m : UInt64) (k : Nat)
    (hit : wordReciprocal d k = some m) :
    magicQuot x m k = x / d ∧ x - magicQuot x m k * d = x % d :=
  reciprocal_correct x d m k (wordReciprocal_valid d m k hit)

/-- #tooth The neighbouring low multiplier rounds an exact multiple down. -/
theorem reciprocal_65521 :
    let m := reciprocal 65521 15
    validReciprocal 65521 m 15 = true ∧
    validReciprocal 65521 (m-1) 15 = false ∧
    magicQuot 65521 (m-1) 15 ≠ 1 ∧
    magicQuot 0xffffffffffffffff m 15 = 0xffffffffffffffff / 65521 := by decide +kernel

theorem scalar_rc (n : UInt64) (h : RcHeap) (fuel : Nat) :
    isTaggedScalar (tagScalar n) = true ∧ h.dupVal (.scalar n) = .ok h ∧
      h.dropVal fuel (.scalar n) = .ok h :=
  ⟨isTaggedScalar_tagScalar n, rfl, by cases fuel <;> rfl⟩

/-- Any borrowed pointer for which this frame owns a reference forces
    cleanup. A borrowed parameter backed by an outer owner does not. -/
theorem tail_holds_iff (owned borrowed free : List AnfVar) (v : AnfVar) :
    v ∈ tailHolds owned borrowed free ↔ v ∈ owned ∧ v ∈ borrowed ∧ v ∉ free := by
  simp [tailHolds]

private def next (body : AnfExp) : AnfFunDecl :=
  { name := "next", params := [(0,.borrowed),(1,.owned)], body }

/-- For any heap and subsequent body, move the pending drop before a
    transfer. The callee sees the borrowed value unchanged. -/
theorem forwarded_borrow (h : RcHeap) (a dead : RcVal) (k : Nat) (body : AnfExp) :
    let ds := [next body]
    let edge := (perceusElabExp 8 ds [1] 10 (.tailCall 0 [.var 0,.scalar 0]) true).1
    evalRcExp (k+2) ds h {owned := [(1,dead)], borrowed := [(0,a)]} [] edge =
      (do
        let h' ← h.dropVal (k+1) dead
        evalRcExp k ds h' {owned := [(1,.scalar 0)], borrowed := [(0,a)]} [] body) := by
  rfl

private def reader : AnfFunDecl :=
  { name := "read", params := [(0,.borrowed)]
    body := .letVal 1 (.projField 0 0) (.ret (.var 1)) }

private def run (b : AnfExp) (h : RcHeap) :=
  let caller : AnfFunDecl := { name := "caller", params := [(0,.owned)], body := b }
  let m := perceusCompileModule ⟨[reader,caller],1⟩ true
  evalRcExp 40 m.funcs h {owned := [(0,.ptr 0)]} [] m.funcs[1]!.body

/-- #tooth A locally owned argument cannot be dropped before the read.
    A loan without an owner still names the original, now freed, cell. -/
theorem local_owner (n : UInt64) :
    let h : RcHeap := {cells := #[.live 1 (.ctor 0 [.scalar n])]}
    run (.tailCall 0 [.var 0]) h = .ok (.scalar n, {cells := #[.free], freeCount := 1}) ∧
    evalRcExp 16 [reader] h {owned := [(1,.ptr 0)], borrowed := [(0,.ptr 0)]} []
      (.drop 1 (.tailCall 0 [.var 0])) = .error (.useAfterFree 0) := by
  constructor <;> rfl

private def withUpdate (op : AnfRhs) : AnfExp :=
  .letVal 2 op (.letVal 3 (.directCall 0 [.var 1]) (.ret (.var 3)))

private def write := AnfRhs.arraySetCow 0 (.scalar 0) (.scalar 0)

set_option maxRecDepth 8192 in
/-- #tooth A slot overwritten before its first use needs an independent
    retain. The array and old element each reach zero exactly once. -/
theorem slot_lifetime :
    canBorrowSlot [reader] 0 1 (.letVal 2 (.directCall 0 [.var 1]) (.ret (.var 0))) = true ∧
    canBorrowSlot [reader] 0 1 (withUpdate write) = false ∧
    canBorrowSlot [reader] 0 1 (withUpdate (.arrayPushCow 0 (.scalar 0))) = false ∧
    canBorrowSlot [reader] 0 1 (withUpdate (.arraySwapCow 0 (.scalar 0) (.scalar 1))) = false ∧
    run (.letVal 1 (.arrayGet 0 (.scalar 0)) (withUpdate write))
      {cells := #[.live 1 (.array [.ptr 1]),.live 1 (.ctor 0 [.scalar 42])]} =
      .ok (.scalar 42, {cells := #[.free,.free], freeCount := 2, reuseHits := 1}) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Every admitted parameter is justified by all entrance and loop
    edges with the final facts in scope. No monotonicity assumption on
    the back-edge analysis is required for this safety property. -/
theorem all_join_edges (ps : List AnfVar) (entries : List (List Bool))
    (back : List AnfVar → List (List Bool)) (fuel : Nat) (x : AnfVar) :
    let final := stabilizeScalars ps back fuel (ps.filter (scalarEdges ps entries))
    x ∈ final → ∀ edge ∈ entries ++ back final,
      edge.length = ps.length ∧ edge[ps.idxOf x]? = some true := by
  have step (n : Nat) (xs : List AnfVar) :
      let ys := stabilizeScalars ps back n xs
      x ∈ ys → x ∈ xs ∧ scalarEdges ps (back ys) x = true := by
    induction n generalizing xs with
    | zero => simp [stabilizeScalars]
    | succ n ih =>
      rw [stabilizeScalars]
      dsimp only
      split
      · next eq =>
        intro mem
        exact ⟨mem, (List.mem_filter.mp ((beq_iff_eq.mp eq) ▸ mem :
          x ∈ xs.filter (scalarEdges ps (back xs)))).2⟩
      · intro mem
        obtain ⟨prior,ok⟩ := ih _ mem
        exact ⟨(List.mem_filter.mp prior).1,ok⟩
  intro final hx edge member
  obtain ⟨prior,ok⟩ := step fuel _ hx
  have check : (edge.length == ps.length && edge[ps.idxOf x]?.getD false) = true := by
    rcases List.mem_append.mp member with left | right
    · exact List.all_eq_true.mp (List.mem_filter.mp prior).2 edge left
    · exact List.all_eq_true.mp ok edge right
  have both := Bool.and_eq_true _ _ |>.mp check
  refine ⟨beq_iff_eq.mp both.1, ?_⟩
  cases h : edge[ps.idxOf x]? with
  | none => simp [h] at both
  | some b => simpa [h] using both.2

private def scalarFn : AnfFunDecl :=
  {name := "zero", params := [], body := .ret (.scalar 0), signature := .scalars [] true}

/-- #tooth Removing a fact on one back edge invalidates another
    parameter on the next round. No entry provides no evidence. -/
theorem join_witness :
    let start := AnfExp.letVal 3 (.directCall 0 []) (.jmp 9 [.var 3,.var 0])
    let good := AnfExp.jmp 9 [.var 2,.var 1]
    let bad := AnfExp.jmp 9 [.var 2,.var 4]
    joinScalars [scalarFn] [0] 9 [1,2] good start = [1,2] ∧
    joinScalars [scalarFn] [0] 9 [1,2] bad start = [] ∧
    joinScalars [scalarFn] [0] 9 [1,2] good (.ret (.scalar 0)) = [] ∧
    joinScalars [scalarFn] [0] 9 [1,2] (.ret (.scalar 0))
      (.ifScalar (.var 0) start (.jmp 9 [.var 4,.scalar 0])) = [2] := by decide +kernel

private def result (m : SinterModule) (xs : List UInt64) : Option UInt64 := do
  let .returned x _ _ ← evalModule 160 m xs #[] | none
  return x

-- Only the generated function is linked for execution. Both
-- orders of immediate inputs must bypass the runtime call.
private def choiceResult (capture : Bool) (x y : UInt64) : Option (Bool × UInt64) := do
  let k := if capture then AnfExp.drop 3 (.ret (.var 2)) else .ret (.var 3)
  let arms := AnfExp.ifScalar (.var 2) (.drop 1 (.jmp 4 [.var 0])) (.drop 0 (.jmp 4 [.var 1]))
  let f := lowerAnfDecl (Array.replicate NumLayout.count default) {
    name := "choice", signature := .scalars [0,1] true, params := [(0,.owned),(1,.owned)]
    body := .dup 1 (.dup 0 (.letVal 2 (.runtimeCall (.numeric .le) [.var 0,.var 1])
      (.jp 4 [3] k arms))) }
  let ops ← f.decodeAllSlots
  let selected := (ops.zip (ops.drop 1)).any fun
    | (.cmp .ule false c a b, .select .i64 _ cond t e) => c == cond && a == t && b == e
    | _ => false
  guard (ops.any fun | .call _ _ _ idx .. => idx == NumLayout.index .le | _ => false)
  let out ← result {funcs := #[f],entryFunc := 0} [tagScalar x,tagScalar y]
  return (selected,out)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
/-- #tooth. Keeping the Boolean alive in the continuation must prevent fusion. -/
theorem choice_slots :
    choiceResult false 3 42 = some (true,tagScalar 3) ∧
    choiceResult false 42 3 = some (true,tagScalar 3) ∧
    choiceResult true 42 3 = some (false,tagScalar 0) := by decide +kernel

private def countdown : AnfModule :=
  ⟨[{ name := "countdown", params := [(0,.owned),(1,.borrowed)]
      body := .ifScalar (.var 0)
        (.letVal 2 (.prim .sub (.var 0) (.scalar 1)) (.tailCall 0 [.var 2,.var 1]))
        (.ret (.var 1)) }],0⟩

private def hasCall (f : SinterFunc) : Bool :=
  f.decodeAllSlots.any fun ops => ops.any fun
    | .tailCall .. | .call .. => true
    | _ => false

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem counted_loop :
    let m := lowerAnfToSinterModule (perceusCompileModule countdown true)
    checkModuleWf m = true ∧ checkObserveBounded m.funcs[0]! = true ∧
    hasCall m.funcs[0]! = false ∧ result m [tagScalar 3,tagScalar 42] = some (tagScalar 42) :=
  by decide +kernel

/-- Exercise encode, decode and execution of the actual emitted operations. -/
private def divResult (op : AnfPrimOp) (x d : UInt64) : Option UInt64 := do
  let decl : AnfFunDecl := {
    name := "divide", params := [(0,.owned)]
    signature := .words [0] true
    body := .letVal 1 (.prim op (.var 0) (.scalar d)) (.ret (.var 1)) (.rawWord 64)}
  let f := lowerAnfDecl (Array.replicate 7 default) decl
  let m : SinterModule := {funcs := #[f], entryFunc := 0}
  guard (checkModuleWf m)
  let ops ← f.decodeAllSlots
  guard (!ops.any fun
    | .select .. | .alu .udiv64 .. | .alu .urem64 .. => true
    | _ => false)
  result m [x]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem divider_slots :
    divResult .div 0xffffffffffffffff 65521 = some (0xffffffffffffffff / 65521) ∧
    divResult .mod 0xffffffffffffffff 65521 = some (0xffffffffffffffff % 65521) ∧
    divResult .div 0x8000000000000000 0x8000000000000000 = some 1 ∧
    divResult .mod 0x8000000000000005 0x8000000000000000 = some 5 ∧
    divResult .mod 7 0 = some 7 ∧ divResult .div 7 0 = some 0 := by decide +kernel

private def arrayResult (index : UInt64) (fallback : Option UInt64) : Option UInt64 := do
  let f := lowerAnfDecl (Array.replicate 14 default) {
    name := "read", params := [(0,.borrowed),(1,.borrowed)]
    body := .letVal 2 (.arrayGet 0 (.var 1) fallback) (.ret (.var 2)) }
  let m : SinterModule := {funcs := #[f], entryFunc := 0}
  guard (checkModuleWf m && !hasCall f)
  let a : ArenaView := ⟨0,255,256,ByteArray.mk {toList := List.replicate 272 0}⟩
  let a := a.writeMasked .w64 128 ArrayLayout.sizeOff 1
  let a := a.writeMasked .w64 128 ArrayLayout.dataOff (tagScalar 42)
  match ← evalModule 40 m [128,tagScalar index] #[a] with
  | .returned x .. => return x
  | .trapped 11 .. => return 0
  | _ => none

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
/-- #tooth. A miss with no default must trap. A supplied default must
    not override a hit or read a neighbouring slot. -/
theorem bounds_witness :
    arrayResult 0 (some 7) = some (tagScalar 42) ∧
    arrayResult 1 (some 7) = some (tagScalar 7) ∧
    arrayResult 1 none = some 0 := by decide +kernel

private def scalarCaller : AnfFunDecl := {
  name := "caller", params := [(0,.owned)], signature := .scalars [0] true
  body := .letVal 1 (.directCall 0 []) (.jp 3 [2] (.ret (.scalar 0)) (.jmp 3 [.var 1])) }

private def calls (d : AnfFunDecl) (ds : List AnfFunDecl) : Option (List UInt16) := do
  let fn := lowerAnfDecl (Array.replicate 7 default) d (decls := ds)
  return (← fn.decodeAllSlots).filterMap fun
    | .call _ _ _ f .. => some f
    | _ => none

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1800000 in
/-- #tooth. Changing only the return convention of the callee forces
    cleanup at the join. Test both linear and native elaboration. -/
theorem signature_chain :
    let ds := [scalarFn,scalarCaller]
    let ordinary := perceusCompileDecl ds scalarCaller
    let native := perceusCompileDecl ds scalarCaller (eraseScalarRc := true)
    let unknown := [{scalarFn with signature := {}},scalarCaller]
    native.body = scalarCaller.body ∧
    calls ordinary ds = some [7] ∧ calls native ds = some [7] ∧
    (calls (perceusCompileDecl unknown scalarCaller (eraseScalarRc := true)) unknown).any
      (·.contains runtimeDropIdx) = true := by
  exact ⟨rfl,rfl,rfl,rfl⟩

private def comparison (op : AnfPrimOp) (keep : Bool) : Option Bool := do
  let f := lowerAnfDecl (Array.replicate 7 default) {
    name := "branch", params := [(0,.owned)], signature := .words [0]
    body := .letVal 1 (.prim op (.var 0) (.scalar 3))
      (.ifScalar (.var 1) (.ret (if keep then .var 1 else .scalar 1)) (.ret (.scalar 0))) }
  let slots ← f.decodeAllSlots
  let m : SinterModule := {funcs := #[f],entryFunc := 0}
  guard (checkModuleWf m && result m [0xffffffffffffffff] == some (tagScalar 0))
  return slots.any fun
    | .aluImm .shl64 .. | .aluImm .or64 .. | .aluImm .lshr64 .. => true
    | _ => false

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1800000 in
/-- #tooth. A comparison result that also escapes as a value still
    needs its tagged binding in the chosen branch. -/
theorem comparison_slots :
    comparison .eq false = some false ∧ comparison .lt false = some false ∧
    comparison .le false = some false ∧ comparison .le true = some true := by decide +kernel

/-- Whenever `canBorrowSlot` approves borrowing an array element `x` from `arr`,
    the owner `arr` is guaranteed free/live at entry of `e` (preventing early drop
    before the borrowed use). -/
private theorem canBorrowWith_owner_live (ds : DeclLookup) (arr x : AnfVar) (info : LiveInfo) (e : AnfExp)
    (h : canBorrowWith ds arr x info e = true) :
    expMentionsVar arr e = true := by
  match e with
  | .letVal v rhs body _ =>
    unfold canBorrowWith at h
    simp only [Bool.and_eq_true, bne_iff_ne] at h
    obtain ⟨⟨⟨⟨⟨hva, _⟩, _⟩, _⟩, _⟩, htail⟩ := h
    have hneq : (v == arr) = false := beq_eq_false_iff_ne.mpr hva
    simp only [expMentionsVar, hneq, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true]
    split at htail
    · exact Or.inr (canBorrowWith_owner_live ds arr x info.first body htail)
    · exact Or.inr (Bool.and_eq_true_iff.mp htail).2
  | .ret _ | .dup _ _ | .drop _ _ | .dropReuse _ _ | .reset _ _ _ _ _
  | .cases _ _ _ | .ifScalar _ _ _ | .jp _ _ _ _ | .jmp _ _ | .tailCall _ _ =>
    simp [canBorrowWith] at h

theorem canBorrowSlot_owner_live (ds : List AnfFunDecl) (arr x : AnfVar) (e : AnfExp)
    (h : canBorrowSlot ds arr x e = true) : expMentionsVar arr e = true :=
  canBorrowWith_owner_live (fun i => ds[i]?) arr x (.build e) e h

private def consumer : AnfFunDecl :=
  { name := "consumeArr", params := [(0,.owned)]
    body := .letVal 1 (.arraySetCow 0 (.scalar 0) (.scalar 99)) (.ret (.var 1)) }

set_option maxRecDepth 16384 in
/-- #tooth. An owned call that mutates or consumes `arr` between `arrayGet` and use
    forces `canBorrowSlot = false`, retaining the element and preventing UAF.
    Shadowing a live owned variable read by `rhs` moves the old owner to a fresh
    temporary before binding `dst`, preventing both UAF and leaks. -/
theorem tooth_borrow_and_shadow_safety :
    let ds := [reader, consumer]
    let afterOwnedCall := AnfExp.letVal 2 (.directCall 1 [.var 0])
      (.letVal 3 (.directCall 0 [.var 1]) (.ret (.var 3)))
    let shadowProj := AnfExp.letVal 0 (.projField 0 0) (.ret (.var 0))
    let shadowRead := AnfExp.letVal 0 (.directCall 0 [.var 0]) (.ret (.var 0))
    let hArr : RcHeap := {cells := #[.live 1 (.array [.ptr 1]), .live 1 (.ctor 0 [.scalar 42])]}
    let hNested : RcHeap := {cells := #[.live 1 (.ctor 0 [.ptr 1]), .live 1 (.ctor 0 [.scalar 77])]}
    let hOne : RcHeap := {cells := #[.live 1 (.ctor 0 [.scalar 55])]}
    let caller : AnfFunDecl :=
      { name := "c", params := [(0,.owned)]
        body := .letVal 1 (.arrayGet 0 (.scalar 0)) afterOwnedCall }
    let m := perceusCompileModule ⟨[reader, consumer, caller], 2⟩ true
    canBorrowSlot ds 0 1 afterOwnedCall = false ∧
    evalRcExp 64 m.funcs hArr {owned := [(0,.ptr 0)]} [] m.funcs[2]!.body =
      .ok (.scalar 42, {cells := #[.free, .free], freeCount := 2, reuseHits := 1}) ∧
    (match run shadowProj hNested with
     | .ok (.ptr 1, hOut) => hOut.getCell 0 == .free && hOut.getCell 1 == .live 1 (.ctor 0 [.scalar 77])
     | _ => false) = true ∧
    run shadowRead hOne = .ok (.scalar 55, {cells := #[.free], freeCount := 1}) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- #tooth. Under linear (`eraseScalarRc = false`) elaboration, passing an owned
    known-scalar variable to both `.owned` and `.borrowed` tailCall parameters
    demotes cleanly with matching post-call drop instead of leaking an unmatched `dup`. -/
theorem tooth_tailCall_linear_no_unmatched_dup :
    let callee : AnfFunDecl := { name := "g", params := [(0,.owned),(1,.borrowed)], body := .ret (.var 0) }
    let caller : AnfFunDecl :=
      { name := "f", params := [(0,.owned)], signature := .scalars [0]
        body := .tailCall 0 [.var 0, .var 0] }
    let compiled := perceusCompileDecl [callee, caller] caller (eraseScalarRc := false)
    (match compiled.body with
     | .dup 0 (.letVal _ (.directCall 0 [.var 0, .var 0]) (.drop 0 (.ret (.var _))) _) => true
     | _ => false) = true := rfl

/-- The alternative, reset and join binders hide different sets of names.
The free variable in the default arm lies outside the dense word window. -/
theorem live_shadowing :
    let arm := AnfExp.reset 4 64 1 [5]
      (.dropReuse 4 (.tailCall 0 [.var 5, .var 63, .var 65]))
    let body := AnfExp.cases 0 [.mk 1 false [63] arm] (some (.ret (.var 1000000)))
    let e := AnfExp.jp 0 [65] body (.letVal 64 (.atom (.var 1)) (.jmp 0 [.var 64]))
    let info := LiveInfo.build e
    let names := [0,1,4,5,63,64,65,1000000]
    names.filter info.free.contains = names.filter (fun x => expMentionsVar x e) ∧
    names.filter info.first.free.contains = [0,64,65,1000000] ∧
    names.filter info.second.free.contains = [1] := by decide +kernel

/-- A local inference and a rebinding of the same parameter both unwind.
Restoring an inner mark must leave the outer scope intact. -/
theorem restore_bindings :
    let b := Bindings.bind {} 1000000 1 true
    let outer := b.trail.size
    let c := (b.bind 1000000 2 false).bind 3 4 false
    let inner := c.trail.size
    let d := ((c.noteScalar 3).bind 1000000 5 true).restore inner
    let e := d.restore outer
    d.lookup 1000000 = some 2 ∧ d.lookup 3 = some 4 ∧
    d.scalars.contains 3 = false ∧ d.scalars.contains 1000000 = false ∧
    e.lookup 3 = none ∧ e.lookup 1000000 = some 1 ∧
    e.scalars.contains 1000000 = true := by decide +kernel

end Sinter.Perceus.AnfLoopChecks
