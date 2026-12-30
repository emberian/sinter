/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Scalar

/-!
# Scalar lowering and the tagged calling convention

Pure ANF computes on full words. The ABI forgets bit 63 at each tag/untag
boundary. Even with small inputs and a small final answer, the two semantics
can take different branches. The observation side conditions below are
therefore essential.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Sinter.Perceus.LowerSsaSim
open Sinter.Ir Scalar

/-- Project just the returned word, discarding observations. -/
def returnedWord : Option StepOutcome → Option UInt64
  | some (.returned w _ _) => some w
  | _ => none

/-- #tooth. With the ABI mask, equality changes from false to true. -/
theorem tooth_add_eq :
    evalAnfPrim .eq (evalAnfPrim .add 0x7FFFFFFFFFFFFFFF 1) 0 = 0 ∧
    evalAnfPrim .eq (payload (evalAnfPrim .add 0x7FFFFFFFFFFFFFFF 1)) 0 = 1 := by
  constructor <;> rfl

/-- #tooth. A logical shift can move the discarded bit into the payload. -/
theorem tooth_add_lshr :
    evalAnfPrim .lshr (evalAnfPrim .add 0x7FFFFFFFFFFFFFFF 1) 1 = 0x4000000000000000 ∧
    evalAnfPrim .lshr (payload (evalAnfPrim .add 0x7FFFFFFFFFFFFFFF 1)) 1 = 0 := by
  constructor <;> rfl

#trjitt_verify_axioms tooth_add_eq
#trjitt_verify_axioms tooth_add_lshr

set_option maxRecDepth 32768 in
theorem overflow_mismatch :
    evalPureModule 16 overflow [.scalar 0x7FFFFFFFFFFFFFFF] = some (.scalar 0) ∧
    returnedWord (evalModule 64 (Scalar.lower overflow)
      [tagScalar 0x7FFFFFFFFFFFFFFF] #[]) = some (tagScalar 42) ∧
    returnedWord (evalModule 64 (lowerAnfToSinterModule overflow)
      [tagScalar 0x7FFFFFFFFFFFFFFF] #[]) = some (tagScalar 42) := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

#trjitt_verify_axioms overflow_mismatch


/-! ## Payload representation and width transfer -/

theorem payload_nat (x : UInt64) : (payload x).toNat = x.toNat % 2^63 := by
  rw [payload, UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 63

theorem payload_lt (x : UInt64) : (payload x).toNat < 2^63 := by
  rw [payload_nat]
  exact Nat.mod_lt _ (by decide)

theorem payload_id {x : UInt64} (h : x.toNat < 2^63) : payload x = x := by
  exact UInt64.toNat_inj.mp ((payload_nat _).trans (Nat.mod_eq_of_lt h))

theorem tag_payload (x : UInt64) : tagScalar (payload x) = tagScalar x := by
  have shift : payload x <<< 1 = x <<< 1 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_shiftLeft, UInt64.toNat_shiftLeft, payload_nat,
      show (1 : UInt64).toNat % 64 = 1 from rfl, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  unfold tagScalar
  rw [shift]

/-- A symbolic binding carries the pure word and the bits in the raw register.
The latter can have a different carry, including after constant folding. -/
structure Cell where
  src : UInt64
  raw : UInt64
  width : Nat
  cap : width ≤ 64
  fits : raw.toNat < 2^width
  low : payload raw = payload src

namespace Cell

def input (x : UInt64) : Cell :=
  ⟨x, payload x, 63, by decide, payload_lt x, payload_id (payload_lt x)⟩

def exactWord (x : Cell) : UInt64 :=
  if x.width ≤ 63 then x.raw else payload x.raw

theorem exactWord_eq (x : Cell) : x.exactWord = payload x.src := by
  rw [← x.low, exactWord]
  split
  · exact (payload_id (Nat.lt_of_lt_of_le x.fits
      (Nat.pow_le_pow_right (by decide) (by assumption)))).symm
  · rfl

theorem tagged (x : Cell) : tagScalar x.raw = tagScalar (payload x.src) := by
  rw [← x.low, tag_payload]

def widthOf (op : AnfPrimOp) (a b : Nat) : Nat :=
  match op with
  | .eq | .lt | .le => 1
  | .add => min 64 (1 + max a b)
  | .mul => min 64 (a + b)
  | .shl | .sub64 | .fp _ => 64
  | .bitAnd => min a b
  | .bitOr | .bitXor => max a b
  | .mask8 => 8
  | .mask16 => 16
  | .mask32 => 32
  | _ => 63

/-- Narrow masks discard the carry themselves. The five commutative ALU
operations can propagate it. The remaining instructions use exact operands. -/
def strict (op : AnfPrimOp) : Bool :=
  match op with
  | .mask8 | .mask16 | .mask32 => false
  | _ => (rawAlu? op).isNone

def compute (op : AnfPrimOp) (a b : Cell) : UInt64 :=
  if strict op then evalAnfPrim op a.exactWord b.exactWord
  else evalAnfPrim op a.raw b.raw

private theorem cap_of (op : AnfPrimOp) (a b : Cell) :
    widthOf op a.width b.width ≤ 64 := by
  have := a.cap
  have := b.cap
  cases op <;> simp only [widthOf] <;> omega

private theorem capped {x : UInt64} {w : Nat} (h : x.toNat < 2^w) :
    x.toNat < 2^min 64 w := by
  rcases Nat.le_total 64 w with l|l
  · rw [Nat.min_eq_left l]; exact x.toNat_lt
  · rw [Nat.min_eq_right l]; exact h

theorem compute_fits (op : AnfPrimOp) (a b : Cell) :
    (compute op a b).toNat < 2^(widthOf op a.width b.width) := by
  have ha := a.fits
  have hb := b.fits
  have xa : a.raw.toNat < 2^(max a.width b.width) :=
    Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..))
  have xb : b.raw.toNat < 2^(max a.width b.width) :=
    Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..))
  have ex : a.exactWord.toNat < 2^63 := by rw [exactWord_eq]; exact payload_lt _
  cases op <;> simp only [compute, strict, rawAlu?, Option.isNone, Bool.false_eq_true,
    ↓reduceIte, widthOf, evalAnfPrim]
  case add =>
    apply capped
    rw [UInt64.toNat_add, Nat.pow_add]
    apply Nat.lt_of_le_of_lt (Nat.mod_le ..)
    omega
  case mul =>
    apply capped
    rw [UInt64.toNat_mul, Nat.pow_add]
    exact Nat.lt_of_le_of_lt (Nat.mod_le ..) (Nat.mul_lt_mul_of_lt_of_lt ha hb)
  case sub =>
    split
    · decide
    · rename_i h
      change ¬ a.exactWord.toNat < b.exactWord.toNat at h
      rw [UInt64.toNat_sub]
      omega
  case div =>
    split
    · decide
    · rw [UInt64.toNat_div]; exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) ex
  case mod =>
    split
    · exact ex
    · rw [UInt64.toNat_mod]; exact Nat.lt_of_le_of_lt (Nat.mod_le ..) ex
  case bitAnd =>
    rw [UInt64.toNat_and]
    rcases Nat.le_total a.width b.width with l|l
    · rw [Nat.min_eq_left l]; exact Nat.lt_of_le_of_lt Nat.and_le_left ha
    · rw [Nat.min_eq_right l]; exact Nat.lt_of_le_of_lt Nat.and_le_right hb
  case bitOr => rw [UInt64.toNat_or]; exact Nat.or_lt_two_pow xa xb
  case bitXor => rw [UInt64.toNat_xor]; exact Nat.xor_lt_two_pow xa xb
  case shl | sub64 | fp => exact UInt64.toNat_lt _
  case lshr =>
    rw [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self ..) ex
  case eq | lt | le => split <;> decide
  case mask8 | mask16 | mask32 =>
    rw [UInt64.toNat_and]
    exact Nat.and_lt_two_pow _ (by decide)

/-- The ABI observation discipline. No bound on sums, products or their
chains is needed. A strict consumer must see the same operands in pure ANF. -/
def Safe (op : AnfPrimOp) (a b : Cell) : Prop :=
  strict op = true → a.src.toNat < 2^63 ∧ b.src.toNat < 2^63

private theorem mask_low (a : Cell) (m : UInt64)
    (h : 0x7FFFFFFFFFFFFFFF &&& m = m) : a.raw &&& m = a.src &&& m := by
  have hm (v : UInt64) : payload v &&& m = v &&& m := by
    apply UInt64.eq_of_toBitVec_eq
    exact (BitVec.and_assoc v.toBitVec (0x7FFFFFFFFFFFFFFF : UInt64).toBitVec m.toBitVec).trans
      (congrArg (fun z => v.toBitVec &&& z.toBitVec) h)
  rw [← hm a.raw, a.low, hm]

private theorem alu_low {op : AnfPrimOp} {alu : AluOp} (h : rawAlu? op = some alu)
    (a b : Cell) : payload (evalAnfPrim op a.raw b.raw) =
        payload (evalAnfPrim op a.src b.src) := by
  have chain (x y : UInt64) : tagScalar (evalAnfPrim op x y) =
      tagScalar (evalAnfPrim op (payload x) (payload y)) := by
    have eq := raw_alu_chain op alu x y h
    rw [untag_tag_mask, untag_tag_mask] at eq
    have alu_eq : evalAlu alu x y = some (evalAnfPrim op x y) := by
      cases op <;> simp [rawAlu?] at h <;> subst alu <;> rfl
    rw [alu_eq] at eq
    exact Option.some.inj eq
  have t := chain a.raw b.raw
  rw [a.low, b.low, ← chain] at t
  have u := congrArg untagScalar t
  rw [untag_tag_mask, untag_tag_mask] at u
  exact u

theorem compute_low (op : AnfPrimOp) (a b : Cell) (safe : Safe op a b) :
    payload (compute op a b) = payload (evalAnfPrim op a.src b.src) := by
  unfold compute
  split
  · obtain ⟨ha,hb⟩ := safe (by assumption)
    rw [exactWord_eq, exactWord_eq, payload_id ha, payload_id hb]
  · rename_i ns
    cases h : rawAlu? op with
    | some alu => exact alu_low h a b
    | none =>
      cases op <;> simp [strict, rawAlu?] at ns h
      all_goals
        simp only [evalAnfPrim]
        exact congrArg payload (mask_low a _ (by decide))

def prim (op : AnfPrimOp) (a b : Cell) (h : Safe op a b) : Cell :=
  ⟨evalAnfPrim op a.src b.src, compute op a b, widthOf op a.width b.width,
   cap_of op a b, compute_fits op a b, compute_low op a b h⟩

#trjitt_verify_axioms cap_of
#trjitt_verify_axioms capped
#trjitt_verify_axioms mask_low
#trjitt_verify_axioms alu_low

end Cell

#trjitt_verify_axioms payload_nat
#trjitt_verify_axioms payload_lt
#trjitt_verify_axioms payload_id
#trjitt_verify_axioms tag_payload
#trjitt_verify_axioms Cell.exactWord_eq
#trjitt_verify_axioms Cell.tagged
#trjitt_verify_axioms Cell.compute_fits
#trjitt_verify_axioms Cell.compute_low


/-! ## Scalar instructions

Replay low words only. The refinement below quantifies over the high register
file and the observation history, including the effects of selects and moves.
-/

abbrev Regs := Array UInt64

def rd (rs : Regs) (r : VReg) : UInt64 :=
  if h : r.toNat < rs.size then rs[r.toNat] else 0

def wr (rs : Regs) (r : VReg) (v : UInt64) : Regs :=
  if r.toNat < rs.size then rs.set! r.toNat v else rs

def assign (rs : Regs) (fs : List VReg) (xs : List UInt64) : Regs :=
  (fs.zip xs).foldl (fun acc (f,v) => wr acc f v) rs

def extend (k : UInt32) : UInt64 :=
  UInt64.ofBitVec ((Int32.ofBitVec k.toBitVec).toBitVec.signExtend 64)

-- Only operations independent of both high halves may participate in
-- low-word replay. Include the two register-bank moves used by emitRawPrim.
private def scalarFp (c : UInt8) : Bool :=
  c == 20 || c == 21 || c == 22 || c == 23 || c == 24 || c == 25 ||
  c == 30 || c == 31 || c == 32 || c == 34 || c == 35 || c == 41 ||
  (c == 99 || c == 100 || c == 101 || c == 102 || c == 103 || c == 104)

def transfer (rs : Regs) : SinterSlot → Option Regs
  | .const64 _ d k => some (wr rs d k)
  | .mov _ d a => some (wr rs d (rd rs a))
  | .alu o d a b => (evalAlu o (rd rs a) (rd rs b)).map (wr rs d)
  | .aluImm o d a k => (evalAlu o (rd rs a) (extend k)).map (wr rs d)
  | .cmp c w d a b => some (wr rs d (evalCmp c w (rd rs a) (rd rs b)))
  | .select _ d c a b => some (wr rs d (if rd rs c != 0 then rd rs a else rd rs b))
  | .fpSimd c d a b _ _ =>
    if scalarFp c then
      (Sinter.Isa.FloatSimd.evalFpSimdCode c (rd rs a) 0
        (if b == noReg then 0 else rd rs b) 0 0 0 0).map fun v => wr rs d v.1
    else none
  | .observePt .. => some rs
  | _ => none

def runSlots (rs : Regs) (ss : List SinterSlot) : Option Regs :=
  ss.foldlM transfer rs

theorem runSlots_cons (rs : Regs) (s : SinterSlot) (ss : List SinterSlot) :
    runSlots rs (s :: ss) = (transfer rs s).bind (fun r => runSlots r ss) := rfl

theorem runSlots_append (rs : Regs) (as bs : List SinterSlot) :
    runSlots rs (as ++ bs) = (runSlots rs as).bind (fun r => runSlots r bs) := by
  simp only [runSlots, List.foldlM_append]
  rfl

/-- Exercise the real emitter for arbitrary operands, including its guarded
quotient and remainder sequences. Two reserved inputs and six free registers
suffice for every primitive. -/
def emitted (o : AnfPrimOp) : List SinterSlot :=
  ((LowerM.emitRawPrim o 0 1).run { regTypes := #[.i64, .i64] }).2.slots.toList

def rawResult (o : AnfPrimOp) (a b : UInt64) : Option UInt64 :=
  (runSlots #[a,b,0,0,0,0,0,0] (emitted o)).map (fun r => rd r 2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem emitRawPrim_correct (o : AnfPrimOp) (a b : UInt64) :
    rawResult o a b = some (evalAnfPrim o a b) := by
  cases o
  case fp op => cases op <;> rfl
  case div | mod =>
    let pre : List SinterSlot := [.const64 .i64 4 0, .const64 .i64 5 1,
      .cmp .eq false 3 1 4, .select .i64 6 3 5 1]
    let flag : UInt64 := if b == 0 then 1 else 0
    let den := if flag != 0 then (1 : UInt64) else b
    have before : runSlots #[a,b,0,0,0,0,0,0] pre = some #[a,b,0,flag,0,1,den,0] := rfl
    unfold rawResult
    first
    | rw [show emitted .div = pre ++ [.alu .udiv64 7 0 6, .select .i64 2 3 4 7] from rfl]
    | rw [show emitted .mod = pre ++ [.alu .urem64 7 0 6, .select .i64 2 3 0 7] from rfl]
    rw [runSlots_append, before, Option.bind_some]
    by_cases hb : b = 0
    · subst b; rfl
    · have nz : (b == 0) = false := by simp [hb]
      have hz : flag = 0 := by simp [flag,nz]
      have hd : den = b := by simp [den,hz]
      rw [hd,hz,runSlots_cons]
      have q : ∀ o : AluOp, transfer #[a,b,0,0,0,1,b,0] (.alu o 7 0 6) =
          (evalAlu o a b).map (wr #[a,b,0,0,0,1,b,0] 7) := fun _ => rfl
      rw [q,evalAlu,nz,evalAnfPrim,nz]
      rfl
  case sub =>
    change some (if (if decide (a < b) then (1 : UInt64) else 0) != 0 then 0 else a - b) =
      some (if a < b then 0 else a - b)
    by_cases h : a < b <;> simp [h]
  case lt => simp only [evalAnfPrim]; change some (if decide (a < b) then 1 else 0) = _; simp
  case le => simp only [evalAnfPrim]; change some (if decide (a ≤ b) then 1 else 0) = _; simp
  all_goals rfl

#trjitt_verify_axioms runSlots_cons
#trjitt_verify_axioms runSlots_append
#trjitt_verify_axioms emitRawPrim_correct

theorem modular_subtraction (a b : UInt64) :
    emitted .sub64 = [.alu .sub64 2 0 1] ∧
    rawResult .sub64 a b = some (a - b) ∧
    evalAnfPrim .mask32 (evalAnfPrim .sub64 a b) 0 =
      (a.toUInt32 - b.toUInt32).toUInt64 := by
  refine ⟨rfl, emitRawPrim_correct _ _ _, ?_⟩
  rw [← UInt64.toUInt32_sub]
  apply UInt64.toNat_inj.mp
  simp only [evalAnfPrim, UInt64.toNat_and, UInt32.toNat_toUInt64, UInt64.toNat_toUInt32]
  exact Nat.and_two_pow_sub_one_eq_mod _ 32

/-- #tooth. Substituting the natural-number lowering loses both borrows. -/
theorem tooth_subtraction_underflow :
    rawResult .sub64 0 1 = some 0xffffffffffffffff ∧
    rawResult .mask32 (evalAnfPrim .sub64 0 1) 0 = some 0xffffffff ∧
    rawResult .sub 0 1 = some 0 ∧ rawResult .sub 0 1 ≠ rawResult .sub64 0 1 := by
  decide +kernel

#trjitt_verify_axioms modular_subtraction
#trjitt_verify_axioms tooth_subtraction_underflow

structure PC where
  fn : UInt16
  blk : UInt16
  op : UInt32
  deriving DecidableEq

def PC.next (p : PC) : PC := { p with op := p.op + 1 }

def state (p : PC) (rs hi : Regs) (snaps : List ObserveSnap) : ExecState :=
  ⟨p.fn, p.blk, p.op, rs, hi, [], #[], snaps⟩

structure Fetch (m : SinterModule) (p : PC) (s : SinterSlot) : Prop where
  fn : p.fn.toNat < m.funcs.size
  blk : p.blk.toNat < m.funcs[p.fn.toNat].blocks.size
  slot : m.funcs[p.fn.toNat].getSlot? p.op.toNat = some s

/-- A checked slice of the final byte slab, after block renumbering. -/
inductive Layout (m : SinterModule) : PC → List SinterSlot → PC → Prop where
  | nil {p} : Layout m p [] p
  | cons {p s ss q} (f : Fetch m p s) (tail : Layout m p.next ss q) :
      Layout m p (s :: ss) q

set_option maxHeartbeats 800000 in
theorem transfer_step {m : SinterModule} {p : PC} {s : SinterSlot} {rs rs' : Regs}
    (f : Fetch m p s) (h : transfer rs s = some rs') (hi : Regs) (sn : List ObserveSnap) :
    ∃ hi' sn', stepState m (state p rs hi sn) = some (.next (state p.next rs' hi' sn')) := by
  obtain ⟨hf,hb,hs⟩ := f
  simp only [stepState, state, hf, hb, ↓reduceDIte, hs]
  cases s <;> simp only [transfer] at h
  all_goals try contradiction
  case fpSimd c d a b z i =>
    split at h <;> try contradiction
    rename_i ok
    simp only [scalarFp, Bool.or_eq_true, beq_iff_eq] at ok
    rcases ok with (((((((((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl)|rfl) |
      (((((rfl|rfl)|rfl)|rfl)|rfl)|rfl)
    all_goals
      cases h
      exact ⟨_, _, rfl⟩
  case alu o d a b =>
    cases he : evalAlu o (rd rs a) (rd rs b) <;> rw [he] at h
    · contradiction
    · injection h with eq
      subst rs'
      dsimp only
      split
      · rename_i _ h'
        change evalAlu o (rd rs a) (rd rs b) = some _ at h'
        rw [he] at h'
        cases h'
        exact ⟨_, _, rfl⟩
      · rename_i h'
        exact absurd he (by rw [show evalAlu o (rd rs a) (rd rs b) = none from h']; simp)
  case aluImm o d a k =>
    cases he : evalAlu o (rd rs a) (extend k) <;> rw [he] at h
    · contradiction
    · injection h with eq
      subst rs'
      dsimp only
      split
      · rename_i _ h'
        change evalAlu o (rd rs a) (extend k) = some _ at h'
        rw [he] at h'
        cases h'
        exact ⟨_, _, rfl⟩
      · rename_i h'
        exact absurd he (by rw [show evalAlu o (rd rs a) (extend k) = none from h']; simp)
  all_goals
    injection h with eq
    subst rs'
    exact ⟨_, _, rfl⟩

#trjitt_verify_axioms transfer_step


theorem Layout.run {m : SinterModule} {p q : PC} {ss : List SinterSlot} {rs rs' : Regs}
    (layout : Layout m p ss q) (h : runSlots rs ss = some rs')
    (hi : Regs) (sn : List ObserveSnap) :
    ∃ hi' sn', ∀ k, runSteps (k + ss.length) m (state p rs hi sn) =
      runSteps k m (state q rs' hi' sn') := by
  induction layout generalizing rs hi sn with
  | nil =>
    change some rs = some rs' at h
    injection h with he
    subst rs'
    exact ⟨hi,sn,fun _ => rfl⟩
  | @cons p s ss q f _ ih =>
    rw [runSlots_cons] at h
    cases he : transfer rs s <;> rw [he] at h
    · contradiction
    · obtain ⟨hi₁,sn₁,hstep⟩ := transfer_step f he hi sn
      obtain ⟨hi₂,sn₂,hr⟩ := ih h hi₁ sn₁
      refine ⟨hi₂,sn₂,fun k => ?_⟩
      rw [List.length_cons, ← Nat.add_assoc, runSteps, hstep]
      exact hr k

#trjitt_verify_axioms Layout.run

/-! ## Structural certificates for arbitrary straight-line regions

Bindings are kept in shadowing order. The certificate interleaves two kinds
of syntax-directed steps. Source bindings build expressions with width
proofs. Target slots substitute into a register file. The final read is
checked against the raw expression. This allows sharing, constant folding,
and moving instructions earlier in the same region. No rule takes a premise
about either evaluator's result.
-/

abbrev Bindings := List (AnfVar × Cell)

def project (g : Bindings) : PureEnv :=
  g.map fun (v,c) => (v, PureVal.scalar c.src)

def readAtom (g : Bindings) : AnfAtom → Option Cell
  | .scalar n => some (Cell.input n)
  | .var v => (g.find? (fun x => x.1 == v)).map Prod.snd

theorem readAtom_sound {g : Bindings} {a : AnfAtom} {c : Cell}
    (h : readAtom g a = some c) : evalPureAtom (project g) a = some (.scalar c.src) := by
  cases a with
  | scalar n =>
    injection h with e
    subst c
    rfl
  | var v =>
    induction g with
    | nil => contradiction
    | cons x xs ih =>
      rcases x with ⟨w,d⟩
      by_cases he : w = v
      · subst w
        simp [readAtom] at h
        subst c
        simp [evalPureAtom, project, PureEnv.lookup?]
      · have h' : readAtom xs (.var v) = some c := by simpa [readAtom,he] using h
        simpa [evalPureAtom, project, PureEnv.lookup?, he] using ih h'

/-- A postcondition is checked at a source boundary after the last scalar
slot. It can inspect the remaining source syntax and the final registers. -/
abbrev Post := Bindings → AnfExp → Regs → Prop

inductive Region (K : Post) : Bindings → AnfExp → Regs → List SinterSlot → Prop where
  | done {g e rs} (k : K g e rs) : Region K g e rs []
  | emit {g e rs rs' s ss} (slot : transfer rs s = some rs')
      (tail : Region K g e rs' ss) : Region K g e rs (s :: ss)
  | atom {g x a c body rs ss} (val : readAtom g a = some c)
      (tail : Region K ((x,c)::g) body rs ss) : Region K g (.letVal x (.atom a) body) rs ss
  | prim {g x op a b u v body rs ss} (left : readAtom g a = some u)
      (right : readAtom g b = some v) (safe : Cell.Safe op u v)
      (tail : Region K ((x, Cell.prim op u v safe)::g) body rs ss) :
      Region K g (.letVal x (.prim op a b) body) rs ss
  | dup {g x body rs ss} (tail : Region K g body rs ss) : Region K g (.dup x body) rs ss
  | drop {g x body rs ss} (tail : Region K g body rs ss) : Region K g (.drop x body) rs ss

theorem Region.sound {K : Post} {g : Bindings} {e : AnfExp} {rs : Regs} {ss : List SinterSlot}
    (cert : Region K g e rs ss) {ds : List AnfFunDecl} {js : List PureJp}
    {fuel : Nat} {result : PureVal} (ev : evalPureExp fuel ds (project g) js e = some result) :
    ∃ g' e' rs' n, runSlots rs ss = some rs' ∧ K g' e' rs' ∧ n < fuel ∧
      evalPureExp (n+1) ds (project g') js e' = some result := by
  induction cert generalizing fuel with
  | done k =>
    cases fuel with
    | zero => contradiction
    | succ n => exact ⟨_,_,_,n,rfl,k,Nat.lt_succ_self _,ev⟩
  | emit slot _ ih =>
    obtain ⟨g',e',rs',n,hr,hk,hn,he⟩ := ih ev
    exact ⟨g',e',rs',n,by rw [runSlots_cons, slot]; exact hr,hk,hn,he⟩
  | atom val _ ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      cases k with
      | zero => contradiction
      | succ n =>
        rw [evalPureExp, evalPureRhs, readAtom_sound val] at ev
        obtain ⟨g',e',rs',i,hr,hk,hn,he⟩ := ih (fuel := n+1) ev
        exact ⟨g',e',rs',i,hr,hk,Nat.lt_succ_of_lt hn,he⟩
  | prim l r safe _ ih =>
    cases fuel with
    | zero => contradiction
    | succ k =>
      cases k with
      | zero => contradiction
      | succ n =>
        rw [evalPureExp, evalPureRhs, readAtom_sound l, readAtom_sound r] at ev
        obtain ⟨g',e',rs',i,hr,hk,hn,he⟩ := ih (fuel := n+1) ev
        exact ⟨g',e',rs',i,hr,hk,Nat.lt_succ_of_lt hn,he⟩
  | dup _ ih | drop _ ih =>
    cases fuel with
    | zero => contradiction
    | succ n =>
      rw [evalPureExp] at ev
      obtain ⟨g',e',rs',i,hr,hk,hn,he⟩ := ih (fuel := n) ev
      exact ⟨g',e',rs',i,hr,hk,Nat.lt_succ_of_lt hn,he⟩

#trjitt_verify_axioms readAtom_sound
#trjitt_verify_axioms Region.sound


/-- A tagged return or an untagged condition. -/
inductive Port where
  | ret (r : VReg)
  | cond (r : VReg) (yes no : AnfExp)

/-- These two local checks refer only to register expressions, the current
raw bindings and the syntax at the port. -/
inductive Boundary : Port → Post where
  | ret {g a c rs r} (v : readAtom g a = some c) (out : rd rs r = tagScalar c.raw) :
      Boundary (.ret r) g (.ret a) rs
  | cond {g a c rs r y n} (v : readAtom g a = some c) (out : rd rs r = c.exactWord)
      (small : c.src.toNat < 2^63) : Boundary (.cond r y n) g (.ifScalar a y n) rs

/-- At a conditional, report the actual ANF condition and both continuations.
The equality of condition words is stronger than agreement on nonzeroness. -/
def Observes (ds : List AnfFunDecl) (js : List PureJp) (res : UInt64)
    (g : Bindings) (e : AnfExp) (rs : Regs) (fuel : Nat) : Port → Prop
  | .ret r => rd rs r = tagScalar (payload res)
  | .cond r y n => ∃ a c, e = .ifScalar a y n ∧
      evalPureAtom (project g) a = some (.scalar c) ∧ rd rs r = c ∧
      evalPureExp fuel ds (project g) js (if rd rs r != 0 then y else n) = some (.scalar res)

theorem boundary_sound {port : Port} {g : Bindings} {e : AnfExp} {rs : Regs}
    {ds : List AnfFunDecl} {js : List PureJp} {fuel : Nat} {res : UInt64}
    (b : Boundary port g e rs)
    (ev : evalPureExp (fuel+1) ds (project g) js e = some (.scalar res)) :
    Observes ds js res g e rs fuel port := by
  cases b with
  | @ret _ _ c _ _ v out =>
    rw [evalPureExp, readAtom_sound v] at ev
    have eq := PureVal.scalar.inj (Option.some.inj ev)
    exact out.trans (c.tagged.trans (congrArg (fun z => tagScalar (payload z)) eq))
  | @cond _ a c _ _ _ _ v out small =>
    have h := readAtom_sound v
    rw [Cell.exactWord_eq, payload_id small] at out
    refine ⟨a,c.src,rfl,h,out,?_⟩
    rw [evalPureExp, h] at ev
    rw [out]
    exact ev

/-- Drive the public fusion hook. A variable alias or an RC operation on an
entry parameter can stop a single invocation of the hook, just as it does in
the block lowerer. Resume after the unfused step in that case. -/
def lowerRegion : Nat → AnfExp → LowerM (Option Port)
  | 0, _ => pure none
  | k+1, e => do
    let (rest,cond) ← Scalar.fuse e
    match rest with
    | .ret a => return some (.ret (← LowerM.resolveAtom a))
    | .ifScalar _ y n => return cond.map (fun r => .cond r y n)
    | .letVal v (.atom a) body =>
      LowerM.bindAnfVar v (← LowerM.resolveAtom a)
      lowerRegion k body
    | .dup _ body | .drop _ body => lowerRegion k body
    | _ => return none

def stream (s : LowerSt) (k : Nat) (e : AnfExp) : List SinterSlot :=
  ((lowerRegion k e).run s).2.slots.toList.drop s.slots.size

/-- Translation validation for the stream emitted by fusion. The certificate
is independent of source evaluation fuel, result, declarations and join
stack. Use `Region.sound` for arbitrary slices, including unfused ones. -/
theorem region_of_certificate {g : Bindings} {e : AnfExp} {rs : Regs}
    {ds : List AnfFunDecl} {js : List PureJp} {fuel k : Nat} {res : UInt64}
    {s : LowerSt} (port : Port)
    (ends : ((lowerRegion k e).run s).1 = some port)
    (cert : Region (Boundary port) g e rs (stream s k e))
    (ev : evalPureExp fuel ds (project g) js e = some (.scalar res)) :
    ∃ g' e' rs' n, runSlots rs (stream s k e) = some rs' ∧ n < fuel ∧
      evalPureExp (n+1) ds (project g') js e' = some (.scalar res) ∧
      ((lowerRegion k e).run s).1 = some port ∧ Observes ds js res g' e' rs' n port := by
  obtain ⟨g',e',rs',n,run,b,lt,src⟩ := cert.sound ev
  exact ⟨g',e',rs',n,run,lt,src,ends,boundary_sound b src⟩

#trjitt_verify_axioms boundary_sound
#trjitt_verify_axioms region_of_certificate


/-! ## Control transfers and parameter passing

Each edge is checked against both argument slices in the final module.
Actual arguments are read simultaneously before any formal is overwritten.
-/

inductive Edge (m : SinterModule) (p : PC) (rs : Regs) (t off : UInt16) (cnt : UInt8) :
    PC → Regs → Prop where
  | mk {srcs dsts : List VReg}
      (hf : p.fn.toNat < m.funcs.size)
      (ht : t.toNat < m.funcs[p.fn.toNat].blocks.size)
      (ha : m.funcs[p.fn.toNat].getArgs off cnt = some srcs)
      (hd : let b := m.funcs[p.fn.toNat].blocks[t.toNat]
            m.funcs[p.fn.toNat].getArgs b.paramsOff b.paramsCnt = some dsts) :
      Edge m p rs t off cnt ⟨p.fn,t,m.funcs[p.fn.toNat].blocks[t.toNat].startOp⟩
        (assign rs dsts (srcs.map (rd rs)))

inductive Entry (m : SinterModule) (f : UInt16) (args : List UInt64) : PC → Regs → Prop where
  | mk {formals : List VReg} (hf : f.toNat < m.funcs.size)
      (hb : 0 < m.funcs[f.toNat].blocks.size)
      (hd : let b := m.funcs[f.toNat].blocks[0]
            m.funcs[f.toNat].getArgs b.paramsOff b.paramsCnt = some formals)
      (len : formals.length = args.length) :
      Entry m f args ⟨f,0,m.funcs[f.toNat].blocks[0].startOp⟩
        (assign (Array.replicate m.funcs[f.toNat].numRegs.toNat 0) formals args)

variable {m : SinterModule} {p q : PC} {rs rs' : Regs}

theorem Entry.start {args : List UInt64} (e : Entry m m.entryFunc args p rs) (k : Nat) :
    evalModule k m args #[] = runSteps k m (state p rs #[] []) := by
  cases e with
  | mk hf hb hd len =>
    dsimp only at hd
    simp only [evalModule, hf, hb, ↓reduceDIte, hd, beq_iff_eq, len, ↓reduceIte]
    rfl

theorem Edge.br {t off tok : UInt16} {cnt : UInt8}
    (e : Edge m p rs t off cnt q rs') (f : Fetch m p (.br t off cnt tok))
    (hi : Regs) (sn : List ObserveSnap) :
    ∃ hi', stepState m (state p rs hi sn) = some (.next (state q rs' hi' sn)) := by
  cases e with
  | mk hf ht ha hd =>
    dsimp only at hd
    simp only [stepState, state, hf, f.blk, ↓reduceDIte, f.slot, ht, ha, hd]
    exact ⟨_,rfl⟩

theorem Edge.cond {t u off off' tok r : UInt16} {cnt cnt' : UInt8}
    (f : Fetch m p (.brCond r t off cnt u off' cnt' tok))
    (e : if rd rs r != 0 then Edge m p rs t off cnt q rs'
         else Edge m p rs u off' cnt' q rs')
    (hi : Regs) (sn : List ObserveSnap) :
    ∃ hi', stepState m (state p rs hi sn) = some (.next (state q rs' hi' sn)) := by
  simp only [stepState, state, f.fn, f.blk, ↓reduceDIte, f.slot]
  by_cases h : (rd rs r != 0) = true
  · rw [ite_eq_left h] at e
    erw [ite_eq_left h]
    cases e with
    | mk hf ht ha hd =>
      dsimp only at hd
      dsimp only
      erw [dite_eq_left ht, ha, hd]
      exact ⟨_,rfl⟩
  · rw [ite_eq_right h] at e
    erw [ite_eq_right h]
    cases e with
    | mk hf ht ha hd =>
      dsimp only at hd
      dsimp only
      erw [dite_eq_left ht, ha, hd]
      exact ⟨_,rfl⟩

theorem Entry.tail {callee off tok : UInt16} {cnt : UInt8} {srcs : List VReg}
    (f : Fetch m p (.tailCall callee off cnt tok))
    (ha : (m.funcs[p.fn.toNat]'f.fn).getArgs off cnt = some srcs)
    (e : Entry m callee (srcs.map (rd rs)) q rs')
    (hi : Regs) (sn : List ObserveSnap) :
    ∃ hi', stepState m (state p rs hi sn) = some (.next (state q rs' hi' sn)) := by
  cases e with
  | mk hf hb hd _ =>
    dsimp only at hd
    simp only [stepState, state, f.fn, f.blk, ↓reduceDIte, f.slot, hf, hb, ha, hd]
    exact ⟨_,rfl⟩

theorem Fetch.ret {r tok : UInt16} (f : Fetch m p (.ret .i64 r tok))
    (lo hi : Regs) (sn : List ObserveSnap) :
    stepState m (state p lo hi sn) = some (.returned (rd lo r) #[] sn) := by
  simp only [stepState, state, f.fn, f.blk, ↓reduceDIte, f.slot]
  rfl

#trjitt_verify_axioms Entry.start
#trjitt_verify_axioms Edge.br
#trjitt_verify_axioms Edge.cond
#trjitt_verify_axioms Entry.tail
#trjitt_verify_axioms Fetch.ret


/-! ## Inductive simulation across control flow

An invariant assigns register facts to program points. It need not unroll
backedges. Each proof obligation ends at the next control transfer. In
particular, no obligation assumes that evaluating a loop or callee succeeds.
-/

abbrev Invariant := PureEnv → List PureJp → AnfExp → PC → Regs → Prop

inductive Exit (ds : List AnfFunDecl) (m : SinterModule) (I : Invariant)
    (js : List PureJp) (p : PC) : Post where
  | ret {g a rs r tok} (b : Boundary (.ret r) g (.ret a) rs)
      (f : Fetch m p (.ret .i64 r tok)) : Exit ds m I js p g (.ret a) rs
  | branch {g a rs r y n t u off cnt off' cnt' tok q rs'}
      (b : Boundary (.cond r y n) g (.ifScalar a y n) rs)
      (f : Fetch m p (.brCond r t off cnt u off' cnt' tok))
      (edge : if rd rs r != 0 then Edge m p rs t off cnt q rs'
              else Edge m p rs u off' cnt' q rs')
      (succ : I (project g) js (if rd rs r != 0 then y else n) q rs') :
      Exit ds m I js p g (.ifScalar a y n) rs
  | jp {g rs id params loop body}
      (succ : I (project g) (⟨id,params,project g,loop⟩::js) body p rs) :
      Exit ds m I js p g (.jp id params loop body) rs
  | jmp {g rs id args j vs t off cnt tok q rs'}
      (lookup : js.find? (fun j => j.jpId == id) = some j)
      (actuals : evalPureAtoms (project g) args = some vs)
      (f : Fetch m p (.br t off cnt tok)) (edge : Edge m p rs t off cnt q rs')
      (succ : I (j.declEnv.bindMany j.params vs) js j.jpBody q rs') :
      Exit ds m I js p g (.jmp id args) rs
  | tail {g rs id args d vs callee off cnt tok srcs q rs'}
      (lookup : ds[id]? = some d)
      (actuals : evalPureAtoms (project g) args = some vs)
      (f : Fetch m p (.tailCall callee off cnt tok))
      (ha : (m.funcs[p.fn.toNat]'f.fn).getArgs off cnt = some srcs)
      (entry : Entry m callee (srcs.map (rd rs)) q rs')
      (succ : I (PureEnv.bindMany [] (d.params.map Prod.fst) vs) [] d.body q rs') :
      Exit ds m I js p g (.tailCall id args) rs

/-- A bound on each checked slice gives a uniform fuel conversion. -/
def Closed (ds : List AnfFunDecl) (m : SinterModule) (I : Invariant) (budget : Nat) : Prop :=
  ∀ env js e p rs, I env js e p rs → ∃ g ss q, project g = env ∧
    ss.length < budget ∧ Layout m p ss q ∧ Region (Exit ds m I js q) g e rs ss

def Returns (m : SinterModule) (p : PC) (rs : Regs) (k : Nat) (res : UInt64) : Prop :=
  ∀ hi sn, ∃ sn', runSteps k m (state p rs hi sn) = some (.returned (tagScalar res) #[] sn')

theorem Returns.next {k : Nat} {res : UInt64}
    (step : ∀ hi sn, ∃ hi', stepState m (state p rs hi sn) = some (.next (state q rs' hi' sn)))
    (h : Returns m q rs' k res) : Returns m p rs (k+1) res := by
  intro hi sn
  obtain ⟨hi',hs⟩ := step hi sn
  rw [runSteps,hs]
  exact h hi' sn

theorem Exit.sound {ds : List AnfFunDecl} {I : Invariant} {js : List PureJp}
    {g : Bindings} {e : AnfExp} {n k : Nat} {res : UInt64}
    (x : Exit ds m I js p g e rs)
    (ev : evalPureExp (n+1) ds (project g) js e = some (.scalar res))
    (ih : ∀ env js e p rs, I env js e p rs → evalPureExp n ds env js e = some (.scalar res) →
      ∀ l, k ≤ l → Returns m p rs l res) :
    Returns m p rs (k+1) res := by
  cases x with
  | ret b f =>
    have h := boundary_sound b ev
    simp only [Observes,tag_payload] at h
    intro hi sn
    exact ⟨sn,by rw [runSteps, f.ret, h]⟩
  | branch b f edge succ =>
    obtain ⟨_,_,_,_,_,src⟩ := boundary_sound b ev
    exact Returns.next (Edge.cond f edge) (ih _ _ _ _ _ succ src k (Nat.le_refl _))
  | jp succ =>
    rw [evalPureExp] at ev
    exact ih _ _ _ _ _ succ ev (k+1) (Nat.le_succ _)
  | jmp lookup actuals f edge succ =>
    rw [evalPureExp, lookup, actuals] at ev
    dsimp only at ev
    split at ev
    · exact Returns.next (edge.br f) (ih _ _ _ _ _ succ ev k (Nat.le_refl _))
    · contradiction
  | tail lookup actuals f ha entry succ =>
    rw [evalPureExp, lookup, actuals] at ev
    dsimp only at ev
    split at ev
    · exact Returns.next (Entry.tail f ha entry) (ih _ _ _ _ _ succ ev k (Nat.le_refl _))
    · contradiction

theorem Closed.sound {ds : List AnfFunDecl} {I : Invariant} {budget : Nat}
    (closed : Closed ds m I budget) {env : PureEnv} {js : List PureJp} {e : AnfExp}
    {fuel k : Nat} {res : UInt64} (inv : I env js e p rs)
    (ev : evalPureExp fuel ds env js e = some (.scalar res)) (enough : fuel * budget ≤ k) :
    Returns m p rs k res := by
  induction fuel using Nat.strongRecOn generalizing env js e p rs k with
  | ind fuel ih =>
    obtain ⟨g,ss,q,rfl,limit,layout,region⟩ := closed _ _ _ _ _ inv
    obtain ⟨g',e',rs',n,run,x,lt,src⟩ := region.sound ev
    have hb := Nat.le_trans (Nat.mul_le_mul_right budget (show n+1 ≤ fuel from lt)) enough
    rw [Nat.succ_mul] at hb
    let rem := k - ss.length - 1
    have count : k = rem + 1 + ss.length := by unfold rem; omega
    have h : Returns m q rs' (rem+1) res :=
      x.sound src (fun _ _ _ _ _ h e l le => ih n lt h e (k := l) (by unfold rem at le; omega))
    intro hi sn
    obtain ⟨hi',sn',hr⟩ := layout.run run hi sn
    rw [count,hr]
    exact h hi' sn'

/-- Checked lowering of a whole module, with one uniform calling convention
for every scalar input. The invariant covers both entry and loop headers. -/
structure Certified (src : AnfModule) (m : SinterModule) (I : Invariant) (budget : Nat) : Prop where
  closed : Closed src.funcs m I budget
  entry : ∀ d, src.funcs[src.entryFunc]? = some d →
    ∀ args : List UInt64, (∀ v ∈ args, v.toNat < 2^63) → d.params.length = args.length →
      ∃ p rs, Entry m m.entryFunc (args.map tagScalar) p rs ∧
        I (PureEnv.bindMany [] (d.params.map Prod.fst) (args.map PureVal.scalar)) [] d.body p rs

theorem anf_to_machssa_cfg_simulates {src : AnfModule} {I : Invariant} {budget : Nat}
    {fuel ssaFuel : Nat} {res : UInt64} (cert : Certified src m I budget)
    (args : List UInt64) (small : ∀ v ∈ args, v.toNat < 2^63)
    (ev : evalPureModule fuel src (args.map PureVal.scalar) = some (.scalar res))
    (enough : fuel * budget ≤ ssaFuel) :
    ∃ sn, evalModule ssaFuel m (args.map tagScalar) #[] = some (.returned (tagScalar res) #[] sn) := by
  unfold evalPureModule at ev
  cases hd : src.funcs[src.entryFunc]? <;> rw [hd] at ev
  · contradiction
  · dsimp only at ev
    split at ev
    · rename_i h
      simp only [beq_iff_eq,List.length_map] at h
      obtain ⟨p,rs,start,inv⟩ := cert.entry _ hd args small h
      rw [start.start]
      exact cert.closed.sound inv ev enough #[] []
    · contradiction

#trjitt_verify_axioms Returns.next
#trjitt_verify_axioms Exit.sound
#trjitt_verify_axioms Closed.sound
#trjitt_verify_axioms anf_to_machssa_cfg_simulates


/-- Decode from the bytes used by the interpreter. -/
def checkSlice (m : SinterModule) (p : PC) : List SinterSlot → PC → Bool
  | [], q => p == q
  | s::ss, q =>
    if hf : p.fn.toNat < m.funcs.size then
      p.blk.toNat < m.funcs[p.fn.toNat].blocks.size &&
      m.funcs[p.fn.toNat].getSlot? p.op.toNat == some s && checkSlice m p.next ss q
    else false

theorem checkSlice_sound {ss : List SinterSlot} (h : checkSlice m p ss q = true) :
    Layout m p ss q := by
  induction ss generalizing p with
  | nil =>
    simp only [checkSlice,beq_iff_eq] at h
    subst p
    exact .nil
  | cons s ss ih =>
    rw [checkSlice] at h
    split at h
    · simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
      exact .cons ⟨by assumption,h.1.1,h.1.2⟩ (ih h.2)
    · contradiction


def readEdge (m : SinterModule) (p : PC) (t off : UInt16) (cnt : UInt8) :
    Option (UInt32 × List VReg × List VReg) :=
  if hf : p.fn.toNat < m.funcs.size then
    if ht : t.toNat < m.funcs[p.fn.toNat].blocks.size then
      let b := m.funcs[p.fn.toNat].blocks[t.toNat]
      match m.funcs[p.fn.toNat].getArgs off cnt,
            m.funcs[p.fn.toNat].getArgs b.paramsOff b.paramsCnt with
      | some xs, some ys => some (b.startOp,xs,ys)
      | _,_ => none
    else none
  else none

theorem readEdge_sound {t off : UInt16} {cnt : UInt8} {op : UInt32} {xs ys : List VReg}
    (h : readEdge m p t off cnt = some (op,xs,ys)) (rs : Regs) :
    Edge m p rs t off cnt ⟨p.fn,t,op⟩ (assign rs ys (xs.map (rd rs))) := by
  unfold readEdge at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  cases h
  exact .mk (by assumption) (by assumption) (by assumption) (by assumption)

def readEntry (m : SinterModule) (f : UInt16) : Option (UInt32 × Nat × List VReg) :=
  if hf : f.toNat < m.funcs.size then
    if hb : 0 < m.funcs[f.toNat].blocks.size then
      let b := m.funcs[f.toNat].blocks[0]
      match m.funcs[f.toNat].getArgs b.paramsOff b.paramsCnt with
      | some ys => some (b.startOp,m.funcs[f.toNat].numRegs.toNat,ys)
      | none => none
    else none
  else none

theorem readEntry_sound {f : UInt16} {op : UInt32} {n : Nat} {ys : List VReg}
    {args : List UInt64} (h : readEntry m f = some (op,n,ys)) (len : ys.length = args.length) :
    Entry m f args ⟨f,0,op⟩ (assign (Array.replicate n 0) ys args) := by
  unfold readEntry at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  dsimp only at h
  split at h <;> try contradiction
  cases h
  exact .mk (by assumption) (by assumption) (by assumption) len

theorem Layout.first {s : SinterSlot} {ss : List SinterSlot} (l : Layout m p (s :: ss) q) :
    Fetch m p s := by cases l with | cons f _ => exact f

theorem Layout.init {ss : List SinterSlot} {s : SinterSlot}
    (l : Layout m p (ss ++ [s]) q) :
    ∃ r, Layout m p ss r ∧ Fetch m r s := by
  induction ss generalizing p with
  | nil => exact ⟨p,.nil,l.first⟩
  | cons x xs ih =>
    cases l with
    | cons f l =>
      obtain ⟨r,a,b⟩ := ih l
      exact ⟨r,.cons f a,b⟩

#trjitt_verify_axioms checkSlice_sound
#trjitt_verify_axioms readEdge_sound
#trjitt_verify_axioms readEntry_sound
#trjitt_verify_axioms Layout.first
#trjitt_verify_axioms Layout.init

@[simp] theorem size_wr (r : VReg) (v : UInt64) : (wr rs r v).size = rs.size := by
  unfold wr
  split <;> simp

theorem rd_wr (a b : VReg) (v : UInt64) :
    rd (wr rs a v) b = if a.toNat = b.toNat ∧ a.toNat < rs.size then v else rd rs b := by
  by_cases eq : a.toNat = b.toNat
  · have := UInt16.toNat_inj.mp eq
    subst b
    by_cases h : a.toNat < rs.size
    · simp [wr,rd,h,Array.set!]
    · simp [wr,h]
  · simp only [rd,size_wr,eq,false_and,↓reduceIte]
    split
    · rename_i hb
      unfold wr
      split
      · exact Array.getElem_setIfInBounds_ne hb eq
      · rfl
    · rfl

#trjitt_verify_axioms size_wr
#trjitt_verify_axioms rd_wr

/-! ## A loop with a lexical capture and a must-tail exit

Shift the first parameter until it vanishes. The other parameter stays live
across the backedge and goes to a different function at the exit. -/

namespace ShiftLoop

def again : AnfExp :=
  .letVal 3 (.prim .lshr (.var 2) (.scalar 1)) (.jmp 9 [.var 3])
def leave : AnfExp := .tailCall 1 [.var 1]
def header : AnfExp := .ifScalar (.var 2) again leave
def beginLoop : AnfExp := .jmp 9 [.var 0]
def body : AnfExp := .jp 9 [2] header beginLoop
def finish : AnfExp := .ret (.var 4)
def src : AnfModule :=
  ⟨[{name := "shiftLoop", params := [(0,.owned),(1,.owned)], body},
    {name := "finish", params := [(4,.owned)], body := finish}],0⟩

def target : SinterModule := Scalar.lower src #[] 8

def entryOps : List SinterSlot := [.observePt 100 2]
def testOps : List SinterSlot := [.observePt 101 4, .aluImm .lshr64 5 3 1]
def shiftOps : List SinterSlot :=
  [.aluImm .lshr64 8 3 1, .const64 .i64 9 1, .alu .lshr64 10 8 9,
   .aluImm .shl64 11 10 1, .aluImm .or64 12 11 1]

set_option maxRecDepth 32768 in
theorem image :
    checkModuleWf target = true ∧
    (target.funcs[0]?.bind (·.decodeAllSlots)) =
      some (entryOps ++ [.br 1 3 1 2] ++ testOps ++ [.brCond 5 2 4 0 3 4 0 4] ++
            shiftOps ++ [.br 1 4 1 6, .tailCall 1 5 1 7]) ∧
    (target.funcs[1]?.bind (·.decodeAllSlots)) =
      some [.observePt 100 1, .ret .i64 0 1] := by decide +kernel

#trjitt_verify_axioms image

def base (n x : UInt64) : Bindings := [(1,.input x),(0,.input n)]
def loopEnv (n x v : UInt64) : Bindings := (2,.input v)::base n x
def joins (n x : UInt64) : List PureJp := [⟨9,[2],project (base n x),header⟩]

def startRegs (n x : UInt64) : Regs := #[tagScalar n, tagScalar x,0,0,0,0,0,0,0,0,0,0,0]

/-- The invariant constrains only live registers at loop blocks. -/
structure Live (rs : Regs) (x v : UInt64) : Prop where
  size : rs.size = 13
  capture : rd rs 1 = tagScalar x
  param : rd rs 3 = tagScalar v

inductive Inv : Invariant where
  | start (n x : UInt64) (hn : n.toNat < 2^63) :
      Inv (project (base n x)) [] body ⟨0,0,0⟩ (startRegs n x)
  | initial (n x : UInt64) (hn : n.toNat < 2^63) :
      Inv (project (base n x)) (joins n x) beginLoop ⟨0,0,1⟩ (startRegs n x)
  | test (n x v : UInt64) (hv : v.toNat < 2^63) {rs} (live : Live rs x v) :
      Inv (project (loopEnv n x v)) (joins n x) header ⟨0,1,2⟩ rs
  | shift (n x v : UInt64) (hv : v.toNat < 2^63) {rs} (live : Live rs x v) :
      Inv (project (loopEnv n x v)) (joins n x) again ⟨0,2,5⟩ rs
  | exit (n x v : UInt64) {rs} (live : Live rs x v) :
      Inv (project (loopEnv n x v)) (joins n x) leave ⟨0,3,11⟩ rs
  | final (x : UInt64) : Inv (project [(4,.input x)]) [] finish ⟨1,0,0⟩ #[tagScalar x,0]

set_option maxRecDepth 32768 in
set_option synthInstance.maxSize 1024 in
/-- Check all jumps, block headers and argument slices together. -/
theorem facts :
    checkSlice target ⟨0,0,0⟩ entryOps ⟨0,0,1⟩ = true ∧
    checkSlice target ⟨0,0,1⟩ [.br 1 3 1 2] ⟨0,0,2⟩ = true ∧
    checkSlice target ⟨0,1,2⟩ testOps ⟨0,1,4⟩ = true ∧
    checkSlice target ⟨0,1,4⟩ [.brCond 5 2 4 0 3 4 0 4] ⟨0,1,5⟩ = true ∧
    checkSlice target ⟨0,2,5⟩ shiftOps ⟨0,2,10⟩ = true ∧
    checkSlice target ⟨0,2,10⟩ [.br 1 4 1 6] ⟨0,2,11⟩ = true ∧
    checkSlice target ⟨0,3,11⟩ [.tailCall 1 5 1 7] ⟨0,3,12⟩ = true ∧
    checkSlice target ⟨1,0,0⟩ [.observePt 100 1] ⟨1,0,1⟩ = true ∧
    checkSlice target ⟨1,0,1⟩ [.ret .i64 0 1] ⟨1,0,2⟩ = true ∧
    readEdge target ⟨0,0,1⟩ 1 3 1 = some (2,[0],[3]) ∧
    readEdge target ⟨0,2,10⟩ 1 4 1 = some (2,[12],[3]) ∧
    readEdge target ⟨0,1,4⟩ 2 4 0 = some (5,[],[]) ∧
    readEdge target ⟨0,1,4⟩ 3 4 0 = some (11,[],[]) ∧
    (target.funcs[0]?.bind (·.getArgs 5 1)) = some [1] ∧
    target.entryFunc = 0 ∧
    readEntry target 0 = some (0,13,[0,1]) ∧
    readEntry target 1 = some (0,2,[0]) := by decide +kernel

#trjitt_verify_axioms facts


theorem untag_shift (x : UInt64) (h : x.toNat < 2^63) :
    tagScalar x >>> (extend 1 &&& 63) = x := untagScalar_tagScalar _ h

def half (v : UInt64) := evalAnfPrim .lshr v 1

theorem half_nat (v : UInt64) : (half v).toNat = v.toNat / 2 := by
  change (v >>> (1 : UInt64)).toNat = _
  rw [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow]
  rfl

theorem test_region {n x v : UInt64} (hv : v.toNat < 2^63) (live : Live rs x v)
    (f : Fetch m ⟨0,1,4⟩ (.brCond 5 2 4 0 3 4 0 4))
    (yes : readEdge m ⟨0,1,4⟩ 2 4 0 = some (5,[],[]))
    (no : readEdge m ⟨0,1,4⟩ 3 4 0 = some (11,[],[])) :
    Region (Exit src.funcs m Inv (joins n x) ⟨0,1,4⟩) (loopEnv n x v) header rs testOps := by
  let r := wr rs 5 v
  have l : Live r x v := by
    refine ⟨by simp [r,live.size],?_,?_⟩ <;>
      simp +decide [r,rd_wr,live.capture,live.param]
  have h : rd r 5 = v := by simp +decide [r,rd_wr,live.size]
  have b : Boundary (.cond 5 again leave) (loopEnv n x v) header r := by
    refine .cond (c := Cell.input v) rfl ?_ hv
    rw [h,Cell.exactWord_eq]
    exact (payload_id hv).symm
  refine .emit (rs' := rs) rfl (.emit (rs' := r) ?_ (.done ?_))
  · simp only [transfer,evalAlu,live.param,untag_shift v hv]
    rfl
  · by_cases z : (rd r 5 != 0) = true
    · refine .branch (q := ⟨0,2,5⟩) (rs' := r) b f ?_ ?_
      · rw [ite_eq_left z]; exact readEdge_sound yes r
      · rw [ite_eq_left z]; exact .shift n x v hv l
    · refine .branch (q := ⟨0,3,11⟩) (rs' := r) b f ?_ ?_
      · rw [ite_eq_right z]; exact readEdge_sound no r
      · rw [ite_eq_right z]; exact .exit n x v l

set_option maxHeartbeats 600000 in
theorem shift_region {n x v : UInt64} (hv : v.toNat < 2^63) (live : Live rs x v)
    (f : Fetch m ⟨0,2,10⟩ (.br 1 4 1 6))
    (back : readEdge m ⟨0,2,10⟩ 1 4 1 = some (2,[12],[3])) :
    Region (Exit src.funcs m Inv (joins n x) ⟨0,2,10⟩) (loopEnv n x v) again rs shiftOps := by
  let a := wr rs 8 v
  let b := wr a 9 1
  let c := wr b 10 (half v)
  let d := wr c 11 (half v <<< 1)
  let z := wr d 12 (tagScalar (half v))
  have e8 : rd b 8 = v := by simp +decide [b,a,rd_wr,live.size]
  have e9 : rd b 9 = 1 := by simp +decide [b,a,rd_wr,live.size]
  have e10 : rd c 10 = half v := by simp +decide [c,b,a,rd_wr,live.size]
  have e11 : rd d 11 = half v <<< 1 := by simp +decide [d,c,b,a,rd_wr,live.size]
  have sz : z.size = 13 := by simp [z,d,c,b,a,live.size]
  have e12 : rd z 12 = tagScalar (half v) := by simp +decide [z,d,c,b,a,rd_wr,live.size]
  have hcap : rd z 1 = tagScalar x := by simp +decide [z,d,c,b,a,rd_wr,live.capture]
  have live' : Live (wr z 3 (rd z 12)) x (half v) := by
    constructor <;> simp +decide [rd_wr,sz,hcap,e12]
  have small : (half v).toNat < 2^63 := by rw [half_nat]; omega
  refine .prim (u := .input v) (v := .input 1) rfl rfl (fun _ => ⟨hv,by decide⟩) ?_
  refine .emit (rs' := a) ?_ (.emit (rs' := b) rfl (.emit (rs' := c) ?_
    (.emit (rs' := d) ?_ (.emit (rs' := z) ?_ (.done ?_)))))
  · simp only [transfer,evalAlu,live.param,untag_shift v hv]; rfl
  · simp only [transfer,evalAlu,e8,e9]; rfl
  · simp only [transfer,evalAlu,e10]; rfl
  · simp only [transfer,evalAlu,e11]; rfl
  · have edge (r : Regs) : Edge m ⟨0,2,10⟩ r 1 4 1 ⟨0,1,2⟩ (wr r 3 (rd r 12)) :=
      readEdge_sound back r
    exact .jmp (j := ⟨9,[2],project (base n x),header⟩) (vs := [.scalar (half v)])
      rfl rfl f (edge z) (.test n x (half v) small live')

#trjitt_verify_axioms untag_shift
#trjitt_verify_axioms half_nat
#trjitt_verify_axioms test_region
#trjitt_verify_axioms shift_region


set_option maxHeartbeats 800000 in
theorem certified : Certified src target Inv 6 := by
  have F := facts
  generalize target = m at F ⊢
  obtain ⟨initOps, j0, tOps, cond, sOps, j1, tc, finOps, ret, first, back, yes, no,
    actual, main, en, callee⟩ := F
  constructor
  · intro env js e p rs inv
    cases inv with
    | start n x hn =>
      exact ⟨base n x,entryOps,_,rfl,by decide,checkSlice_sound initOps,
        .emit (rs' := startRegs n x) rfl (.done (.jp (.initial n x hn)))⟩
    | initial n x hn =>
      have live : Live (wr (startRegs n x) 3 (tagScalar n)) x n := ⟨rfl,rfl,rfl⟩
      exact ⟨base n x,[],_,rfl,by decide,.nil,.done
        (.jmp (j := ⟨9,[2],project (base n x),header⟩) (vs := [.scalar n])
          rfl rfl (checkSlice_sound j0).first (readEdge_sound first (startRegs n x))
          (.test n x n hn live))⟩
    | test n x v hv live =>
      exact ⟨loopEnv n x v,testOps,_,rfl,by decide,checkSlice_sound tOps,
        test_region hv live (checkSlice_sound cond).first yes no⟩
    | shift n x v hv live =>
      exact ⟨loopEnv n x v,shiftOps,_,rfl,by decide,checkSlice_sound sOps,
        shift_region hv live (checkSlice_sound j1).first back⟩
    | @exit n x v rs live =>
      have fetch := (checkSlice_sound tc).first
      have hf : 0 < m.funcs.size := fetch.fn
      rw [Array.getElem?_eq_getElem hf,Option.bind_some] at actual
      have call : Entry m 1 ([1].map (rd rs)) ⟨1,0,0⟩ #[tagScalar x,0] := by
        simp only [List.map_cons,List.map_nil,live.capture]
        exact readEntry_sound callee rfl
      exact ⟨loopEnv n x v,[],_,rfl,by decide,.nil,.done
        (.tail (d := { name := "finish", params := [(4,.owned)], body := finish })
          (vs := [.scalar x]) rfl rfl fetch actual call (.final x))⟩
    | final x =>
      have out : rd #[tagScalar x,0] 0 = tagScalar (Cell.input x).raw := (tag_payload x).symm
      exact ⟨[(4,.input x)],[.observePt 100 1],_,rfl,by decide,checkSlice_sound finOps,
        .emit (rs' := #[tagScalar x,0]) rfl (.done
          (.ret (.ret (c := .input x) rfl out) (checkSlice_sound ret).first))⟩
  · intro d hd args small len
    have h : some ({name := "shiftLoop", params := [(0,.owned),(1,.owned)], body} : AnfFunDecl)
        = some d := hd
    cases h
    change 2 = args.length at len
    match args with
    | [n,x] =>
      rw [main]
      exact ⟨_,_,readEntry_sound en rfl,.start n x (small n (by simp))⟩
    | [] | [_] | _::_::_::_ => simp at len

#trjitt_verify_axioms certified


theorem iterate (n x v : UInt64) (fuel : Nat) (enough : 3*v.toNat+3 ≤ fuel) :
    evalPureExp fuel src.funcs (project (loopEnv n x v)) (joins n x) header = some (.scalar x) := by
  induction fuel using Nat.strongRecOn generalizing v with
  | ind fuel ih =>
    obtain ⟨k,rfl⟩ : ∃ k, fuel = k+3 := ⟨fuel-3, by omega⟩
    rw [header,evalPureExp]
    change evalPureExp (k+2) src.funcs (project (loopEnv n x v)) (joins n x)
      (if v != 0 then again else leave) = _
    split
    · rename_i nz
      have h : v.toNat ≠ 0 := by
        intro eq
        have e : v = 0 := UInt64.toNat_inj.mp eq
        subst v
        contradiction
      have small : 3*(half v).toNat+3 ≤ k := by rw [half_nat]; omega
      exact ih k (by omega) (half v) small
    · rfl

theorem pure_result (n x : UInt64) :
    evalPureModule (3*n.toNat+5) src [.scalar n,.scalar x] = some (.scalar x) :=
  iterate n x n _ (Nat.le_refl _)

/-- The same checked CFG works for every pair of scalar inputs. The first
can drive any number of right shifts up to the payload width. -/
theorem loop_all_inputs (n x : UInt64) (hn : n.toNat < 2^63) (hx : x.toNat < 2^63) :
    evalPureModule (3*n.toNat+5) src [.scalar n,.scalar x] = some (.scalar x) ∧
    ∃ sn, evalModule ((3*n.toNat+5)*6) (Scalar.lower src #[] 8) [tagScalar n,tagScalar x] #[] =
      some (.returned (tagScalar x) #[] sn) := by
  refine ⟨pure_result n x, ?_⟩
  have small : ∀ v ∈ [n,x], v.toNat < 2^63 := by
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl <;> assumption
  exact anf_to_machssa_cfg_simulates certified [n,x] small (fuel := 3*n.toNat+5)
    (res := x) (pure_result n x) (Nat.le_refl _)

#trjitt_verify_axioms iterate
#trjitt_verify_axioms pure_result
#trjitt_verify_axioms loop_all_inputs

end ShiftLoop


/-! ## More target fuel cannot repair an observation mismatch -/

theorem run_stable {k : Nat} {st : ExecState} {x : UInt64}
    (h : returnedWord (runSteps k m st) = some x) (more : Nat) :
    returnedWord (runSteps (k+more) m st) = some x := by
  induction k generalizing st with
  | zero => contradiction
  | succ k ih =>
    rw [runSteps] at h
    rw [Nat.succ_add,runSteps]
    cases he : stepState m st <;> rw [he] at h
    · contradiction
    · rename_i o
      cases o with
      | next s => exact ih h
      | returned => exact h
      | trapped => contradiction

theorem eval_stable {k l : Nat} {args : List UInt64} {x : UInt64}
    (h : returnedWord (evalModule k m args #[]) = some x) (le : k ≤ l) :
    returnedWord (evalModule l m args #[]) = some x := by
  obtain ⟨more,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold evalModule at h ⊢
  split at h <;> rename_i hf
  · rw [dite_eq_left hf]
    dsimp only at h ⊢
    split at h <;> rename_i hb
    · rw [dite_eq_left hb]
      split at h
      · split at h
        · rename_i hn
          rw [ite_eq_left hn]
          exact run_stable h more
        · contradiction
      · contradiction
    · contradiction
  · contradiction

theorem mismatch_all_fuel {args : List UInt64}
    (h : returnedWord (evalModule 64 m args #[]) = some (tagScalar 42)) (k : Nat) :
    returnedWord (evalModule k m args #[]) ≠ some (tagScalar 0) := by
  intro bad
  have a := eval_stable h (Nat.le_max_left 64 k)
  have b := eval_stable bad (Nat.le_max_right 64 k)
  exact (by decide : tagScalar 42 ≠ tagScalar 0) (Option.some.inj (a.symm.trans b))

/-- #tooth. Even existential target fuel, well-sized inputs and a well-sized
result cannot make the unrestricted implication true. -/
theorem tooth_unrestricted_lowering :
    (0x7FFFFFFFFFFFFFFF : UInt64).toNat < 2^63 ∧ (0 : UInt64).toNat < 2^63 ∧
    evalPureModule 16 overflow [.scalar 0x7FFFFFFFFFFFFFFF] = some (.scalar 0) ∧
    ∀ k, returnedWord (evalModule k (Scalar.lower overflow)
            [tagScalar 0x7FFFFFFFFFFFFFFF] #[]) ≠ some (tagScalar 0) ∧
         returnedWord (evalModule k (lowerAnfToSinterModule overflow)
            [tagScalar 0x7FFFFFFFFFFFFFFF] #[]) ≠ some (tagScalar 0) :=
  ⟨by decide, by decide, overflow_mismatch.1, fun k =>
    ⟨mismatch_all_fuel overflow_mismatch.2.1 k,mismatch_all_fuel overflow_mismatch.2.2 k⟩⟩

#trjitt_verify_axioms run_stable
#trjitt_verify_axioms eval_stable
#trjitt_verify_axioms mismatch_all_fuel
#trjitt_verify_axioms tooth_unrestricted_lowering


/-! ## Input-independent validation of fused instructions

Build a word expression for each register. Reject out-of-bounds writes and
possibly trapping instructions. The checker compares syntax, so successful
checking does not depend on testing concrete inputs.
-/

inductive Wire where
  | reg (r : VReg)
  | lit (k : UInt64)
  | alu (o : AluOp) (a b : Wire)
  | cmp (c : CmpCond) (is32 : Bool) (a b : Wire)
  | float (op : F64Prim) (a b : Wire)
  | mux (c x y : Wire)
  deriving DecidableEq

namespace Wire

def val (rs : Regs) : Wire → UInt64
  | .reg r => rd rs r
  | .lit k => k
  | .alu o a b => (evalAlu o (val rs a) (val rs b)).getD 0
  | .cmp c w a b => evalCmp c w (val rs a) (val rs b)
  | .float op a b => op.eval (val rs a) (val rs b)
  | .mux c x y => if val rs c != 0 then val rs x else val rs y

def guard (y : Wire) : Wire := .mux (.cmp .eq false y (.lit 0)) (.lit 1) y

def guarded : Wire → Bool
  | .mux c x y => c == .cmp .eq false y (.lit 0) && x == .lit 1
  | .lit k => k != 0
  | _ => false

theorem guarded_ne {y : Wire} (h : guarded y = true) (rs : Regs) : y.val rs ≠ 0 := by
  cases y <;> simp [guarded] at h
  case lit => exact h
  case mux c x y =>
    rcases h with ⟨rfl,rfl⟩
    by_cases z : y.val rs = 0 <;> simp [val,evalCmp,z]

def total (o : AluOp) (y : Wire) : Bool :=
  match o with
  | .udiv64 | .urem64 => guarded y
  | .add64 | .sub64 | .mul64 | .and64 | .or64 | .xor64 | .shl64 | .lshr64 | .zext32 => true
  | _ => false

theorem total_ok {o : AluOp} {y : Wire} (h : total o y = true) (rs : Regs) (x : Wire) :
    evalAlu o (x.val rs) (y.val rs) = some ((alu o x y).val rs) := by
  cases o <;> simp only [total] at h <;> try contradiction
  all_goals try rfl
  all_goals simp [val,evalAlu,guarded_ne h rs]

abbrev File := VReg → Wire

def arithmetic (o : AluOp) (d : VReg) (a b : Wire) : Option (VReg × Wire) :=
  if total o b then some (d,.alu o a b) else none

def decode (t : File) : SinterSlot → Option (VReg × Wire)
  | .const64 _ d k => some (d,.lit k)
  | .mov _ d a => some (d,t a)
  | .alu o d a b => arithmetic o d (t a) (t b)
  | .aluImm o d a k => arithmetic o d (t a) (.lit (extend k))
  | .cmp c w d a b => some (d,.cmp c w (t a) (t b))
  | .select _ d c a b => some (d,.mux (t c) (t a) (t b))
  | _ => none

def Agrees (init rs : Regs) (t : File) := ∀ r, rd rs r = (t r).val init

theorem decode_ok {init : Regs} {t : File} {s : SinterSlot} {d : VReg} {w : Wire}
    (agr : Agrees init rs t) (h : decode t s = some (d,w)) :
    transfer rs s = some (wr rs d (w.val init)) := by
  unfold Agrees at agr
  cases s <;> simp only [decode,arithmetic] at h <;> try contradiction
  case alu =>
    split at h <;> try contradiction
    cases h
    rw [transfer,agr,agr,total_ok (by assumption)]
    rfl
  case aluImm _ _ _ k =>
    split at h <;> try contradiction
    cases h
    rw [transfer,agr,show extend k = (lit (extend k)).val init from rfl,
      total_ok (by assumption)]
    rfl
  all_goals cases h; simp only [transfer,val,agr]

def put (t : File) (d : VReg) (w : Wire) : File :=
  fun r => if d.toNat = r.toNat then w else t r

def build (size : Nat) (t : File) : List SinterSlot → Option File
  | [] => some t
  | s :: ss => do
    let (d,w) ← decode t s
    if d.toNat < size then build size (put t d w) ss else none

theorem build_ok {init : Regs} {t u : File} {ss : List SinterSlot}
    (agr : Agrees init rs t) (h : build rs.size t ss = some u) :
    ∃ rs', runSlots rs ss = some rs' ∧ Agrees init rs' u := by
  induction ss generalizing t rs with
  | nil =>
    cases h
    exact ⟨rs,rfl,agr⟩
  | cons s ss ih =>
    rw [build] at h
    cases hd : decode t s with
    | none => rw [hd] at h; contradiction
    | some pair =>
      rcases pair with ⟨d,w⟩
      rw [hd] at h
      change (if d.toNat < rs.size then build rs.size (put t d w) ss else none) = some u at h
      split at h <;> try contradiction
      rename_i small
      have a : Agrees init (wr rs d (w.val init)) (put t d w) := by
        intro r
        rw [rd_wr,put,agr]
        simp only [small, and_true]
        split <;> rfl
      rw [runSlots_cons,decode_ok agr hd,Option.bind_some]
      exact ih a (by rw [size_wr]; exact h)

end Wire

def Port.reg : Port → VReg
  | .ret r | .cond r _ _ => r

def validate (size : Nat) (ss : List SinterSlot) (out : Port) (expected : Wire) : Bool :=
  match Wire.build size Wire.reg ss with
  | some file => file out.reg == expected
  | none => false

theorem validate_sound {ss : List SinterSlot} {out : Port} {expected : Wire}
    (h : validate rs.size ss out expected = true) :
    ∃ rs', runSlots rs ss = some rs' ∧ rd rs' out.reg = expected.val rs := by
  unfold validate at h
  split at h <;> try contradiction
  rename_i t ht
  obtain ⟨r,hr,agr⟩ := Wire.build_ok (init := rs) (rs := rs) (fun _ => rfl) ht
  rw [beq_iff_eq] at h
  exact ⟨r,hr,by rw [agr,h]⟩

#trjitt_verify_axioms Wire.guarded_ne
#trjitt_verify_axioms Wire.total_ok
#trjitt_verify_axioms Wire.decode_ok
#trjitt_verify_axioms Wire.build_ok
#trjitt_verify_axioms validate_sound


namespace Wire

def tag (a : Wire) := alu .or64 (alu .shl64 a (.lit 1)) (.lit 1)
def exactOperand (width : Nat) (a : Wire) :=
  if width ≤ 63 then a else alu .and64 a (.lit 0x7FFFFFFFFFFFFFFF)

def prim (op : AnfPrimOp) (a b : Wire) : Wire :=
  match op with
  | .add => .alu .add64 a b
  | .sub64 => .alu .sub64 a b
  | .sub => .mux (.cmp .ult false a b) (.lit 0) (.alu .sub64 a b)
  | .mul => .alu .mul64 a b
  | .div => .mux (.cmp .eq false b (.lit 0)) (.lit 0) (.alu .udiv64 a (guard b))
  | .mod => .mux (.cmp .eq false b (.lit 0)) a (.alu .urem64 a (guard b))
  | .bitAnd => .alu .and64 a b
  | .bitOr => .alu .or64 a b
  | .bitXor => .alu .xor64 a b
  | .shl => .alu .shl64 a b
  | .lshr => .alu .lshr64 a b
  | .eq => .cmp .eq false a b
  | .lt => .cmp .ult false a b
  | .le => .cmp .ule false a b
  | .mask8 => .alu .and64 a (.lit 255)
  | .mask16 => .alu .and64 a (.lit 65535)
  | .mask32 => .alu .zext32 a a
  | .fp op => .float op a b

theorem prim_val (op : AnfPrimOp) (a b : Wire) :
    (prim op a b).val rs = evalAnfPrim op (a.val rs) (b.val rs) := by
  cases op <;> try rfl
  case div | mod =>
    by_cases h : b.val rs = 0 <;> simp [prim,val,guard,evalCmp,evalAlu,evalAnfPrim,h]
  case sub =>
    by_cases h : a.val rs < b.val rs <;> simp [prim,val,evalCmp,evalAlu,evalAnfPrim,h]
  case lt | le => simp [prim,val,evalCmp,evalAnfPrim]

end Wire

/-- A source binding has a symbolic raw expression. Its free variables are
the entry registers, never intermediate machine states. -/
structure Symbol (init : Regs) where
  cell : Cell
  term : Wire
  valid : term.val init = cell.raw

namespace Symbol

def input (r : VReg) (x : UInt64) (tagged : rd rs r = tagScalar x) : Symbol rs :=
  ⟨.input x,.alu .lshr64 (.reg r) (.lit 1), by
    simp only [Wire.val,evalAlu,Option.getD_some]
    change untagScalar (rd rs r) = payload x
    rw [tagged,untag_tag_mask]; rfl⟩

def literal (rs : Regs) (n : UInt64) : Symbol rs :=
  ⟨.input n,.lit (payload n),rfl⟩

def exactTerm (x : Symbol rs) : Wire := x.term.exactOperand x.cell.width

theorem exact_val (x : Symbol rs) : x.exactTerm.val rs = x.cell.exactWord := by
  unfold exactTerm Wire.exactOperand Cell.exactWord
  split
  · exact x.valid
  · change payload (x.term.val rs) = _
    rw [x.valid]

def combine (op : AnfPrimOp) (a b : Symbol rs) (safe : Cell.Safe op a.cell b.cell) : Symbol rs :=
  ⟨Cell.prim op a.cell b.cell safe,
   if Cell.strict op then .prim op a.exactTerm b.exactTerm else .prim op a.term b.term, by
    change _ = Cell.compute op a.cell b.cell
    unfold Cell.compute
    split
    · rw [Wire.prim_val,exact_val,exact_val]
    · rw [Wire.prim_val,a.valid,b.valid]⟩

end Symbol

abbrev Symbols (rs : Regs) := List (AnfVar × Symbol rs)
def forget (g : Symbols rs) : Bindings := g.map (fun (x,v) => (x,v.cell))

def symbolAt (g : Symbols rs) : AnfAtom → Option (Symbol rs)
  | .scalar n => some (.literal rs n)
  | .var x => (g.find? (fun a => a.1 == x)).map Prod.snd

theorem symbolAt_sound {g : Symbols rs} {a : AnfAtom} {x : Symbol rs}
    (h : symbolAt g a = some x) : readAtom (forget g) a = some x.cell := by
  cases a with
  | scalar n => cases h; rfl
  | var v =>
    induction g with
    | nil => contradiction
    | cons y g ih =>
      rcases y with ⟨w,b⟩
      by_cases he : w = v
      · subst w
        simp [symbolAt] at h
        subst x
        simp [readAtom,forget]
      · have t : symbolAt g (.var v) = some x := by simpa [symbolAt,he] using h
        simpa [readAtom,forget,he] using ih t

/-- Purely source-side derivation of the expression to compare. It has no
target stream parameter. Only strict uses need a source range proof. -/
inductive Source {rs : Regs} : Symbols rs → AnfExp → Port → Wire → Prop where
  | ret {g a x r} (v : symbolAt g a = some x) :
      Source g (.ret a) (.ret r) x.term.tag
  | cond {g a x r y n} (v : symbolAt g a = some x) (h : x.cell.src.toNat < 2^63) :
      Source g (.ifScalar a y n) (.cond r y n) x.exactTerm
  | atom {g a x dst e port w} (v : symbolAt g a = some x)
      (tail : Source ((dst,x)::g) e port w) :
      Source g (.letVal dst (.atom a) e) port w
  | prim {g a b x y dst op e port w} (l : symbolAt g a = some x) (r : symbolAt g b = some y)
      (safe : Cell.Safe op x.cell y.cell)
      (tail : Source ((dst,Symbol.combine op x y safe)::g) e port w) :
      Source g (.letVal dst (.prim op a b) e) port w
  | dup {g v e port w} (tail : Source g e port w) : Source g (.dup v e) port w
  | drop {g v e port w} (tail : Source g e port w) : Source g (.drop v e) port w

theorem Source.sound {g : Symbols rs} {e : AnfExp} {port : Port} {w : Wire}
    (s : Source g e port w) (out : rd rs' port.reg = w.val rs) :
    Region (Boundary port) (forget g) e rs' [] := by
  induction s with
  | @ret g a x r v =>
    refine .done (.ret (symbolAt_sound v) ?_)
    simp only [Wire.tag, Wire.val,evalAlu,Option.getD_some] at out
    change rd rs' r = tagScalar (x.term.val rs) at out
    rw [out,x.valid]
  | cond v h =>
    rw [Symbol.exact_val] at out
    exact .done (.cond (symbolAt_sound v) out h)
  | atom v _ ih => exact .atom (symbolAt_sound v) (ih out)
  | prim l r safe _ ih => exact .prim (symbolAt_sound l) (symbolAt_sound r) safe (ih out)
  | dup _ ih => exact .dup (ih out)
  | drop _ ih => exact .drop (ih out)

theorem Region.prepend {K : Post} {g : Bindings} {e : AnfExp} {ss : List SinterSlot}
    (h : runSlots rs ss = some rs') (last : Region K g e rs' []) : Region K g e rs ss := by
  induction ss generalizing rs with
  | nil => cases h; exact last
  | cons s ss ih =>
    rw [runSlots_cons] at h
    cases hx : transfer rs s <;> rw [hx] at h
    · contradiction
    · exact .emit hx (ih h)

#trjitt_verify_axioms Wire.prim_val
#trjitt_verify_axioms Symbol.exact_val
#trjitt_verify_axioms symbolAt_sound
#trjitt_verify_axioms Source.sound
#trjitt_verify_axioms Region.prepend


theorem Source.checked {g : Symbols rs} {e : AnfExp} {port : Port} {w : Wire}
    (source : Source g e port w) {ss : List SinterSlot} (check : validate rs.size ss port w = true) :
    ∃ r, runSlots rs ss = some r ∧ rd r port.reg = w.val rs ∧
      Region (Boundary port) (forget g) e rs ss := by
  obtain ⟨r,run,out⟩ := validate_sound check
  exact ⟨r,run,out,Region.prepend run (source.sound out)⟩

#trjitt_verify_axioms Source.checked

/-- Universal simulation for validated fusion. The source derivation
specifies the raw expression and justifies its strict uses. The executable
test on actual output slots sees only the register count and the expression.
In particular it never has access to the inputs or the ANF result. -/
theorem scalar_region_eval_simulates {g : Symbols rs} {e : AnfExp} {port : Port} {w : Wire}
    {s : LowerSt} {k fuel : Nat} {ds : List AnfFunDecl} {js : List PureJp} {res : UInt64}
    (source : Source g e port w) (ends : ((lowerRegion k e).run s).1 = some port)
    (check : validate rs.size (stream s k e) port w = true)
    (ev : evalPureExp fuel ds (project (forget g)) js e = some (.scalar res)) :
    ∃ g' e' rs' n, runSlots rs (stream s k e) = some rs' ∧ n < fuel ∧
      evalPureExp (n+1) ds (project g') js e' = some (.scalar res) ∧
      ((lowerRegion k e).run s).1 = some port ∧ Observes ds js res g' e' rs' n port := by
  obtain ⟨_,_,_,cert⟩ := source.checked check
  exact region_of_certificate port ends cert ev

#trjitt_verify_axioms scalar_region_eval_simulates

namespace Examples

def two : LowerSt := { regTypes := #[.i64,.i64], varMap := [(0,0),(1,1)] }
def untag (r : VReg) : Wire := .alu .lshr64 (.reg r) (.lit 1)
def sum : Wire := .alu .add64 (untag 0) (untag 1)
def product : Wire := .alu .mul64 sum (untag 0)

def arithmetic : AnfExp :=
  .letVal 2 (.atom (.var 0))
    (.letVal 3 (.prim .add (.var 2) (.var 1))
      (.dup 3 (.letVal 4 (.prim .mul (.var 3) (.var 2)) (.drop 3 (.ret (.var 4))))))

def retReg : Option Port → Option VReg
  | some (.ret r) => some r
  | _ => none

theorem retReg_eq {p : Option Port} {r : VReg} (h : retReg p = some r) : p = some (.ret r) := by
  cases p with
  | none => contradiction
  | some port =>
    cases port <;> try contradiction
    cases h
    rfl

set_option maxRecDepth 8192 in
theorem arithmetic_ends : retReg ((lowerRegion 2 arithmetic).run two).1 = some 7 := by
  decide +kernel

#trjitt_verify_axioms retReg_eq
#trjitt_verify_axioms arithmetic_ends

set_option maxRecDepth 8192 in
theorem arithmetic_check :
    validate 8 (stream two 2 arithmetic) (.ret 7) product.tag = true := by decide +kernel

/-- An arbitrary carry from either the sum or the product is allowed. -/
theorem arithmetic_all (x y : UInt64) :
    ∃ r, runSlots #[tagScalar x,tagScalar y,0,0,0,0,0,0] (stream two 2 arithmetic) = some r ∧
      rd r 7 = tagScalar (payload ((x+y)*x)) := by
  let rs : Regs := #[tagScalar x,tagScalar y,0,0,0,0,0,0]
  let a : Symbol rs := .input 0 x rfl
  let b : Symbol rs := .input 1 y rfl
  let g : Symbols rs := [(0,a),(1,b)]
  have sa : Cell.Safe .add a.cell b.cell := by intro h; contradiction
  let z := Symbol.combine .add a b sa
  have sm : Cell.Safe .mul z.cell a.cell := by intro h; contradiction
  let w := Symbol.combine .mul z a sm
  have src : Source g arithmetic (.ret 7) product.tag :=
    .atom (x := a) rfl (.prim (x := a) (y := b) rfl rfl sa
      (.dup (.prim (x := z) (y := a) rfl rfl sm (.drop (.ret (x := w) rfl)))))
  have ends := retReg_eq arithmetic_ends
  have ev : evalPureExp 8 [] (project (forget g)) [] arithmetic = some (.scalar ((x+y)*x)) := rfl
  obtain ⟨_,_,r,_,hr,_,_,_,out⟩ := scalar_region_eval_simulates src ends arithmetic_check ev
  exact ⟨r,hr,out⟩

def one : LowerSt := { regTypes := #[.i64], varMap := [(0,0)] }
def yes : AnfExp := .ret (.scalar 42)
def no : AnfExp := .ret (.scalar 0)
def branch : AnfExp :=
  .letVal 1 (.prim .add (.var 0) (.scalar 1))
    (.letVal 2 (.prim .eq (.var 1) (.scalar 0)) (.ifScalar (.var 2) yes no))

def increment : Wire := .alu .add64 (untag 0) (.lit 1)
def test : Wire := .cmp .eq false (increment.exactOperand 64) (.lit 0)

set_option maxRecDepth 8192 in
theorem branch_check : validate 7 (stream one 1 branch) (.cond 6 yes no) test = true := by
  decide +kernel

/-- #tooth. Redirect equality to the unmasked sum in the actual emitted stream. -/
def removeMask (s : SinterSlot) : SinterSlot :=
  match s with
  | .cmp .eq false d _ b => .cmp .eq false d 2 b
  | other => other

set_option maxRecDepth 8192 in
theorem tooth_mutated_stream :
    validate 7 ((stream one 1 branch).map removeMask) (.cond 6 yes no) test = false := by
  decide +kernel

theorem branch_all (x : UInt64) (hx : x.toNat < 2^63-1) :
    ∃ r, runSlots #[tagScalar x,0,0,0,0,0,0] (stream one 1 branch) = some r ∧
      rd r 6 = evalAnfPrim .eq (x+1) 0 ∧
      evalPureExp 8 [] [(0,.scalar x)] [] branch =
        evalPureExp 5 [] [(2,.scalar (rd r 6)),(1,.scalar (x+1)),(0,.scalar x)] []
          (if rd r 6 != 0 then yes else no) := by
  let rs : Regs := #[tagScalar x,0,0,0,0,0,0]
  let a : Symbol rs := .input 0 x rfl
  let b := Symbol.literal rs 1
  let g : Symbols rs := [(0,a)]
  have sa : Cell.Safe .add a.cell b.cell := by intro h; contradiction
  let z := Symbol.combine .add a b sa
  let c := Symbol.literal rs 0
  have se : Cell.Safe .eq z.cell c.cell := by
    intro _
    change (x+1).toNat < 2^63 ∧ (0 : UInt64).toNat < 2^63
    refine ⟨?_,by decide⟩
    rw [UInt64.toNat_add,show (1 : UInt64).toNat = 1 from rfl]; omega
  let w := Symbol.combine .eq z c se
  have small : w.cell.src.toNat < 2^63 := by
    change (if x+1 == 0 then (1 : UInt64) else 0).toNat < 2^63
    split <;> decide
  have src : Source g branch (.cond 6 yes no) test :=
    .prim (x := a) (y := b) rfl rfl sa
      (.prim (x := z) (y := c) rfl rfl se (.cond (x := w) rfl small))
  obtain ⟨r,run,out,_⟩ := src.checked branch_check
  have he : rd r 6 = evalAnfPrim .eq (x+1) 0 := by
    change rd r 6 = w.exactTerm.val rs at out
    rw [out,Symbol.exact_val,Cell.exactWord_eq,payload_id small]
    rfl
  exact ⟨r,run,he,by rw [he]; rfl⟩

#trjitt_verify_axioms arithmetic_check
#trjitt_verify_axioms arithmetic_all
#trjitt_verify_axioms branch_check
#trjitt_verify_axioms tooth_mutated_stream
#trjitt_verify_axioms branch_all

end Examples



/-! ## The ABI semantics without any source range restriction

The baseline operation decodes *both tagged operands* and tags the result.
This semantics is useful even for programs such as `Scalar.overflow` for
which full-word ANF preservation is false. Both interpreters below recurse
on the original syntax. One works on tagged words, the other constructs
the symbolic raw expression checked against the fused stream.
-/

def Cell.canonical (x : Cell) : Cell :=
  ⟨payload x.src, x.raw, x.width, x.cap, x.fits, by rw [x.low,payload_id (payload_lt _)]⟩

theorem Cell.compute_payload (op : AnfPrimOp) (a b : Cell) :
    payload (Cell.compute op a b) =
      payload (evalAnfPrim op (payload a.src) (payload b.src)) :=
  Cell.compute_low op a.canonical b.canonical (fun _ => ⟨payload_lt _,payload_lt _⟩)

def Symbol.canonical (a : Symbol rs) : Symbol rs := ⟨a.cell.canonical,a.term,a.valid⟩

def Symbol.abi (op : AnfPrimOp) (a b : Symbol rs) :=
  Symbol.combine op a.canonical b.canonical (fun _ => ⟨payload_lt _,payload_lt _⟩)

namespace Abi

structure Algebra (V W : Type) where
  literal : UInt64 → V
  binary : AnfPrimOp → V → V → V
  ret : V → W
  cond : V → W

variable {V W : Type}

def atom (ops : Algebra V W) (env : AnfVar → V) : AnfAtom → V
  | .scalar n => ops.literal n
  | .var x => env x

def bind (g : AnfVar → V) (x : AnfVar) (v : V) : AnfVar → V :=
  fun i => if i = x then v else g i

/-- Stop at the branch. Leaves outside the scalar grammar are rejected. -/
def fold (ops : Algebra V W) (env : AnfVar → V) : AnfExp → Option W
  | .ret a => some (ops.ret (atom ops env a))
  | .ifScalar a _ _ => some (ops.cond (atom ops env a))
  | .letVal x (.atom a) e => fold ops (bind env x (atom ops env a)) e
  | .letVal x (.prim op a b) e =>
    fold ops (bind env x (ops.binary op (atom ops env a) (atom ops env b))) e
  | .dup _ e | .drop _ e => fold ops env e
  | _ => none

def tagged : Algebra UInt64 UInt64 :=
  ⟨tagScalar, fun op a b => tagScalar (evalAnfPrim op (untagScalar a) (untagScalar b)),
    id, untagScalar⟩

def raw (rs : Regs) : Algebra (Symbol rs) Wire :=
  ⟨Symbol.literal rs, Symbol.abi, fun a => a.term.tag, Symbol.exactTerm⟩

def encode (a : Symbol rs) := tagScalar a.cell.src

theorem atom_eq (g : AnfVar → Symbol rs) (a : AnfAtom) :
    atom tagged (encode ∘ g) a = encode (atom (raw rs) g a) := by
  cases a <;> rfl

theorem bind_eq (g : AnfVar → Symbol rs) (i : AnfVar) (a : Symbol rs) :
    bind (encode ∘ g) i (encode a) = encode ∘ bind g i a := by
  funext j
  simp only [bind,Function.comp_apply]
  split <;> rfl

theorem binary_eq (o : AnfPrimOp) (a b : Symbol rs) :
    tagged.binary o (encode a) (encode b) = encode ((raw rs).binary o a b) := by
  change tagScalar (evalAnfPrim o (untagScalar (tagScalar a.cell.src))
    (untagScalar (tagScalar b.cell.src))) = _
  rw [untag_tag_mask,untag_tag_mask]
  rfl

theorem ret_eq (a : Symbol rs) : tagged.ret (encode a) = ((raw rs).ret a).val rs := by
  change tagScalar a.cell.src = a.term.tag.val rs
  simp only [Wire.tag,Wire.val,evalAlu,Option.getD_some,a.valid]
  exact (a.cell.tagged.trans (tag_payload _)).symm

theorem cond_eq (a : Symbol rs) : tagged.cond (encode a) = ((raw rs).cond a).val rs := by
  change untagScalar (tagScalar a.cell.src) = a.exactTerm.val rs
  rw [untag_tag_mask,Symbol.exact_val,Cell.exactWord_eq]
  rfl

/-- Structural induction, including overflowing results subsequently used by
strict comparisons and shifts. No observation safety hypotheses are needed
when comparing with the tagged baseline. -/
theorem raw_eq_tagged (g : AnfVar → Symbol rs) (e : AnfExp) :
    fold tagged (encode ∘ g) e = (fold (raw rs) g e).map (Wire.val rs) := by
  cases e with
  | ret a => rw [fold,fold,atom_eq,ret_eq]; rfl
  | ifScalar => rw [fold,fold,atom_eq,cond_eq]; rfl
  | dup _ body | drop _ body => exact raw_eq_tagged g body
  | letVal x rhs body =>
    cases rhs with
    | atom a =>
      rw [fold,fold,atom_eq,bind_eq]
      exact raw_eq_tagged _ body
    | prim o a b =>
      rw [fold,fold,atom_eq,atom_eq,binary_eq,bind_eq]
      exact raw_eq_tagged _ body
    | _ => rfl
  | _ => rfl
termination_by structural e

theorem fused_eq_tagged {e : AnfExp} {s : LowerSt} {k : Nat} {w : Wire} {port : Port}
    (g : AnfVar → Symbol rs) (src : fold (raw rs) g e = some w)
    (ends : ((lowerRegion k e).run s).1 = some port)
    (ok : validate rs.size (stream s k e) port w = true) :
    ∃ r, runSlots rs (stream s k e) = some r ∧
      (((lowerRegion k e).run s).1.map (fun o => rd r o.reg)) = fold tagged (encode ∘ g) e := by
  obtain ⟨r,run,out⟩ := validate_sound ok
  exact ⟨r,run,by rw [ends,raw_eq_tagged,src,Option.map_some,Option.map_some,out]⟩

#trjitt_verify_axioms atom_eq
#trjitt_verify_axioms bind_eq
#trjitt_verify_axioms binary_eq
#trjitt_verify_axioms ret_eq
#trjitt_verify_axioms cond_eq
#trjitt_verify_axioms raw_eq_tagged
#trjitt_verify_axioms fused_eq_tagged

end Abi

#trjitt_verify_axioms Cell.compute_payload

def shiftOverflow : AnfModule :=
  let body : AnfExp := .letVal 1 (.prim .add (.var 0) (.scalar 1))
    (.letVal 2 (.prim .lshr (.var 1) (.scalar 1)) (.ret (.var 2)))
  ⟨[{ name := "shiftCarry", params := [(0,.owned)], body }],0⟩

set_option maxRecDepth 16384 in
/-- #tooth. Full ANF moves the carry into bit 62. Both lowerings drop it. -/
theorem tooth_shift_module :
    evalPureModule 8 shiftOverflow [.scalar 0x7FFFFFFFFFFFFFFF] =
      some (.scalar 0x4000000000000000) ∧
    returnedWord (evalModule 64 (Scalar.lower shiftOverflow)
      [tagScalar 0x7FFFFFFFFFFFFFFF] #[]) = some (tagScalar 0) ∧
    returnedWord (evalModule 64 (lowerAnfToSinterModule shiftOverflow)
      [tagScalar 0x7FFFFFFFFFFFFFFF] #[]) = some (tagScalar 0) := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

#trjitt_verify_axioms tooth_shift_module

end Sinter.Perceus.LowerSsaSim

