/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Opt.AeGraph

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

namespace Sinter.Opt.AeGraph
open Sinter.Ir Sinter.Isa.FloatSimd

/-- The type checker accepts a pair producer with an i64 destination.
    An ALU write preserves the old upper word, whereas a move copies both. -/
def upperWordExample : SinterModule :=
  { entryFunc := 0, funcs := #[SinterFunc.ofSlots "upper_word" 1 .i64
    #[.i64, .tok, .i64, .i64, .i64]
    #[{ startOp := 0, endOp := 4, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.fpSimd FpSimdOp.v128FromPair64.code 2 0 0 noReg 0,
      .aluImm .add64 3 2 0,
      .fpSimd FpSimdOp.v128Extract64.code 4 3 noReg noReg 1,
      .ret .i64 4 1] #[0]] }

/-- Mutated unsound candidate that rewrites `.aluImm .add64 3 2 0` to `.mov .i64 3 2`,
    corrupting `regsHi[3]` from `0` to `regsHi[2] = 7`. -/
def upperWordBuggyOpt : SinterModule :=
  { entryFunc := 0, funcs := #[SinterFunc.ofSlots "upper_word" 1 .i64
    #[.i64, .tok, .i64, .i64, .i64]
    #[{ startOp := 0, endOp := 4, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.fpSimd FpSimdOp.v128FromPair64.code 2 0 0 noReg 0,
      .mov .i64 3 2,
      .fpSimd FpSimdOp.v128Extract64.code 4 3 noReg noReg 1,
      .ret .i64 4 1] #[0]] }

def upperWordBuggyTrace : AeModTrace :=
  { funcs := #[{ steps := #[.id, .alg .add64ZeroR, .id, .id] }] }

/-- `#tooth`: `checkAeRewrite` rejects the upper-word-corrupting move rewrite,
    while `optimizeAeGraph` preserves exact semantics (`0` returned, not `7`). -/
theorem tooth_upper_word_mov_refused :
    checkAeRewrite upperWordExample upperWordBuggyOpt upperWordBuggyTrace = false ∧
    evalModule 4 upperWordExample [7] #[] = some (.returned 0 #[] []) ∧
    evalModule 4 upperWordBuggyOpt [7] #[] = some (.returned 7 #[] []) ∧
    evalModule 4 (optimizeAeGraph upperWordExample).1 [7] #[] = some (.returned 0 #[] []) :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem evalAlu_or64_zero_left (x : UInt64) : evalAlu .or64 0 x = some x := by
  unfold evalAlu; dsimp only
  congr 1
  apply UInt64.eq_of_toBitVec_eq
  simp

theorem evalAlu_shl64_zero (x : UInt64) : evalAlu .shl64 x 0 = some x := by
  simp [evalAlu]

theorem evalAlu_lshr64_zero (x : UInt64) : evalAlu .lshr64 x 0 = some x := by
  simp [evalAlu]

theorem maskCoalesce64 (x : UInt64) (m₁ m₂ : UInt32) :
    (x &&& m₁.toUInt64) &&& m₂.toUInt64 = x &&& (m₁ &&& m₂).toUInt64 := by
  rw [uint64_and_assoc, UInt32.toUInt64_and]

def signImm (i : UInt32) : UInt64 :=
  UInt64.ofBitVec ((Int32.ofBitVec i.toBitVec).toBitVec.signExtend 64)

theorem maskCoalesce64_signed (x : UInt64) (m₁ m₂ : UInt32) :
    (x &&& signImm m₁) &&& signImm m₂ = x &&& signImm (m₁ &&& m₂) := by
  rw [uint64_and_assoc]
  congr 1
  apply UInt64.eq_of_toBitVec_eq
  simp [signImm, BitVec.signExtend_and]

/-! ## Independent value check on the decoded instruction streams

After checking the original trace, replay the two programs with a shared
symbolic register file. Compare both halves of every write and the effects
in program order. Expressions refer to the current memory. A store starts
a new symbolic environment, so a previous read cannot justify a later hit.
A register holds only a successfully evaluated expression. This matters
for division, missing views and invalid SIMD operations. -/
namespace Strict

abbrev Words := Array UInt64
abbrev Memory := Array ArenaView

def rd (r : Words) (i : VReg) : UInt64 :=
  if h : i.toNat < r.size then r[i.toNat] else 0

def wr (r : Words) (i : VReg) (v : UInt64) : Words :=
  if i.toNat < r.size then r.set! i.toNat v else r

def pad (n : Nat) (r : Words) : Words :=
  if r.size < n then r ++ Array.replicate (n - r.size) 0 else r

@[simp] theorem wr_size (r : Words) (i : VReg) (v : UInt64) :
    (wr r i v).size = r.size := by unfold wr; split <;> simp

theorem rd_opt (r : Words) (i : VReg) : rd r i = r[i.toNat]?.getD 0 := by
  by_cases h : i.toNat < r.size
  · simp [rd,h]
  · rw [Array.getElem?_eq_none (by omega)]; simp [rd,h]

theorem rd_wr (r : Words) (d i : VReg) (v : UInt64) (hd : d.toNat < r.size) :
    rd (wr r d v) i = if d = i then v else rd r i := by
  simp only [rd_opt, wr, hd, ↓reduceIte, Array.set!_eq_setIfInBounds,
    Array.getElem?_setIfInBounds, UInt16.toNat_inj]
  split <;> rfl

theorem rd_pad (n : Nat) (r : Words) (i : VReg) : rd (pad n r) i = rd r i := by
  unfold pad
  split
  · simp only [rd_opt, Array.getElem?_append]
    by_cases h : i.toNat < r.size
    · simp [h]
    · rw [Array.getElem?_eq_none (xs := r) (i := i.toNat) (by omega)]
      simp [h, Array.getElem?_replicate]; split <;> rfl
  · rfl

theorem rd_high (n : Nat) (r : Words) (d i : VReg) (v : UInt64) (hd : d.toNat < n) :
    rd (wr (pad n r) d v) i = if d = i then v else rd r i := by
  rw [rd_wr, rd_pad]
  unfold pad; split
  · simp only [Array.size_append, Array.size_replicate]; omega
  · omega

structure Base where
  lo : Words
  hi : Words
  mem : Memory

abbrev Result := Except UInt32 UInt64

def val : Result → UInt64
  | .ok x => x
  | .error _ => 0

def alu (op : AluOp) (x y : UInt64) : Result :=
  match evalAlu op x y with
  | some v => .ok v
  | none => .error 1

def load (a : Memory) (w : MemWidth) (z : Bool) (v : UInt16) (i : UInt64)
    (off : UInt32) (hi : Bool) : Result :=
  if h : v.toNat < a.size then
    if w == .w128 then
      let p := a[v.toNat].readMasked128 i off
      .ok (if hi then p.2 else p.1)
    else .ok (if hi then 0 else a[v.toNat].readMasked w z i off)
  else .error 2

def simd (op : UInt8) (a b c d e f : UInt64) (imm : UInt32) (hi : Bool) : Result :=
  match evalFpSimdCode op a b c d e f imm with
  | some p => .ok (if hi then p.2 else p.1)
  | none => .error 3

inductive Expr where
  | num (x : UInt64)
  | input (r : VReg) (hi : Bool)
  | bin (op : AluOp) (x y : Expr)
  | cmp (cc : CmpCond) (is32 : Bool) (x y : Expr)
  | select (c x y : Expr)
  | len (v : UInt16)
  | read (w : MemWidth) (z : Bool) (v : UInt16) (idx : Expr) (off : UInt32) (hi : Bool)
  | fp (op : UInt8) (a b c d e f : Expr) (imm : UInt32) (hi : Bool)
  deriving DecidableEq

def eval (ρ : Base) : Expr → Result
  | .num x => .ok x
  | .input r hi => .ok (rd (if hi then ρ.hi else ρ.lo) r)
  | .bin op x y => alu op (val (eval ρ x)) (val (eval ρ y))
  | .cmp cc k x y => .ok (evalCmp cc k (val (eval ρ x)) (val (eval ρ y)))
  | .select c x y => if val (eval ρ c) != 0 then eval ρ x else eval ρ y
  | .len v => if h : v.toNat < ρ.mem.size then .ok ρ.mem[v.toNat].byteLen else .error 2
  | .read w z v i o h => load ρ.mem w z v (val (eval ρ i)) o h
  | .fp op a b c d e f i h => simd op (val (eval ρ a)) (val (eval ρ b))
      (val (eval ρ c)) (val (eval ρ d)) (val (eval ρ e)) (val (eval ρ f)) i h

def mask (x : Expr) (m : UInt64) : Expr :=
  match x with
  | .bin .and64 a (.num n) => .bin .and64 a (.num (n &&& m))
  | _ => .bin .and64 x (.num m)

theorem mask_sound (ρ : Base) (x : Expr) (m : UInt64) :
    eval ρ (mask x m) = alu .and64 (val (eval ρ x)) m := by
  unfold mask
  split
  · simp only [eval, val, alu, evalAlu, uint64_and_assoc]
  · rfl

def simplify (op : AluOp) (x y : Expr) : Expr :=
  match op with
  | .add64 => if y = .num 0 then x else if x = .num 0 then y else .bin op x y
  | .sub64 => if y = .num 0 then x else if x = y then .num 0 else .bin op x y
  | .and64 => if x = y then x else if y = .num 0 then .num 0 else
    match y with
    | .num m => mask x m
    | _ => .bin op x y
  | .or64 => if x = y then x else if y = .num 0 then x else if x = .num 0 then y else .bin op x y
  | .xor64 => if x = y then .num 0 else if y = .num 0 then x else .bin op x y
  | .mul64 => if y = .num 1 then x else if x = .num 1 then y else
    if y = .num 0 then .num 0 else .bin op x y
  | .shl64 | .lshr64 => if y = .num 0 then x else .bin op x y
  | _ => .bin op x y

theorem simplify_sound (ρ : Base) (op : AluOp) (x y : Expr) (a b : UInt64)
    (hx : eval ρ x = .ok a) (hy : eval ρ y = .ok b) :
    eval ρ (simplify op x y) = alu op a b := by
  have raw : eval ρ (.bin op x y) = alu op a b := by rw [eval,hx,hy]; rfl
  unfold simplify
  split <;> (repeat' split) <;> try exact raw
  all_goals
    subst_vars
    try simp only [eval, Except.ok.injEq] at hx hy
    subst_vars
    simp_all [mask_sound, eval, val, alu, evalAlu_add64_zero_right, evalAlu_add64_zero_left,
      evalAlu_sub64_zero, evalAlu_sub64_self, evalAlu_and64_self, evalAlu_and64_zero,
      evalAlu_or64_self, evalAlu_or64_zero, evalAlu_or64_zero_left,
      evalAlu_xor64_zero, evalAlu_xor64_self, evalAlu_mul64_zero_right,
      evalAlu_mul64_one_right, evalAlu_mul64_one_left, evalAlu_shl64_zero, evalAlu_lshr64_zero]

/-- Regenerating the tag replaces precisely bit zero. -/
theorem retag (x : UInt64) : ((x >>> 1) <<< 1 ||| 1) = (x ||| 1) := by
  apply UInt64.eq_of_toBitVec_eq
  change ((x.toBitVec >>> (1 : Nat)) <<< (1 : Nat) ||| 1#64) = (x.toBitVec ||| 1#64)
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  cases i with
  | zero => simp
  | succ i =>
    simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, Nat.add_comm 1 i, hi]

private def tagNorm (op : AluOp) (x y : Expr) : Expr :=
  match op, x, y with
  | .or64, .bin .shl64 (.bin .lshr64 a (.num 1)) (.num 1), .num 1 =>
    .bin .or64 a (.num 1)
  | _, _, _ => simplify op x y

private theorem tagNorm_sound (ρ : Base) (op : AluOp) (x y : Expr) (a b : UInt64)
    (hx : eval ρ x = .ok a) (hy : eval ρ y = .ok b) :
    eval ρ (tagNorm op x y) = alu op a b := by
  unfold tagNorm
  split
  · simp only [eval, val, alu, evalAlu, Except.ok.injEq] at hx hy
    subst a b
    simp only [eval, val, alu, evalAlu, show (1 : UInt64) &&& 63 = 1 from rfl, retag]
  · exact simplify_sound ρ op x y a b hx hy

-- Normalize the complete address before masking. Both additions are
-- UInt64 operations, so even a wrapping index gives the same masked byte.
private def address (x : Expr) (off : UInt32) : Expr :=
  match x with
  | .bin .add64 a (.num k) => .bin .add64 a (.num (k + off.toUInt64))
  | _ => .bin .add64 x (.num off.toUInt64)

private theorem address_sound (ρ : Base) (x : Expr) (off : UInt32) :
    val (eval ρ (address x off)) = val (eval ρ x) + off.toUInt64 := by
  unfold address
  split
  · simp only [eval, val, alu, evalAlu, UInt64.add_assoc]
  · rfl

private def normCore (op : AluOp) (x y : Expr) : Expr :=
  match x,y with
  | .num a, .num b =>
    match evalAlu op a b with
    | some v => .num v
    | none => .bin op x y
  | _, _ => tagNorm op x y

private theorem normCore_sound (ρ : Base) (op : AluOp) (x y : Expr) (a b : UInt64)
    (hx : eval ρ x = .ok a) (hy : eval ρ y = .ok b) :
    eval ρ (normCore op x y) = alu op a b := by
  unfold normCore
  split
  · simp only [eval, Except.ok.injEq] at hx hy
    subst_vars
    unfold alu
    split <;> simp_all [eval, alu, val]
  · exact tagNorm_sound ρ op x y a b hx hy

/-- Shift encodings observe exactly the low six bits of the count. -/
def norm (op : AluOp) (x y : Expr) : Expr :=
  match op,y with
  | .shl64,.num k | .lshr64,.num k | .ashr64,.num k => normCore op x (.num (k &&& 63))
  | _,_ => normCore op x y

theorem norm_sound (ρ : Base) (op : AluOp) (x y : Expr) (a b : UInt64)
    (hx : eval ρ x = .ok a) (hy : eval ρ y = .ok b) :
    eval ρ (norm op x y) = alu op a b := by
  unfold norm
  split
  all_goals first | exact normCore_sound _ _ _ _ _ _ hx hy | skip
  all_goals
    simp only [eval, Except.ok.injEq] at hy
    subst b
    rename_i k
    rw [normCore_sound ρ _ x (.num (k &&& 63)) a (k &&& 63) hx rfl]
    simp [alu, evalAlu, UInt64.and_assoc]

structure Table where
  lo : VReg → Expr
  hi : VReg → Expr

def empty (entry : Bool) : Table :=
  ⟨fun i => .input i false, fun i => if entry then .num 0 else .input i true⟩

def Table.put (t : Table) (d : VReg) (x y : Expr) : Table :=
  ⟨fun i => if d = i then x else t.lo i, fun i => if d = i then y else t.hi i⟩

def Holds (ρ : Base) (t : Table) (r u : Words) : Prop :=
  ∀ i, eval ρ (t.lo i) = .ok (rd r i) ∧ eval ρ (t.hi i) = .ok (rd u i)

theorem holds_put (ρ : Base) (t : Table) (r u : Words) (d : VReg) (x y : Expr)
    (a b : UInt64) (touch : Bool)
    (ht : Holds ρ t r u) (hd : d.toNat < r.size)
    (hx : eval ρ x = .ok a) (hy : eval ρ y = .ok b)
    (keep : touch = false → y = t.hi d) :
    Holds ρ (t.put d x y) (wr r d a) (if touch then wr (pad r.size u) d b else u) := by
  intro i
  cases touch <;> simp only [Table.put, rd_wr _ _ _ _ hd, rd_high _ _ _ _ _ hd,
    Bool.false_eq_true, ↓reduceIte]
  · split
    · subst i; exact ⟨hx, by rw [keep rfl]; exact (ht d).2⟩
    · exact ht i
  · split
    · exact ⟨hx,hy⟩
    · exact ht i

def byteArrayEq (a b : ByteArray) : Bool := decide (a.data.toList = b.data.toList)

theorem byteArrayEq_refl (a : ByteArray) : byteArrayEq a a = true := by
  simp [byteArrayEq]

theorem byteArrayEq_eq {a b : ByteArray} (h : byteArrayEq a b = true) : a = b :=
  ByteArray.ext (Array.ext' (of_decide_eq_true h))

/-- Exact procedure equality with O(1) pointer-identity fast path at runtime
    and zero `Array.beq` `WellFounded.fix` loops in the kernel. -/
def funcEq (f g : SinterFunc) : Bool :=
  withPtrEq f g (fun _ =>
    decide (f.opExt.toList = g.opExt.toList) && f.name == g.name && f.numRegs == g.numRegs && f.arity == g.arity &&
    f.retTy == g.retTy && f.numOps == g.numOps &&
    byteArrayEq f.opsSlab g.opsSlab && byteArrayEq f.argsSlab g.argsSlab &&
    decide (f.blocks.toList = g.blocks.toList) && decide (f.regTypes.toList = g.regTypes.toList)) (by
    rintro rfl
    simp [byteArrayEq_refl])

theorem funcEq_refl (f : SinterFunc) : funcEq f f = true := by
  unfold funcEq withPtrEq
  simp [byteArrayEq_refl]

theorem funcEq_eq {f g : SinterFunc} (h : funcEq f g = true) : f = g := by
  unfold funcEq withPtrEq at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hext, hn⟩, hr⟩, ha⟩, hrt⟩, ho⟩, hops⟩, hargs⟩, hb⟩, ht⟩ := h
  have eext := Array.ext' hext
  have eops := byteArrayEq_eq hops
  have eargs := byteArrayEq_eq hargs
  have eb := Array.ext' hb
  have et := Array.ext' ht
  cases f; cases g
  simp only at eext hn hr ha hrt ho eops eargs eb et
  subst eext hn hr ha hrt ho eops eargs eb et
  congr 1
  exact Subsingleton.elim _ _

def noHiWriteSlot : SinterSlot → Bool
  | .fpSimd .. | .sliceLoad .w128 .. => false
  | _ => true

def noHiWriteFn (f : SinterFunc) : Bool :=
  (List.range f.numOps.toNat).all fun i =>
    match f.slotReader i with | none => true | some s => noHiWriteSlot s

theorem noHiWriteFn_at {f : SinterFunc} {i : Nat} {s : SinterSlot}
    (h : noHiWriteFn f = true) (hs : f.getSlot? i = some s) : noHiWriteSlot s = true := by
  have lt : i < f.numOps.toNat := by
    unfold SinterFunc.getSlot? at hs; split at hs <;> simp_all
  have hi := List.all_eq_true.mp h i (List.mem_range.mpr lt)
  simpa [SinterFunc.slotReader_eq, hs] using hi

theorem size_pad {n : Nat} {u : Words} (hu : u.size ≤ n) : (pad n u).size = n := by
  unfold pad
  split
  · simp; omega
  · omega

theorem size_wr_pad {n : Nat} {u : Words} (hu : u.size ≤ n) (d : VReg) (v : UInt64) :
    (wr (pad n u) d v).size ≤ n := by
  rw [wr_size, size_pad hu]
  exact Nat.le_refl _

theorem rd_wr_pad {n : Nat} {u : Words} (hu : u.size ≤ n) (d : VReg) (v : UInt64) (i : VReg) :
    rd (wr (pad n u) d v) i = if d.toNat < n ∧ d = i then v else rd u i := by
  by_cases hd : d.toNat < n
  · rw [rd_high n u d i v hd]; simp [hd]
  · have hnot : ¬ d.toNat < (pad n u).size := by rw [size_pad hu]; exact hd
    simp [wr, hnot, hd, rd_pad]

def HiBound (n : Nat) (u u' : Words) : Prop := u.size ≤ n ∧ u'.size ≤ n

abbrev Edge := UInt16 × UInt16 × UInt8

inductive Action where
  | set (d : VReg) (lo hi : Expr)
  | wide (op : WideOp) (dLo dHi : VReg) (a b c : Expr)
  | store (w : MemWidth) (v : UInt16) (idx lo hi : Expr) (off : UInt32)
  | atomicLoad (d : VReg) (v : UInt16) (idx : Expr) (off : UInt32)
  | atomicStore (v : UInt16) (idx val : Expr) (off : UInt32)
  | atomicCas (d : VReg) (v : UInt16) (idx exp rep : Expr) (off : UInt32)
  | atomicRmw (op : AtomicRmwOp) (d : VReg) (v : UInt16) (idx val : Expr) (off : UInt32)
  | atomicFence
  | atomicOr (v : UInt16) (val : Expr)
  | call (d : VReg) (callee aOff : UInt16) (aCnt : UInt8)
  | tailCall (callee aOff : UInt16) (aCnt : UInt8)
  | observe (id : UInt32)
  | branch (c : Expr) (yes no : Edge)
  | table (index : Expr) (off count fallback : UInt16)
  | ret (lo hi : Expr)
  | trap (code : UInt32)
  deriving DecidableEq

def optArg (f : VReg → Expr) (r : VReg) : Expr := if r == noReg then .num 0 else f r

def describe (t : Table) : SinterSlot → Option Action
  | .const64 _ d v => some (.set d (.num v) (.num 0))
  | .mov _ d x => some (.set d (t.lo x) (t.hi x))
  | .alu op d x y => some (.set d (norm op (t.lo x) (t.lo y)) (t.hi d))
  | .aluImm op d x i => some (.set d (norm op (t.lo x) (.num (signImm i))) (t.hi d))
  | .wide op dLo dHi x y z => some (.wide op dLo dHi (t.lo x) (t.lo y) (optArg t.lo z))
  | .cmp cc k d x y => some (.set d (.cmp cc k (t.lo x) (t.lo y)) (t.hi d))
  | .select _ d c x y => some (.set d (.select (t.lo c) (t.lo x) (t.lo y))
                                       (.select (t.lo c) (t.hi x) (t.hi y)))
  | .viewLen d v _ => some (.set d (.len v) (t.hi d))
  | .sliceLoad w z d v i _ off =>
    some (.set d (.read w z v (address (t.lo i) off) 0 false)
      (if w == .w128 then .read w z v (address (t.lo i) off) 0 true else .num 0))
  | .fpSimd op d x y z i =>
    let e := Expr.fp op (t.lo x) (t.hi x) (optArg t.lo y) (optArg t.hi y)
      (optArg t.lo z) (optArg t.hi z) i
    some (.set d (e false) (e true))
  | .sliceStore w _ v i x _ off => some (.store w v (address (t.lo i) off) (t.lo x) (t.hi x) 0)
  | .atomicLoad64 d _ _ v i _ off => some (.atomicLoad d v (t.lo i) off)
  | .atomicStore64 _ _ v i x _ off => some (.atomicStore v (t.lo i) (t.lo x) off)
  | .atomicCas64 d _ _ v i x y _ off => some (.atomicCas d v (t.lo i) (t.lo x) (t.lo y) off)
  | .atomicRmw64 op d _ _ v i x _ off => some (.atomicRmw op d v (t.lo i) (t.lo x) off)
  | .atomicFence .. => some .atomicFence
  | .atomicOr64 _ v x _ => some (.atomicOr v (t.lo x))
  | .call _ d _ c o cnt _ => some (.call d c o cnt)
  | .tailCall c o cnt _ => some (.tailCall c o cnt)
  | .observePt id _ => some (.observe id)
  | .br b o c _ => some (.branch (.num 1) (b,o,c) (b,o,c))
  | .brTable i off n d _ => some (.table (t.lo i) off n d)
  | .brCond i b o c b' o' c' _ => some (.branch (t.lo i) (b,o,c) (b',o',c'))
  | .ret _ x _ => some (.ret (t.lo x) (t.hi x))
  | .trap c => some (.trap c)
  | _ => none

def touchHi : SinterSlot → Bool
  | .alu .. | .aluImm .. | .cmp .. | .viewLen .. => false
  | _ => true

theorem keep_hi {t : Table} {s : SinterSlot} {d : VReg} {x y : Expr}
    (h : describe t s = some (.set d x y)) (ht : touchHi s = false) :
    y = t.hi d := by
  cases s <;> simp only [touchHi, Bool.true_eq_false] at ht <;> try contradiction
  all_goals simp [describe] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl

def state (fid b : UInt16) (pc : UInt32) (r u : Words) (frs : List CallFrame) (a : Memory)
    (sn : List ObserveSnap) : ExecState :=
  { funcId := fid, blkId := b, pc, regs := r, regsHi := u,
    frames := frs, arenas := a, snaps := sn }

def bind (r : Words) (ds : List VReg) (vs : List UInt64) :=
  (ds.zip vs).foldl (fun rs (d,x) => wr rs d x) r

def bindHi (n : Nat) (u : Words) (ds : List VReg) (vs : List UInt64) :=
  (ds.zip vs).foldl (fun rs (d,x) => wr (pad n rs) d x) u

def jump (fid : UInt16) (f : SinterFunc) (r u : Words) (frs : List CallFrame) (a : Memory)
    (sn : List ObserveSnap) (edge : Edge) : Option StepOutcome :=
  let (b,o,c) := edge
  if h : b.toNat < f.blocks.size then
    let blk := f.blocks[b.toNat]
    match f.getArgs o c, f.getArgs blk.paramsOff blk.paramsCnt with
    | some xs, some ys => some (.next (state fid b blk.startOp
        (bind r ys (xs.map (rd r))) (bindHi r.size u ys (xs.map (rd u))) frs a sn))
    | _, _ => none
  else none

def perform (m : SinterModule) (fid : UInt16) (f : SinterFunc) (b : UInt16) (pc : UInt32)
    (r u : Words) (frs : List CallFrame) (ρ : Base) (sn : List ObserveSnap) (touch : Bool) :
    Action → Option StepOutcome
  | .set d x y =>
    match eval ρ x, eval ρ y with
    | .ok a, .ok h =>
      some (.next (state fid b (pc+1) (wr r d a)
        (if touch then wr (pad r.size u) d h else u) frs ρ.mem sn))
    | .error code, _ | _, .error code => some (.trapped code ρ.mem sn)
  | .wide op dLo dHi x y z =>
    let (lo, hi) := evalWide op (val (eval ρ x)) (val (eval ρ y)) (val (eval ρ z))
    some (.next (state fid b (pc+1) (wr (wr r dLo lo) dHi hi) u frs ρ.mem sn))
  | .store w v i x y off =>
    if hv : v.toNat < ρ.mem.size then
      let view := ρ.mem[v.toNat]
      let idx := val (eval ρ i)
      let lo := val (eval ρ x)
      let view' := if w == .w128 then view.writeMasked128 idx off lo (val (eval ρ y))
                   else view.writeMasked w idx off lo
      some (.next (state fid b (pc+1) r u frs (ρ.mem.set! v.toNat view') sn))
    else some (.trapped 2 ρ.mem sn)
  | .atomicLoad d v i off =>
    if hv : v.toNat < ρ.mem.size then
      let idx := ArenaView.atomicIndex (val (eval ρ i)) off
      let old := ρ.mem[v.toNat].readMasked .w64 true idx 0
      some (.next (state fid b (pc+1) (wr r d old) u frs ρ.mem sn))
    else some (.trapped 2 ρ.mem sn)
  | .atomicStore v i x off =>
    if hv : v.toNat < ρ.mem.size then
      let idx := ArenaView.atomicIndex (val (eval ρ i)) off
      let vw := ρ.mem[v.toNat].writeMasked .w64 idx 0 (val (eval ρ x))
      some (.next (state fid b (pc+1) r u frs (ρ.mem.set! v.toNat vw) sn))
    else some (.trapped 2 ρ.mem sn)
  | .atomicCas d v i x y off =>
    if hv : v.toNat < ρ.mem.size then
      let idx := ArenaView.atomicIndex (val (eval ρ i)) off
      let vw := ρ.mem[v.toNat]
      let old := vw.readMasked .w64 true idx 0
      let a' := if old == val (eval ρ x) then
          ρ.mem.set! v.toNat (vw.writeMasked .w64 idx 0 (val (eval ρ y)))
        else ρ.mem
      some (.next (state fid b (pc+1) (wr r d old) u frs a' sn))
    else some (.trapped 2 ρ.mem sn)
  | .atomicRmw op d v i x off =>
    if hv : v.toNat < ρ.mem.size then
      let idx := ArenaView.atomicIndex (val (eval ρ i)) off
      let vw := ρ.mem[v.toNat]
      let old := vw.readMasked .w64 true idx 0
      let vw' := vw.writeMasked .w64 idx 0 (op.apply old (val (eval ρ x)))
      some (.next (state fid b (pc+1) (wr r d old) u frs (ρ.mem.set! v.toNat vw') sn))
    else some (.trapped 2 ρ.mem sn)
  | .atomicFence =>
    some (.next (state fid b (pc+1) r u frs ρ.mem sn))
  | .atomicOr v x =>
    if hv : v.toNat < ρ.mem.size then
      let vw := ρ.mem[v.toNat].atomicOr64 (val (eval ρ x))
      some (.next (state fid b (pc+1) r u frs (ρ.mem.set! v.toNat vw) sn))
    else some (.trapped 2 ρ.mem sn)
  | .call d c o cnt =>
    if hc : c.toNat < m.funcs.size then
      let callee := m.funcs[c.toNat]
      if callee.blocks.size > 0 then
        let entry := callee.blocks[0]!
        match f.getArgs o cnt, callee.getArgs entry.paramsOff entry.paramsCnt with
        | some xs, some ys =>
          let calleeRegs := bind (Array.replicate callee.numRegs.toNat 0) ys (xs.map (rd r))
          let calleeRegsHi := bindHi callee.numRegs.toNat (Array.replicate callee.numRegs.toNat 0) ys (xs.map (rd u))
          let fr : CallFrame := ⟨fid, b, pc + 1, d, r, u⟩
          some (.next (state c 0 entry.startOp calleeRegs calleeRegsHi (fr :: frs) ρ.mem sn))
        | _, _ => none
      else none
    else none
  | .tailCall c o cnt =>
    if hc : c.toNat < m.funcs.size then
      let callee := m.funcs[c.toNat]
      if hcb : 0 < callee.blocks.size then
        let entry := callee.blocks[0]
        match f.getArgs o cnt, callee.getArgs entry.paramsOff entry.paramsCnt with
        | some xs, some ys =>
          let calleeRegs := bind (Array.replicate callee.numRegs.toNat 0) ys (xs.map (rd r))
          let calleeRegsHi := bindHi callee.numRegs.toNat (Array.replicate callee.numRegs.toNat 0) ys (xs.map (rd u))
          some (.next (state c 0 entry.startOp calleeRegs calleeRegsHi frs ρ.mem sn))
        | _, _ => none
      else none
    else none
  | .observe id =>
    some (.next (state fid b (pc+1) r u frs ρ.mem (sn ++ [⟨id,fid,b,pc,r⟩])))
  | .table i off count d =>
    match f.getTable off count with
    | none => none
    | some ts =>
      let tgt := tableTarget ts d (val (eval ρ i))
      if ht : tgt.toNat < f.blocks.size then
        let blk := f.blocks[tgt.toNat]
        if blk.paramsCnt == 0 then some (.next (state fid tgt blk.startOp r u frs ρ.mem sn))
        else none
      else none
  | .branch c yes no =>
    jump fid f r u frs ρ.mem sn (if val (eval ρ c) != 0 then yes else no)
  | .ret lo hi =>
    let rv := val (eval ρ lo)
    let rvHi := val (eval ρ hi)
    match frs with
    | [] => some (.returned rv ρ.mem sn)
    | fr :: rest =>
      some (.next (state fr.callerFunc fr.callerBlk fr.resumePc
        (wr fr.callerRegs fr.retDst rv)
        (wr (pad fr.callerRegs.size fr.callerRegsHi) fr.retDst rvHi) rest ρ.mem sn))
  | .trap c => some (.trapped c ρ.mem sn)

def FuncAt (m : SinterModule) (fid : UInt16) (f : SinterFunc) : Prop :=
  ∃ h : fid.toNat < m.funcs.size, m.funcs[fid.toNat] = f

theorem step_sound {m : SinterModule} {fid : UInt16} {f : SinterFunc} (hm : FuncAt m fid f)
    {b : UInt16} {pc : UInt32} {r u : Words} {frs : List CallFrame} {ρ : Base} {t : Table} {s : SinterSlot}
    {act : Action} (sn : List ObserveSnap) (ht : Holds ρ t r u)
    (hb : b.toNat < f.blocks.size) (hs : f.getSlot? pc.toNat = some s)
    (ha : describe t s = some act) :
    stepState m (state fid b pc r u frs ρ.mem sn) =
      perform m fid f b pc r u frs ρ sn (touchHi s) act := by
  have lo := fun i => (ht i).1
  have hi := fun i => (ht i).2
  have optLo (i : VReg) :
      val (eval ρ (optArg t.lo i)) = if i == noReg then 0 else rd r i := by
    unfold optArg; split <;> simp only [eval, lo, val]
  have optHi (i : VReg) :
      val (eval ρ (optArg t.hi i)) = if i == noReg then 0 else rd u i := by
    unfold optArg; split <;> simp only [eval, hi, val]
  obtain ⟨hf,hf'⟩ := hm
  subst f
  unfold stepState
  simp only [state, hf, hb, hs, ↓reduceDIte]
  cases s <;> simp only [describe, Option.some.injEq, reduceCtorEq] at ha <;> try contradiction
  all_goals subst act
  case alu op d x y =>
    rw [perform, norm_sound _ _ _ _ _ _ (lo x) (lo y), hi]
    change (match evalAlu op (rd r x) (rd r y) with
      | some v => some (StepOutcome.next (state fid b (pc+1) (wr r d v) u frs ρ.mem sn))
      | none => some (.trapped 1 ρ.mem sn)) = _
    unfold alu
    cases evalAlu op (rd r x) (rd r y) <;> rfl
  case aluImm op d x i =>
    rw [perform, norm_sound _ _ _ _ _ (signImm i) (lo x) rfl, hi]
    change (match evalAlu op (rd r x) (signImm i) with
      | some v => some (StepOutcome.next (state fid b (pc+1) (wr r d v) u frs ρ.mem sn))
      | none => some (.trapped 1 ρ.mem sn)) = _
    unfold alu
    cases evalAlu op (rd r x) (signImm i) <;> rfl
  case wide op dLo dHi x y z =>
    simp only [perform, eval, lo, optLo, val.eq_1]; rfl
  case fpSimd op d x y z i =>
    simp only [perform, eval, optLo, optHi, lo, hi, val.eq_1, simd]
    let ev := evalFpSimdCode op (rd r x) (rd u x)
      (if y == noReg then 0 else rd r y) (if y == noReg then 0 else rd u y)
      (if z == noReg then 0 else rd r z) (if z == noReg then 0 else rd u z) i
    change (match ev with
      | some (a,h) => some (StepOutcome.next (state fid b (pc+1) (wr r d a)
          (wr (pad r.size u) d h) frs ρ.mem sn))
      | none => some (.trapped 3 ρ.mem sn)) = _
    cases he : ev with
    | none => unfold ev at he; rw [he]
    | some p => obtain ⟨a,h⟩ := p; unfold ev at he; rw [he]; rfl
  case sliceLoad w z d v i tok off =>
    by_cases hv : v.toNat < ρ.mem.size
    · cases w <;> simp only [perform, eval, address_sound, lo, val.eq_1, load, hv, ↓reduceDIte, beq_self_eq_true,
        ↓reduceIte, ArenaView.readMasked, ArenaView.readMasked128, ArenaView.maskedOff,
        show (0 : UInt32).toUInt64 = 0 from rfl, UInt64.add_zero] <;> rfl
    · simp only [perform, eval, load, hv, ↓reduceDIte]
  case sliceStore w out v i x tok off =>
    by_cases hv : v.toNat < ρ.mem.size <;>
      simp only [perform, address_sound, lo, hi, val.eq_1, hv, ↓reduceDIte,
        ArenaView.writeMasked, ArenaView.writeMasked128, ArenaView.maskedOff,
        show (0 : UInt32).toUInt64 = 0 from rfl, UInt64.add_zero] <;> rfl
  case viewLen d v tok =>
    by_cases hv : v.toNat < ρ.mem.size <;>
      simp only [perform, eval, hi, hv, ↓reduceDIte] <;> rfl
  case select ty d c x y =>
    simp only [perform, eval, lo, hi, val]
    change some (StepOutcome.next (state fid b (pc+1)
      (wr r d (if rd r c != 0 then rd r x else rd r y))
      (wr (pad r.size u) d (if rd r c != 0 then rd u x else rd u y)) frs ρ.mem sn)) = _
    cases (rd r c != 0) <;> rfl
  case atomicLoad64 d _ _ v i _ off =>
    by_cases hv : v.toNat < ρ.mem.size <;> simp only [perform, eval, lo, val, hv, ↓reduceDIte] <;> rfl
  case atomicStore64 _ _ v i x _ off =>
    by_cases hv : v.toNat < ρ.mem.size <;> simp only [perform, eval, lo, val, hv, ↓reduceDIte] <;> rfl
  case atomicCas64 d _ _ v i x y _ off =>
    by_cases hv : v.toNat < ρ.mem.size <;> simp only [perform, eval, lo, val, hv, ↓reduceDIte] <;> rfl
  case atomicRmw64 op d _ _ v i x _ off =>
    by_cases hv : v.toNat < ρ.mem.size <;> simp only [perform, eval, lo, val, hv, ↓reduceDIte] <;> rfl
  case atomicOr64 _ v x _ =>
    by_cases hv : v.toNat < ρ.mem.size <;> simp only [perform, eval, lo, val, hv, ↓reduceDIte] <;> rfl
  case call _ d _ c o cnt _ =>
    simp only [perform]; rfl
  case tailCall c o cnt _ =>
    simp only [perform]; rfl
  case ret _ x _ =>
    simp only [perform, eval, lo, hi, val]; cases frs <;> simp only [wrReg_size] <;> rfl
  all_goals simp only [perform, eval, lo, hi, val] <;> rfl

/-! ## Block invariants and linear memory

Scalar mode checks that every upper-word result is zero, including across
back edges. Vector mode instead starts non-entry blocks with arbitrary
common upper words and permits genuine pair operations. Only the initial
entry can assume zero in that mode. -/

def High (scalar : Bool) (u u' : Words) : Prop :=
  ∀ i, rd u i = rd u' i ∧ (scalar = true → rd u i = 0)

def Clean (scalar : Bool) (t : Table) : Prop := scalar = true → ∀ i, t.hi i = .num 0

theorem high_of_holds {ρ : Base} {t : Table} {r u u' : Words} {scalar : Bool}
    (clean : Clean scalar t) (h : Holds ρ t r u) (h' : Holds ρ t r u') :
    High scalar u u' := by
  intro i
  refine ⟨Except.ok.inj ((h i).2.symm.trans (h' i).2), fun hs => ?_⟩
  have hi := (h i).2
  rw [clean hs i] at hi
  exact (Except.ok.inj hi).symm

/-- Facts name current registers. Recheck every equation after parallel
    edge binding, including on backedges, before replaying it in a fresh
    symbolic environment. Neither dominance nor SSA is a proof premise. -/
inductive Rhs where
  | lit (v : UInt64)
  | copy (x : VReg)
  | bin (op : AluOp) (x y : VReg)
  | imm (op : AluOp) (x : VReg) (y : UInt32)
  deriving Inhabited

abbrev BlockFacts := List (VReg × Rhs)

def Rhs.expr (lo : VReg → Expr) : Rhs → Expr
  | .lit v => .num v
  | .copy x => lo x
  | .bin op x y => norm op (lo x) (lo y)
  | .imm op x y => norm op (lo x) (.num (signImm y))

def Rhs.value (r : Words) : Rhs → Result
  | .lit v => .ok v
  | .copy x => .ok (rd r x)
  | .bin op x y => alu op (rd r x) (rd r y)
  | .imm op x y => alu op (rd r x) (signImm y)

theorem Rhs.sound {ρ : Base} {r : Words} {lo : VReg → Expr}
    (h : ∀ i, eval ρ (lo i) = .ok (rd r i)) (q : Rhs) :
    eval ρ (q.expr lo) = q.value r := by
  cases q with
  | lit => rfl
  | copy => exact h _
  | bin => exact norm_sound _ _ _ _ _ _ (h _) (h _)
  | imm => exact norm_sound _ _ _ _ _ _ (h _) rfl

def replay : BlockFacts → VReg → Expr
  | [], i => .input i false
  | (d, q) :: fs, i =>
    if d = i then q.expr (replay fs) else replay fs i

def startTable (entry : Bool) (fs : BlockFacts) : Table :=
  ⟨replay fs, fun i => if entry then .num 0 else .input i true⟩

def FactsHoldWords (fs : BlockFacts) (r : Words) : Prop :=
  ∀ p ∈ fs, p.2.value r = .ok (rd r p.1)

theorem factsHold_empty (r : Words) : FactsHoldWords [] r := by simp [FactsHoldWords]

theorem bind_size (r : Words) (ds : List VReg) (vs : List UInt64) :
    (bind r ds vs).size = r.size := by
  induction ds generalizing r vs with
  | nil => rfl
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons x xs => exact (ih (wr r d x) xs).trans (wr_size ..)

theorem high_copy {scalar : Bool} {u u' : Words} (h : High scalar u u')
    (n : Nat) (ds xs : List VReg) (valid : ∀ d ∈ ds, d.toNat < n) :
    High scalar (bindHi n u ds (xs.map (rd u))) (bindHi n u' ds (xs.map (rd u'))) := by
  suffices aux : ∀ (ds xs : List VReg) (v v' : Words), High scalar v v' →
      (∀ d ∈ ds, d.toNat < n) →
      High scalar (bindHi n v ds (xs.map (rd u))) (bindHi n v' ds (xs.map (rd u'))) from
    aux ds xs u u' h valid
  intro ys
  induction ys with
  | nil => exact fun _ _ _ hh _ => hh
  | cons d ys ih =>
    intro zs v v' hv hd
    cases zs with
    | nil => exact hv
    | cons z zs =>
      refine ih zs (wr (pad n v) d (rd u z)) (wr (pad n v') d (rd u' z)) ?_
        (fun i hi => hd i (List.mem_cons_of_mem d hi))
      intro i
      rw [rd_high _ _ _ _ _ (hd d (by simp)), rd_high _ _ _ _ _ (hd d (by simp))]
      split
      · exact h z
      · exact hv i

theorem restartFacts {scalar : Bool} {u u' : Words} {fs : BlockFacts} (r : Words) (a : Memory)
    (h : High scalar u u') (hf : FactsHoldWords fs r) :
    Holds ⟨r,u,a⟩ (startTable scalar fs) r u ∧ Holds ⟨r,u,a⟩ (startTable scalar fs) r u' := by
  have loOk (i : VReg) : eval ⟨r,u,a⟩ ((startTable scalar fs).lo i) = .ok (rd r i) := by
    change eval _ (replay fs i) = _
    clear h
    induction fs generalizing i with
    | nil => rfl
    | cons p fs ih =>
      rcases p with ⟨d,q⟩
      have tail := ih (fun p hp => hf p (List.mem_cons_of_mem _ hp))
      rw [replay]
      split
      · subst i
        exact (q.sound tail).trans (hf (d,q) (by simp))
      · exact tail i
  constructor <;> intro i <;> refine ⟨loOk i, ?_⟩ <;> cases scalar
  · rfl
  · exact congrArg Except.ok ((h i).2 rfl).symm
  · exact congrArg Except.ok (h i).1
  · exact congrArg Except.ok (((h i).2 rfl).symm.trans (h i).1)

def postEdge (lo : VReg → Expr) (ys xs : List VReg) : VReg → Expr :=
  (ys.zip xs).foldl (fun f (d, x) i => if d = i then lo x else f i) lo

theorem postEdge_holds {ρ : Base} {lo : VReg → Expr} {r : Words}
    (hlo : ∀ i, eval ρ (lo i) = .ok (rd r i))
    (ys xs : List VReg) (valid : ∀ d ∈ ys, d.toNat < r.size) :
    ∀ i, eval ρ (postEdge lo ys xs i) = .ok (rd (bind r ys (xs.map (rd r))) i) := by
  suffices aux : ∀ (ds zs : List VReg) (f : VReg → Expr) (cur : Words),
      cur.size = r.size →
      (∀ i, eval ρ (f i) = .ok (rd cur i)) →
      (∀ d ∈ ds, d.toNat < r.size) →
      ∀ i, eval ρ ((ds.zip zs).foldl (fun g (d, x) j => if d = j then lo x else g j) f i) =
           .ok (rd (bind cur ds (zs.map (rd r))) i) from
    aux ys xs lo r rfl hlo valid
  intro ds
  induction ds with
  | nil => exact fun _ _ _ _ hf _ i => hf i
  | cons d ds ih =>
    intro zs f cur hsz hf hd i
    cases zs with
    | nil => exact hf i
    | cons z zs =>
      have hd0 : d.toNat < cur.size := hsz ▸ hd d (by simp)
      refine ih zs (fun j => if d = j then lo z else f j) (wr cur d (rd r z))
        ((wr_size ..).trans hsz) (fun j => ?_) (fun x hx => hd x (List.mem_cons_of_mem d hx)) i
      rw [rd_wr _ _ _ _ hd0]
      split
      · exact hlo z
      · exact hf j

def validFact (lo : VReg → Expr) (p : VReg × Rhs) : Bool :=
  decide (lo p.1 = p.2.expr lo)

def factsCheck (lo : VReg → Expr) (fs : BlockFacts) : Bool :=
  fs.all (validFact lo)

theorem factsCheck_sound {ρ : Base} {lo : VReg → Expr} {r : Words} {fs : BlockFacts}
    (hlo : ∀ i, eval ρ (lo i) = .ok (rd r i))
    (hok : factsCheck lo fs = true) :
    FactsHoldWords fs r := by
  intro p hp
  have eq := of_decide_eq_true (List.all_eq_true.mp hok p hp)
  rw [← p.2.sound hlo, ← eq, hlo]

def filterFacts (lo : VReg → Expr) (fs : BlockFacts) : BlockFacts :=
  fs.filter (validFact lo)

theorem filterFacts_sound {ρ : Base} {lo : VReg → Expr} {r : Words} {fs : BlockFacts}
    (hlo : ∀ i, eval ρ (lo i) = .ok (rd r i)) :
    FactsHoldWords (filterFacts lo fs) r := by
  apply factsCheck_sound hlo
  exact List.all_eq_true.mpr fun _ h => (List.mem_filter.mp h).2

def recordFact (fs : BlockFacts) : SinterSlot → BlockFacts
  | .const64 _ d v => (d, .lit v) :: fs
  | .mov _ d x => (d, .copy x) :: fs
  | .alu op d x y => (d, .bin op x y) :: fs
  | .aluImm op d x y => (d, .imm op x y) :: fs
  | _ => fs

def trackFacts (fs : BlockFacts) (o : SinterSlot) (d : VReg) (x : Expr) : BlockFacts :=
  match x with
  | .num v => (d, .lit v) :: fs
  | _ =>
    match o with
    | .mov _ d' y => if d == d' && d != y then (d, .copy y) :: fs else fs
    | _ => fs

private theorem size_bindHi {n : Nat} {u : Words} (hu : u.size ≤ n)
    (ds : List VReg) (vs : List UInt64) : (bindHi n u ds vs).size ≤ n := by
  induction ds generalizing u vs with
  | nil => exact hu
  | cons d ds ih =>
    cases vs with
    | nil => exact hu
    | cons v vs => exact ih (size_wr_pad hu d v) vs

theorem high_wr_pad {scalar : Bool} {n : Nat} {u u' : Words}
    (hb : HiBound n u u') (hh : High scalar u u') (d : VReg) (v : UInt64)
    (hv : scalar = true → v = 0) :
    High scalar (wr (pad n u) d v) (wr (pad n u') d v) := by
  intro i
  rw [rd_wr_pad hb.1, rd_wr_pad hb.2]
  split
  · exact ⟨rfl, hv⟩
  · exact hh i

theorem high_bindHi_vals {scalar : Bool} {n : Nat} {u u' : Words}
    (hb : HiBound n u u') (hh : High scalar u u') (ds : List VReg) (vs : List UInt64)
    (hv : scalar = true → ∀ v ∈ vs, v = 0) :
    High scalar (bindHi n u ds vs) (bindHi n u' ds vs) := by
  induction ds generalizing u u' vs with
  | nil => exact hh
  | cons d ds ih =>
    cases vs with
    | nil => exact hh
    | cons v vs =>
      exact ih ⟨size_wr_pad hb.1 d v, size_wr_pad hb.2 d v⟩
        (high_wr_pad hb hh d v (fun hs => hv hs v List.mem_cons_self))
        vs (fun hs x hx => hv hs x (List.mem_cons_of_mem _ hx))

theorem high_replicate (scalar : Bool) (n : Nat) :
    High scalar (Array.replicate n 0) (Array.replicate n 0) :=
  fun i => ⟨rfl, fun _ => by simp [rd]⟩

def edgeOk (f g : SinterFunc) (scalar entryStart : Bool) (hints : Array BlockFacts) (t : Table) (e : Edge) : Bool :=
  let (b,o,c) := e
  if hf : b.toNat < f.blocks.size then
    if hg : b.toNat < g.blocks.size then
      if hh : b.toNat < hints.size then
        let p := f.blocks[b.toNat]
        let q := g.blocks[b.toNat]
        match f.getArgs o c, f.getArgs p.paramsOff p.paramsCnt with
        | some xs, some ys =>
          (scalar || !entryStart || b != 0) && p.startOp == q.startOp &&
            g.getArgs o c == some xs && g.getArgs q.paramsOff q.paramsCnt == some ys &&
            ys.all (·.toNat < f.numRegs.toNat) &&
            factsCheck (postEdge t.lo ys xs) hints[b.toNat]
        | _, _ => false
      else false
    else false
  else false

/-- In addition to comparing the full write, require a proof of zero
    for the upper word copied by any introduced scalar move. -/
def moveOk (t : Table) (s : SinterSlot) : SinterSlot → Bool
  | .mov .i64 d x => slotEq s (.mov .i64 d x) || decide (t.hi x = .num 0)
  | _ => true

def tableEdgeOk (f g : SinterFunc) (scalar entryStart : Bool) (hints : Array BlockFacts)
    (t : Table) (b : UInt16) : Bool :=
  if hf : b.toNat < f.blocks.size then
    if hg : b.toNat < g.blocks.size then
      if hh : b.toNat < hints.size then
        let p := f.blocks[b.toNat]
        let q := g.blocks[b.toNat]
        (scalar || !entryStart || b != 0) && p.startOp == q.startOp && p.paramsCnt == 0 &&
          q.paramsCnt == 0 && factsCheck t.lo hints[b.toNat]
      else false
    else false
  else false

def exprSize : Expr → Nat
  | .num _ | .input .. | .len _ => 1
  | .read _ _ _ i _ _ => 1 + exprSize i
  | .bin _ x y | .cmp _ _ x y => 1 + exprSize x + exprSize y
  | .select c x y => 1 + exprSize c + exprSize x + exprSize y
  | .fp _ a b c d e f _ _ =>
    1 + exprSize a + exprSize b + exprSize c + exprSize d + exprSize e + exprSize f

def litsOnly (fs : BlockFacts) : BlockFacts :=
  fs.filter fun p => match p.2 with | .lit _ | .copy _ => true | _ => false

def keepAcrossDef (d : VReg) (fs : BlockFacts) : BlockFacts :=
  fs.filter fun p => p.1 != d && match p.2 with | .lit _ => true | .copy x => x != d | _ => false

theorem factsHold_wr_keepAcrossDef {fs : BlockFacts} {r : Words}
    (hf : FactsHoldWords fs r) (d : VReg) (v : UInt64) :
    FactsHoldWords (keepAcrossDef d fs) (wr r d v) := by
  intro p hp
  have ⟨hmem, hcond⟩ := List.mem_filter.mp hp
  simp only [Bool.and_eq_true, bne_iff_ne] at hcond
  have h1 : rd (wr r d v) p.1 = rd r p.1 := by
    by_cases hd : d.toNat < r.size
    · rw [rd_wr _ _ _ _ hd, ite_eq_right (Ne.symm hcond.1)]
    · simp [wr, hd]
  have hval := hf p hmem
  cases hp2 : p.2 with
  | lit w => simpa [Rhs.value, hp2, h1] using hval
  | copy x =>
    simp only [hp2, bne_iff_ne] at hcond
    have hx : rd (wr r d v) x = rd r x := by
      by_cases hd : d.toNat < r.size
      · rw [rd_wr _ _ _ _ hd, ite_eq_right (Ne.symm hcond.2)]
      · simp [wr, hd]
    simpa [Rhs.value, hp2, h1, hx] using hval
  | bin _ _ _ => simp [hp2] at hcond
  | imm _ _ _ => simp [hp2] at hcond

theorem decodeAllSlots_getSlot? {fn : SinterFunc} {sls : List SinterSlot}
    (h : fn.decodeAllSlots = some sls) :
    sls.length = fn.numOps.toNat ∧
    ∀ (i : Nat) (s : SinterSlot), sls[i]? = some s → fn.getSlot? i = some s := by
  exact ⟨SinterFunc.length_of_decode h,
    fun i _ hi => (SinterFunc.getSlot?_eq_getElem? h i).trans hi⟩

theorem fnHasNoHiWrite_imp_noHiWriteFn {f : SinterFunc} (h : fnHasNoHiWrite f = true) :
    noHiWriteFn f = true := by
  unfold fnHasNoHiWrite at h
  cases hd : f.decodeAllSlots with
  | none => rw [hd] at h; contradiction
  | some sls =>
    rw [hd] at h
    obtain ⟨hlen, hget⟩ := decodeAllSlots_getSlot? hd
    rw [noHiWriteFn, SinterFunc.slotReader_eq, List.all_eq_true]
    intro i hi
    have hlt : i < sls.length := by rw [hlen]; exact List.mem_range.mp hi
    have hmem : sls[i] ∈ sls := List.getElem_mem hlt
    have hslot : f.getSlot? i = some sls[i] := hget i sls[i] (List.getElem?_eq_getElem hlt)
    rw [hslot]
    have hall := List.all_eq_true.mp h sls[i] hmem
    cases hsi : sls[i] with
    | sliceLoad w _ _ _ _ _ _ => cases w <;> simp [hsi, noHiWriteSlot] at hall ⊢
    | _ => simp [hsi, noHiWriteSlot] at hall ⊢

def checkBlock (f g : SinterFunc) (scalar entryStart : Bool) (hints : Array BlockFacts)
    (fs : BlockFacts) : Nat → UInt32 → Table → Bool
  | 0, _, _ => false
  | k+1, pc, t =>
    match f.slotReader pc.toNat, g.slotReader pc.toNat with
    | some s, some o =>
      match describe t s, describe t o with
      | some a, some a' =>
        moveOk t s o && decide (a = a') &&
          match a with
          | .set d x y =>
            d.toNat < f.numRegs.toNat && (!scalar || decide (y = .num 0)) &&
              let fs' := trackFacts fs o d x
              let t' := t.put d x y
              if exprSize x > 10 || exprSize y > 10 then
                let fs'' := filterFacts t'.lo (litsOnly fs')
                checkBlock f g scalar entryStart hints fs'' k (pc+1) (startTable scalar fs'')
              else
                checkBlock f g scalar entryStart hints fs' k (pc+1) t'
          | .wide .. =>
            checkBlock f g scalar entryStart hints [] k (pc+1) (startTable scalar [])
          | .atomicLoad d .. | .atomicCas d .. | .atomicRmw _ d .. =>
            let fs' := keepAcrossDef d (filterFacts t.lo (litsOnly fs))
            checkBlock f g scalar entryStart hints fs' k (pc+1) (startTable scalar fs')
          | .call .. =>
            (!entryStart || scalar) &&
              checkBlock f g scalar entryStart hints [] k (pc+1) (startTable scalar [])
          | .store .. | .atomicStore .. | .atomicFence | .atomicOr .. =>
            let fs' := filterFacts t.lo (litsOnly fs)
            checkBlock f g scalar entryStart hints fs' k (pc+1) (startTable scalar fs')
          | .observe .. => checkBlock f g scalar entryStart hints fs k (pc+1) t
          | .table _ off n d =>
            match f.getTable off n with
            | none => false
            | some ts => g.getTable off n == some ts &&
                (d :: ts).all (tableEdgeOk f g scalar entryStart hints t)
          | .branch _ yes no =>
            edgeOk f g scalar entryStart hints t yes && edgeOk f g scalar entryStart hints t no
          | .tailCall .. => !entryStart || scalar
          | .ret .. | .trap .. => true
      | _, _ => false
    | _, _ => false

/-- Linear $O(N)$ pre-decoded block checker mirroring `checkBlock` with zero
    quadratic `getSlot?` ByteArray indexing and fast skip on identical slots. -/
def checkBlockStream (f g : SinterFunc) (scalar entryStart : Bool) (hints : Array BlockFacts)
    (fs : BlockFacts) (pc : UInt32) (t : Table) : List SinterSlot → List SinterSlot → Bool
  | s :: ss, o :: os =>
    let matched? : Option Action :=
      if slotEq s o then describe t s
      else match describe t s, describe t o with
        | some a, some a' => if moveOk t s o && decide (a = a') then some a else none
        | _, _ => none
    match matched? with
    | none => false
    | some a =>
      match a with
      | .set d x y =>
        d.toNat < f.numRegs.toNat && (!scalar || decide (y = .num 0)) &&
          let fs' := trackFacts fs o d x
          let t' := t.put d x y
          if exprSize x > 10 || exprSize y > 10 then
            let fs'' := filterFacts t'.lo (litsOnly fs')
            checkBlockStream f g scalar entryStart hints fs'' (pc+1) (startTable scalar fs'') ss os
          else
            checkBlockStream f g scalar entryStart hints fs' (pc+1) t' ss os
      | .wide .. =>
        checkBlockStream f g scalar entryStart hints [] (pc+1) (startTable scalar []) ss os
      | .atomicLoad d .. | .atomicCas d .. | .atomicRmw _ d .. =>
        let fs' := keepAcrossDef d (filterFacts t.lo (litsOnly fs))
        checkBlockStream f g scalar entryStart hints fs' (pc+1) (startTable scalar fs') ss os
      | .call .. =>
        (!entryStart || scalar) &&
          checkBlockStream f g scalar entryStart hints [] (pc+1) (startTable scalar []) ss os
      | .store .. | .atomicStore .. | .atomicFence | .atomicOr .. =>
        let fs' := filterFacts t.lo (litsOnly fs)
        checkBlockStream f g scalar entryStart hints fs' (pc+1) (startTable scalar fs') ss os
      | .observe .. => checkBlockStream f g scalar entryStart hints fs (pc+1) t ss os
      | .table _ off n d =>
        match f.getTable off n with
        | none => false
        | some ts => g.getTable off n == some ts &&
            (d :: ts).all (tableEdgeOk f g scalar entryStart hints t)
      | .branch _ yes no =>
        edgeOk f g scalar entryStart hints t yes && edgeOk f g scalar entryStart hints t no
      | .tailCall .. => !entryStart || scalar
      | .ret .. | .trap .. => true
  | _, _ => false

private theorem moveOk_self (t : Table) (s : SinterSlot) : moveOk t s s = true := by
  cases s with
  | mov ty d x =>
    cases ty <;> simp [moveOk]
    exact Or.inl (slotEq_iff .. |>.mpr rfl)
  | _ => rfl

private def checkAct (f g : SinterFunc) (scalar entryStart : Bool) (hints : Array BlockFacts)
    (fs : BlockFacts) (o : SinterSlot) (t : Table) (cont : BlockFacts → Table → Bool) : Action → Bool
  | .set d x y =>
    d.toNat < f.numRegs.toNat && (!scalar || decide (y = .num 0)) &&
      let fs' := trackFacts fs o d x
      let t' := t.put d x y
      if exprSize x > 10 || exprSize y > 10 then
        let fs'' := filterFacts t'.lo (litsOnly fs')
        cont fs'' (startTable scalar fs'')
      else
        cont fs' t'
  | .wide .. =>
    cont [] (startTable scalar [])
  | .atomicLoad d .. | .atomicCas d .. | .atomicRmw _ d .. =>
    let fs' := keepAcrossDef d (filterFacts t.lo (litsOnly fs))
    cont fs' (startTable scalar fs')
  | .call .. =>
    (!entryStart || scalar) && cont [] (startTable scalar [])
  | .store .. | .atomicStore .. | .atomicFence | .atomicOr .. =>
    let fs' := filterFacts t.lo (litsOnly fs)
    cont fs' (startTable scalar fs')
  | .observe .. => cont fs t
  | .table _ off n d =>
    match f.getTable off n with
    | none => false
    | some ts => g.getTable off n == some ts &&
        (d :: ts).all (tableEdgeOk f g scalar entryStart hints t)
  | .branch _ yes no =>
    edgeOk f g scalar entryStart hints t yes && edgeOk f g scalar entryStart hints t no
  | .tailCall .. => !entryStart || scalar
  | .ret .. | .trap .. => true

private theorem checkAct_mono {f g : SinterFunc} {scalar entryStart : Bool}
    {hints : Array BlockFacts} {fs : BlockFacts} {s : SinterSlot} {t : Table}
    {c1 c2 : BlockFacts → Table → Bool}
    (himp : ∀ fs' t', c1 fs' t' = true → c2 fs' t' = true)
    (a : Action) (h : checkAct f g scalar entryStart hints fs s t c1 a = true) :
    checkAct f g scalar entryStart hints fs s t c2 a = true := by
  cases a with
  | set d x y =>
    unfold checkAct at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    refine ⟨h.1, ?_⟩
    have h2 := h.2
    split at h2
    · next hbig => simp only [hbig, ↓reduceIte]; exact himp _ _ h2
    · next hbig => simp only [hbig, ↓reduceIte]; exact himp _ _ h2
  | wide _ _ _ _ _ _ => exact himp _ _ h
  | atomicLoad _ _ _ _ => exact himp _ _ h
  | atomicCas _ _ _ _ _ _ => exact himp _ _ h
  | atomicRmw _ _ _ _ _ _ => exact himp _ _ h
  | store _ _ _ _ _ _ => exact himp _ _ h
  | atomicStore _ _ _ _ => exact himp _ _ h
  | atomicFence => exact himp _ _ h
  | atomicOr _ _ => exact himp _ _ h
  | observe _ => exact himp _ _ h
  | call _ _ _ _ =>
    unfold checkAct at h ⊢
    simp only [Bool.and_eq_true] at h ⊢
    exact ⟨h.1, himp _ _ h.2⟩
  | table _ _ _ _ => exact h
  | branch _ _ _ => exact h
  | tailCall _ _ _ => exact h
  | ret _ _ => exact h
  | trap _ => exact h

private theorem checkBlockStream_sound {f g : SinterFunc} {scalar entryStart : Bool}
    {hints : Array BlockFacts} {fs : BlockFacts} {pc : UInt32} {t : Table}
    {sBlk oBlk : List SinterSlot}
    (hlen : sBlk.length = oBlk.length)
    (hwrap : pc.toNat + sBlk.length < UInt32.size)
    (hf : ∀ j s, sBlk[j]? = some s → f.getSlot? (pc.toNat + j) = some s)
    (hg : ∀ j o, oBlk[j]? = some o → g.getSlot? (pc.toNat + j) = some o)
    (ok : checkBlockStream f g scalar entryStart hints fs pc t sBlk oBlk = true) :
    checkBlock f g scalar entryStart hints fs sBlk.length pc t = true := by
  induction sBlk generalizing oBlk fs pc t with
  | nil => cases oBlk <;> simp [checkBlockStream] at ok
  | cons s ss ih =>
    cases oBlk with
    | nil => simp at hlen
    | cons o os =>
      have hlen' : ss.length = os.length := Nat.succ.inj hlen
      have hfs : f.getSlot? pc.toNat = some s := by simpa using hf 0 s rfl
      have hgo : g.getSlot? pc.toNat = some o := by simpa using hg 0 o rfl
      have hu32 : UInt32.size = 2 ^ 32 := rfl
      have hpc1 : (pc + 1).toNat = pc.toNat + 1 := by
        simp only [List.length_cons] at hwrap
        rw [UInt32.toNat_add, show (1 : UInt32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
      have hf' : ∀ j x, ss[j]? = some x → f.getSlot? ((pc + 1).toNat + j) = some x := fun j x hj => by
        rw [hpc1, show pc.toNat + 1 + j = pc.toNat + (j + 1) by omega]
        exact hf (j + 1) x hj
      have hg' : ∀ j x, os[j]? = some x → g.getSlot? ((pc + 1).toNat + j) = some x := fun j x hj => by
        rw [hpc1, show pc.toNat + 1 + j = pc.toNat + (j + 1) by omega]
        exact hg (j + 1) x hj
      have hwrap' : (pc + 1).toNat + ss.length < UInt32.size := by
        simp only [List.length_cons] at hwrap; omega
      have hstep : ∀ (a : Action),
          checkAct f g scalar entryStart hints fs o t
            (fun fs' t' => checkBlockStream f g scalar entryStart hints fs' (pc+1) t' ss os) a = true →
          checkAct f g scalar entryStart hints fs o t
            (fun fs' t' => checkBlock f g scalar entryStart hints fs' ss.length (pc+1) t') a = true :=
        fun a h => checkAct_mono (fun _ _ hc => ih hlen' hwrap' hf' hg' hc) a h
      unfold checkBlockStream at ok
      simp only [List.length_cons, checkBlock, SinterFunc.slotReader_eq, hfs, hgo]
      by_cases heq : slotEq s o = true
      · have hso : s = o := (slotEq_iff s o).mp heq
        subst hso
        simp only [heq, ↓reduceIte] at ok
        cases hd : describe t s with
        | none => rw [hd] at ok; contradiction
        | some a =>
          rw [hd] at ok
          simp only [moveOk_self, decide_true, Bool.and_self, Bool.true_and]
          exact hstep a ok
      · simp only [heq, Bool.false_eq_true, ↓reduceIte] at ok
        cases hds : describe t s with
        | none => rw [hds] at ok; contradiction
        | some a =>
          cases hdo : describe t o with
          | none => rw [hds, hdo] at ok; contradiction
          | some a' =>
            rw [hds, hdo] at ok
            dsimp only at ok
            by_cases hpair : (moveOk t s o && decide (a = a')) = true
            · simp only [hpair, ↓reduceIte] at ok
              simp only [hpair, Bool.true_and]
              exact hstep a ok
            · simp only [hpair, Bool.false_eq_true, ↓reduceIte] at ok

private def takeDrop {α : Type} : Nat → List α → List α × List α
  | 0, xs => ([], xs)
  | _+1, [] => ([], [])
  | n+1, x :: xs =>
    let (a, b) := takeDrop n xs
    (x :: a, b)

private theorem takeDrop_eq {α : Type} (n : Nat) (xs : List α) :
    takeDrop n xs = (xs.take n, xs.drop n) := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    cases xs with
    | nil => rfl
    | cons x xs => simp [takeDrop, ih xs]

private def checkBlocksStreamAux (f g : SinterFunc) (scalar entryStart : Bool)
    (hints : Array BlockFacts) (fsAll gsAll : List SinterSlot) :
    Nat → List SinterBlock → Nat → List SinterSlot → List SinterSlot → Bool
  | _, [], _, _, _ => true
  | i, b :: bs, pos, fRem, gRem =>
    if hh : i < hints.size then
      let start := b.startOp.toNat
      let stop := b.endOp.toNat
      let len := stop - start
      let (fBlk, fRem') :=
        if start == pos then takeDrop len fRem
        else ((fsAll.drop start).take len, fRem)
      let (gBlk, gRem') :=
        if start == pos then takeDrop len gRem
        else ((gsAll.drop start).take len, gRem)
      let nextPos := if start == pos then stop else pos
      start ≤ stop && stop ≤ f.numOps.toNat && fBlk.length == len && gBlk.length == len &&
        checkBlockStream f g scalar entryStart hints hints[i] b.startOp
          (startTable (scalar || (entryStart && i == 0)) hints[i]) fBlk gBlk &&
        checkBlocksStreamAux f g scalar entryStart hints fsAll gsAll (i + 1) bs nextPos fRem' gRem'
    else false

def checkBlocksFast (f g : SinterFunc) (scalar entryStart : Bool) (hints : Array BlockFacts) : Bool :=
  hints.size == f.blocks.size &&
  (match hints[0]? with | some [] => true | _ => false) &&
  match f.decodeAllSlots, g.decodeAllSlots with
  | some fsAll, some gsAll =>
    checkBlocksStreamAux f g scalar entryStart hints fsAll gsAll 0 f.blocks.toList 0 fsAll gsAll
  | _, _ => false

private theorem checkBlocksStreamAux_sound {f g : SinterFunc} {scalar entryStart : Bool}
    {hints : Array BlockFacts} {fsAll gsAll : List SinterSlot}
    (hfAll : ∀ j s, fsAll[j]? = some s → f.getSlot? j = some s)
    (hgAll : ∀ j o, gsAll[j]? = some o → g.getSlot? j = some o)
    (i pos : Nat) (bs : List SinterBlock) (fRem gRem : List SinterSlot)
    (hfRem : fRem = fsAll.drop pos) (hgRem : gRem = gsAll.drop pos)
    (hbs : ∀ k (hk : k < bs.length), ∃ h : i + k < f.blocks.size, bs[k] = f.blocks[i + k])
    (ok : checkBlocksStreamAux f g scalar entryStart hints fsAll gsAll i bs pos fRem gRem = true) :
    ∀ k (hk : k < bs.length),
      let bi := i + k
      ∃ (hb : bi < f.blocks.size) (hh : bi < hints.size),
        checkBlock f g scalar entryStart hints hints[bi]
          (f.blocks[bi].endOp.toNat - f.blocks[bi].startOp.toNat) f.blocks[bi].startOp
          (startTable (scalar || (entryStart && bi == 0)) hints[bi]) = true := by
  induction bs generalizing i pos fRem gRem with
  | nil => intro k hk; cases hk
  | cons b bs ih =>
    unfold checkBlocksStreamAux at ok
    split at ok <;> try contradiction
    rename_i hhi
    let start := b.startOp.toNat
    let stop := b.endOp.toNat
    let len := stop - start
    let fPair := if start == pos then takeDrop len fRem else ((fsAll.drop start).take len, fRem)
    let gPair := if start == pos then takeDrop len gRem else ((gsAll.drop start).take len, gRem)
    let nextPos := if start == pos then stop else pos
    change (start ≤ stop && stop ≤ f.numOps.toNat && fPair.1.length == len && gPair.1.length == len &&
      checkBlockStream f g scalar entryStart hints hints[i] b.startOp
        (startTable (scalar || (entryStart && i == 0)) hints[i]) fPair.1 gPair.1 &&
      checkBlocksStreamAux f g scalar entryStart hints fsAll gsAll (i + 1) bs nextPos fPair.2 gPair.2) = true at ok
    have ok' := ok
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok'
    obtain ⟨⟨⟨⟨⟨hss, hstop⟩, hflen⟩, hglen⟩, hblk⟩, hrest⟩ := ok'
    have hfBlkEq : fPair.1 = (fsAll.drop start).take len := by
      dsimp only [fPair]
      split
      · next he => rw [takeDrop_eq, hfRem, beq_iff_eq.mp he]
      · rfl
    have hgBlkEq : gPair.1 = (gsAll.drop start).take len := by
      dsimp only [gPair]
      split
      · next he => rw [takeDrop_eq, hgRem, beq_iff_eq.mp he]
      · rfl
    have hnextF : fPair.2 = fsAll.drop nextPos := by
      dsimp only [fPair, nextPos]
      split
      · next he =>
        have hp : start = pos := beq_iff_eq.mp he
        have hlenEq : pos + len = stop := by dsimp only [start, stop, len] at hss hp ⊢; omega
        rw [takeDrop_eq, hfRem, List.drop_drop, hlenEq]
      · exact hfRem
    have hnextG : gPair.2 = gsAll.drop nextPos := by
      dsimp only [gPair, nextPos]
      split
      · next he =>
        have hp : start = pos := beq_iff_eq.mp he
        have hlenEq : pos + len = stop := by dsimp only [start, stop, len] at hss hp ⊢; omega
        rw [takeDrop_eq, hgRem, List.drop_drop, hlenEq]
      · exact hgRem
    intro k hk
    cases k with
    | zero =>
      obtain ⟨hb0, heqb⟩ := hbs 0 (by simp)
      simp only [Nat.add_zero] at hb0 heqb ⊢
      refine ⟨hb0, hhi, ?_⟩
      rw [← heqb]
      have hlenf : ((fsAll.drop start).take len).length = len := hfBlkEq ▸ hflen
      have hleng : ((gsAll.drop start).take len).length = len := hgBlkEq ▸ hglen
      rw [hfBlkEq, hgBlkEq] at hblk
      have hnum : f.numOps.toNat < UInt32.size := f.numOps.toNat_lt
      have hwrap : b.startOp.toNat + ((fsAll.drop start).take len).length < UInt32.size := by
        rw [hlenf]; dsimp only [start, stop, len] at hss hstop ⊢; omega
      have hcs := checkBlockStream_sound (hlenf.trans hleng.symm) hwrap
        (fun j s hj => by
          rw [List.getElem?_take] at hj
          split at hj <;> try contradiction
          rw [List.getElem?_drop] at hj
          exact hfAll (start + j) s hj)
        (fun j o hj => by
          rw [List.getElem?_take] at hj
          split at hj <;> try contradiction
          rw [List.getElem?_drop] at hj
          exact hgAll (start + j) o hj) hblk
      rwa [hlenf] at hcs
    | succ k =>
      have hbs' : ∀ j (hj : j < bs.length), ∃ h : i + 1 + j < f.blocks.size, bs[j] = f.blocks[i + 1 + j] := fun j hj => by
        obtain ⟨h1, h2⟩ := hbs (j + 1) (by simp; omega)
        exact ⟨by omega, by simpa [show i + (j + 1) = i + 1 + j by omega] using h2⟩
      have hrec := ih (i + 1) nextPos fPair.2 gPair.2 hnextF hnextG hbs' hrest k (by simp at hk; omega)
      simpa only [show i + 1 + k = i + (k + 1) by omega] using hrec

def checkBlocks (f g : SinterFunc) (scalar entryStart : Bool) (hints : Array BlockFacts) : Bool :=
  hints.size == f.blocks.size &&
  (match hints[0]? with | some [] => true | _ => false) &&
  (List.range f.blocks.size).all fun i =>
    if h : i < f.blocks.size then
      if hh : i < hints.size then
        let b := f.blocks[i]
        let fs := hints[i]
        checkBlock f g scalar entryStart hints fs (b.endOp.toNat - b.startOp.toNat) b.startOp
          (startTable (scalar || (entryStart && i == 0)) fs)
      else false
    else false

theorem checkBlocksFast_sound {f g : SinterFunc} {scalar entryStart : Bool} {hints : Array BlockFacts}
    (ok : checkBlocksFast f g scalar entryStart hints = true) :
    checkBlocks f g scalar entryStart hints = true := by
  unfold checkBlocksFast at ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨hsz, h0⟩, hstream⟩ := ok
  cases hfd : f.decodeAllSlots with
  | none => rw [hfd] at hstream; contradiction
  | some fsAll =>
    cases hgd : g.decodeAllSlots with
    | none => rw [hfd, hgd] at hstream; contradiction
    | some gsAll =>
      rw [hfd, hgd] at hstream
      obtain ⟨_, hfAll⟩ := decodeAllSlots_getSlot? hfd
      obtain ⟨_, hgAll⟩ := decodeAllSlots_getSlot? hgd
      have hall := checkBlocksStreamAux_sound hfAll hgAll 0 0 f.blocks.toList fsAll gsAll rfl rfl
        (fun k hk => ⟨by simpa using hk, by simp⟩) hstream
      unfold checkBlocks
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true]
      refine ⟨⟨hsz, h0⟩, fun i hi => ?_⟩
      have hlt : i < f.blocks.toList.length := by simpa using List.mem_range.mp hi
      obtain ⟨hb, hh, hck⟩ := hall i hlt
      simp only [Nat.zero_add] at hb hh hck
      simp only [hb, hh, ↓reduceDIte]
      exact hck

theorem at_block {f g : SinterFunc} {scalar entryStart : Bool} {hints : Array BlockFacts}
    (ok : checkBlocks f g scalar entryStart hints = true)
    (i : Nat) (h : i < f.blocks.size) (hh : i < hints.size) :
    ∃ k, checkBlock f g scalar entryStart hints hints[i] k f.blocks[i].startOp
      (startTable (scalar || (entryStart && i == 0)) hints[i]) = true := by
  unfold checkBlocks at ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  have hi := ok.2 i (List.mem_range.mpr h)
  simp only [h, hh, ↓reduceDIte] at hi
  exact ⟨_,hi⟩

def resume (m : SinterModule) (fuel : Nat) : Option StepOutcome → Option StepOutcome
  | none => none
  | some (.next st) => runSteps fuel m st
  | some done => some done

def checkFuncWith (scalar entryStart : Bool) (f g : SinterFunc) (hints : Array BlockFacts) : Bool :=
  if hf : 0 < f.blocks.size then
    if hg : 0 < g.blocks.size then
      let b := f.blocks[0]
      let c := g.blocks[0]
      f.numRegs == g.numRegs && byteArrayEq f.argsSlab g.argsSlab &&
        b.startOp == c.startOp &&
        f.getArgs b.paramsOff b.paramsCnt == g.getArgs c.paramsOff c.paramsCnt &&
        checkBlocksFast f g scalar entryStart hints
    else false
  else false

structure ModOk (m n : SinterModule) (scalar entryStart : Bool) : Prop where
  sizeEq : m.funcs.size = n.funcs.size
  singleIfEntry : entryStart = true → scalar = false → m.funcs.size ≤ 1
  funcsOk : ∀ (i : Nat) (hm : i < m.funcs.size) (hn : i < n.funcs.size),
    (m.funcs[i] = n.funcs[i] ∧ (scalar = true → noHiWriteFn m.funcs[i] = true)) ∨
    (∃ hints, checkFuncWith scalar entryStart m.funcs[i] n.funcs[i] hints = true)

inductive StackRel (m n : SinterModule) (scalar entryStart : Bool) :
    List CallFrame → List CallFrame → Prop
  | nil : StackRel m n scalar entryStart [] []
  | exact {id b : UInt16} {pc : UInt32} {d : VReg} {r u u' : Words} {frs frs' : List CallFrame}
      (hm : id.toNat < m.funcs.size) (hn : id.toNat < n.funcs.size)
      (eq : m.funcs[id.toNat] = n.funcs[id.toNat])
      (nh : scalar = true → noHiWriteFn m.funcs[id.toNat] = true)
      (hb : HiBound r.size u u') (hh : High scalar u u')
      (rest : StackRel m n scalar entryStart frs frs') :
    StackRel m n scalar entryStart (⟨id,b,pc,d,r,u⟩::frs) (⟨id,b,pc,d,r,u'⟩::frs')
  | opt {id b : UInt16} {f g : SinterFunc} {hints : Array BlockFacts} {pc : UInt32} {d : VReg}
      {r u u' : Words} {frs frs' : List CallFrame}
      (hm : FuncAt m id f) (hn : FuncAt n id g)
      (hf : b.toNat < f.blocks.size) (hg : b.toNat < g.blocks.size)
      (sz : r.size = f.numRegs.toNat) (aEq : f.argsSlab = g.argsSlab)
      (all : checkBlocks f g scalar entryStart hints = true)
      (hb : HiBound r.size u u') (hh : High scalar u u')
      (k : Nat) (hk : checkBlock f g scalar entryStart hints [] k pc (startTable scalar []) = true)
      (rest : StackRel m n scalar entryStart frs frs') :
    StackRel m n scalar entryStart (⟨id,b,pc,d,r,u⟩::frs) (⟨id,b,pc,d,r,u'⟩::frs')

def OptSim (m n : SinterModule) (scalar entryStart : Bool) (fuel : Nat) : Prop :=
  ∀ (id b : UInt16) (f g : SinterFunc) (hints : Array BlockFacts) (pc : UInt32)
    (r u u' : Words) (frs frs' : List CallFrame) (ρ : Base) (t : Table)
    (fs : BlockFacts) (sn : List ObserveSnap) (k : Nat),
    FuncAt m id f → FuncAt n id g → f.argsSlab = g.argsSlab →
    checkBlocks f g scalar entryStart hints = true →
    b.toNat < f.blocks.size → b.toNat < g.blocks.size → r.size = f.numRegs.toNat →
    HiBound r.size u u' → Clean scalar t → Holds ρ t r u → Holds ρ t r u' →
    StackRel m n scalar entryStart frs frs' →
    checkBlock f g scalar entryStart hints fs k pc t = true →
    runSteps fuel n (state id b pc r u' frs' ρ.mem sn) =
    runSteps fuel m (state id b pc r u frs ρ.mem sn)

def ExactSim (m n : SinterModule) (scalar entryStart : Bool) (fuel : Nat) : Prop :=
  ∀ (id b : UInt16) (pc : UInt32) (r u u' : Words) (frs frs' : List CallFrame)
    (a : Memory) (sn : List ObserveSnap),
    (hm : id.toNat < m.funcs.size) → (hn : id.toNat < n.funcs.size) →
    m.funcs[id.toNat] = n.funcs[id.toNat] →
    (scalar = true → noHiWriteFn m.funcs[id.toNat] = true) →
    HiBound r.size u u' → High scalar u u' → StackRel m n scalar entryStart frs frs' →
    runSteps fuel n (state id b pc r u' frs' a sn) =
    runSteps fuel m (state id b pc r u frs a sn)

def Sim (m n : SinterModule) (scalar entryStart : Bool) (fuel : Nat) : Prop :=
  OptSim m n scalar entryStart fuel ∧ ExactSim m n scalar entryStart fuel

private theorem same_args {f g : SinterFunc} (h : f.argsSlab = g.argsSlab) : f.getArgs = g.getArgs := by
  funext x y; simp only [SinterFunc.getArgs_eq_window, SinterFunc.getArgsWindow, h]

theorem jump_sound {m n : SinterModule} {id : UInt16} {f g : SinterFunc} {scalar entryStart : Bool}
    {hints : Array BlockFacts} {fuel : Nat}
    (hm : FuncAt m id f) (hn : FuncAt n id g) (aEq : f.argsSlab = g.argsSlab)
    (all : checkBlocks f g scalar entryStart hints = true) (ih : OptSim m n scalar entryStart fuel)
    {ρ : Base} {t : Table} (r u u' : Words) (frs frs' : List CallFrame) (sn : List ObserveSnap) (edge : Edge)
    (sz : r.size = f.numRegs.toNat) (hb : HiBound r.size u u') (ht : Holds ρ t r u)
    (hu : High scalar u u') (hstk : StackRel m n scalar entryStart frs frs')
    (he : edgeOk f g scalar entryStart hints t edge = true) :
    resume n fuel (jump id g r u' frs' ρ.mem sn edge) = resume m fuel (jump id f r u frs ρ.mem sn edge) := by
  rcases edge with ⟨b,o,c⟩
  unfold edgeOk at he
  dsimp only at he
  split at he <;> try contradiction
  rename_i hf
  split at he <;> try contradiction
  rename_i hg
  split at he <;> try contradiction
  rename_i hh
  split at he <;> try contradiction
  rename_i xs ys hx hy
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨⟨hb0,pc⟩,hx'⟩,hy'⟩,valid⟩,hfc⟩ := he
  simp only [jump, hf, hg, ↓reduceDIte, hx, hy, hx', hy', ← pc, resume]
  obtain ⟨k,hk⟩ := at_block all b.toNat hf hh
  have start : (scalar || (entryStart && (b.toNat == 0))) = scalar := by
    cases scalar
    · cases entryStart
      · rfl
      · simp at hb0
        simp
        exact fun eq => hb0 (UInt16.toNat_inj.mp eq)
    · rfl
  rw [start] at hk
  have copy := high_copy hu r.size ys xs (by rw [sz]; exact valid)
  have postH := postEdge_holds (fun i => (ht i).1) ys xs (by rw [sz]; exact valid)
  have hfacts := factsCheck_sound postH hfc
  obtain ⟨h,h'⟩ := restartFacts (bind r ys (xs.map (rd r))) ρ.mem copy hfacts
  have hbd : HiBound (bind r ys (xs.map (rd r))).size
      (bindHi r.size u ys (xs.map (rd u))) (bindHi r.size u' ys (xs.map (rd u'))) := by
    rw [bind_size]; exact ⟨size_bindHi hb.1 _ _, size_bindHi hb.2 _ _⟩
  exact ih id b f g hints _ _ _ _ frs frs'
    ⟨bind r ys (xs.map (rd r)), bindHi r.size u ys (xs.map (rd u)), ρ.mem⟩
    (startTable scalar hints[b.toNat]) hints[b.toNat] sn k
    hm hn aEq all hf hg ((bind_size ..).trans sz) hbd
    (by intro hs i; simp [startTable,hs]) h h' hstk hk

def retStep (rv rvHi : UInt64) (a : Memory) (sn : List ObserveSnap) :
    List CallFrame → Option StepOutcome
  | [] => some (.returned rv a sn)
  | fr :: rest => some (.next (state fr.callerFunc fr.callerBlk fr.resumePc
      (wr fr.callerRegs fr.retDst rv)
      (wr (pad fr.callerRegs.size fr.callerRegsHi) fr.retDst rvHi) rest a sn))

private theorem return_sound {m n : SinterModule} {scalar entryStart : Bool} {fuel : Nat}
    (ih : Sim m n scalar entryStart fuel) {frs frs' : List CallFrame}
    (hstk : StackRel m n scalar entryStart frs frs') (rv rvHi : UInt64)
    (hrvHi : scalar = true → rvHi = 0) (a : Memory) (sn : List ObserveSnap) :
    resume n fuel (retStep rv rvHi a sn frs') = resume m fuel (retStep rv rvHi a sn frs) := by
  cases hstk with
  | nil => rfl
  | @exact cid cb cpc cd cr cu cu' _ _ hm hn eq nh hb hh rest =>
    simp only [retStep, resume]
    have hb' : HiBound (wr cr cd rv).size (wr (pad cr.size cu) cd rvHi) (wr (pad cr.size cu') cd rvHi) := by
      rw [wr_size]; exact ⟨size_wr_pad hb.1 cd rvHi, size_wr_pad hb.2 cd rvHi⟩
    exact ih.2 cid cb cpc (wr cr cd rv) _ _ _ _ a sn hm hn eq nh hb' (high_wr_pad hb hh cd rvHi hrvHi) rest
  | @opt cid cb cf cg chints cpc cd cr cu cu' _ _ hm hn hf hg sz aEq all hb hh k hk rest =>
    simp only [retStep, resume]
    have hb' : HiBound (wr cr cd rv).size (wr (pad cr.size cu) cd rvHi) (wr (pad cr.size cu') cd rvHi) := by
      rw [wr_size]; exact ⟨size_wr_pad hb.1 cd rvHi, size_wr_pad hb.2 cd rvHi⟩
    have hh' := high_wr_pad hb hh cd rvHi hrvHi
    obtain ⟨h1, h2⟩ := restartFacts (wr cr cd rv) a hh' (factsHold_empty _)
    exact ih.1 cid cb cf cg chints cpc (wr cr cd rv) _ _ _ _ ⟨wr cr cd rv, wr (pad cr.size cu) cd rvHi, a⟩
      (startTable scalar []) [] sn k
      hm hn aEq all hf hg ((wr_size ..).trans sz) hb' (by intro hs i; simp [startTable, hs]) h1 h2 rest hk

private theorem call_dispatch {m n : SinterModule} {scalar entryStart : Bool} {fuel : Nat}
    (modOk : ModOk m n scalar entryStart) (ih : Sim m n scalar entryStart fuel)
    (canCall : (!entryStart || scalar) = true)
    (c : UInt16) (xs : List VReg) (r u u' : Words) (hh : High scalar u u')
    (frs frs' : List CallFrame) (hstk : StackRel m n scalar entryStart frs frs')
    (a : Memory) (sn : List ObserveSnap) :
    resume n fuel (if hc : c.toNat < n.funcs.size then
      let callee := n.funcs[c.toNat]
      if hcb : 0 < callee.blocks.size then
        let entry := callee.blocks[0]
        match some xs, callee.getArgs entry.paramsOff entry.paramsCnt with
        | some xs, some ys =>
          some (.next (state c 0 entry.startOp
            (bind (Array.replicate callee.numRegs.toNat 0) ys (xs.map (rd r)))
            (bindHi callee.numRegs.toNat (Array.replicate callee.numRegs.toNat 0) ys (xs.map (rd u'))) frs' a sn))
        | _, _ => none
      else none
    else none) =
    resume m fuel (if hc : c.toNat < m.funcs.size then
      let callee := m.funcs[c.toNat]
      if hcb : 0 < callee.blocks.size then
        let entry := callee.blocks[0]
        match some xs, callee.getArgs entry.paramsOff entry.paramsCnt with
        | some xs, some ys =>
          some (.next (state c 0 entry.startOp
            (bind (Array.replicate callee.numRegs.toNat 0) ys (xs.map (rd r)))
            (bindHi callee.numRegs.toNat (Array.replicate callee.numRegs.toNat 0) ys (xs.map (rd u))) frs a sn))
        | _, _ => none
      else none
    else none) := by
  by_cases hm : c.toNat < m.funcs.size
  · have hn : c.toNat < n.funcs.size := modOk.sizeEq ▸ hm
    have hmap : xs.map (rd u') = xs.map (rd u) := List.map_congr_left fun x _ => (hh x).1.symm
    have hvals : scalar = true → ∀ v ∈ xs.map (rd u), v = 0 := by
      intro hs v hv; simp only [List.mem_map] at hv; obtain ⟨x,_,rfl⟩ := hv; exact (hh x).2 hs
    rcases modOk.funcsOk c.toNat hm hn with ⟨eq, nh⟩ | ⟨hints, hok⟩
    · simp only [hm, hn, ↓reduceDIte, ← eq, hmap]
      by_cases hcb : 0 < m.funcs[c.toNat].blocks.size
      · simp only [hcb, ↓reduceDIte]
        cases hys : m.funcs[c.toNat].getArgs (m.funcs[c.toNat].blocks[0]).paramsOff
            (m.funcs[c.toNat].blocks[0]).paramsCnt with
        | none => rfl
        | some ys =>
          simp only [resume]
          rw [hmap]
          let nr := m.funcs[c.toNat].numRegs.toNat
          have hbd : HiBound (bind (Array.replicate nr 0) ys (xs.map (rd r))).size
              (bindHi nr (Array.replicate nr 0) ys (xs.map (rd u)))
              (bindHi nr (Array.replicate nr 0) ys (xs.map (rd u))) := by
            rw [bind_size, Array.size_replicate]
            exact ⟨size_bindHi (by simp) _ _, size_bindHi (by simp) _ _⟩
          have hh' := high_bindHi_vals (n := nr) (by simp [HiBound]) (high_replicate scalar nr) ys (xs.map (rd u)) hvals
          exact ih.2 c 0 _ _ _ _ frs frs' a sn hm hn eq nh hbd hh' hstk
      · simp only [hcb, ↓reduceDIte]; rfl
    · unfold checkFuncWith at hok
      split at hok <;> try contradiction
      rename_i hfb
      split at hok <;> try contradiction
      rename_i hgb
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨hregs, hargs⟩, hstart⟩, hparams⟩, hallFast⟩ := hok
      have hall := checkBlocksFast_sound hallFast
      simp only [hm, hn, hfb, hgb, ↓reduceDIte, ← hregs, ← hstart, ← hparams]
      cases hys : m.funcs[c.toNat].getArgs (m.funcs[c.toNat].blocks[0]).paramsOff
          (m.funcs[c.toNat].blocks[0]).paramsCnt with
      | none => rfl
      | some ys =>
        simp only [resume]
        rw [hmap]
        have hszHints : hints.size = m.funcs[c.toNat].blocks.size := by
          unfold checkBlocks at hall; simp only [Bool.and_eq_true, beq_iff_eq] at hall; exact hall.1.1
        have h0Hints : hints[0]'(by omega) = [] := by
          unfold checkBlocks at hall; simp only [Bool.and_eq_true] at hall
          have h0 := hall.1.2
          rw [Array.getElem?_eq_getElem (by omega)] at h0
          cases heq : hints[0]'(by omega) <;> simp [heq] at h0; rfl
        obtain ⟨k, hk⟩ := at_block hall 0 hfb (by omega)
        have hst : (scalar || (entryStart && (0 == 0))) = scalar := by
          cases scalar <;> cases entryStart <;> simp_all
        rw [hst, h0Hints] at hk
        let nr := m.funcs[c.toNat].numRegs.toNat
        have hbd : HiBound (bind (Array.replicate nr 0) ys (xs.map (rd r))).size
            (bindHi nr (Array.replicate nr 0) ys (xs.map (rd u)))
            (bindHi nr (Array.replicate nr 0) ys (xs.map (rd u))) := by
          rw [bind_size, Array.size_replicate]
          exact ⟨size_bindHi (by simp) _ _, size_bindHi (by simp) _ _⟩
        have hh' := high_bindHi_vals (n := nr) (by simp [HiBound]) (high_replicate scalar nr) ys (xs.map (rd u)) hvals
        obtain ⟨h1, h2⟩ := restartFacts (bind (Array.replicate nr 0) ys (xs.map (rd r))) a hh' (factsHold_empty _)
        exact ih.1 c 0 m.funcs[c.toNat] n.funcs[c.toNat] hints _ _ _ _ frs frs' ⟨_, _, a⟩
          (startTable scalar []) [] sn k ⟨hm, rfl⟩ ⟨hn, rfl⟩ (byteArrayEq_eq hargs) hall hfb hgb
          (by rw [bind_size, Array.size_replicate]) hbd (by intro hs i; simp [startTable, hs]) h1 h2 hstk hk
  · have hn : ¬ c.toNat < n.funcs.size := modOk.sizeEq ▸ hm
    simp only [hm, hn, ↓reduceDIte]; rfl

private theorem rdReg_eq_rd : rdReg = rd := rfl
private theorem wrReg_eq_wr : wrReg = wr := rfl
private theorem wrRegHi_eq_wr_pad (n : Nat) (u : Words) (d : VReg) (v : UInt64) :
    wrRegHi n u d v = wr (pad n u) d v := rfl
private theorem bindParams_eq_bind : bindParams = bind := rfl
private theorem bindParamsHi_eq_bindHi : bindParamsHi = bindHi := rfl

set_option maxHeartbeats 2400000 in
private theorem exact_step {m n : SinterModule} {scalar entryStart : Bool} {fuel : Nat}
    (modOk : ModOk m n scalar entryStart) (ih : Sim m n scalar entryStart fuel)
    (id b : UInt16) (pc : UInt32) (r u u' : Words) (frs frs' : List CallFrame)
    (a : Memory) (sn : List ObserveSnap)
    (hm : id.toNat < m.funcs.size) (hn : id.toNat < n.funcs.size)
    (eq : m.funcs[id.toNat] = n.funcs[id.toNat])
    (nh : scalar = true → noHiWriteFn m.funcs[id.toNat] = true)
    (hbd : HiBound r.size u u') (hh : High scalar u u')
    (hstk : StackRel m n scalar entryStart frs frs') :
    runSteps (fuel + 1) n (state id b pc r u' frs' a sn) =
    runSteps (fuel + 1) m (state id b pc r u frs a sn) := by
  rw [runSteps, runSteps]
  change resume n fuel (stepState n (state id b pc r u' frs' a sn)) =
         resume m fuel (stepState m (state id b pc r u frs a sn))
  unfold stepState
  dsimp only [state]
  simp only [hm, hn, ↓reduceDIte]
  simp only [← eq]
  by_cases hb : b.toNat < m.funcs[id.toNat].blocks.size
  · simp only [hb, ↓reduceDIte]
    cases hs : m.funcs[id.toNat].getSlot? pc.toNat with
    | none => rfl
    | some sl =>
      have hno : scalar = true → noHiWriteSlot sl = true := fun hsc => noHiWriteFn_at (nh hsc) hs
      dsimp only
      simp only [rdReg_eq_rd, wrReg_eq_wr, wrRegHi_eq_wr_pad, bindParams_eq_bind, bindParamsHi_eq_bindHi]
      cases sl with
      | const64 _ d imm =>
        dsimp only; simp only [resume]
        exact ih.2 id b (pc+1) _ _ _ frs frs' a sn hm hn eq nh
          (by rw [wr_size]; exact ⟨size_wr_pad hbd.1 d 0, size_wr_pad hbd.2 d 0⟩)
          (high_wr_pad hbd hh d 0 (fun _ => rfl)) hstk
      | mov _ d src =>
        dsimp only; simp only [resume, (hh src).1]
        exact ih.2 id b (pc+1) _ _ _ frs frs' a sn hm hn eq nh
          (by rw [wr_size]; exact ⟨size_wr_pad hbd.1 d _, size_wr_pad hbd.2 d _⟩)
          (high_wr_pad hbd hh d (rd u' src) (fun hsc => (hh src).1.symm.trans ((hh src).2 hsc))) hstk
      | alu op d s1 s2 =>
        dsimp only
        cases evalAlu op (rd r s1) (rd r s2) with
        | none => rfl
        | some v =>
          simp only [resume]
          exact ih.2 id b (pc+1) _ u u' frs frs' a sn hm hn eq nh (by rw [wr_size]; exact hbd) hh hstk
      | aluImm op d s1 imm =>
        dsimp only
        cases evalAlu op (rd r s1) _ with
        | none => rfl
        | some v =>
          simp only [resume]
          exact ih.2 id b (pc+1) _ u u' frs frs' a sn hm hn eq nh (by rw [wr_size]; exact hbd) hh hstk
      | wide op dLo dHi s1 s2 s3 =>
        dsimp only; simp only [resume]
        exact ih.2 id b (pc+1) _ u u' frs frs' a sn hm hn eq nh (by rw [wr_size, wr_size]; exact hbd) hh hstk
      | cmp cc is32 d s1 s2 =>
        dsimp only; simp only [resume]
        exact ih.2 id b (pc+1) _ u u' frs frs' a sn hm hn eq nh (by rw [wr_size]; exact hbd) hh hstk
      | select _ d cond vt vf =>
        dsimp only; simp only [resume, (hh vt).1, (hh vf).1]
        have hv : scalar = true → (if rd r cond != 0 then rd u' vt else rd u' vf) = 0 := fun hsc => by
          split
          · exact (hh vt).1.symm.trans ((hh vt).2 hsc)
          · exact (hh vf).1.symm.trans ((hh vf).2 hsc)
        exact ih.2 id b (pc+1) _ _ _ frs frs' a sn hm hn eq nh
          (by rw [wr_size]; exact ⟨size_wr_pad hbd.1 d _, size_wr_pad hbd.2 d _⟩)
          (high_wr_pad hbd hh d _ hv) hstk
      | sliceLoad w z d vid idx _ disp =>
        dsimp only
        by_cases hv : vid.toNat < a.size
        · simp only [hv, ↓reduceDIte]
          by_cases hw : (w == .w128) = true
          · simp only [hw, ↓reduceIte, resume]
            have hnotsc : scalar = false := by
              cases scalar
              · rfl
              · have h1 := hno rfl
                have : w = .w128 := beq_iff_eq.mp hw
                subst this; simp [noHiWriteSlot] at h1
            exact ih.2 id b (pc+1) _ _ _ frs frs' a sn hm hn eq nh
              (by rw [wr_size]; exact ⟨size_wr_pad hbd.1 d _, size_wr_pad hbd.2 d _⟩)
              (high_wr_pad hbd hh d _ (fun h => by rw [hnotsc] at h; contradiction)) hstk
          · simp only [hw, Bool.false_eq_true, ↓reduceIte, resume]
            exact ih.2 id b (pc+1) _ _ _ frs frs' a sn hm hn eq nh
              (by rw [wr_size]; exact ⟨size_wr_pad hbd.1 d 0, size_wr_pad hbd.2 d 0⟩)
              (high_wr_pad hbd hh d 0 (fun _ => rfl)) hstk
        · simp only [hv, ↓reduceDIte]; rfl
      | sliceStore w _ vid idx valReg _ disp =>
        dsimp only
        by_cases hv : vid.toNat < a.size
        · simp only [hv, ↓reduceDIte, (hh valReg).1, resume]
          exact ih.2 id b (pc+1) r u u' frs frs' _ sn hm hn eq nh hbd hh hstk
        · simp only [hv, ↓reduceDIte]; rfl
      | atomicLoad64 d _ _ vid i _ off =>
        dsimp only
        by_cases hv : vid.toNat < a.size
        · simp only [hv, ↓reduceDIte, resume]
          exact ih.2 id b (pc+1) _ u u' frs frs' a sn hm hn eq nh (by rw [wr_size]; exact hbd) hh hstk
        · simp only [hv, ↓reduceDIte]; rfl
      | atomicStore64 _ _ vid i x _ off =>
        dsimp only
        by_cases hv : vid.toNat < a.size
        · simp only [hv, ↓reduceDIte, resume]
          exact ih.2 id b (pc+1) r u u' frs frs' _ sn hm hn eq nh hbd hh hstk
        · simp only [hv, ↓reduceDIte]; rfl
      | atomicCas64 d _ _ vid i x y _ off =>
        dsimp only
        by_cases hv : vid.toNat < a.size
        · simp only [hv, ↓reduceDIte, resume]
          exact ih.2 id b (pc+1) _ u u' frs frs' _ sn hm hn eq nh (by rw [wr_size]; exact hbd) hh hstk
        · simp only [hv, ↓reduceDIte]; rfl
      | atomicRmw64 op d _ _ vid i x _ off =>
        dsimp only
        by_cases hv : vid.toNat < a.size
        · simp only [hv, ↓reduceDIte, resume]
          exact ih.2 id b (pc+1) _ u u' frs frs' _ sn hm hn eq nh (by rw [wr_size]; exact hbd) hh hstk
        · simp only [hv, ↓reduceDIte]; rfl
      | atomicFence _ _ _ =>
        dsimp only; simp only [resume]
        exact ih.2 id b (pc+1) r u u' frs frs' a sn hm hn eq nh hbd hh hstk
      | atomicOr64 _ vid val _ =>
        dsimp only
        by_cases hv : vid.toNat < a.size
        · simp only [hv, ↓reduceDIte, resume]
          exact ih.2 id b (pc+1) r u u' frs frs' _ sn hm hn eq nh hbd hh hstk
        · simp only [hv, ↓reduceDIte]; rfl
      | viewLen d vid _ =>
        dsimp only
        by_cases hv : vid.toNat < a.size
        · simp only [hv, ↓reduceDIte, resume]
          exact ih.2 id b (pc+1) _ u u' frs frs' a sn hm hn eq nh (by rw [wr_size]; exact hbd) hh hstk
        · simp only [hv, ↓reduceDIte]; rfl
      | observePt obsId _ =>
        dsimp only; simp only [resume]
        exact ih.2 id b (pc+1) r u u' frs frs' a _ hm hn eq nh hbd hh hstk
      | fpSimd op d s1 s2 s3 imm32 =>
        dsimp only
        have hnotsc : scalar = false := by
          cases scalar
          · rfl
          · have h1 := hno rfl; simp [noHiWriteSlot] at h1
        have hs2 : (if s2 == noReg then 0 else rd u' s2) = (if s2 == noReg then 0 else rd u s2) := by
          split <;> first | rfl | exact (hh s2).1.symm
        have hs3 : (if s3 == noReg then 0 else rd u' s3) = (if s3 == noReg then 0 else rd u s3) := by
          split <;> first | rfl | exact (hh s3).1.symm
        rw [(hh s1).1, hs2, hs3]
        cases Sinter.Isa.FloatSimd.evalFpSimdCode op (rd r s1) (rd u' s1)
            (if s2 == noReg then 0 else rd r s2) (if s2 == noReg then 0 else rd u s2)
            (if s3 == noReg then 0 else rd r s3) (if s3 == noReg then 0 else rd u s3) imm32 with
        | none => rfl
        | some p =>
          obtain ⟨dLo, dHi⟩ := p
          simp only [resume]
          exact ih.2 id b (pc+1) _ _ _ frs frs' a sn hm hn eq nh
            (by rw [wr_size]; exact ⟨size_wr_pad hbd.1 d dHi, size_wr_pad hbd.2 d dHi⟩)
            (high_wr_pad hbd hh d dHi (fun h => by rw [hnotsc] at h; contradiction)) hstk
      | br tgt o cnt _ =>
        dsimp only
        by_cases ht : tgt.toNat < m.funcs[id.toNat].blocks.size
        · simp only [ht, ↓reduceDIte]
          cases m.funcs[id.toNat].getArgs o cnt with
          | none => rfl
          | some xs =>
            cases m.funcs[id.toNat].getArgs (m.funcs[id.toNat].blocks[tgt.toNat]).paramsOff
                (m.funcs[id.toNat].blocks[tgt.toNat]).paramsCnt with
            | none => rfl
            | some ys =>
              simp only [resume]
              have hmap : xs.map (rd u') = xs.map (rd u) := List.map_congr_left fun x _ => (hh x).1.symm
              rw [hmap]
              have hvals : scalar = true → ∀ v ∈ xs.map (rd u), v = 0 := by
                intro hsc v hv; simp only [List.mem_map] at hv; obtain ⟨x,_,rfl⟩ := hv; exact (hh x).2 hsc
              exact ih.2 id tgt _ _ _ _ frs frs' a sn hm hn eq nh
                (by rw [bind_size]; exact ⟨size_bindHi hbd.1 _ _, size_bindHi hbd.2 _ _⟩)
                (high_bindHi_vals hbd hh ys _ hvals) hstk
        · simp only [ht, ↓reduceDIte]; rfl
      | brCond cond tb to tc fb fo fc _ =>
        dsimp only
        by_cases htest : (rd r cond != 0) = true <;> simp only [htest, ↓reduceIte, Bool.false_eq_true]
        · by_cases ht : tb.toNat < m.funcs[id.toNat].blocks.size
          · simp only [ht, ↓reduceDIte]
            cases m.funcs[id.toNat].getArgs to tc with
            | none => rfl
            | some xs =>
              cases m.funcs[id.toNat].getArgs (m.funcs[id.toNat].blocks[tb.toNat]).paramsOff
                  (m.funcs[id.toNat].blocks[tb.toNat]).paramsCnt with
              | none => rfl
              | some ys =>
                simp only [resume]
                have hmap : xs.map (rd u') = xs.map (rd u) := List.map_congr_left fun x _ => (hh x).1.symm
                rw [hmap]
                have hvals : scalar = true → ∀ v ∈ xs.map (rd u), v = 0 := by
                  intro hsc v hv; simp only [List.mem_map] at hv; obtain ⟨x,_,rfl⟩ := hv; exact (hh x).2 hsc
                exact ih.2 id tb _ _ _ _ frs frs' a sn hm hn eq nh
                  (by rw [bind_size]; exact ⟨size_bindHi hbd.1 _ _, size_bindHi hbd.2 _ _⟩)
                  (high_bindHi_vals hbd hh ys _ hvals) hstk
          · simp only [ht, ↓reduceDIte]; rfl
        · by_cases ht : fb.toNat < m.funcs[id.toNat].blocks.size
          · simp only [ht, ↓reduceDIte]
            cases m.funcs[id.toNat].getArgs fo fc with
            | none => rfl
            | some xs =>
              cases m.funcs[id.toNat].getArgs (m.funcs[id.toNat].blocks[fb.toNat]).paramsOff
                  (m.funcs[id.toNat].blocks[fb.toNat]).paramsCnt with
              | none => rfl
              | some ys =>
                simp only [resume]
                have hmap : xs.map (rd u') = xs.map (rd u) := List.map_congr_left fun x _ => (hh x).1.symm
                rw [hmap]
                have hvals : scalar = true → ∀ v ∈ xs.map (rd u), v = 0 := by
                  intro hsc v hv; simp only [List.mem_map] at hv; obtain ⟨x,_,rfl⟩ := hv; exact (hh x).2 hsc
                exact ih.2 id fb _ _ _ _ frs frs' a sn hm hn eq nh
                  (by rw [bind_size]; exact ⟨size_bindHi hbd.1 _ _, size_bindHi hbd.2 _ _⟩)
                  (high_bindHi_vals hbd hh ys _ hvals) hstk
          · simp only [ht, ↓reduceDIte]; rfl
      | brTable rIdx off cnt d _ =>
        dsimp only
        cases m.funcs[id.toNat].getTable off cnt with
        | none => rfl
        | some ts =>
          dsimp only
          by_cases ht : (tableTarget ts d (rd r rIdx)).toNat < m.funcs[id.toNat].blocks.size
          · simp only [ht, ↓reduceDIte]
            by_cases hcnt : ((m.funcs[id.toNat].blocks[(tableTarget ts d (rd r rIdx)).toNat]).paramsCnt == 0) = true
            · simp only [hcnt, ↓reduceIte, resume]
              exact ih.2 id _ _ r u u' frs frs' a sn hm hn eq nh hbd hh hstk
            · simp only [hcnt, Bool.false_eq_true, ↓reduceIte]; rfl
          · simp only [ht, ↓reduceDIte]; rfl
      | call _ d _ c o cnt _ =>
        dsimp only
        cases hcan : (!entryStart || scalar) with
        | true =>
          have hfr : StackRel m n scalar entryStart (⟨id, b, pc+1, d, r, u⟩ :: frs)
              (⟨id, b, pc+1, d, r, u'⟩ :: frs') :=
            .exact hm hn eq nh hbd hh hstk
          cases hxs : m.funcs[id.toNat].getArgs o cnt with
          | none =>
            by_cases hc : c.toNat < m.funcs.size
            · have hc' : c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
              simp only [hc, hc', ↓reduceDIte, gt_iff_lt]
              split <;> split <;> rfl
            · have hc' : ¬ c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
              simp only [hc, hc', ↓reduceDIte]; rfl
          | some xs =>
            have hdisp := call_dispatch modOk ih hcan c xs r u u' hh _ _ hfr a sn
            by_cases hc : c.toNat < m.funcs.size
            · have hc' : c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
              simp only [hc, hc', ↓reduceDIte, gt_iff_lt] at hdisp ⊢
              by_cases hcb : 0 < m.funcs[c.toNat].blocks.size
              · by_cases hcb' : 0 < n.funcs[c.toNat].blocks.size
                · simp only [hcb, hcb', ↓reduceDIte, ↓reduceIte,
                    getElem!_pos m.funcs[c.toNat].blocks 0 hcb, getElem!_pos n.funcs[c.toNat].blocks 0 hcb'] at hdisp ⊢
                  exact hdisp
                · simp only [hcb, hcb', ↓reduceDIte, ↓reduceIte,
                    getElem!_pos m.funcs[c.toNat].blocks 0 hcb] at hdisp ⊢
                  exact hdisp
              · by_cases hcb' : 0 < n.funcs[c.toNat].blocks.size
                · simp only [hcb, hcb', ↓reduceDIte, ↓reduceIte,
                    getElem!_pos n.funcs[c.toNat].blocks 0 hcb'] at hdisp ⊢
                  exact hdisp
                · simp only [hcb, hcb', ↓reduceDIte, ↓reduceIte] at hdisp ⊢; exact hdisp
            · have hc' : ¬ c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
              simp only [hc, hc', ↓reduceDIte]; rfl
        | false =>
          have hnotsc : scalar = false := by cases scalar <;> simp_all
          have hent : entryStart = true := by cases entryStart <;> simp_all
          have hsz1 : m.funcs.size ≤ 1 := modOk.singleIfEntry hent hnotsc
          by_cases hc : c.toNat < m.funcs.size
          · have hc' : c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
            have hcid : c.toNat = id.toNat := by omega
            have eqc : m.funcs[c.toNat] = n.funcs[c.toNat] := by simp only [hcid]; exact eq
            have nhc : scalar = true → noHiWriteFn m.funcs[c.toNat] = true := fun h => by rw [hnotsc] at h; contradiction
            simp only [hc, hc', ↓reduceDIte, ← eqc, gt_iff_lt]
            by_cases hcb : 0 < m.funcs[c.toNat].blocks.size
            · simp only [hcb, ↓reduceDIte, ↓reduceIte, getElem!_pos m.funcs[c.toNat].blocks 0 hcb]
              cases m.funcs[id.toNat].getArgs o cnt with
              | none => rfl
              | some xs =>
                cases m.funcs[c.toNat].getArgs (m.funcs[c.toNat].blocks[0]).paramsOff
                    (m.funcs[c.toNat].blocks[0]).paramsCnt with
                | none => rfl
                | some ys =>
                  simp only [resume]
                  have hmap : xs.map (rd u') = xs.map (rd u) := List.map_congr_left fun x _ => (hh x).1.symm
                  rw [hmap]
                  have hfr : StackRel m n scalar entryStart (⟨id, b, pc+1, d, r, u⟩ :: frs)
                      (⟨id, b, pc+1, d, r, u'⟩ :: frs') :=
                    .exact hm hn eq nh hbd hh hstk
                  let nr := m.funcs[c.toNat].numRegs.toNat
                  exact ih.2 c 0 _ _ _ _ _ _ a sn hc hc' eqc nhc
                    (by rw [bind_size, Array.size_replicate]; exact ⟨size_bindHi (by simp) _ _, size_bindHi (by simp) _ _⟩)
                    (high_bindHi_vals (n := nr) (by simp [HiBound]) (high_replicate scalar nr) ys _ (fun h => by rw [hnotsc] at h; contradiction))
                    hfr
            · simp only [hcb, ↓reduceDIte, ↓reduceIte]; rfl
          · have hc' : ¬ c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
            simp only [hc, hc', ↓reduceDIte]; rfl
      | tailCall c o cnt _ =>
        dsimp only
        cases hcan : (!entryStart || scalar) with
        | true =>
          cases hxs : m.funcs[id.toNat].getArgs o cnt with
          | none =>
            by_cases hc : c.toNat < m.funcs.size
            · have hc' : c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
              simp only [hc, hc', ↓reduceDIte]
              split <;> split <;> rfl
            · have hc' : ¬ c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
              simp only [hc, hc', ↓reduceDIte]; rfl
          | some xs =>
            have hdisp := call_dispatch modOk ih hcan c xs r u u' hh frs frs' hstk a sn
            by_cases hc : c.toNat < m.funcs.size
            · have hc' : c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
              simp only [hc, hc', ↓reduceDIte] at hdisp ⊢
              exact hdisp
            · have hc' : ¬ c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
              simp only [hc, hc', ↓reduceDIte]; rfl
        | false =>
          have hnotsc : scalar = false := by cases scalar <;> simp_all
          have hent : entryStart = true := by cases entryStart <;> simp_all
          have hsz1 : m.funcs.size ≤ 1 := modOk.singleIfEntry hent hnotsc
          by_cases hc : c.toNat < m.funcs.size
          · have hc' : c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
            have hcid : c.toNat = id.toNat := by omega
            have eqc : m.funcs[c.toNat] = n.funcs[c.toNat] := by simp only [hcid]; exact eq
            have nhc : scalar = true → noHiWriteFn m.funcs[c.toNat] = true := fun h => by rw [hnotsc] at h; contradiction
            simp only [hc, hc', ↓reduceDIte, ← eqc]
            by_cases hcb : 0 < m.funcs[c.toNat].blocks.size
            · simp only [hcb, ↓reduceDIte]
              cases m.funcs[id.toNat].getArgs o cnt with
              | none => rfl
              | some xs =>
                cases m.funcs[c.toNat].getArgs (m.funcs[c.toNat].blocks[0]).paramsOff
                    (m.funcs[c.toNat].blocks[0]).paramsCnt with
                | none => rfl
                | some ys =>
                  simp only [resume]
                  have hmap : xs.map (rd u') = xs.map (rd u) := List.map_congr_left fun x _ => (hh x).1.symm
                  rw [hmap]
                  let nr := m.funcs[c.toNat].numRegs.toNat
                  exact ih.2 c 0 _ _ _ _ frs frs' a sn hc hc' eqc nhc
                    (by rw [bind_size, Array.size_replicate]; exact ⟨size_bindHi (by simp) _ _, size_bindHi (by simp) _ _⟩)
                    (high_bindHi_vals (n := nr) (by simp [HiBound]) (high_replicate scalar nr) ys _ (fun h => by rw [hnotsc] at h; contradiction))
                    hstk
            · simp only [hcb, ↓reduceDIte]; rfl
          · have hc' : ¬ c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
            simp only [hc, hc', ↓reduceDIte]; rfl
      | ret _ valReg _ =>
        dsimp only; simp only [wr_size]; rw [(hh valReg).1]
        exact return_sound ih hstk (rd r valReg) (rd u' valReg)
          (fun hsc => (hh valReg).1.symm.trans ((hh valReg).2 hsc)) a sn
      | trap _ => rfl
      | shapeGuard _ _ _ _ => rfl
      | shapeLoad _ _ _ _ _ => rfl
      | shapeStore _ _ _ _ _ _ => rfl
  · simp only [hb, ↓reduceDIte]; rfl

set_option maxHeartbeats 3000000 in
theorem lockstep {m n : SinterModule} {scalar entryStart : Bool}
    (modOk : ModOk m n scalar entryStart) (fuel : Nat) :
    Sim m n scalar entryStart fuel := by
  induction fuel with
  | zero => exact ⟨by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; rfl,
                   by intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; rfl⟩
  | succ fuel ih =>
    constructor
    · intro id b f g hints pc r u u' frs frs' ρ t fs sn k hm hn aEq all hf hg sz hbd clean h h' hstk ok
      cases k with
      | zero => contradiction
      | succ k =>
        rw [checkBlock, SinterFunc.slotReader_eq] at ok
        split at ok <;> try contradiction
        rename_i s o hs ho
        split at ok <;> try contradiction
        rename_i act act' ha ha'
        obtain ⟨hpair, next⟩ := Bool.and_eq_true_iff.mp ok
        have eq : act = act' := of_decide_eq_true (Bool.and_eq_true_iff.mp hpair).2
        subst act'
        rw [runSteps, runSteps, step_sound hn sn h' hg ho ha', step_sound hm sn h hf hs ha]
        change resume n fuel (perform n id g b pc r u' frs' ρ sn (touchHi o) act) =
               resume m fuel (perform m id f b pc r u frs ρ sn (touchHi s) act)
        cases act with
        | trap => rfl
        | ret lo hi =>
          simp only [perform]
          have hhi : scalar = true → val (eval ρ hi) = 0 := by
            intro hsc
            cases s <;> simp only [describe, Option.some.injEq, reduceCtorEq] at ha <;> try contradiction
            case ret _ x _ =>
              obtain ⟨_, rfl⟩ := ha
              rw [clean hsc x]; rfl
          exact return_sound ih hstk (val (eval ρ lo)) (val (eval ρ hi)) hhi ρ.mem sn
        | set d x y =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
            Bool.not_eq_true'] at next
          obtain ⟨⟨hd,hy⟩,cont⟩ := next
          rw [← sz] at hd
          have clean' : Clean scalar (t.put d x y) := by
            intro sc i
            simp only [Table.put]
            split
            · exact hy.resolve_left (by simp [sc])
            · exact clean sc i
          simp only [perform]
          cases ex : eval ρ x with
          | error => rfl
          | ok a =>
            cases ey : eval ρ y with
            | error => rfl
            | ok v =>
              have hbd' : HiBound (wr r d a).size
                  (if touchHi s then wr (pad r.size u) d v else u)
                  (if touchHi o then wr (pad r.size u') d v else u') := by
                rw [wr_size]
                constructor
                · split; exact size_wr_pad hbd.1 d v; exact hbd.1
                · split; exact size_wr_pad hbd.2 d v; exact hbd.2
              have hp1 := holds_put ρ t r u d x y a v _ h hd ex ey (keep_hi ha)
              have hp2 := holds_put ρ t r u' d x y a v _ h' hd ex ey (keep_hi ha')
              split at cont
              · have hh := high_of_holds clean' hp1 hp2
                have hfs'' := filterFacts_sound (fs := litsOnly (trackFacts fs o d x)) (fun j => (hp1 j).1)
                obtain ⟨hr1, hr2⟩ := restartFacts (wr r d a) ρ.mem hh hfs''
                exact ih.1 id b f g hints (pc+1) _ _ _ frs frs'
                  ⟨wr r d a, if touchHi s then wr (pad r.size u) d v else u, ρ.mem⟩
                  (startTable scalar (filterFacts (t.put d x y).lo (litsOnly (trackFacts fs o d x)))) _ sn k
                  hm hn aEq all hf hg ((wr_size ..).trans sz) hbd' (by intro sc j; simp [startTable, sc]) hr1 hr2 hstk cont
              · exact ih.1 id b f g hints (pc+1) _ _ _ frs frs' ρ _ _ sn k hm hn aEq all hf hg
                  ((wr_size ..).trans sz) hbd' clean' hp1 hp2 hstk cont
        | wide op dLo dHi x y z =>
          simp only [perform, resume]
          have hh := high_of_holds clean h h'
          let wp := evalWide op (val (eval ρ x)) (val (eval ρ y)) (val (eval ρ z))
          let r' := wr (wr r dLo wp.1) dHi wp.2
          obtain ⟨h1, h2⟩ := restartFacts r' ρ.mem hh (factsHold_empty _)
          have hbd' : HiBound r'.size u u' := by
            simp only [r', wr_size]; exact hbd
          exact ih.1 id b f g hints (pc+1) r' u u' frs frs' ⟨r', u, ρ.mem⟩ (startTable scalar []) [] sn k
            hm hn aEq all hf hg ((wr_size ..).trans ((wr_size ..).trans sz)) hbd'
            (by intro sc j; simp [startTable, sc]) h1 h2 hstk next
        | observe obsId =>
          simp only [perform, resume]
          exact ih.1 id b f g hints (pc+1) r u u' frs frs' ρ t fs _ k hm hn aEq all hf hg sz hbd clean h h' hstk next
        | store w v idx lo hi off =>
          simp only [perform]
          split
          · have hh := high_of_holds clean h h'
            let view := ρ.mem[v.toNat]'(by assumption)
            let i := val (eval ρ idx)
            let x := val (eval ρ lo)
            let v' := if w == .w128 then view.writeMasked128 i off x (val (eval ρ hi))
                      else view.writeMasked w i off x
            have hfs' := filterFacts_sound (fs := litsOnly fs) (fun j => (h j).1)
            obtain ⟨hr,hr'⟩ := restartFacts r (ρ.mem.set! v.toNat v') hh hfs'
            exact ih.1 id b f g hints (pc+1) r u u' frs frs' _ _ _ sn k hm hn aEq all hf hg sz hbd
              (by intro sc j; simp [startTable,sc]) hr hr' hstk next
          · rfl
        | atomicLoad d v idx off =>
          simp only [perform]
          split
          · simp only [resume]
            have hh := high_of_holds clean h h'
            let old := ρ.mem[v.toNat].readMasked .w64 true (ArenaView.atomicIndex (val (eval ρ idx)) off) 0
            let r' := wr r d old
            have hfs' := factsHold_wr_keepAcrossDef (filterFacts_sound (fs := litsOnly fs) (fun j => (h j).1)) d old
            obtain ⟨h1, h2⟩ := restartFacts r' ρ.mem hh hfs'
            exact ih.1 id b f g hints (pc+1) r' u u' frs frs' ⟨r', u, ρ.mem⟩
              (startTable scalar (keepAcrossDef d (filterFacts t.lo (litsOnly fs)))) _ sn k
              hm hn aEq all hf hg ((wr_size ..).trans sz) (by rw [wr_size]; exact hbd)
              (by intro sc j; simp [startTable, sc]) h1 h2 hstk next
          · rfl
        | atomicStore v idx x off =>
          simp only [perform]
          split
          · simp only [resume]
            have hh := high_of_holds clean h h'
            have hfs' := filterFacts_sound (fs := litsOnly fs) (fun j => (h j).1)
            let a' := ρ.mem.set! v.toNat (ρ.mem[v.toNat].writeMasked .w64 (ArenaView.atomicIndex (val (eval ρ idx)) off) 0 (val (eval ρ x)))
            obtain ⟨h1, h2⟩ := restartFacts r a' hh hfs'
            exact ih.1 id b f g hints (pc+1) r u u' frs frs' ⟨r, u, a'⟩ (startTable scalar (filterFacts t.lo (litsOnly fs))) _ sn k
              hm hn aEq all hf hg sz hbd (by intro sc j; simp [startTable, sc]) h1 h2 hstk next
          · rfl
        | atomicCas d v idx x y off =>
          simp only [perform]
          split
          · simp only [resume]
            have hh := high_of_holds clean h h'
            let ii := ArenaView.atomicIndex (val (eval ρ idx)) off
            let vw := ρ.mem[v.toNat]
            let old := vw.readMasked .w64 true ii 0
            let a' := if old == val (eval ρ x) then ρ.mem.set! v.toNat (vw.writeMasked .w64 ii 0 (val (eval ρ y))) else ρ.mem
            let r' := wr r d old
            have hfs' := factsHold_wr_keepAcrossDef (filterFacts_sound (fs := litsOnly fs) (fun j => (h j).1)) d old
            obtain ⟨h1, h2⟩ := restartFacts r' a' hh hfs'
            exact ih.1 id b f g hints (pc+1) r' u u' frs frs' ⟨r', u, a'⟩
              (startTable scalar (keepAcrossDef d (filterFacts t.lo (litsOnly fs)))) _ sn k
              hm hn aEq all hf hg ((wr_size ..).trans sz) (by rw [wr_size]; exact hbd)
              (by intro sc j; simp [startTable, sc]) h1 h2 hstk next
          · rfl
        | atomicRmw op d v idx x off =>
          simp only [perform]
          split
          · simp only [resume]
            have hh := high_of_holds clean h h'
            let ii := ArenaView.atomicIndex (val (eval ρ idx)) off
            let vw := ρ.mem[v.toNat]
            let old := vw.readMasked .w64 true ii 0
            let a' := ρ.mem.set! v.toNat (vw.writeMasked .w64 ii 0 (op.apply old (val (eval ρ x))))
            let r' := wr r d old
            have hfs' := factsHold_wr_keepAcrossDef (filterFacts_sound (fs := litsOnly fs) (fun j => (h j).1)) d old
            obtain ⟨h1, h2⟩ := restartFacts r' a' hh hfs'
            exact ih.1 id b f g hints (pc+1) r' u u' frs frs' ⟨r', u, a'⟩
              (startTable scalar (keepAcrossDef d (filterFacts t.lo (litsOnly fs)))) _ sn k
              hm hn aEq all hf hg ((wr_size ..).trans sz) (by rw [wr_size]; exact hbd)
              (by intro sc j; simp [startTable, sc]) h1 h2 hstk next
          · rfl
        | atomicFence =>
          simp only [perform, resume]
          have hh := high_of_holds clean h h'
          have hfs' := filterFacts_sound (fs := litsOnly fs) (fun j => (h j).1)
          obtain ⟨h1, h2⟩ := restartFacts r ρ.mem hh hfs'
          exact ih.1 id b f g hints (pc+1) r u u' frs frs' ⟨r, u, ρ.mem⟩ (startTable scalar (filterFacts t.lo (litsOnly fs))) _ sn k
            hm hn aEq all hf hg sz hbd (by intro sc j; simp [startTable, sc]) h1 h2 hstk next
        | atomicOr v x =>
          simp only [perform]
          split
          · simp only [resume]
            have hh := high_of_holds clean h h'
            have hfs' := filterFacts_sound (fs := litsOnly fs) (fun j => (h j).1)
            let a' := ρ.mem.set! v.toNat (ρ.mem[v.toNat].atomicOr64 (val (eval ρ x)))
            obtain ⟨h1, h2⟩ := restartFacts r a' hh hfs'
            exact ih.1 id b f g hints (pc+1) r u u' frs frs' ⟨r, u, a'⟩ (startTable scalar (filterFacts t.lo (litsOnly fs))) _ sn k
              hm hn aEq all hf hg sz hbd (by intro sc j; simp [startTable, sc]) h1 h2 hstk next
          · rfl
        | call d c o cnt =>
          obtain ⟨canCall, cont⟩ := Bool.and_eq_true_iff.mp next
          have hh := high_of_holds clean h h'
          have hfr : StackRel m n scalar entryStart (⟨id, b, pc+1, d, r, u⟩ :: frs)
              (⟨id, b, pc+1, d, r, u'⟩ :: frs') :=
            .opt hm hn hf hg sz aEq all hbd hh k cont hstk
          simp only [perform, ← same_args aEq, gt_iff_lt]
          cases hxs : f.getArgs o cnt with
          | none =>
            by_cases hc : c.toNat < m.funcs.size
            · have hc' : c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
              simp only [hc, hc', ↓reduceDIte]
              split <;> split <;> rfl
            · have hc' : ¬ c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
              simp only [hc, hc', ↓reduceDIte]; rfl
          | some xs =>
            have hdisp := call_dispatch modOk ih canCall c xs r u u' hh _ _ hfr ρ.mem sn
            by_cases hc : c.toNat < m.funcs.size
            · have hc' : c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
              simp only [hc, hc', ↓reduceDIte] at hdisp ⊢
              by_cases hcb : 0 < m.funcs[c.toNat].blocks.size
              · by_cases hcb' : 0 < n.funcs[c.toNat].blocks.size
                · simp only [hcb, hcb', ↓reduceDIte, ↓reduceIte,
                    getElem!_pos m.funcs[c.toNat].blocks 0 hcb, getElem!_pos n.funcs[c.toNat].blocks 0 hcb'] at hdisp ⊢
                  simpa only [] using hdisp
                · simp only [hcb, hcb', ↓reduceDIte, ↓reduceIte,
                    getElem!_pos m.funcs[c.toNat].blocks 0 hcb] at hdisp ⊢
                  simpa only [] using hdisp
              · by_cases hcb' : 0 < n.funcs[c.toNat].blocks.size
                · simp only [hcb, hcb', ↓reduceDIte, ↓reduceIte,
                    getElem!_pos n.funcs[c.toNat].blocks 0 hcb'] at hdisp ⊢
                  simpa only [] using hdisp
                · simp only [hcb, hcb', ↓reduceDIte, ↓reduceIte] at hdisp ⊢; exact hdisp
            · have hc' : ¬ c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
              simp only [hc, hc', ↓reduceDIte]; rfl
        | tailCall c o cnt =>
          have hh := high_of_holds clean h h'
          simp only [perform, ← same_args aEq]
          cases hxs : f.getArgs o cnt with
          | none =>
            by_cases hc : c.toNat < m.funcs.size
            · have hc' : c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
              simp only [hc, hc', ↓reduceDIte]
              split <;> split <;> rfl
            · have hc' : ¬ c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
              simp only [hc, hc', ↓reduceDIte]; rfl
          | some xs =>
            have hdisp := call_dispatch modOk ih next c xs r u u' hh frs frs' hstk ρ.mem sn
            by_cases hc : c.toNat < m.funcs.size
            · have hc' : c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
              simp only [hc, hc', ↓reduceDIte] at hdisp ⊢
              simpa only [] using hdisp
            · have hc' : ¬ c.toNat < n.funcs.size := modOk.sizeEq ▸ hc
              simp only [hc, hc', ↓reduceDIte]; rfl
        | table idx off count d =>
          dsimp only at next
          cases he : f.getTable off count with
          | none => rw [he] at next; contradiction
          | some ts =>
            rw [he] at next
            obtain ⟨ht,edges⟩ := Bool.and_eq_true_iff.mp next
            let tgt := tableTarget ts d (val (eval ρ idx))
            have mem : tgt ∈ d :: ts := by
              unfold tgt tableTarget
              cases hx : ts[(val (eval ρ idx)).toNat]? with
              | none => exact List.mem_cons_self
              | some _ => exact List.mem_cons_of_mem _ (List.mem_of_getElem? hx)
            have he' := List.all_eq_true.mp edges _ mem
            unfold tableEdgeOk at he'
            split at he' <;> try contradiction
            rename_i hf'
            split at he' <;> try contradiction
            rename_i hg'
            split at he' <;> try contradiction
            rename_i hh
            simp only [Bool.and_eq_true, beq_iff_eq] at he'
            obtain ⟨⟨⟨⟨hb0,pc'⟩,hp⟩,hq⟩,hc⟩ := he'
            simp only [perform, he, beq_iff_eq.mp ht,
              show tableTarget ts d (val (eval ρ idx)) = tgt from rfl,
              hf', hg', ↓reduceDIte, hp, hq, beq_self_eq_true, ↓reduceIte, ← pc', resume]
            obtain ⟨j,hj⟩ := at_block all tgt.toNat hf' hh
            have start : (scalar || (entryStart && (tgt.toNat == 0))) = scalar := by
              cases scalar
              · cases entryStart
                · rfl
                · simp at hb0
                  simp
                  exact fun eq => hb0 (UInt16.toNat_inj.mp eq)
              · rfl
            rw [start] at hj
            obtain ⟨h1,h2⟩ := restartFacts r ρ.mem (high_of_holds clean h h')
              (factsCheck_sound (fun j => (h j).1) hc)
            exact ih.1 id tgt f g hints _ r u u' frs frs' ⟨r,u,ρ.mem⟩ _ _ sn j hm hn aEq all hf' hg' sz hbd
              (by intro hs i; simp [startTable,hs]) h1 h2 hstk hj
        | branch c yes no =>
          obtain ⟨ht,hf'⟩ := Bool.and_eq_true_iff.mp next
          simp only [perform]
          split
          · exact jump_sound hm hn aEq all ih.1 r u u' frs frs' sn yes sz hbd h (high_of_holds clean h h') hstk ht
          · exact jump_sound hm hn aEq all ih.1 r u u' frs frs' sn no sz hbd h (high_of_holds clean h h') hstk hf'
    · exact exact_step modOk ih

/-- Untrusted dominator-based entry-fact hint generator for `Strict.checkFunc`.
    Bounds symbolic nesting depth so `replay` never expands exponential `Expr` trees.
    Soundness of `checkFunc` does NOT depend on this function's correctness! -/
private def recordFactBounded (st : BlockFacts × List (VReg × Nat)) (s : SinterSlot) :
    BlockFacts × List (VReg × Nat) :=
  let (fs, depths) := st
  if fs.length ≥ 12 then st else
  let dep (r : VReg) : Nat := (depths.lookup r).getD 0
  match s with
  | .const64 _ d v => ((d, .lit v) :: fs, (d, 0) :: depths)
  | .mov _ d x =>
    let dx := dep x
    if dx < 3 then ((d, .copy x) :: fs, (d, dx) :: depths) else st
  | .alu op d x y =>
    let dp := max (dep x) (dep y) + 1
    if dp ≤ 2 then ((d, .bin op x y) :: fs, (d, dp) :: depths) else st
  | .aluImm op d x y =>
    let dp := dep x + 1
    if dp ≤ 2 then ((d, .imm op x y) :: fs, (d, dp) :: depths) else st
  | _ => st

def inferBlockFacts (fn : SinterFunc) : Array BlockFacts :=
  match splitBlockSlices fn with
  | none => Array.replicate fn.blocks.size []
  | some bSlices =>
    let dom := computeDomInfoFromSlices fn fn.blocks.size bSlices
    let (entryHints, _) := (List.range fn.blocks.size).foldl
      (init := ((Array.empty : Array BlockFacts), (Array.empty : Array (BlockFacts × List (VReg × Nat)))))
      fun (hintsAcc, exits) bi =>
        let (prevFs, prevDep) := match dom.domParent[bi]! with
          | some d => exits[d]?.getD ([], [])
          | none => ([], [])
        let blk := fn.blocks[bi]!
        let (facts, deps) := match dom.singleFwd[bi]! with
          | some (_, o, c) =>
            let params := (fn.getArgs blk.paramsOff blk.paramsCnt).getD []
            let args := (fn.getArgs o c).getD []
            (params.zip args).foldl (init := (prevFs, prevDep)) fun (fs, dp) (d, x) =>
              let dx := (dp.lookup x).getD 0
              if dx < 3 then ((d, .copy x) :: fs, (d, dx) :: dp) else (fs, dp)
          | none => (prevFs, prevDep)
        let exitState := (bSlices[bi]!).foldl recordFactBounded (facts, deps)
        (hintsAcc.push facts, exits.push exitState)
    entryHints

def checkFunc (scalar entryStart : Bool) (f g : SinterFunc) : Bool :=
  let emptyHints := Array.replicate f.blocks.size []
  checkFuncWith scalar entryStart f g emptyHints ||
  checkFuncWith scalar entryStart f g (inferBlockFacts f)

def checkModuleWith (scalar entryStart : Bool) (m n : SinterModule) : Bool :=
  m.entryFunc == n.entryFunc &&
  m.funcs.size == n.funcs.size &&
  (!entryStart || scalar || m.funcs.size ≤ 1) &&
  (List.range m.funcs.size).all fun i =>
    if h1 : i < m.funcs.size then
      if h2 : i < n.funcs.size then
        let f := m.funcs[i]
        let g := n.funcs[i]
        (funcEq f g && (!scalar || fnHasNoHiWrite f)) || checkFunc scalar entryStart f g
      else false
    else false

def checkModule (m n : SinterModule) : Bool :=
  let isSingle := m.funcs.size == 1
  if !isSingle then
    checkModuleWith false false m n || checkModuleWith true false m n
  else
    checkModuleWith true true m n || checkModuleWith false true m n ||
    checkModuleWith false false m n

private theorem modOk_of_checkModuleWith {m n : SinterModule} {scalar entryStart : Bool}
    (ok : checkModuleWith scalar entryStart m n = true) :
    m.entryFunc = n.entryFunc ∧ ModOk m n scalar entryStart := by
  unfold checkModuleWith at ok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', List.all_eq_true] at ok
  obtain ⟨⟨⟨he, hsz⟩, hsingle⟩, hall⟩ := ok
  refine ⟨he, ⟨hsz, ?_, ?_⟩⟩
  · intro hent hsc
    rcases hsingle with (h1 | h2) | h3
    · rw [hent] at h1; contradiction
    · rw [hsc] at h2; contradiction
    · exact h3
  · intro i hm hn
    have hi := hall i (List.mem_range.mpr hm)
    simp only [hm, hn, ↓reduceDIte, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hi
    rcases hi with ⟨heq, hnh⟩ | hcf
    · refine .inl ⟨funcEq_eq heq, fun hsc => fnHasNoHiWrite_imp_noHiWriteFn (hnh.resolve_left (by simp [hsc]))⟩
    · unfold checkFunc at hcf
      rcases Bool.or_eq_true_iff.mp hcf with h1 | h2
      · exact .inr ⟨_, h1⟩
      · exact .inr ⟨_, h2⟩

theorem module_sound_of_modOk {m n : SinterModule} {scalar entryStart : Bool}
    (idEq : m.entryFunc = n.entryFunc) (modOk : ModOk m n scalar entryStart)
    (fuel : Nat) (args : List UInt64) (a : Memory) :
    evalModule fuel n args a = evalModule fuel m args a := by
  unfold evalModule
  rw [← idEq]
  by_cases hm : m.entryFunc.toNat < m.funcs.size
  · have hn : m.entryFunc.toNat < n.funcs.size := modOk.sizeEq ▸ hm
    rcases modOk.funcsOk m.entryFunc.toNat hm hn with ⟨eq, nh⟩ | ⟨hints, hok⟩
    · simp only [hm, hn, ↓reduceDIte, ← eq]
      by_cases hf : 0 < m.funcs[m.entryFunc.toNat].blocks.size
      · simp only [hf, ↓reduceDIte]
        cases m.funcs[m.entryFunc.toNat].getArgs
            (m.funcs[m.entryFunc.toNat].blocks[0]).paramsOff
            (m.funcs[m.entryFunc.toNat].blocks[0]).paramsCnt with
        | none => rfl
        | some xs =>
          by_cases arity : (xs.length == args.length) = true <;>
            simp only [arity, Bool.false_eq_true, ↓reduceIte]
          · exact (lockstep modOk fuel).2 m.entryFunc 0 _ _ #[] #[] [] [] a [] hm hn eq nh
              ⟨Nat.zero_le _, Nat.zero_le _⟩ (fun _ => ⟨rfl, fun _ => rfl⟩) .nil
      · simp only [hf, ↓reduceDIte]
    · unfold checkFuncWith at hok
      split at hok <;> try contradiction
      rename_i hf
      split at hok <;> try contradiction
      rename_i hg
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      obtain ⟨⟨⟨⟨sz, hargs⟩, pc⟩, params⟩, allFast⟩ := hok
      have all := checkBlocksFast_sound allFast
      have hszHints : hints.size = m.funcs[m.entryFunc.toNat].blocks.size := by
        unfold checkBlocks at all; simp only [Bool.and_eq_true, beq_iff_eq] at all; exact all.1.1
      have h0Hints : hints[0]'(by omega) = [] := by
        unfold checkBlocks at all; simp only [Bool.and_eq_true] at all
        have h0 := all.1.2
        rw [Array.getElem?_eq_getElem (by omega)] at h0
        cases heq : hints[0]'(by omega) <;> simp [heq] at h0; rfl
      obtain ⟨k, hk⟩ := at_block all 0 hf (by omega)
      simp only [beq_self_eq_true, Bool.and_true, h0Hints] at hk
      simp only [hm, hn, hf, hg, ↓reduceDIte, ← sz, ← pc, ← params]
      cases m.funcs[m.entryFunc.toNat].getArgs
          (m.funcs[m.entryFunc.toNat].blocks[0]).paramsOff
          (m.funcs[m.entryFunc.toNat].blocks[0]).paramsCnt with
      | none => rfl
      | some xs =>
        by_cases arity : (xs.length == args.length) = true <;>
          simp only [arity, Bool.false_eq_true, ↓reduceIte]
        · let r := bind (Array.replicate m.funcs[m.entryFunc.toNat].numRegs.toNat 0) xs args
          have h1 : Holds ⟨r,#[],a⟩ (startTable (scalar || entryStart) []) r #[] := by
            intro i
            cases scalar <;> cases entryStart <;> refine ⟨rfl, ?_⟩ <;> simp [startTable, eval, rd]
          have hcl : Clean scalar (startTable (scalar || entryStart) []) := by
            intro hs i; simp [startTable, hs]
          exact (lockstep modOk fuel).1 m.entryFunc 0 _ _ hints _ r #[] #[] [] [] ⟨r,#[],a⟩
            (startTable (scalar || entryStart) []) [] [] k ⟨hm, rfl⟩ ⟨hn, rfl⟩ (byteArrayEq_eq hargs)
            all hf hg (by simp [r, bind_size]) ⟨Nat.zero_le _, Nat.zero_le _⟩ hcl h1 h1 .nil hk
  · have hn : ¬ m.entryFunc.toNat < n.funcs.size := modOk.sizeEq ▸ hm
    simp only [hm, hn, ↓reduceDIte]

theorem module_sound_with {m n : SinterModule} {scalar entryStart : Bool}
    (ok : checkModuleWith scalar entryStart m n = true) (fuel : Nat) (args : List UInt64) (a : Memory) :
    evalModule fuel n args a = evalModule fuel m args a := by
  obtain ⟨idEq, modOk⟩ := modOk_of_checkModuleWith ok
  exact module_sound_of_modOk idEq modOk fuel args a

theorem module_sound {m n : SinterModule}
    (ok : checkModule m n = true) (fuel : Nat) (args : List UInt64) (a : Memory) :
    evalModule fuel n args a = evalModule fuel m args a := by
  unfold checkModule at ok
  dsimp only at ok
  split at ok
  · rcases Bool.or_eq_true_iff.mp ok with h | h
    · exact module_sound_with h fuel args a
    · exact module_sound_with h fuel args a
  · simp only [Bool.or_eq_true] at ok
    rcases ok with (h | h) | h
    · exact module_sound_with h fuel args a
    · exact module_sound_with h fuel args a
    · exact module_sound_with h fuel args a

/-- Single-pass verified per-function AEGraph application.
    Single-function modules use full `checkModule` (including entry-start upper-lane
    facts); multi-function modules verify each modified procedure once via `checkFunc`
    and keep any rejected procedure untouched (`ModOk` holds by construction). -/
def applyChecked (src : SinterModule) : SinterModule :=
  if src.funcs.size == 1 then
    let opt0 := (optimizeAeGraph src).1
    if checkModule src opt0 then opt0 else src
  else
    let sc := src.funcs.toList.all fnHasNoHiWrite
    let fs := src.funcs.toList.map fun f =>
      let g := (optimizeFuncAeWith sc false f).1
      if funcEq f g then f
      else if checkFunc sc false f g then g
      else f
    { src with funcs := fs.toArray }

theorem applyChecked_sound (src : SinterModule) (fuel : Nat) (args : List UInt64) (a : Memory) :
    evalModule fuel (applyChecked src) args a = evalModule fuel src args a := by
  unfold applyChecked
  split
  · dsimp only
    split
    · next h => exact module_sound h fuel args a
    · rfl
  · dsimp only
    let sc := src.funcs.toList.all fnHasNoHiWrite
    let step : SinterFunc → SinterFunc := fun f =>
      let g := (optimizeFuncAeWith sc false f).1
      if funcEq f g then f
      else if checkFunc sc false f g then g
      else f
    have hmod : ModOk src { src with funcs := (src.funcs.toList.map step).toArray } sc false := by
      refine ⟨by simp, by intro h; contradiction, ?_⟩
      intro i hm hn
      have hget : ({ src with funcs := (src.funcs.toList.map step).toArray }.funcs)[i] =
          step src.funcs[i] := by simp
      rw [hget]
      dsimp only [step]
      split
      · refine .inl ⟨rfl, fun hsc => ?_⟩
        have hmem : src.funcs[i] ∈ src.funcs.toList := Array.getElem_mem_toList hm
        exact fnHasNoHiWrite_imp_noHiWriteFn (List.all_eq_true.mp hsc src.funcs[i] hmem)
      · split
        · next hcf =>
          unfold checkFunc at hcf
          rcases Bool.or_eq_true_iff.mp hcf with h1 | h2
          · exact .inr ⟨_, h1⟩
          · exact .inr ⟨_, h2⟩
        · refine .inl ⟨rfl, fun hsc => ?_⟩
          have hmem : src.funcs[i] ∈ src.funcs.toList := Array.getElem_mem_toList hm
          exact fnHasNoHiWrite_imp_noHiWriteFn (List.all_eq_true.mp hsc src.funcs[i] hmem)
    exact module_sound_of_modOk (m := src) (n := { src with funcs := (src.funcs.toList.map step).toArray })
      rfl hmod fuel args a

end Strict

/-- The trace checker plus an independent decoded whole-module value check
    supporting multi-function calls, tail calls, wide arithmetic, atomics,
    SIMD, and jump tables. Unchanged procedures are verified in O(1). -/
def checkAeRewriteStrict (src opt : SinterModule) (trace : AeModTrace) : Bool :=
  checkAeRewrite src opt trace && Strict.checkModule src opt

/-- Complete outcome equality, including snapshots, traps, memory and
    exhaustion of fuel. Neither valid inputs nor sufficient fuel are assumed. -/
theorem checkAeRewrite_evalModule_sound (src opt : SinterModule) (trace : AeModTrace)
    (fuel : Nat) (args : List UInt64) (arenas : Array ArenaView)
    (ok : checkAeRewriteStrict src opt trace = true) :
    evalModule fuel opt args arenas = evalModule fuel src args arenas :=
  Strict.module_sound (Bool.and_eq_true_iff.mp ok).2 fuel args arenas

theorem tooth_strict_upper_word_refused :
    checkAeRewriteStrict upperWordExample upperWordBuggyOpt upperWordBuggyTrace = false := by
  decide +kernel

theorem upperWordExample_opt_strict :
    checkAeRewriteStrict upperWordExample (optimizeAeGraph upperWordExample).1
      (optimizeAeGraph upperWordExample).2 = true := by decide +kernel

theorem upperWordExample_universal_equiv (fuel : Nat) (x : UInt64) (a : Array ArenaView) :
    evalModule fuel (optimizeAeGraph upperWordExample).1 [x] a =
    evalModule fuel upperWordExample [x] a :=
  checkAeRewrite_evalModule_sound _ _ _ _ _ _ upperWordExample_opt_strict

theorem sampleDomPropMod_strict :
    checkAeRewriteStrict sampleDomPropMod (optimizeAeGraph sampleDomPropMod).1
      (optimizeAeGraph sampleDomPropMod).2 = true := by decide +kernel

theorem sampleDomPropMod_universal_equiv (fuel : Nat) (x : UInt64) (a : Array ArenaView) :
    evalModule fuel (optimizeAeGraph sampleDomPropMod).1 [x] a =
    evalModule fuel sampleDomPropMod [x] a :=
  checkAeRewrite_evalModule_sound _ _ _ _ _ _ sampleDomPropMod_strict

theorem sampleAeSrcMod_strict :
    checkAeRewriteStrict sampleAeSrcMod (optimizeAeGraph sampleAeSrcMod).1
      (optimizeAeGraph sampleAeSrcMod).2 = true := by decide +kernel

theorem sampleAeSrcMod_universal_equiv (x : UInt64) (a : ArenaView) :
    evalModule 16 (optimizeAeGraph sampleAeSrcMod).1 [x] #[a] =
    evalModule 16 sampleAeSrcMod [x] #[a] :=
  checkAeRewrite_evalModule_sound _ _ _ _ _ _ sampleAeSrcMod_strict

/-- The optimizer coalesces the masks here. It does not propagate that
    equality into the two different address registers in this trace. -/
theorem sampleAeSrcMod_trace :
    (optimizeAeGraph sampleAeSrcMod).2.funcs[0]!.steps =
      #[.id, .alg (.maskCoalesce64 255 65535), .id, .id, .id, .id] := rfl

theorem sampleAeSrcMod_result (x : UInt64) (a : ArenaView) :
    let v := a.readMasked .w64 true (x &&& 255) 0
    evalModule 16 (optimizeAeGraph sampleAeSrcMod).1 [x] #[a] = some (.returned (v+v) #[a] []) := by
  rw [sampleAeSrcMod_universal_equiv]
  have h : evalModule 16 sampleAeSrcMod [x] #[a] = some (.returned
      (a.readMasked .w64 true ((x &&& 255) &&& 65535) 0 +
       a.readMasked .w64 true (x &&& 255) 0) #[a] []) := by
    change runSteps 16 sampleAeSrcMod
      (Strict.state 0 0 0 #[x,0,0,0,0,0,0] #[] [] #[a] []) = _
    have id0 : sampleAeSrcMod.entryFunc = 0 := rfl
    have h0 : sampleAeSrcMod.funcs[0].getSlot? 0 = some (.aluImm .and64 2 0 255) := rfl
    have h1 : sampleAeSrcMod.funcs[0].getSlot? 1 = some (.aluImm .and64 3 2 65535) := rfl
    have h2 : sampleAeSrcMod.funcs[0].getSlot? 2 = some (.sliceLoad .w64 true 4 0 3 1 0) := rfl
    have h3 : sampleAeSrcMod.funcs[0].getSlot? 3 = some (.sliceLoad .w64 true 5 0 2 1 0) := rfl
    have h4 : sampleAeSrcMod.funcs[0].getSlot? 4 = some (.alu .add64 6 4 5) := rfl
    have h5 : sampleAeSrcMod.funcs[0].getSlot? 5 = some (.ret .i64 6 1) := rfl
    have hf : 0 < sampleAeSrcMod.funcs.size := by decide
    have hb : 0 < sampleAeSrcMod.funcs[0].blocks.size := by decide +revert
    have hw : (MemWidth.w64 == MemWidth.w128) = false := rfl
    have hv : 0 < #[a].size := by simp
    simp only [runSteps, stepState, Strict.state, id0, UInt16.toNat_zero, hf, hb, ↓reduceDIte,
      UInt32.reduceToNat, UInt32.reduceAdd, h0,h1,h2,h3,h4,h5, hv, hw, Bool.false_eq_true, ↓reduceIte,
      evalAlu]
    rfl
  rw [h, uint64_and_assoc]
  rfl

/-- The two loads really use the same register here. Exercise load GVN,
    canonical substitution into addition, and a following token change. -/
def doubleWord : SinterModule :=
  { entryFunc := 0, funcs := #[SinterFunc.ofSlots "double_word" 1 .i64
    #[.i64,.tok,.i64,.i64,.i64,.tok]
    #[{ startOp := 0, endOp := 5, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.sliceLoad .w64 true 2 0 0 1 0,
      .sliceLoad .w64 true 3 0 0 1 0,
      .alu .add64 4 2 3,
      .sliceStore .w64 5 0 0 4 1 0,
      .ret .i64 4 5] #[0]] }

theorem doubleWord_strict :
    (optimizeAeGraph doubleWord).2.funcs[0]!.steps[1]! = .tokLoadGvn 0 ∧
    checkAeRewriteStrict doubleWord (optimizeAeGraph doubleWord).1
      (optimizeAeGraph doubleWord).2 = true := by decide +kernel

theorem doubleWord_result (x : UInt64) (a : ArenaView) :
    let v := a.readMasked .w64 true x 0
    evalModule 5 (optimizeAeGraph doubleWord).1 [x] #[a] =
      some (.returned (v+v) #[a.writeMasked .w64 x 0 (v+v)] []) := by
  rw [checkAeRewrite_evalModule_sound _ _ _ _ _ _ doubleWord_strict.2]
  change runSteps 5 doubleWord (Strict.state 0 0 0 #[x,0,0,0,0,0] #[] [] #[a] []) = _
  have h : doubleWord.entryFunc = 0 := rfl
  have h0 : doubleWord.funcs[0].getSlot? 0 = some (.sliceLoad .w64 true 2 0 0 1 0) := rfl
  have h1 : doubleWord.funcs[0].getSlot? 1 = some (.sliceLoad .w64 true 3 0 0 1 0) := rfl
  have h2 : doubleWord.funcs[0].getSlot? 2 = some (.alu .add64 4 2 3) := rfl
  have h3 : doubleWord.funcs[0].getSlot? 3 = some (.sliceStore .w64 5 0 0 4 1 0) := rfl
  have h4 : doubleWord.funcs[0].getSlot? 4 = some (.ret .i64 4 5) := rfl
  have hf : 0 < doubleWord.funcs.size := by decide
  have hb : 0 < doubleWord.funcs[0].blocks.size := by decide +revert
  have hw : (MemWidth.w64 == MemWidth.w128) = false := rfl
  have hv : 0 < #[a].size := by simp
  simp only [runSteps, stepState, Strict.state, h, UInt16.toNat_zero, hf, hb, ↓reduceDIte,
    UInt32.reduceToNat, UInt32.reduceAdd, h0,h1,h2,h3,h4, hv, hw, Bool.false_eq_true, ↓reduceIte,
    evalAlu]
  rfl

theorem tooth_strict_load_across_store :
    checkAeRewriteStrict sampleIllegalAcrossStoreSrc sampleIllegalAcrossStoreOpt
      sampleIllegalAcrossStoreTrace = false := by decide +kernel

/-- A pair producer really can have a nonzero upper word. Duplicating it
    with a vector move preserves both halves. -/
def pairGvn : SinterModule :=
  { entryFunc := 0, funcs := #[SinterFunc.ofSlots "pair_gvn" 1 .i64
    #[.i64,.tok,.v128,.v128,.i64]
    #[{ startOp := 0, endOp := 4, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.fpSimd FpSimdOp.v128FromPair64.code 2 0 0 noReg 0,
      .fpSimd FpSimdOp.v128FromPair64.code 3 0 0 noReg 0,
      .fpSimd FpSimdOp.v128Extract64.code 4 3 noReg noReg 1,
      .ret .i64 4 1] #[0]] }

theorem pairGvn_strict :
    (optimizeAeGraph pairGvn).2.funcs[0]!.steps[1]! = .pureGvn 0 ∧
    checkAeRewriteStrict pairGvn (optimizeAeGraph pairGvn).1
      (optimizeAeGraph pairGvn).2 = true := by decide +kernel

/-- A scalar loop copies the decremented argument back to its own header.
    Its observation records the register file on each iteration. -/
def observedLoop : SinterModule :=
  { entryFunc := 0, funcs := #[SinterFunc.ofSlots "observed_loop" 1 .i64
    #[.i64,.tok,.i64,.tok,.i64,.i64,.i64,.tok]
    #[{ startOp := 0, endOp := 1, paramsOff := 0, paramsCnt := 1, tokParam := 1 },
      { startOp := 1, endOp := 5, paramsOff := 1, paramsCnt := 1, tokParam := 3 },
      { startOp := 5, endOp := 6, paramsOff := 4, paramsCnt := 1, tokParam := 7 }]
    #[.br 1 0 1 1,
      .observePt 27 3,
      .aluImm .add64 4 2 0,
      .aluImm .sub64 5 4 1,
      .brCond 4 1 2 1 2 3 1 3,
      .ret .i64 6 7] #[0,2,5,4,6]] }

theorem observedLoop_strict :
    (optimizeAeGraph observedLoop).2.funcs[0]!.steps[2]! = .alg .add64ZeroR ∧
    checkAeRewriteStrict observedLoop (optimizeAeGraph observedLoop).1
      (optimizeAeGraph observedLoop).2 = true := by decide +kernel

theorem observedLoop_equiv (fuel : Nat) (x : UInt64) (a : Array ArenaView) :
    evalModule fuel (optimizeAeGraph observedLoop).1 [x] a =
      evalModule fuel observedLoop [x] a :=
  checkAeRewrite_evalModule_sound _ _ _ _ _ _ observedLoop_strict.2

/-- The representative lives above a diamond. A move in the entry
    block also has to be canonicalized to recognize the expression. -/
def diamond : SinterModule :=
  { entryFunc := 0, funcs := #[SinterFunc.ofSlots "diamond" 1 .i64
    #[.i64,.tok,.i64,.i64,.tok,.tok,.tok,.i64]
    #[{ startOp := 0, endOp := 3, paramsOff := 0, paramsCnt := 1, tokParam := 1 },
      { startOp := 3, endOp := 4, paramsOff := 1, paramsCnt := 0, tokParam := 4 },
      { startOp := 4, endOp := 5, paramsOff := 1, paramsCnt := 0, tokParam := 5 },
      { startOp := 5, endOp := 7, paramsOff := 1, paramsCnt := 0, tokParam := 6 }]
    #[.mov .i64 2 0, .alu .mul64 3 0 0, .brCond 0 1 1 0 2 1 0 1,
      .br 3 1 0 4, .br 3 1 0 5, .alu .mul64 7 2 0, .ret .i64 7 6] #[0]] }

set_option maxRecDepth 65536 in
theorem diamond_strict :
    (optimizeAeGraph diamond).2.funcs[0]!.steps[5]! = .pureGvn 1 ∧
    (optimizeAeGraph diamond).1.funcs[0]!.getSlot? 5 = some (.mov .i64 7 3) ∧
    checkAeRewriteStrict diamond (optimizeAeGraph diamond).1
      (optimizeAeGraph diamond).2 = true := by decide +kernel

theorem diamond_equiv (k : Nat) (xs : List UInt64) (a : Array ArenaView) :
    evalModule k (optimizeAeGraph diamond).1 xs a = evalModule k diamond xs a :=
  checkAeRewrite_evalModule_sound _ _ _ _ _ _ diamond_strict.2.2

/-- Multi-function module whose entry contains `.call` alongside a `v128` SIMD
    sibling (modeling `sweepSegmentFunc`): `optimizeAeGraph` optimizes the
    `.call`-bearing entry (mask coalescing + constant fold) and
    `checkAeRewriteStrict` verifies the whole module with zero bailout. -/
def multiCallSimd : SinterModule :=
  let simdFn := SinterFunc.ofSlots "simd_sibling" 1 .i64
    #[.i64, .tok, .v128, .i64]
    #[{ startOp := 0, endOp := 3, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.fpSimd FpSimdOp.v128FromPair64.code 2 0 0 noReg 0,
      .const64 .i64 3 1,
      .ret .i64 3 1] #[0]
  let entryFn := SinterFunc.ofSlots "caller_entry" 1 .i64
    #[.i64, .tok, .i64, .tok, .i64, .i64, .i64]
    #[{ startOp := 0, endOp := 5, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.call .i64 2 3 0 0 1 1,
      .const64 .i64 4 0,
      .aluImm .and64 5 2 0xFF,
      .aluImm .and64 6 5 0x0F,
      .ret .i64 6 3] #[0]
  { entryFunc := 1, funcs := #[simdFn, entryFn] }

set_option maxRecDepth 65536 in
theorem multiCallSimd_strict :
    (optimizeAeGraph multiCallSimd).2.funcs[1]!.steps[3]! = .alg (.maskCoalesce64 0xFF 0x0F) ∧
    (optimizeAeGraph multiCallSimd).1.funcs[1]!.getSlot? 3 = some (.aluImm .and64 6 2 0x0F) ∧
    checkAeRewriteStrict multiCallSimd (optimizeAeGraph multiCallSimd).1
      (optimizeAeGraph multiCallSimd).2 = true := by decide +kernel

theorem multiCallSimd_equiv (fuel : Nat) (x : UInt64) (a : Array ArenaView) :
    evalModule fuel (optimizeAeGraph multiCallSimd).1 [x] a =
      evalModule fuel multiCallSimd [x] a :=
  checkAeRewrite_evalModule_sound _ _ _ _ _ _ multiCallSimd_strict.2.2

private def scalarFolds : SinterModule :=
  { entryFunc := 0, funcs := #[SinterFunc.ofSlots "scalar_folds" 1 .i64
    #[.i64,.tok,.i64,.i64,.i64,.tok,.i64,.i64,.i64,.i64,.i64]
    #[⟨0,10,0,1,1⟩]
    #[.aluImm .add64 2 0 16, .aluImm .add64 4 0 24,
      .sliceLoad .w64 true 3 0 2 1 8, .sliceStore .w64 5 0 4 3 1 8,
      .aluImm .lshr64 6 3 1, .const64 .i64 9 130, .aluImm .shl64 7 6 1,
      .aluImm .or64 8 7 1, .alu .lshr64 10 8 9, .ret .i64 10 5] #[0]] }

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
theorem scalarFolds_strict :
    let (m,t) := optimizeAeGraph scalarFolds
    m.funcs[0]!.getSlot? 2 = some (.sliceLoad .w64 true 3 0 0 1 24) ∧
    m.funcs[0]!.getSlot? 3 = some (.sliceStore .w64 5 0 0 3 1 32) ∧
    m.funcs[0]!.getSlot? 7 = some (.aluImm .or64 8 3 1) ∧
    m.funcs[0]!.getSlot? 8 = some (.aluImm .lshr64 10 8 2) ∧
    checkAeRewriteStrict scalarFolds m t = true := by decide +kernel

end Sinter.Opt.AeGraph
