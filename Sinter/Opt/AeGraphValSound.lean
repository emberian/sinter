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

#trjitt_verify_axioms tooth_upper_word_mov_refused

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

#trjitt_verify_axioms maskCoalesce64_signed
#trjitt_verify_axioms maskCoalesce64
#trjitt_verify_axioms evalAlu_shl64_zero
#trjitt_verify_axioms evalAlu_lshr64_zero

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

def norm (op : AluOp) (x y : Expr) : Expr :=
  match x,y with
  | .num a, .num b =>
    match evalAlu op a b with
    | some v => .num v
    | none => .bin op x y
  | _, _ => simplify op x y

theorem norm_sound (ρ : Base) (op : AluOp) (x y : Expr) (a b : UInt64)
    (hx : eval ρ x = .ok a) (hy : eval ρ y = .ok b) :
    eval ρ (norm op x y) = alu op a b := by
  unfold norm
  split
  · simp only [eval, Except.ok.injEq] at hx hy
    subst_vars
    unfold alu
    split <;> simp_all [eval, alu, val]
  · exact simplify_sound ρ op x y a b hx hy

#trjitt_verify_axioms wr_size
#trjitt_verify_axioms rd_opt
#trjitt_verify_axioms rd_wr
#trjitt_verify_axioms rd_pad
#trjitt_verify_axioms rd_high
#trjitt_verify_axioms mask_sound
#trjitt_verify_axioms simplify_sound
#trjitt_verify_axioms norm_sound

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

abbrev Edge := UInt16 × UInt16 × UInt8

inductive Action where
  | set (d : VReg) (lo hi : Expr)
  | store (w : MemWidth) (v : UInt16) (idx lo hi : Expr) (off : UInt32)
  | observe (id : UInt32)
  | branch (c : Expr) (yes no : Edge)
  | table (index : Expr) (off count fallback : UInt16)
  | ret (x : Expr)
  | trap (code : UInt32)
  deriving DecidableEq

def optArg (f : VReg → Expr) (r : VReg) : Expr := if r == noReg then .num 0 else f r

def describe (t : Table) : SinterSlot → Option Action
  | .const64 _ d v => some (.set d (.num v) (.num 0))
  | .mov _ d x => some (.set d (t.lo x) (t.hi x))
  | .alu op d x y => some (.set d (norm op (t.lo x) (t.lo y)) (t.hi d))
  | .aluImm op d x i => some (.set d (norm op (t.lo x) (.num (signImm i))) (t.hi d))
  | .cmp cc k d x y => some (.set d (.cmp cc k (t.lo x) (t.lo y)) (t.hi d))
  | .select _ d c x y => some (.set d (.select (t.lo c) (t.lo x) (t.lo y))
                                       (.select (t.lo c) (t.hi x) (t.hi y)))
  | .viewLen d v _ => some (.set d (.len v) (t.hi d))
  | .sliceLoad w z d v i _ off =>
    some (.set d (.read w z v (t.lo i) off false)
      (if w == .w128 then .read w z v (t.lo i) off true else .num 0))
  | .fpSimd op d x y z i =>
    let e := Expr.fp op (t.lo x) (t.hi x) (optArg t.lo y) (optArg t.hi y)
      (optArg t.lo z) (optArg t.hi z) i
    some (.set d (e false) (e true))
  | .sliceStore w _ v i x _ off => some (.store w v (t.lo i) (t.lo x) (t.hi x) off)
  | .observePt id _ => some (.observe id)
  | .br b o c _ => some (.branch (.num 1) (b,o,c) (b,o,c))
  | .brTable i off n d _ => some (.table (t.lo i) off n d)
  | .brCond i b o c b' o' c' _ => some (.branch (t.lo i) (b,o,c) (b',o',c'))
  | .ret _ x _ => some (.ret (t.lo x))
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

def state (m : SinterModule) (b : UInt16) (pc : UInt32) (r u : Words) (a : Memory)
    (sn : List ObserveSnap) : ExecState :=
  { funcId := m.entryFunc, blkId := b, pc, regs := r, regsHi := u,
    frames := [], arenas := a, snaps := sn }

def bind (r : Words) (ds : List VReg) (vs : List UInt64) :=
  (ds.zip vs).foldl (fun rs (d,x) => wr rs d x) r

def bindHi (n : Nat) (u : Words) (ds : List VReg) (vs : List UInt64) :=
  (ds.zip vs).foldl (fun rs (d,x) => wr (pad n rs) d x) u

def jump (m : SinterModule) (f : SinterFunc) (r u : Words) (a : Memory)
    (sn : List ObserveSnap) (edge : Edge) : Option StepOutcome :=
  let (b,o,c) := edge
  if h : b.toNat < f.blocks.size then
    let blk := f.blocks[b.toNat]
    match f.getArgs o c, f.getArgs blk.paramsOff blk.paramsCnt with
    | some xs, some ys => some (.next (state m b blk.startOp
        (bind r ys (xs.map (rd r))) (bindHi r.size u ys (xs.map (rd u))) a sn))
    | _, _ => none
  else none

def perform (m : SinterModule) (f : SinterFunc) (b : UInt16) (pc : UInt32)
    (r u : Words) (ρ : Base) (sn : List ObserveSnap) (touch : Bool) :
    Action → Option StepOutcome
  | .set d x y =>
    match eval ρ x, eval ρ y with
    | .ok a, .ok h =>
      some (.next (state m b (pc+1) (wr r d a)
        (if touch then wr (pad r.size u) d h else u) ρ.mem sn))
    | .error code, _ | _, .error code => some (.trapped code ρ.mem sn)
  | .store w v i x y off =>
    if hv : v.toNat < ρ.mem.size then
      let view := ρ.mem[v.toNat]
      let idx := val (eval ρ i)
      let lo := val (eval ρ x)
      let view' := if w == .w128 then view.writeMasked128 idx off lo (val (eval ρ y))
                   else view.writeMasked w idx off lo
      some (.next (state m b (pc+1) r u (ρ.mem.set! v.toNat view') sn))
    else some (.trapped 2 ρ.mem sn)
  | .observe id =>
    some (.next (state m b (pc+1) r u ρ.mem (sn ++ [⟨id,m.entryFunc,b,pc,r⟩])))
  | .table i off count d =>
    match f.getTable off count with
    | none => none
    | some ts =>
      let tgt := tableTarget ts d (val (eval ρ i))
      if ht : tgt.toNat < f.blocks.size then
        let blk := f.blocks[tgt.toNat]
        if blk.paramsCnt == 0 then some (.next (state m tgt blk.startOp r u ρ.mem sn))
        else none
      else none
  | .branch c yes no =>
    jump m f r u ρ.mem sn (if val (eval ρ c) != 0 then yes else no)
  | .ret x => some (.returned (val (eval ρ x)) ρ.mem sn)
  | .trap c => some (.trapped c ρ.mem sn)

def Entry (m : SinterModule) (f : SinterFunc) : Prop :=
  ∃ h : m.entryFunc.toNat < m.funcs.size, m.funcs[m.entryFunc.toNat] = f

theorem step_sound {m : SinterModule} {f : SinterFunc} (hm : Entry m f)
    {b : UInt16} {pc : UInt32} {r u : Words} {ρ : Base} {t : Table} {s : SinterSlot}
    {act : Action} (sn : List ObserveSnap) (ht : Holds ρ t r u)
    (hb : b.toNat < f.blocks.size) (hs : f.getSlot? pc.toNat = some s)
    (ha : describe t s = some act) :
    stepState m (state m b pc r u ρ.mem sn) =
      perform m f b pc r u ρ sn (touchHi s) act := by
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
      | some v => some (StepOutcome.next (state m b (pc+1) (wr r d v) u ρ.mem sn))
      | none => some (.trapped 1 ρ.mem sn)) = _
    unfold alu
    cases evalAlu op (rd r x) (rd r y) <;> rfl
  case aluImm op d x i =>
    rw [perform, norm_sound _ _ _ _ _ (signImm i) (lo x) rfl, hi]
    change (match evalAlu op (rd r x) (signImm i) with
      | some v => some (StepOutcome.next (state m b (pc+1) (wr r d v) u ρ.mem sn))
      | none => some (.trapped 1 ρ.mem sn)) = _
    unfold alu
    cases evalAlu op (rd r x) (signImm i) <;> rfl
  case fpSimd op d x y z i =>
    simp only [perform, eval, optLo, optHi, lo, hi, val.eq_1, simd]
    let ev := evalFpSimdCode op (rd r x) (rd u x)
      (if y == noReg then 0 else rd r y) (if y == noReg then 0 else rd u y)
      (if z == noReg then 0 else rd r z) (if z == noReg then 0 else rd u z) i
    change (match ev with
      | some (a,h) => some (StepOutcome.next (state m b (pc+1) (wr r d a)
          (wr (pad r.size u) d h) ρ.mem sn))
      | none => some (.trapped 3 ρ.mem sn)) = _
    cases he : ev with
    | none => unfold ev at he; rw [he]
    | some p => obtain ⟨a,h⟩ := p; unfold ev at he; rw [he]; rfl
  case sliceLoad w z d v i tok off =>
    by_cases hv : v.toNat < ρ.mem.size
    · cases w <;> simp only [perform, eval, lo, val, load, hv, ↓reduceDIte, beq_self_eq_true, ↓reduceIte] <;> rfl
    · simp only [perform, eval, load, hv, ↓reduceDIte]
  case viewLen d v tok =>
    by_cases hv : v.toNat < ρ.mem.size <;>
      simp only [perform, eval, hi, hv, ↓reduceDIte] <;> rfl
  case select ty d c x y =>
    simp only [perform, eval, lo, hi, val]
    change some (StepOutcome.next (state m b (pc+1)
      (wr r d (if rd r c != 0 then rd r x else rd r y))
      (wr (pad r.size u) d (if rd r c != 0 then rd u x else rd u y)) ρ.mem sn)) = _
    cases (rd r c != 0) <;> rfl
  all_goals simp only [perform, eval, lo, hi, val] <;> rfl

#trjitt_verify_axioms holds_put
#trjitt_verify_axioms keep_hi
#trjitt_verify_axioms step_sound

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
  | [] => fun i => .input i false
  | (d,q) :: fs =>
    let lo := replay fs
    let rhs := q.expr lo
    fun i => if d = i then rhs else lo i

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
      dsimp only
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

def trackFacts (fs : BlockFacts) (s : SinterSlot) (d : VReg) (x : Expr) : BlockFacts :=
  match x with
  | .num v => (d, .lit v) :: fs
  | _ => recordFact fs s

def edgeOk (f g : SinterFunc) (scalar : Bool) (hints : Array BlockFacts) (t : Table) (e : Edge) : Bool :=
  let (b,o,c) := e
  if hf : b.toNat < f.blocks.size then
    if hg : b.toNat < g.blocks.size then
      if hh : b.toNat < hints.size then
        let p := f.blocks[b.toNat]
        let q := g.blocks[b.toNat]
        match f.getArgs o c, f.getArgs p.paramsOff p.paramsCnt with
        | some xs, some ys =>
          (scalar || b != 0) && p.startOp == q.startOp &&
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

def tableEdgeOk (f g : SinterFunc) (scalar : Bool) (hints : Array BlockFacts)
    (t : Table) (b : UInt16) : Bool :=
  if hf : b.toNat < f.blocks.size then
    if hg : b.toNat < g.blocks.size then
      if hh : b.toNat < hints.size then
        let p := f.blocks[b.toNat]
        let q := g.blocks[b.toNat]
        (scalar || b != 0) && p.startOp == q.startOp && p.paramsCnt == 0 &&
          q.paramsCnt == 0 && factsCheck t.lo hints[b.toNat]
      else false
    else false
  else false

def checkBlock (f g : SinterFunc) (scalar : Bool) (hints : Array BlockFacts)
    (fs : BlockFacts) : Nat → UInt32 → Table → Bool
  | 0, _, _ => false
  | k+1, pc, t =>
    match f.getSlot? pc.toNat, g.getSlot? pc.toNat with
    | some s, some o =>
      match describe t s, describe t o with
      | some a, some a' =>
        moveOk t s o && decide (a = a') &&
          match a with
          | .set d x y =>
            d.toNat < f.numRegs.toNat && (!scalar || decide (y = .num 0)) &&
              checkBlock f g scalar hints (trackFacts fs s d x) k (pc+1) (t.put d x y)
          | .store .. =>
            let fs' := filterFacts t.lo fs
            checkBlock f g scalar hints fs' k (pc+1) (startTable scalar fs')
          | .observe .. => checkBlock f g scalar hints fs k (pc+1) t
          | .table _ off n d =>
            match f.getTable off n with
            | none => false
            | some ts => g.getTable off n == some ts &&
                (d :: ts).all (tableEdgeOk f g scalar hints t)
          | .branch _ yes no =>
            edgeOk f g scalar hints t yes && edgeOk f g scalar hints t no
          | .ret .. | .trap .. => true
      | _, _ => false
    | _, _ => false

def checkBlocks (f g : SinterFunc) (scalar : Bool) (hints : Array BlockFacts) : Bool :=
  hints.size == f.blocks.size &&
  (match hints[0]? with | some [] => true | _ => false) &&
  (List.range f.blocks.size).all fun i =>
    if h : i < f.blocks.size then
      if hh : i < hints.size then
        let b := f.blocks[i]
        let fs := hints[i]
        checkBlock f g scalar hints fs (b.endOp.toNat - b.startOp.toNat) b.startOp
          (startTable (scalar || i == 0) fs)
      else false
    else false

theorem at_block {f g : SinterFunc} {scalar : Bool} {hints : Array BlockFacts}
    (ok : checkBlocks f g scalar hints = true)
    (i : Nat) (h : i < f.blocks.size) (hh : i < hints.size) :
    ∃ k, checkBlock f g scalar hints hints[i] k f.blocks[i].startOp
      (startTable (scalar || i == 0) hints[i]) = true := by
  unfold checkBlocks at ok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  have hi := ok.2 i (List.mem_range.mpr h)
  simp only [h, hh, ↓reduceDIte] at hi
  exact ⟨_,hi⟩

def resume (m : SinterModule) (fuel : Nat) : Option StepOutcome → Option StepOutcome
  | none => none
  | some (.next st) => runSteps fuel m st
  | some done => some done

def Sim (m n : SinterModule) (f g : SinterFunc) (scalar : Bool) (hints : Array BlockFacts)
    (fuel : Nat) : Prop :=
  ∀ (b : UInt16) (pc : UInt32) (r u u' : Words) (ρ : Base) (t : Table)
    (fs : BlockFacts) (sn : List ObserveSnap) (k : Nat),
    b.toNat < f.blocks.size → b.toNat < g.blocks.size → r.size = f.numRegs.toNat →
    Clean scalar t → Holds ρ t r u → Holds ρ t r u' →
    checkBlock f g scalar hints fs k pc t = true →
    runSteps fuel n (state n b pc r u' ρ.mem sn) = runSteps fuel m (state m b pc r u ρ.mem sn)

theorem jump_sound {m n : SinterModule} {f g : SinterFunc} {scalar : Bool}
    {hints : Array BlockFacts} {fuel : Nat}
    (all : checkBlocks f g scalar hints = true) (ih : Sim m n f g scalar hints fuel)
    {ρ : Base} {t : Table} (r u u' : Words) (sn : List ObserveSnap) (edge : Edge)
    (sz : r.size = f.numRegs.toNat) (ht : Holds ρ t r u)
    (hu : High scalar u u') (he : edgeOk f g scalar hints t edge = true) :
    resume n fuel (jump n g r u' ρ.mem sn edge) = resume m fuel (jump m f r u ρ.mem sn edge) := by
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
  obtain ⟨⟨⟨⟨⟨hb,pc⟩,hx'⟩,hy'⟩,valid⟩,hfc⟩ := he
  simp only [jump, hf, hg, ↓reduceDIte, hx, hy, hx', hy', ← pc, resume]
  obtain ⟨k,hk⟩ := at_block all b.toNat hf hh
  have start : (scalar || b.toNat == 0) = scalar := by
    cases scalar
    · simp at hb
      simp
      exact fun eq => hb (UInt16.toNat_inj.mp eq)
    · rfl
  rw [start] at hk
  have copy := high_copy hu r.size ys xs (by rw [sz]; exact valid)
  have postH := postEdge_holds (fun i => (ht i).1) ys xs (by rw [sz]; exact valid)
  have hfacts := factsCheck_sound postH hfc
  obtain ⟨h,h'⟩ := restartFacts (bind r ys (xs.map (rd r))) ρ.mem copy hfacts
  exact ih b _ _ _ _ ⟨bind r ys (xs.map (rd r)), bindHi r.size u ys (xs.map (rd u)), ρ.mem⟩
    (startTable scalar hints[b.toNat]) hints[b.toNat] sn k
    hf hg ((bind_size ..).trans sz)
    (by intro hs i; simp [startTable,hs]) h h' hk

theorem lockstep {m n : SinterModule} {f g : SinterFunc} {scalar : Bool}
    {hints : Array BlockFacts}
    (hm : Entry m f) (hn : Entry n g) (idEq : n.entryFunc = m.entryFunc)
    (all : checkBlocks f g scalar hints = true) (fuel : Nat) :
    Sim m n f g scalar hints fuel := by
  induction fuel with
  | zero => unfold Sim; intros; rfl
  | succ fuel ih =>
    intro b pc r u u' ρ t fs sn k hf hg sz clean h h' ok
    cases k with
    | zero => contradiction
    | succ k =>
      rw [checkBlock] at ok
      split at ok <;> try contradiction
      rename_i s o hs ho
      split at ok <;> try contradiction
      rename_i act act' ha ha'
      obtain ⟨hpair, next⟩ := Bool.and_eq_true_iff.mp ok
      have eq : act = act' := of_decide_eq_true (Bool.and_eq_true_iff.mp hpair).2
      subst act'
      rw [runSteps, runSteps, step_sound hn sn h' hg ho ha', step_sound hm sn h hf hs ha]
      change resume n fuel (perform n g b pc r u' ρ sn (touchHi o) act) =
             resume m fuel (perform m f b pc r u ρ sn (touchHi s) act)
      cases act with
      | ret | trap => rfl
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
            exact ih b (pc+1) _ _ _ ρ _ _ sn k hf hg ((wr_size ..).trans sz) clean'
              (holds_put ρ t r u d x y a v _ h hd ex ey (keep_hi ha))
              (holds_put ρ t r u' d x y a v _ h' hd ex ey (keep_hi ha')) cont
      | observe id =>
        simp only [perform, idEq, resume]
        exact ih b (pc+1) r u u' ρ t fs _ k hf hg sz clean h h' next
      | store w v idx lo hi off =>
        simp only [perform]
        split
        · have hh := high_of_holds clean h h'
          let view := ρ.mem[v.toNat]'(by assumption)
          let i := val (eval ρ idx)
          let x := val (eval ρ lo)
          let v' := if w == .w128 then view.writeMasked128 i off x (val (eval ρ hi))
                    else view.writeMasked w i off x
          have hfs' := filterFacts_sound (fs := fs) (fun j => (h j).1)
          obtain ⟨hr,hr'⟩ := restartFacts r (ρ.mem.set! v.toNat v') hh hfs'
          exact ih b (pc+1) r u u' _ _ _ sn k hf hg sz
            (by intro sc j; simp [startTable,sc]) hr hr' next
        · rfl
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
          obtain ⟨⟨⟨⟨hb,pc'⟩,hp⟩,hq⟩,hc⟩ := he'
          simp only [perform, he, beq_iff_eq.mp ht,
            show tableTarget ts d (val (eval ρ idx)) = tgt from rfl,
            hf', hg', ↓reduceDIte, hp, hq, beq_self_eq_true, ↓reduceIte, ← pc', resume]
          obtain ⟨j,hj⟩ := at_block all tgt.toNat hf' hh
          have start : (scalar || tgt.toNat == 0) = scalar := by
            cases scalar
            · simp at hb
              simp
              exact fun eq => hb (UInt16.toNat_inj.mp eq)
            · rfl
          rw [start] at hj
          obtain ⟨h1,h2⟩ := restartFacts r ρ.mem (high_of_holds clean h h')
            (factsCheck_sound (fun j => (h j).1) hc)
          exact ih tgt _ r u u' ⟨r,u,ρ.mem⟩ _ _ sn j hf' hg' sz
            (by intro hs i; simp [startTable,hs]) h1 h2 hj
      | branch c yes no =>
        obtain ⟨ht,hf'⟩ := Bool.and_eq_true_iff.mp next
        simp only [perform]
        split
        · exact jump_sound all ih r u u' sn yes sz h (high_of_holds clean h h') ht
        · exact jump_sound all ih r u u' sn no sz h (high_of_holds clean h h') hf'

#trjitt_verify_axioms high_of_holds
#trjitt_verify_axioms restartFacts
#trjitt_verify_axioms postEdge_holds
#trjitt_verify_axioms factsCheck_sound
#trjitt_verify_axioms filterFacts_sound
#trjitt_verify_axioms bind_size
#trjitt_verify_axioms high_copy
#trjitt_verify_axioms at_block
#trjitt_verify_axioms jump_sound
#trjitt_verify_axioms lockstep

/-- Untrusted dominator-based entry-fact hint generator for `Strict.checkEntry`.
    Soundness of `checkEntry` does NOT depend on this function's correctness! -/
def inferBlockFacts (fn : SinterFunc) : Array BlockFacts :=
  match splitBlockSlices fn with
  | none => Array.replicate fn.blocks.size []
  | some bSlices =>
    let dom := computeDomInfoFromSlices fn fn.blocks.size bSlices
    let (entryHints, _) := (List.range fn.blocks.size).foldl
      (init := ((Array.empty : Array BlockFacts), (Array.empty : Array BlockFacts)))
      fun (hintsAcc, exits) bi =>
        let prev := match dom.domParent[bi]! with
          | some d => exits[d]?.getD []
          | none => []
        let blk := fn.blocks[bi]!
        let facts := match dom.singleFwd[bi]! with
          | some (_, o, c) =>
            let params := (fn.getArgs blk.paramsOff blk.paramsCnt).getD []
            let args := (fn.getArgs o c).getD []
            (params.zip args).foldl (init := prev) fun fs (d,x) => (d,.copy x) :: fs
          | none => prev
        (hintsAcc.push facts, exits.push ((bSlices[bi]!).foldl recordFact facts))
    entryHints

def checkEntry (f g : SinterFunc) : Bool :=
  if hf : 0 < f.blocks.size then
    if hg : 0 < g.blocks.size then
      let b := f.blocks[0]
      let c := g.blocks[0]
      let hints := inferBlockFacts f
      let emptyHints := Array.replicate f.blocks.size []
      f.numRegs == g.numRegs && b.startOp == c.startOp &&
        f.getArgs b.paramsOff b.paramsCnt == g.getArgs c.paramsOff c.paramsCnt &&
        (checkBlocks f g true hints || checkBlocks f g false hints ||
         checkBlocks f g true emptyHints || checkBlocks f g false emptyHints)
    else false
  else false

theorem entry_sound {m n : SinterModule} {f g : SinterFunc}
    (hm : Entry m f) (hn : Entry n g) (idEq : n.entryFunc = m.entryFunc)
    (ok : checkEntry f g = true) (fuel : Nat) (args : List UInt64) (a : Memory) :
    evalModule fuel n args a = evalModule fuel m args a := by
  unfold checkEntry at ok
  split at ok <;> try contradiction
  rename_i hf
  split at ok <;> try contradiction
  rename_i hg
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at ok
  obtain ⟨⟨⟨sz,pc⟩,params⟩,either⟩ := ok
  obtain ⟨scalar,hints,all⟩ : ∃ scalar hints, checkBlocks f g scalar hints = true := by
    rcases either with ((h | h) | h) | h
    · exact ⟨true, _, h⟩
    · exact ⟨false, _, h⟩
    · exact ⟨true, _, h⟩
    · exact ⟨false, _, h⟩
  have hszHints : hints.size = f.blocks.size := by
    unfold checkBlocks at all
    simp only [Bool.and_eq_true, beq_iff_eq] at all
    exact all.1.1
  have h0Hints : hints[0]'(by omega) = [] := by
    unfold checkBlocks at all
    simp only [Bool.and_eq_true] at all
    have h0 := all.1.2
    have hget : hints[0]? = some (hints[0]'(by omega)) := Array.getElem?_eq_getElem (by omega)
    rw [hget] at h0
    cases heq : hints[0]'(by omega) <;> simp [heq] at h0
    rfl
  obtain ⟨k,hk⟩ := at_block all 0 hf (by omega)
  simp only [beq_self_eq_true, Bool.or_true, h0Hints] at hk
  obtain ⟨hm₀,hm₁⟩ := hm
  obtain ⟨hn₀,hn₁⟩ := hn
  simp only [evalModule, hm₀, hn₀, hm₁, hn₁, hf, hg, ↓reduceDIte, ← sz, ← pc, ← params]
  cases f.getArgs f.blocks[0].paramsOff f.blocks[0].paramsCnt with
  | none => rfl
  | some xs =>
    by_cases arity : (xs.length == args.length) = true <;>
      simp only [arity, Bool.false_eq_true, ↓reduceIte]
    · let r := bind (Array.replicate f.numRegs.toNat 0) xs args
      have h : Holds ⟨r,#[],a⟩ (startTable true []) r #[] := by
        intro i
        refine ⟨rfl, ?_⟩
        simp [startTable,eval,rd]
      exact lockstep ⟨hm₀,hm₁⟩ ⟨hn₀,hn₁⟩ idEq all fuel 0 _ r #[] #[] ⟨r,#[],a⟩
        (startTable true []) [] [] k hf hg (by simp [r,bind_size])
        (by intro _ i; rfl) h h hk

#trjitt_verify_axioms entry_sound

end Strict

/-- The trace checker plus an independent decoded value check. Calls,
    wide two-destination instructions and shape operations in the entry
    function are conservatively refused. No additional SSA assumptions
    are required of the caller. -/
def checkAeRewriteStrict (src opt : SinterModule) (trace : AeModTrace) : Bool :=
  checkAeRewrite src opt trace &&
    if hf : src.entryFunc.toNat < src.funcs.size then
      if hg : opt.entryFunc.toNat < opt.funcs.size then
        Strict.checkEntry src.funcs[src.entryFunc.toNat] opt.funcs[opt.entryFunc.toNat]
      else false
    else false

/-- Complete outcome equality, including snapshots, traps, memory and
    exhaustion of fuel. Neither valid inputs nor sufficient fuel are assumed. -/
theorem checkAeRewrite_evalModule_sound (src opt : SinterModule) (trace : AeModTrace)
    (fuel : Nat) (args : List UInt64) (arenas : Array ArenaView)
    (ok : checkAeRewriteStrict src opt trace = true) :
    evalModule fuel opt args arenas = evalModule fuel src args arenas := by
  obtain ⟨original,strict⟩ := Bool.and_eq_true_iff.mp ok
  have same := (checkAeRewrite_sound src opt trace original).2.2.1
  split at strict <;> try contradiction
  rename_i hf
  split at strict <;> try contradiction
  rename_i hg
  exact Strict.entry_sound ⟨hf,rfl⟩ ⟨hg,rfl⟩ same strict fuel args arenas

#trjitt_verify_axioms checkAeRewrite_evalModule_sound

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

#trjitt_verify_axioms upperWordExample_opt_strict
#trjitt_verify_axioms upperWordExample_universal_equiv
#trjitt_verify_axioms sampleDomPropMod_strict
#trjitt_verify_axioms sampleDomPropMod_universal_equiv

theorem sampleAeSrcMod_strict :
    checkAeRewriteStrict sampleAeSrcMod (optimizeAeGraph sampleAeSrcMod).1
      (optimizeAeGraph sampleAeSrcMod).2 = true := by decide +kernel

theorem sampleAeSrcMod_universal_equiv (x : UInt64) (a : ArenaView) :
    evalModule 16 (optimizeAeGraph sampleAeSrcMod).1 [x] #[a] =
    evalModule 16 sampleAeSrcMod [x] #[a] :=
  checkAeRewrite_evalModule_sound _ _ _ _ _ _ sampleAeSrcMod_strict

#trjitt_verify_axioms tooth_strict_upper_word_refused
#trjitt_verify_axioms sampleAeSrcMod_strict
#trjitt_verify_axioms sampleAeSrcMod_universal_equiv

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
      (Strict.state sampleAeSrcMod 0 0 #[x,0,0,0,0,0,0] #[] #[a] []) = _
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

#trjitt_verify_axioms sampleAeSrcMod_trace
#trjitt_verify_axioms sampleAeSrcMod_result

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
  change runSteps 5 doubleWord (Strict.state doubleWord 0 0 #[x,0,0,0,0,0] #[] #[a] []) = _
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

#trjitt_verify_axioms doubleWord_strict
#trjitt_verify_axioms doubleWord_result
#trjitt_verify_axioms tooth_strict_load_across_store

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

#trjitt_verify_axioms pairGvn_strict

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

#trjitt_verify_axioms observedLoop_strict
#trjitt_verify_axioms observedLoop_equiv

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

#trjitt_verify_axioms diamond_strict
#trjitt_verify_axioms diamond_equiv

end Sinter.Opt.AeGraph
