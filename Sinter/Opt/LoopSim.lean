-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Opt.AeGraphReplay
import Sinter.Opt.SsaDce

/-! Variable-length simulation for slot rewrites with observable PCs. -/
set_option autoImplicit false
namespace Sinter.Opt.LoopOpt
open Sinter.Ir Sinter.Ir.Slab
abbrev Words := Array UInt64
abbrev Mem := Array ArenaView

def patch (f : SinterFunc) (i : Nat) (s : SinterSlot) : SinterFunc :=
  let w := s.encodeSlot
  let ext := Array.ofFn fun j : Fin f.numOps.toNat =>
    if j.val = i then s.encodeExt else f.opExt[j.val]?.getD 0
  {f with decoded := .raw, opExt := ext, opsSlab := baWriteU64LE (baWriteU64LE f.opsSlab (16*i) w.1) (16*i+8) w.2}

variable {f g : SinterFunc} {i j : Nat} {s t : SinterSlot}

theorem fetch (ok : f.getSlot? i = some t) (s : SinterSlot) (j : Nat) :
    (patch f i s).getSlot? j = if j = i then some s else f.getSlot? j := by
  unfold SinterFunc.getSlot? at ok
  split at ok <;> try contradiction
  next h =>
    simp only [patch,SinterFunc.getSlot?,baWriteU64LE_size]
    by_cases e : j = i
    · subst j
      simp only [Array.getElem?_eq_getElem (show i < (Array.ofFn (n := f.numOps.toNat) (fun j => if j.val = i then s.encodeExt else f.opExt[j.val]?.getD 0)).size by simpa using h.1), Array.getElem_ofFn, ↓reduceIte, Option.getD_some]
      rw [ite_eq_left h,baReadU64LE_write_disjoint,baReadU64LE_write_self,
        baReadU64LE_write_self,SinterSlot.decodeSlot_encodeSlot] <;> (try rw [baWriteU64LE_size]) <;> omega
    · rw [ite_eq_right e]
      split
      · rename_i hj
        have he : (Array.ofFn (n := f.numOps.toNat) (fun x => if x.val = i then s.encodeExt else f.opExt[x.val]?.getD 0))[j]?.getD 0 = f.opExt[j]?.getD 0 := by
          rw [Array.getElem?_eq_getElem (by simpa using hj.1)]
          simp [e]
        rw [he,baReadU64LE_write_disjoint,baReadU64LE_write_disjoint,
          baReadU64LE_write_disjoint,baReadU64LE_write_disjoint] <;> omega
      · rfl

def allOpsSlow (f : SinterFunc) (test : Nat → SinterSlot → Bool) : Bool :=
  (List.range f.numOps.toNat).all fun i =>
    match f.getSlot? i with | none => true | some x => test i x

def allOpsStream (test : Nat → SinterSlot → Bool) : Nat → List SinterSlot → Bool
  | _, [] => true
  | i, s :: rest => test i s && allOpsStream test (i + 1) rest

def allOps (f : SinterFunc) (test : Nat → SinterSlot → Bool) : Bool :=
  match f.decodeAllSlots with
  | none => allOpsSlow f test
  | some sls => allOpsStream test 0 sls

private theorem allOpsStream_iff (test : Nat → SinterSlot → Bool) (k : Nat) (sls : List SinterSlot) :
    allOpsStream test k sls = true ↔ ∀ j (hj : j < sls.length), test (k + j) sls[j] = true := by
  induction sls generalizing k with
  | nil => simp [allOpsStream]
  | cons s rest ih =>
    simp only [allOpsStream, Bool.and_eq_true, ih (k + 1)]
    constructor
    · intro ⟨hs, hrest⟩ j hj
      cases j with
      | zero => simpa using hs
      | succ j' =>
        have h := hrest j' (Nat.lt_of_succ_lt_succ hj)
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using h
    · intro h
      refine ⟨by simpa using h 0 (Nat.zero_lt_succ _), fun j hj => ?_⟩
      have h' := h (j + 1) (Nat.succ_lt_succ hj)
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using h'

theorem allOps_eq_slow (f : SinterFunc) (test : Nat → SinterSlot → Bool) :
    allOps f test = allOpsSlow f test := by
  unfold allOps
  cases hd : f.decodeAllSlots with
  | none => rfl
  | some sls =>
    have ⟨hLen, hGet⟩ := AeGraph.Strict.decodeAllSlots_getSlot? hd
    apply Bool.eq_iff_iff.mpr
    rw [allOpsStream_iff]
    unfold allOpsSlow
    rw [List.all_eq_true]
    constructor
    · intro h i hi
      have hlt : i < sls.length := hLen.symm ▸ List.mem_range.mp hi
      have hg := hGet i sls[i] (List.getElem?_eq_getElem hlt)
      simpa [hg] using h i hlt
    · intro h i hi
      have hg := hGet i sls[i] (List.getElem?_eq_getElem hi)
      have hmem : i ∈ List.range f.numOps.toNat := List.mem_range.mpr (hLen ▸ hi)
      have hall := h i hmem
      simpa [hg] using hall

theorem atOp {test : Nat → SinterSlot → Bool} (h : allOps f test = true)
    (hs : f.getSlot? i = some s) : test i s = true := by
  rw [allOps_eq_slow] at h
  have lt : i < f.numOps.toNat := by
    unfold SinterFunc.getSlot? at hs
    split at hs <;> simp_all
  have := List.all_eq_true.mp h i (List.mem_range.mpr lt)
  simpa [hs] using this

def scalarSlot : SinterSlot → Bool
  | .brTable .. | .fpSimd .. | .sliceLoad .w128 .. | .sliceStore .w128 .. => false
  | _ => true

def scalar (f : SinterFunc) := allOps f (fun _ s => scalarSlot s)

def ZeroHi (u : Words) : Prop := ∀ i, rdReg u i = 0
def HiEq (u w : Words) : Prop := ∀ i, rdReg u i = rdReg w i

def isZeroHiFpOp (opCode : UInt8) : Bool :=
  match Sinter.Isa.FloatSimd.FpSimdOp.ofCode? opCode with
  | some op =>
    op.code ≤ 43 || op.code ≥ 99 ||
    op == .v128Extract64 || op == .v128Extract32 || op == .v128Extract8U ||
    op == .v128AnyTrue || op == .i8x16Bitmask ||
    op == .f32x4ExtractLane || op == .f64x2ExtractLane
  | none => false

theorem evalFpSimdCode_hi_zero {opCode : UInt8} {aLo aHi bLo bHi cLo cHi : UInt64}
    {imm : UInt32} {dLo dHi : UInt64}
    (hz : isZeroHiFpOp opCode = true)
    (hev : Sinter.Isa.FloatSimd.evalFpSimdCode opCode aLo aHi bLo bHi cLo cHi imm = some (dLo, dHi)) :
    dHi = 0 := by
  unfold isZeroHiFpOp at hz
  unfold Sinter.Isa.FloatSimd.evalFpSimdCode at hev
  cases h : Sinter.Isa.FloatSimd.FpSimdOp.ofCode? opCode with
  | none => rw [h] at hz; contradiction
  | some op =>
    rw [h] at hz hev
    cases op <;> simp [Sinter.Isa.FloatSimd.FpSimdOp.code] at hz hev <;> exact hev.2.symm

@[inline] def isClean (clean : Array Bool) (r : VReg) : Bool :=
  clean[r.toNat]?.getD false

def MaskHolds (clean : Array Bool) (u : Words) : Prop :=
  ∀ i : VReg, isClean clean i = true → rdReg u i = 0

theorem size_wrRegHi {n : Nat} {u : Words} (hu : u.size ≤ n) (d : VReg) (v : UInt64) :
    (wrRegHi n u d v).size ≤ n :=
  AeGraph.Strict.size_wr_pad hu d v

theorem rdReg_wrRegHi {n : Nat} {u : Words} (hu : u.size ≤ n) (d : VReg) (v : UInt64) (i : VReg) :
    rdReg (wrRegHi n u d v) i = if d.toNat < n ∧ d = i then v else rdReg u i := by
  have heq : wrRegHi n u d v = AeGraph.Strict.wr (AeGraph.Strict.pad n u) d v := rfl
  change AeGraph.Strict.rd (wrRegHi n u d v) i = _
  rw [heq]
  exact AeGraph.Strict.rd_wr_pad hu d v i

theorem size_bindParamsHi {n : Nat} {u : Words} (hu : u.size ≤ n)
    (ds : List VReg) (vs : List UInt64) : (bindParamsHi n u ds vs).size ≤ n := by
  induction ds generalizing u vs with
  | nil => exact hu
  | cons d ds ih =>
    cases vs with
    | nil => exact hu
    | cons v vs => exact ih (size_wrRegHi hu d v) vs

theorem zeroHi_wrRegHi {n : Nat} {u : Words} (hu : u.size ≤ n) (hz : ZeroHi u) (d : VReg) :
    ZeroHi (wrRegHi n u d 0) := by
  intro i
  rw [rdReg_wrRegHi hu]
  split
  · rfl
  · exact hz i

theorem zeroHi_bindParamsHi {n : Nat} {u : Words} (hu : u.size ≤ n) (hz : ZeroHi u)
    (ds : List VReg) (vs : List UInt64) (hv : ∀ v ∈ vs, v = 0) :
    ZeroHi (bindParamsHi n u ds vs) := by
  induction ds generalizing u vs with
  | nil => exact hz
  | cons d ds ih =>
    cases vs with
    | nil => exact hz
    | cons v vs =>
      have hv0 : v = 0 := hv v List.mem_cons_self
      subst hv0
      exact ih (size_wrRegHi hu d 0) (zeroHi_wrRegHi hu hz d) vs
        (fun x hx => hv x (List.mem_cons_of_mem _ hx))

theorem zeroHi_empty : ZeroHi #[] := fun _ => by simp [rdReg]

theorem zeroHi_replicate (n : Nat) : ZeroHi (Array.replicate n 0) := fun i => by
  simp [rdReg]

theorem hiEq_of_zeroHi {u w : Words} (hu : ZeroHi u) (hw : ZeroHi w) : HiEq u w :=
  fun i => (hu i).trans (hw i).symm

theorem hiEq_wrRegHi {n : Nat} {u w : Words} (hu : u.size ≤ n) (hw : w.size ≤ n)
    (heq : HiEq u w) (d : VReg) (v : UInt64) :
    HiEq (wrRegHi n u d v) (wrRegHi n w d v) := by
  intro i
  rw [rdReg_wrRegHi hu, rdReg_wrRegHi hw]
  split
  · rfl
  · exact heq i

theorem hiEq_bindParamsHi {n : Nat} {u w : Words} (hu : u.size ≤ n) (hw : w.size ≤ n)
    (heq : HiEq u w) (ds : List VReg) (vs : List UInt64) :
    HiEq (bindParamsHi n u ds vs) (bindParamsHi n w ds vs) := by
  induction ds generalizing u w vs with
  | nil => exact heq
  | cons d ds ih =>
    cases vs with
    | nil => exact heq
    | cons v vs =>
      exact ih (size_wrRegHi hu d v) (size_wrRegHi hw d v) (hiEq_wrRegHi hu hw heq d v) vs

theorem maskHolds_of_zeroHi {clean : Array Bool} {u : Words} (hz : ZeroHi u) :
    MaskHolds clean u := fun i _ => hz i

theorem maskHolds_wrRegHi {n : Nat} {clean : Array Bool} {u : Words} (hu : u.size ≤ n)
    (hm : MaskHolds clean u) (d : VReg) (v : UInt64) (hv : isClean clean d = true → v = 0) :
    MaskHolds clean (wrRegHi n u d v) := by
  intro i hi
  rw [rdReg_wrRegHi hu]
  split
  · next h => exact hv (h.2 ▸ hi)
  · exact hm i hi

theorem maskHolds_bindParamsHi {n : Nat} {clean : Array Bool} {u : Words} (hu : u.size ≤ n)
    (hm : MaskHolds clean u) (ds : List VReg) (vs : List UInt64)
    (hp : ∀ p ∈ ds.zip vs, isClean clean p.1 = true → p.2 = 0) :
    MaskHolds clean (bindParamsHi n u ds vs) := by
  induction ds generalizing u vs with
  | nil => exact hm
  | cons d ds ih =>
    cases vs with
    | nil => exact hm
    | cons v vs =>
      have hd : isClean clean d = true → v = 0 := hp (d, v) List.mem_cons_self
      exact ih (size_wrRegHi hu d v) (maskHolds_wrRegHi hu hm d v hd) vs
        (fun p h => hp p (List.mem_cons_of_mem _ h))

-- Low words, memory and every snapshot are exact. A const64 clears its
-- upper lane whereas cmp leaves it alone. Scalar code cannot observe that
-- difference, including via a suspended caller.
abbrev Inv := UInt32 → Words → Mem → Prop

inductive Value where
  | lit (ty : ValTy) (v : UInt64)
  | bin (op : AluOp) (x y : VReg)
  | imm (op : AluOp) (x : VReg) (v : UInt32)
  | test (cc : CmpCond) (w : Bool) (x y : VReg)
  | len (vid : UInt16)
  | word (vid : UInt16) (idx : VReg) (off : UInt32)
  deriving Inhabited

def Value.slot (d tok : VReg) : Value → SinterSlot
  | .lit ty v => .const64 ty d v
  | .bin op x y => .alu op d x y
  | .imm op x v => .aluImm op d x v
  | .test cc w x y => .cmp cc w d x y
  | .len vid => .viewLen d vid tok
  | .word vid x off => .sliceLoad .w64 true d vid x tok off

def Value.eval (r : Words) (a : Mem) : Value → Option UInt64
  | .lit _ v => some v
  | .bin op x y => evalAlu op (rdReg r x) (rdReg r y)
  | .imm op x v => evalAlu op (rdReg r x) (AeGraph.signImm v)
  | .test cc w x y => some (evalCmp cc w (rdReg r x) (rdReg r y))
  | .len vid => a[vid.toNat]?.map (·.byteLen)
  | .word vid x off => a[vid.toNat]?.map (·.readMasked .w64 true (rdReg r x) off)

def Value.trap : Value → UInt32
  | .len _ | .word .. => 2
  | _ => 1

structure Info (f g : SinterFunc) : Prop where
  regs : f.numRegs = g.numRegs
  args : f.getArgs = g.getArgs
  blocks : f.blocks.size = g.blocks.size
  params : ∀ {i : Nat} (h : i < f.blocks.size) (k : i < g.blocks.size),
    f.blocks[i].paramsOff = g.blocks[i].paramsOff ∧ f.blocks[i].paramsCnt = g.blocks[i].paramsCnt
  entry : ∀ (h : 0 < f.blocks.size) (k : 0 < g.blocks.size),
    f.blocks[0].startOp = g.blocks[0].startOp

variable {P : Inv} {p q : UInt32} {r : Words} {a : Mem}

inductive Land (f : SinterFunc) (P : Inv) (p q : UInt32) (r : Words) (a : Mem) : Prop
  | same (eq : p = q) (ok : P p r a)
  | skip (d tok : VReg) (v : Value) (z : UInt64)
    (get : f.getSlot? p.toNat = some (v.slot d tok))
    (val : v.eval r a = some z) (wr : wrReg r d z = r)
    (eq : p+1 = q) (ok : P q r a)

structure Edge where
  b : UInt16
  off : UInt16
  cnt : UInt8
  deriving Inhabited, DecidableEq

def edgeClean (f : SinterFunc) (clean : Array Bool) (e : Edge) : Bool :=
  match f.blocks[e.b.toNat]? with
  | none => true
  | some blk =>
    match f.getArgs e.off e.cnt, f.getArgs blk.paramsOff blk.paramsCnt with
    | some xs, some ds => (ds.zip xs).all fun (d, x) => !isClean clean d || isClean clean x
    | _, _ => true

def slotHiClean (f : SinterFunc) (clean : Array Bool) : SinterSlot → Bool
  | .fpSimd op d .. => !isClean clean d || isZeroHiFpOp op
  | .sliceLoad .w128 _ d .. => !isClean clean d
  | .mov _ d x => !isClean clean d || isClean clean x
  | .select _ d _ x y => !isClean clean d || (isClean clean x && isClean clean y)
  | .br b o c _ => edgeClean f clean ⟨b, o, c⟩
  | .brCond _ b o c b' o' c' _ => edgeClean f clean ⟨b, o, c⟩ && edgeClean f clean ⟨b', o', c'⟩
  | .call _ _ _ _ o c _ | .tailCall _ o c _ =>
    (f.getArgs o c).all fun xs => xs.all (isClean clean)
  | .ret _ x _ => isClean clean x
  | _ => true

def hiBoundaryClean (f : SinterFunc) (clean : Array Bool) : Bool :=
  allOps f (fun _ s => slotHiClean f clean s)

private def markDirty (clean : Array Bool) (d : VReg) : Array Bool × Bool :=
  if d.toNat < clean.size && clean[d.toNat]! then (clean.set! d.toNat false, true)
  else (clean, false)

private def stepCleanEdge (f : SinterFunc) (arr : Array Bool) (chg : Bool)
    (b : UInt16) (o : UInt16) (c : UInt8) : Array Bool × Bool :=
  match f.blocks[b.toNat]? with
  | none => (arr, chg)
  | some blk =>
    match f.getArgs o c, f.getArgs blk.paramsOff blk.paramsCnt with
    | some xs, some ds =>
      (ds.zip xs).foldl (init := (arr, chg)) fun (a, ch) (d, x) =>
        if isClean a x then (a, ch)
        else let (a', c') := markDirty a d; (a', ch || c')
    | _, _ => (arr, chg)

private def stepCleanMask (f : SinterFunc) (slots : List SinterSlot) (clean : Array Bool) :
    Array Bool × Bool :=
  slots.foldl (init := (clean, false)) fun (arr, chg) s =>
    match s with
    | .fpSimd op d .. =>
      if isZeroHiFpOp op then (arr, chg)
      else let (a', c') := markDirty arr d; (a', chg || c')
    | .sliceLoad .w128 _ d .. =>
      let (a', c') := markDirty arr d; (a', chg || c')
    | .mov _ d x =>
      if isClean arr x then (arr, chg)
      else let (a', c') := markDirty arr d; (a', chg || c')
    | .select _ d _ x y =>
      if isClean arr x && isClean arr y then (arr, chg)
      else let (a', c') := markDirty arr d; (a', chg || c')
    | .br b o c _ => stepCleanEdge f arr chg b o c
    | .brCond _ b1 o1 c1 b2 o2 c2 _ =>
      let (a1, ch1) := stepCleanEdge f arr chg b1 o1 c1
      stepCleanEdge f a1 ch1 b2 o2 c2
    | _ => (arr, chg)

private def fixCleanMask (f : SinterFunc) (slots : List SinterSlot) : Nat → Array Bool → Array Bool
  | 0, arr => arr
  | k+1, arr =>
    let (arr', chg) := stepCleanMask f slots arr
    if chg then fixCleanMask f slots k arr' else arr'

/-- Untrusted fixpoint inference of registers guaranteed to hold zero in their
    upper 64-bit `v128` lane. Soundness relies strictly on `hiBoundaryClean`. -/
def hiCleanMask (f : SinterFunc) : Array Bool :=
  match f.decodeAllSlots with
  | none => #[]
  | some slots => fixCleanMask f slots (f.numRegs.toNat + 1) (Array.replicate f.numRegs.toNat true)

def edge (f g : SinterFunc) (P : Inv) (r : Words) (a : Mem) (e : Edge) : Prop :=
  ∀ (h : e.b.toNat < f.blocks.size) (k : e.b.toNat < g.blocks.size) xs ys,
    f.getArgs e.off e.cnt = some xs →
    f.getArgs f.blocks[e.b.toNat].paramsOff f.blocks[e.b.toNat].paramsCnt = some ys →
    Land f P f.blocks[e.b.toNat].startOp g.blocks[e.b.toNat].startOp
      (bindParams r ys (xs.map (rdReg r))) a

def choose (r : Words) (d : VReg) (t u : Edge) : Edge :=
  if rdReg r d != 0 then t else u

def dsts : SinterSlot → List VReg
  | .const64 _ d _ | .alu _ d .. | .aluImm _ d .. | .mov _ d ..
  | .select _ d .. | .sliceLoad _ _ d .. | .viewLen d .. | .fpSimd _ d ..
  | .atomicLoad64 d .. | .atomicCas64 d .. | .atomicRmw64 _ d ..
  | .call _ d .. | .cmp _ _ d .. => [d]
  | .wide _ d e .. => [d,e]
  | _ => []

-- For invariant word loads require a read-only region. Keep all atomics
-- as barriers, even when their sequential effect leaves memory unchanged.
def readOnly : SinterSlot → Bool
  | .sliceStore .. | .call .. | .tailCall .. | .shapeStore ..
  | .atomicLoad64 .. | .atomicStore64 .. | .atomicOr64 .. | .atomicRmw64 ..
  | .atomicCas64 .. | .atomicFence .. => false
  | _ => true

def effect (s : SinterSlot) (r u : Words) (a b : Mem) : Prop :=
  r.size = u.size ∧ (∀ x, x ∉ dsts s → rdReg r x = rdReg u x) ∧
  (∀ i : Nat, a[i]?.map (·.byteLen) = b[i]?.map (·.byteLen)) ∧ (readOnly s = true → a = b)

-- An instruction with two control successors needs only the selected edge.
def post (f g : SinterFunc) (P : Inv) (p : UInt32) (r : Words) (a : Mem) :
    SinterSlot → Prop
  | .br b o n _ => edge f g P r a ⟨b,o,n⟩
  | .brCond d b o n c k l _ => edge f g P r a (choose r d ⟨b,o,n⟩ ⟨c,k,l⟩)
  | .cmp cc w d x y =>
    P (p+1) (wrReg r d (evalCmp cc w (rdReg r x) (rdReg r y))) a
  | .call _ d .. => ∀ z a', P (p+1) (wrReg r d z) a'
  | .brTable .. | .tailCall .. | .ret .. | .trap .. => True
  | s => ∀ u b, effect s r u a b → P (p+1) u b

structure Rotation (f g : SinterFunc) (P : Inv) (p : UInt32) (r : Words) (a : Mem)
    (e : Edge) (tok d : VReg) (v : Value) : Prop where
  src : e.b.toNat < f.blocks.size
  dst : e.b.toNat < g.blocks.size
  start : f.blocks[e.b.toNat].startOp = p+1
  shifted : g.blocks[e.b.toNat].startOp = p+1+1
  slot : ∃ t, f.getSlot? (p+1).toNat = some (v.slot d t)
  jump : g.getSlot? (p+1).toNat = some (.br e.b e.off e.cnt tok)
  init : ∃ xs ys, f.getArgs e.off e.cnt = some xs ∧
    f.getArgs f.blocks[e.b.toNat].paramsOff f.blocks[e.b.toNat].paramsCnt = some ys ∧
    let r' := bindParams r ys (xs.map (rdReg r))
    v.eval r' a = v.eval r a ∧
    ∀ z, v.eval r a = some z →
      bindParams (wrReg r d z) ys (xs.map (rdReg (wrReg r d z))) = wrReg r' d z ∧
      P (p+1+1) (wrReg r' d z) a

inductive Rule (f g : SinterFunc) (P : Inv) (p : UInt32) (r : Words) (a : Mem) :
    Option SinterSlot → Option SinterSlot → Prop
  | bad : Rule f g P p r a none none
  | keep {s : SinterSlot} (ok : post f g P p r a s) : Rule f g P p r a (some s) (some s)
  | known {cc w d x y z} (val : evalCmp cc w (rdReg r x) (rdReg r y) = z)
      (ok : P (p+1) (wrReg r d z) a) :
    Rule f g P p r a (some (.cmp cc w d x y)) (some (.const64 .i64 d z))
  | taken {d : VReg} {t u e : Edge} {tok : VReg} (eq : choose r d t u = e)
      (ok : edge f g P r a e) :
    Rule f g P p r a (some (.brCond d t.b t.off t.cnt u.b u.off u.cnt tok))
      (some (.br e.b e.off e.cnt tok))
  | rotate {e : Edge} {tok d : VReg} {v : Value} (ok : Rotation f g P p r a e tok d v) :
    Rule f g P p r a (some (.br e.b e.off e.cnt tok)) (some (v.slot d tok))

structure Law (f g : SinterFunc) (P : Inv) : Prop extends Info f g where
  init : ∀ (h : 0 < f.blocks.size) (r : Words) a, r.size = f.numRegs.toNat → P f.blocks[0].startOp r a
  step : ∀ {p r a}, P p r a → Rule f g P p r a (f.getSlot? p.toNat) (g.getSlot? p.toNat)

theorem rd_other (r : Words) (d x : VReg) (z : UInt64) (ne : x ≠ d) :
    rdReg r x = rdReg (wrReg r d z) x := by
  by_cases h : d.toNat < r.size
  · change AeGraph.Strict.rd r x = AeGraph.Strict.rd (AeGraph.Strict.wr r d z) x
    rw [AeGraph.Strict.rd_wr _ _ _ _ h,ite_eq_right (Ne.symm ne)]
  · simp [wrReg,h]

theorem written (s : SinterSlot) (r : Words) (a : Mem) (d : VReg) (z : UInt64)
    (h : d ∈ dsts s) : effect s r (wrReg r d z) a a :=
  ⟨(Dce.size_wr ..).symm, fun x hx => rd_other _ _ _ _ (by rintro rfl; contradiction),fun _ => rfl,fun _ => rfl⟩

theorem stored (s : SinterSlot) (r : Words) (a : Mem) (i : Nat) (v : ArenaView)
    (h : i < a.size) (len : v.byteLen = a[i].byteLen) (writes : readOnly s = false) : effect s r r a (a.set! i v) := by
  refine ⟨rfl,fun _ _ => rfl,?_,by simp [writes]⟩
  intro j
  by_cases e : i = j
  · subst j; simp [Array.set!,h,len]
  · simp [Array.set!,h,e,Ne.symm e,Array.getElem?_set]

private theorem updateBoth (s : SinterSlot) (r : Words) (a : Mem) (i : Nat)
    (v : ArenaView) (d : VReg) (z : UInt64) (h : i < a.size)
    (len : v.byteLen = a[i].byteLen) (hd : d ∈ dsts s) (writes : readOnly s = false) :
    effect s r (wrReg r d z) a (a.set! i v) :=
  ⟨(Dce.size_wr ..).symm, (written s r a d z hd).2.1, (stored s r a i v h len writes).2.2⟩

open Dce (atPC)

variable {m n : SinterModule} {id b : UInt16} {u w : Words} {sn : List ObserveSnap}
    {xs ys : List CallFrame}

structure Pair (m n : SinterModule) (id : UInt16) (f g : SinterFunc) (P : Inv) : Prop
    extends Law f g P where
  hm : id.toNat < m.funcs.size
  hn : id.toNat < n.funcs.size
  src : m.funcs[id.toNat] = f
  dst : n.funcs[id.toNat] = g
  low : scalar f = true

inductive EntryRel (m n : SinterModule) (id : UInt16) : Prop
  | opt (f g : SinterFunc) (P : Inv) (pair : Pair m n id f g P)
  | exact (hm : id.toNat < m.funcs.size) (hn : id.toNat < n.funcs.size)
          (eq : m.funcs[id.toNat] = n.funcs[id.toNat])
          (clean : Array Bool) (hc : hiBoundaryClean m.funcs[id.toNat] clean = true)

def Pairs (m n : SinterModule) := ∀ i : UInt16,
  (i.toNat ≥ m.funcs.size ∧ i.toNat ≥ n.funcs.size) ∨ EntryRel m n i

inductive Stack (m n : SinterModule) : List CallFrame → List CallFrame → Prop
  | nil : Stack m n [] []
  | push {id b : UInt16} {f g : SinterFunc} {P : Inv} {p : UInt32} {d : VReg} {r u w : Words}
      {xs ys : List CallFrame} (pair : Pair m n id f g P)
      (hf : b.toNat < f.blocks.size) (hg : b.toNat < g.blocks.size)
      (hu : u.size ≤ r.size) (hw : w.size ≤ r.size) (zu : ZeroHi u) (zw : ZeroHi w)
      (resume : ∀ z a, P p (wrReg r d z) a) (rest : Stack m n xs ys) :
    Stack m n (⟨id,b,p,d,r,u⟩::xs) (⟨id,b,p,d,r,w⟩::ys)
  | pushExact {id b : UInt16} {p : UInt32} {d : VReg} {r u w : Words}
      {xs ys : List CallFrame} (hm : id.toNat < m.funcs.size) (hn : id.toNat < n.funcs.size)
      (eq : m.funcs[id.toNat] = n.funcs[id.toNat]) (clean : Array Bool)
      (hc : hiBoundaryClean m.funcs[id.toNat] clean = true)
      (hu : u.size ≤ r.size) (hw : w.size ≤ r.size)
      (heq : HiEq u w) (hmask : MaskHolds clean u) (rest : Stack m n xs ys) :
    Stack m n (⟨id,b,p,d,r,u⟩::xs) (⟨id,b,p,d,r,w⟩::ys)

inductive Rel (m n : SinterModule) : ExecState → ExecState → Prop
  | mk {id b : UInt16} {f g : SinterFunc} {P : Inv} {p : UInt32} {r u w : Words}
      {xs ys : List CallFrame} {a : Mem} {sn : List ObserveSnap} (pair : Pair m n id f g P)
      (hf : b.toNat < f.blocks.size) (hg : b.toNat < g.blocks.size)
      (hu : u.size ≤ r.size) (hw : w.size ≤ r.size) (zu : ZeroHi u) (zw : ZeroHi w)
      (ok : P p r a) (stk : Stack m n xs ys) :
    Rel m n (atPC id b p r u xs a sn) (atPC id b p r w ys a sn)
  | exact {id b : UInt16} {p : UInt32} {r u w : Words} {xs ys : List CallFrame}
      {a : Mem} {sn : List ObserveSnap} (hm : id.toNat < m.funcs.size) (hn : id.toNat < n.funcs.size)
      (eq : m.funcs[id.toNat] = n.funcs[id.toNat]) (clean : Array Bool)
      (hc : hiBoundaryClean m.funcs[id.toNat] clean = true)
      (hu : u.size ≤ r.size) (hw : w.size ≤ r.size)
      (heq : HiEq u w) (hmask : MaskHolds clean u) (stk : Stack m n xs ys) :
    Rel m n (atPC id b p r u xs a sn) (atPC id b p r w ys a sn)

inductive Move (m n : SinterModule) : Option StepOutcome → Option StepOutcome → Prop
  | stuck : Move m n none none
  | next {x y} (rel : Rel m n x y) : Move m n (some (.next x)) (some (.next y))
  | ret (v a sn) : Move m n (some (.returned v a sn)) (some (.returned v a sn))
  | trap (c a sn) : Move m n (some (.trapped c a sn)) (some (.trapped c a sn))
  | left {x o} (more : Move m n (stepState m x) o) : Move m n (some (.next x)) o
  | right {y o} (more : Move m n o (stepState n y)) : Move m n o (some (.next y))

def branch (f : SinterFunc) (id : UInt16) (r u : Words) (xs : List CallFrame) (a : Mem)
    (sn : List ObserveSnap) (e : Edge) : Option StepOutcome :=
  if ht : e.b.toNat < f.blocks.size then
    let blk := f.blocks[e.b.toNat]
    match f.getArgs e.off e.cnt, f.getArgs blk.paramsOff blk.paramsCnt with
    | some rs, some ds =>
      some (.next (atPC id e.b blk.startOp (bindParams r ds (rs.map (rdReg r)))
        (bindParamsHi r.size u ds (rs.map (rdReg u))) xs a sn))
    | _, _ => none
  else none

theorem value_step (hm : id.toNat < m.funcs.size) (src : m.funcs[id.toNat] = f)
    (hb : b.toNat < f.blocks.size) (d tok : VReg) (v : Value)
    (get : f.getSlot? p.toNat = some (v.slot d tok))
    (r u : Words) (xs : List CallFrame) (a : Mem) (sn : List ObserveSnap) :
    stepState m (atPC id b p r u xs a sn) =
    match v.eval r a with
    | none => some (.trapped v.trap a sn)
    | some z => some (.next (atPC id b (p+1) (wrReg r d z)
        (match v with | .lit .. | .word .. => wrRegHi r.size u d 0 | _ => u) xs a sn)) := by
  cases v <;> simp only [atPC,stepState, stepWith,hm,↓reduceDIte,src,hb,get,Value.slot,Value.eval,Value.trap]
  case bin => split <;> simp_all
  case imm => unfold AeGraph.signImm; split <;> simp_all
  case len vid | word vid _ _ =>
    by_cases h : vid.toNat < a.size <;> simp [h]

theorem branch_move (pair : Pair m n id f g P) (stk : Stack m n xs ys)
    {u w : Words} (hu : u.size ≤ r.size) (hw : w.size ≤ r.size)
    (zu : ZeroHi u) (zw : ZeroHi w) (sn : List ObserveSnap) {e : Edge} (ok : edge f g P r a e) :
    Move m n (branch f id r u xs a sn e) (branch g id r w ys a sn e) := by
  by_cases h : e.b.toNat < f.blocks.size
  · have k := pair.blocks ▸ h
    obtain ⟨off,cnt⟩ := pair.params h k
    simp only [branch,h,k,↓reduceDIte,← off,← cnt,← pair.args]
    cases hr : f.getArgs e.off e.cnt with
    | none => exact .stuck
    | some rs =>
      cases hd : f.getArgs f.blocks[e.b.toNat].paramsOff f.blocks[e.b.toNat].paramsCnt with
      | none => exact .stuck
      | some ds =>
        have hzu : ZeroHi (bindParamsHi r.size u ds (rs.map (rdReg u))) :=
          zeroHi_bindParamsHi hu zu ds _ (by intro v hv; simp only [List.mem_map] at hv; obtain ⟨x,_,rfl⟩ := hv; exact zu x)
        have hzw : ZeroHi (bindParamsHi r.size w ds (rs.map (rdReg w))) :=
          zeroHi_bindParamsHi hw zw ds _ (by intro v hv; simp only [List.mem_map] at hv; obtain ⟨x,_,rfl⟩ := hv; exact zw x)
        have hsu : (bindParamsHi r.size u ds (rs.map (rdReg u))).size ≤ (bindParams r ds (rs.map (rdReg r))).size := by
          rw [Dce.size_bind]; exact size_bindParamsHi hu _ _
        have hsw : (bindParamsHi r.size w ds (rs.map (rdReg w))).size ≤ (bindParams r ds (rs.map (rdReg r))).size := by
          rw [Dce.size_bind]; exact size_bindParamsHi hw _ _
        rcases ok h k _ _ hr hd with ⟨eq,hp⟩|⟨d,t,v,z,get,val,wr,eq,hp⟩
        · rw [← eq]; exact .next (.mk pair h k hsu hsw hzu hzw hp stk)
        · apply Move.left
          rw [value_step pair.hm pair.src h d t v get,val]
          simp only [wr,eq]
          cases v
          case lit | word => exact .next (.mk pair h k (size_wrRegHi hsu d 0) hsw (zeroHi_wrRegHi hsu hzu d) hzw hp stk)
          all_goals exact .next (.mk pair h k hsu hsw hzu hzw hp stk)
  · have k := pair.blocks ▸ h
    simp only [branch,h,k,↓reduceDIte]; exact .stuck

theorem rotate_move (pair : Pair m n id f g P) (hf : b.toNat < f.blocks.size)
    (hg : b.toNat < g.blocks.size) (stk : Stack m n xs ys)
    {u w : Words} (hu : u.size ≤ r.size) (hw : w.size ≤ r.size)
    (zu : ZeroHi u) (zw : ZeroHi w) (sn : List ObserveSnap) {e : Edge} {d tok : VReg} {v : Value}
    (a1 : f.getSlot? p.toNat = some (.br e.b e.off e.cnt tok))
    (a2 : g.getSlot? p.toNat = some (v.slot d tok))
    (rot : Rotation f g P p r a e tok d v) :
    Move m n (stepState m (atPC id b p r u xs a sn)) (stepState n (atPC id b p r w ys a sn)) := by
  obtain ⟨t,get⟩ := rot.slot
  obtain ⟨rs,ds,ar,pr,eq,stable⟩ := rot.init
  rw [value_step pair.hn pair.dst hg d tok v a2]
  have br : stepState m (atPC id b p r u xs a sn) = branch f id r u xs a sn e := by
    simp only [stepState, stepWith,atPC,pair.hm,↓reduceDIte,pair.src,hf,a1,branch]
    rfl
  rw [br]
  simp only [branch,rot.src,↓reduceDIte,ar,pr,rot.start]
  apply Move.left
  rw [value_step pair.hm pair.src rot.src d t v get,eq]
  cases ev : v.eval r a with
  | none => exact .trap ..
  | some z =>
    apply Move.right
    obtain ⟨off,cnt⟩ := pair.params rot.src rot.dst
    obtain ⟨bind,ok⟩ := stable z ev
    simp only [stepState, stepWith,atPC,pair.hn,↓reduceDIte,pair.dst,hg,rot.jump,rot.dst,← off,← cnt,
      ← pair.args,ar,pr,rot.shifted,bind]
    have hsu0 : (bindParamsHi r.size u ds (rs.map (rdReg u))).size ≤ (bindParams r ds (rs.map (rdReg r))).size := by
      rw [Dce.size_bind]; exact size_bindParamsHi hu _ _
    have hzu0 : ZeroHi (bindParamsHi r.size u ds (rs.map (rdReg u))) :=
      zeroHi_bindParamsHi hu zu ds _ (by intro q hq; simp only [List.mem_map] at hq; obtain ⟨x,_,rfl⟩ := hq; exact zu x)
    have hsz : (wrReg (bindParams r ds (rs.map (rdReg r))) d z).size = (bindParams r ds (rs.map (rdReg r))).size :=
      Dce.size_wr ..
    cases v
    case lit | word =>
      have hsw1 : (wrRegHi r.size w d 0).size ≤ (wrReg r d z).size := by
        rw [Dce.size_wr]; exact size_wrRegHi hw d 0
      have hzw1 : ZeroHi (wrRegHi r.size w d 0) := zeroHi_wrRegHi hw zw d
      have hsu : (wrRegHi (bindParams r ds (rs.map (rdReg r))).size (bindParamsHi r.size u ds (rs.map (rdReg u))) d 0).size ≤
          (wrReg (bindParams r ds (rs.map (rdReg r))) d z).size := by
        rw [hsz]; exact size_wrRegHi hsu0 d 0
      have hsw : (bindParamsHi (wrReg r d z).size (wrRegHi r.size w d 0) ds (rs.map (rdReg (wrRegHi r.size w d 0)))).size ≤
          (wrReg (bindParams r ds (rs.map (rdReg r))) d z).size := by
        rw [hsz, Dce.size_bind]
        exact Nat.le_trans (size_bindParamsHi hsw1 _ _) (by rw [Dce.size_wr]; exact Nat.le_refl _)
      exact .next (.mk pair rot.src rot.dst hsu hsw (zeroHi_wrRegHi hsu0 hzu0 d)
        (zeroHi_bindParamsHi hsw1 hzw1 ds _ (by intro q hq; simp only [List.mem_map] at hq; obtain ⟨x,_,rfl⟩ := hq; exact hzw1 x)) ok stk)
    all_goals
      have hsw1 : w.size ≤ (wrReg r d z).size := by rw [Dce.size_wr]; exact hw
      have hsu : (bindParamsHi r.size u ds (rs.map (rdReg u))).size ≤
          (wrReg (bindParams r ds (rs.map (rdReg r))) d z).size := by rw [hsz]; exact hsu0
      have hsw : (bindParamsHi (wrReg r d z).size w ds (rs.map (rdReg w))).size ≤
          (wrReg (bindParams r ds (rs.map (rdReg r))) d z).size := by
        rw [hsz, Dce.size_bind, ← Dce.size_wr r d z]; exact size_bindParamsHi hsw1 _ _
      exact .next (.mk pair rot.src rot.dst hsu hsw hzu0
        (zeroHi_bindParamsHi hsw1 zw ds _ (by intro q hq; simp only [List.mem_map] at hq; obtain ⟨x,_,rfl⟩ := hq; exact zw x)) ok stk)

def retMove (rv : UInt64) (a : Mem) (sn : List ObserveSnap) :
    List CallFrame → Option StepOutcome
  | [] => some (.returned rv a sn)
  | fr :: rest => some (.next (atPC fr.callerFunc fr.callerBlk fr.resumePc
      (wrReg fr.callerRegs fr.retDst rv) (wrRegHi (wrReg fr.callerRegs fr.retDst rv).size fr.callerRegsHi fr.retDst 0) rest a sn))

private theorem return_move {rv : UInt64} {a : Mem} {sn : List ObserveSnap}
    (stk : Stack m n xs ys) :
    Move m n (retMove rv a sn xs) (retMove rv a sn ys) := by
  cases stk with
  | nil => exact .ret ..
  | push caller h k hu hw zu zw resume rest =>
    simp only [retMove, wrReg_size]
    exact .next (.mk caller h k
      (by rw [Dce.size_wr]; exact size_wrRegHi hu _ 0)
      (by rw [Dce.size_wr]; exact size_wrRegHi hw _ 0)
      (zeroHi_wrRegHi hu zu _) (zeroHi_wrRegHi hw zw _) (resume _ _) rest)
  | pushExact hm hn eq clean hc hu hw heq hmask rest =>
    simp only [retMove, wrReg_size]
    exact .next (.exact hm hn eq clean hc
      (by rw [Dce.size_wr]; exact size_wrRegHi hu _ 0)
      (by rw [Dce.size_wr]; exact size_wrRegHi hw _ 0)
      (hiEq_wrRegHi hu hw heq _ 0) (maskHolds_wrRegHi hu hmask _ 0 (fun _ => rfl)) rest)

private theorem mem_zip_map {α β γ : Type} (f : β → γ) (ds : List α) (rs : List β) {d : α} {v : γ}
    (h : (d, v) ∈ ds.zip (rs.map f)) : ∃ x, (d, x) ∈ ds.zip rs ∧ f x = v := by
  induction ds generalizing rs with
  | nil => simp at h
  | cons d0 ds ih =>
    cases rs with
    | nil => simp at h
    | cons x0 rs =>
      simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
      rcases h with h0 | hrest
      · cases h0; exact ⟨x0, List.mem_cons_self, rfl⟩
      · obtain ⟨x, hx, hv⟩ := ih rs hrest
        exact ⟨x, List.mem_cons_of_mem _ hx, hv⟩

private theorem exact_branch {id : UInt16} {r u w : Words} {xs ys : List CallFrame}
    (a : Mem) (sn : List ObserveSnap) {e : Edge}
    (hm : id.toNat < m.funcs.size) (hn : id.toNat < n.funcs.size)
    (eq : m.funcs[id.toNat] = n.funcs[id.toNat]) (clean : Array Bool)
    (hc : hiBoundaryClean m.funcs[id.toNat] clean = true)
    (hu : u.size ≤ r.size) (hw : w.size ≤ r.size)
    (heq : HiEq u w) (hmask : MaskHolds clean u) (stk : Stack m n xs ys)
    (hec : edgeClean m.funcs[id.toNat] clean e = true) :
    Move m n (branch m.funcs[id.toNat] id r u xs a sn e) (branch m.funcs[id.toNat] id r w ys a sn e) := by
  unfold branch
  by_cases ht : e.b.toNat < m.funcs[id.toNat].blocks.size
  · simp only [ht, ↓reduceDIte]
    unfold edgeClean at hec
    rw [Array.getElem?_eq_getElem ht] at hec
    cases hr : m.funcs[id.toNat].getArgs e.off e.cnt with
    | none => exact .stuck
    | some rs =>
      cases hd : m.funcs[id.toNat].getArgs (m.funcs[id.toNat].blocks[e.b.toNat]).paramsOff
          (m.funcs[id.toNat].blocks[e.b.toNat]).paramsCnt with
      | none => exact .stuck
      | some ds =>
        dsimp only
        simp only [hr, hd, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hec
        have hmap : rs.map (rdReg u) = rs.map (rdReg w) := List.map_congr_left fun x _ => heq x
        rw [← hmap]
        have hsu : (bindParamsHi r.size u ds (rs.map (rdReg u))).size ≤ (bindParams r ds (rs.map (rdReg r))).size := by
          rw [Dce.size_bind]; exact size_bindParamsHi hu _ _
        have hsw : (bindParamsHi r.size w ds (rs.map (rdReg u))).size ≤ (bindParams r ds (rs.map (rdReg r))).size := by
          rw [Dce.size_bind]; exact size_bindParamsHi hw _ _
        have hheq : HiEq (bindParamsHi r.size u ds (rs.map (rdReg u))) (bindParamsHi r.size w ds (rs.map (rdReg u))) :=
          hiEq_bindParamsHi hu hw heq ds _
        have hmh : MaskHolds clean (bindParamsHi r.size u ds (rs.map (rdReg u))) := by
          apply maskHolds_bindParamsHi hu hmask ds (rs.map (rdReg u))
          intro ⟨d, v⟩ hmem hdclean
          obtain ⟨x, hdx, rfl⟩ := mem_zip_map (rdReg u) ds rs hmem
          rcases hec (d, x) hdx with hfalse | hcleanx
          · rw [hdclean] at hfalse; contradiction
          · exact hmask x hcleanx
        exact .next (.exact hm hn eq clean hc hsu hsw hheq hmh stk)
  · simp only [ht, ↓reduceDIte]; exact .stuck

set_option maxHeartbeats 2400000 in
theorem transition (pairs : Pairs m n) {x y : ExecState} (rel : Rel m n x y) :
    Move m n (stepState m x) (stepState n y) := by
  cases rel with
  | @mk id b f g P p r u w xs ys a sn pair hf hg hu hw zu zw valid stk =>
    have rule := pair.step valid
    generalize h1 : f.getSlot? p.toNat = s1 at rule
    generalize h2 : g.getSlot? p.toNat = s2 at rule
    cases rule with
    | bad =>
      simp only [stepState, stepWith,atPC,pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst,hf,hg,h1,h2]
      exact .stuck
    | rotate rot => exact rotate_move pair hf hg stk hu hw zu zw sn h1 h2 rot
    | known val ok =>
      simp only [stepState, stepWith,atPC,pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst,hf,hg,h1,h2,val]
      exact .next (.mk pair hf hg
        (by rw [Dce.size_wr]; exact hu) (by rw [Dce.size_wr]; exact size_wrRegHi hw _ 0)
        zu (zeroHi_wrRegHi hw zw _) ok stk)
    | @taken d t v e tok eq ok =>
      have h := branch_move pair stk hu hw zu zw sn ok
      rw [← eq] at h
      simp only [stepState, stepWith,atPC,pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst,hf,hg,h1,h2,← eq]
      unfold choose at h ⊢
      by_cases test : (rdReg r d != 0) = true <;> simp only [test,↓reduceIte,Bool.false_eq_true,← pair.src,← pair.dst] at h ⊢ <;> exact h
    | @keep sl postok =>
      have low : scalarSlot sl = true := atOp (test := fun _ s => scalarSlot s) pair.low h1
      simp only [stepState, stepWith,atPC,pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst,hf,hg,h1,h2]
      have advance {r' a' sn' u' w'} (hu' : u'.size ≤ r'.size) (hw' : w'.size ≤ r'.size)
          (zu' : ZeroHi u') (zw' : ZeroHi w') (ok : P (p+1) r' a') :
          Move m n (some (.next (atPC id b (p+1) r' u' xs a' sn')))
            (some (.next (atPC id b (p+1) r' w' ys a' sn'))) :=
        .next (.mk pair hf hg hu' hw' zu' zw' ok stk)
      have advKeep {r' a' sn'} (hr' : r'.size = r.size) (ok : P (p+1) r' a') :
          Move m n (some (.next (atPC id b (p+1) r' u xs a' sn')))
            (some (.next (atPC id b (p+1) r' w ys a' sn'))) :=
        advance (hr'.symm ▸ hu) (hr'.symm ▸ hw) zu zw ok
      have advWrHi {d : VReg} {z : UInt64} {a' sn'} (ok : P (p+1) (wrReg r d z) a') :
          Move m n (some (.next (atPC id b (p+1) (wrReg r d z) (wrRegHi r.size u d 0) xs a' sn')))
            (some (.next (atPC id b (p+1) (wrReg r d z) (wrRegHi r.size w d 0) ys a' sn'))) :=
        advance (by rw [Dce.size_wr]; exact size_wrRegHi hu d 0)
          (by rw [Dce.size_wr]; exact size_wrRegHi hw d 0)
          (zeroHi_wrRegHi hu zu d) (zeroHi_wrRegHi hw zw d) ok
      cases sl <;> simp only [post] at postok <;> dsimp only
      case cmp => exact advKeep (Dce.size_wr ..) postok
      case const64 => exact advWrHi (postok _ _ (written _ _ _ _ _ (by simp [dsts])))
      case mov _ d x =>
        rw [zu x, zw x]
        exact advWrHi (postok _ _ (written _ _ _ _ _ (by simp [dsts])))
      case select _ d c vt vf =>
        by_cases hcond : (rdReg r c != 0) = true <;> simp only [hcond, ↓reduceIte, Bool.false_eq_true]
        · rw [zu vt, zw vt]
          exact advWrHi (postok _ _ (written _ _ _ _ _ (by simp [dsts])))
        · rw [zu vf, zw vf]
          exact advWrHi (postok _ _ (written _ _ _ _ _ (by simp [dsts])))
      case alu | aluImm =>
        split
        · exact advKeep (Dce.size_wr ..) (postok _ _ (written _ _ _ _ _ (by simp [dsts])))
        · exact .trap ..
      case wide =>
        apply advKeep (by simp [Dce.size_wr])
        apply postok
        refine ⟨by simp,?_,fun _ => rfl,fun _ => rfl⟩
        intro i h
        simp [dsts] at h
        exact (rd_other _ _ _ _ h.1).trans (rd_other _ _ _ _ h.2)
      case sliceLoad width _ _ vid _ _ _ =>
        have ne : (width == .w128) = false := by cases width <;> first | rfl | contradiction
        by_cases h : vid.toNat < a.size <;> simp only [h,↓reduceDIte,ne,Bool.false_eq_true,↓reduceIte]
        · exact advWrHi (postok _ _ (written _ _ _ _ _ (by simp [dsts])))
        · exact .trap ..
      case atomicLoad64 _ _ _ vid _ _ _ | viewLen _ vid _ =>
        by_cases h : vid.toNat < a.size <;> simp only [h,↓reduceDIte]
        · exact advKeep (Dce.size_wr ..) (postok _ _ (written _ _ _ _ _ (by simp [dsts])))
        · exact .trap ..
      case sliceStore width _ vid idx z tin disp =>
        have ne : (width == .w128) = false := by cases width <;> first | rfl | contradiction
        by_cases h : vid.toNat < a.size <;> simp only [ne,h,↓reduceDIte,Bool.false_eq_true,↓reduceIte]
        · exact advKeep rfl (postok _ _ (stored _ _ _ _ _ h rfl rfl))
        · exact .trap ..
      case atomicRmw64 _ _ _ _ vid _ _ _ _ =>
        by_cases h : vid.toNat < a.size <;> simp only [h,↓reduceDIte]
        · exact advKeep (Dce.size_wr ..) (postok _ _ (updateBoth _ _ _ _ _ _ _ h rfl (by simp [dsts]) rfl))
        · exact .trap ..
      case atomicCas64 d _ _ vid i x y _ off =>
        by_cases h : vid.toNat < a.size
        · simp only [h,↓reduceDIte]
          by_cases he : (a[vid.toNat].readMasked .w64 true (ArenaView.atomicIndex (rdReg r i) off) 0 == rdReg r x) = true
          · simp only [he,↓reduceIte]
            exact advKeep (Dce.size_wr ..) (postok _ _ (updateBoth _ _ _ _ _ _ _ h rfl (by simp [dsts]) rfl))
          · simp only [he,↓reduceIte]
            exact advKeep (Dce.size_wr ..) (postok _ _ (written _ _ _ _ _ (by simp [dsts])))
        · simp only [h,↓reduceDIte]
          exact .trap ..
      case atomicOr64 _ vid _ _ | atomicStore64 _ _ vid _ _ _ _ =>
        by_cases h : vid.toNat < a.size <;> simp only [h,↓reduceDIte]
        · exact advKeep rfl (postok _ _ (stored _ _ _ _ _ h rfl rfl))
        · exact .trap ..
      case atomicFence | observePt => exact advKeep rfl (postok _ _ ⟨rfl,fun _ _ => rfl,fun _ => rfl,fun _ => rfl⟩)
      case brTable | fpSimd => contradiction
      case shapeGuard | shapeLoad | shapeStore => exact .stuck
      case br => exact branch_move pair stk hu hw zu zw sn postok
      case brCond d _ _ _ _ _ _ _ =>
        unfold choose at postok
        by_cases test : (rdReg r d != 0) = true <;> simp only [test,↓reduceIte,Bool.false_eq_true] at postok ⊢ <;>
          (have bm := branch_move pair stk hu hw zu zw sn postok; simp only [← pair.src,← pair.dst] at bm ⊢; exact bm)
      case trap => exact .trap ..
      case ret _ valReg _ =>
        rw [zu valReg, zw valReg]
        exact return_move stk
      case call ty d tok c o cnt tin | tailCall c o cnt tin =>
        rcases pairs c with ⟨bad,bad'⟩ | entry
        · simp only [Nat.not_lt.mpr bad,Nat.not_lt.mpr bad',↓reduceDIte]
          exact .stuck
        cases entry with
        | opt f' g' P' callee =>
          simp only [callee.hm,callee.hn,↓reduceDIte,callee.src,callee.dst,gt_iff_lt]
          by_cases he : 0 < f'.blocks.size
          · have he' := callee.blocks ▸ he
            obtain ⟨off,len⟩ := callee.params he he'
            simp only [he,he',↓reduceDIte,↓reduceIte,getElem!_pos f'.blocks 0 he,getElem!_pos g'.blocks 0 he',
              ← pair.args,← callee.args,← off,← len,← callee.regs,← callee.entry he he']
            cases hrs : f.getArgs o cnt with
            | none => exact .stuck
            | some rs =>
              cases hds : f'.getArgs f'.blocks[0].paramsOff f'.blocks[0].paramsCnt with
              | none => exact .stuck
              | some ds =>
                have hzu' : ZeroHi (bindParamsHi f'.numRegs.toNat (Array.replicate f'.numRegs.toNat 0) ds (rs.map (rdReg u))) :=
                  zeroHi_bindParamsHi (by simp) (zeroHi_replicate _) ds _ (by intro q hq; simp only [List.mem_map] at hq; obtain ⟨x,_,rfl⟩ := hq; exact zu x)
                have hzw' : ZeroHi (bindParamsHi f'.numRegs.toNat (Array.replicate f'.numRegs.toNat 0) ds (rs.map (rdReg w))) :=
                  zeroHi_bindParamsHi (by simp) (zeroHi_replicate _) ds _ (by intro q hq; simp only [List.mem_map] at hq; obtain ⟨x,_,rfl⟩ := hq; exact zw x)
                have hsu' : (bindParamsHi f'.numRegs.toNat (Array.replicate f'.numRegs.toNat 0) ds (rs.map (rdReg u))).size ≤
                    (bindParams (Array.replicate f'.numRegs.toNat 0) ds (rs.map (rdReg r))).size := by
                  rw [Dce.size_bind, Array.size_replicate]; exact size_bindParamsHi (by simp) _ _
                have hsw' : (bindParamsHi f'.numRegs.toNat (Array.replicate f'.numRegs.toNat 0) ds (rs.map (rdReg w))).size ≤
                    (bindParams (Array.replicate f'.numRegs.toNat 0) ds (rs.map (rdReg r))).size := by
                  rw [Dce.size_bind, Array.size_replicate]; exact size_bindParamsHi (by simp) _ _
                apply Move.next
                apply Rel.mk (b := 0) callee he he' hsu' hsw' hzu' hzw'
                · apply callee.init; simp [Dce.size_bind]
                · first | exact stk | exact .push pair hf hg hu hw zu zw postok stk
          · have he' := callee.blocks ▸ he
            simp only [he,he',↓reduceDIte,↓reduceIte]; exact .stuck
        | exact hm' hn' eq' clean' hc' =>
          simp only [hm',hn',↓reduceDIte,← eq',gt_iff_lt]
          by_cases he : 0 < m.funcs[c.toNat].blocks.size
          · simp only [he,↓reduceDIte,↓reduceIte,getElem!_pos m.funcs[c.toNat].blocks 0 he,← pair.args]
            cases hrs : f.getArgs o cnt with
            | none => exact .stuck
            | some rs =>
              cases hds : m.funcs[c.toNat].getArgs (m.funcs[c.toNat].blocks[0]).paramsOff
                  (m.funcs[c.toNat].blocks[0]).paramsCnt with
              | none => exact .stuck
              | some ds =>
                dsimp only
                have hzu' : ZeroHi (bindParamsHi m.funcs[c.toNat].numRegs.toNat (Array.replicate m.funcs[c.toNat].numRegs.toNat 0) ds (rs.map (rdReg u))) :=
                  zeroHi_bindParamsHi (by simp) (zeroHi_replicate _) ds _ (by intro q hq; simp only [List.mem_map] at hq; obtain ⟨x,_,rfl⟩ := hq; exact zu x)
                have hzw' : ZeroHi (bindParamsHi m.funcs[c.toNat].numRegs.toNat (Array.replicate m.funcs[c.toNat].numRegs.toNat 0) ds (rs.map (rdReg w))) :=
                  zeroHi_bindParamsHi (by simp) (zeroHi_replicate _) ds _ (by intro q hq; simp only [List.mem_map] at hq; obtain ⟨x,_,rfl⟩ := hq; exact zw x)
                have hsu' : (bindParamsHi m.funcs[c.toNat].numRegs.toNat (Array.replicate m.funcs[c.toNat].numRegs.toNat 0) ds (rs.map (rdReg u))).size ≤
                    (bindParams (Array.replicate m.funcs[c.toNat].numRegs.toNat 0) ds (rs.map (rdReg r))).size := by
                  rw [Dce.size_bind, Array.size_replicate]; exact size_bindParamsHi (by simp) _ _
                have hsw' : (bindParamsHi m.funcs[c.toNat].numRegs.toNat (Array.replicate m.funcs[c.toNat].numRegs.toNat 0) ds (rs.map (rdReg w))).size ≤
                    (bindParams (Array.replicate m.funcs[c.toNat].numRegs.toNat 0) ds (rs.map (rdReg r))).size := by
                  rw [Dce.size_bind, Array.size_replicate]; exact size_bindParamsHi (by simp) _ _
                apply Move.next
                apply Rel.exact hm' hn' eq' clean' hc' hsu' hsw' (hiEq_of_zeroHi hzu' hzw') (maskHolds_of_zeroHi hzu')
                first | exact stk | exact .push pair hf hg hu hw zu zw postok stk
          · simp only [he,↓reduceDIte,↓reduceIte]; exact .stuck
  | @exact id b p r u w xs ys a sn hm hn eq clean hc hu hw heq hmask stk =>
    unfold stepState stepWith
    dsimp only [atPC]
    simp only [hm,hn,↓reduceDIte]
    simp only [← eq]
    by_cases hb : b.toNat < m.funcs[id.toNat].blocks.size
    · simp only [hb,↓reduceDIte]
      cases hs : m.funcs[id.toNat].getSlot? p.toNat with
      | none => exact .stuck
      | some sl =>
        have hcl : slotHiClean m.funcs[id.toNat] clean sl = true :=
          atOp (test := fun _ s => slotHiClean _ clean s) hc hs
        have advKeep {r' a' sn'} (hr' : r'.size = r.size) :
            Move m n (some (.next (atPC id b (p+1) r' u xs a' sn')))
              (some (.next (atPC id b (p+1) r' w ys a' sn'))) :=
          .next (.exact hm hn eq clean hc (hr'.symm ▸ hu) (hr'.symm ▸ hw) heq hmask stk)
        cases sl <;> simp only [slotHiClean] at hcl <;> dsimp only
        case const64 _ d _ =>
          exact .next (.exact hm hn eq clean hc
            (by rw [Dce.size_wr]; exact size_wrRegHi hu d 0)
            (by rw [Dce.size_wr]; exact size_wrRegHi hw d 0)
            (hiEq_wrRegHi hu hw heq d 0) (maskHolds_wrRegHi hu hmask d 0 (fun _ => rfl)) stk)
        case mov _ d x =>
          rw [← heq x]
          have hv : isClean clean d = true → rdReg u x = 0 := fun hd => by
            simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcl
            exact hmask x (hcl.resolve_left (by simp [hd]))
          exact .next (.exact hm hn eq clean hc
            (by rw [Dce.size_wr]; exact size_wrRegHi hu d _)
            (by rw [Dce.size_wr]; exact size_wrRegHi hw d _)
            (hiEq_wrRegHi hu hw heq d _) (maskHolds_wrRegHi hu hmask d _ hv) stk)
        case alu | aluImm =>
          split
          · exact advKeep (Dce.size_wr ..)
          · exact .trap ..
        case wide => exact advKeep (by simp [Dce.size_wr])
        case cmp => exact advKeep (Dce.size_wr ..)
        case select _ d c vt vf =>
          rw [← heq vt, ← heq vf]
          have hv : isClean clean d = true → (if rdReg r c != 0 then rdReg u vt else rdReg u vf) = 0 := fun hd => by
            simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hcl
            obtain ⟨hvt, hvf⟩ := hcl.resolve_left (by simp [hd])
            split <;> first | exact hmask vt hvt | exact hmask vf hvf
          exact .next (.exact hm hn eq clean hc
            (by rw [Dce.size_wr]; exact size_wrRegHi hu d _)
            (by rw [Dce.size_wr]; exact size_wrRegHi hw d _)
            (hiEq_wrRegHi hu hw heq d _) (maskHolds_wrRegHi hu hmask d _ hv) stk)
        case sliceLoad width _ d vid idx _ disp =>
          by_cases h : vid.toNat < a.size <;> simp only [h,↓reduceDIte]
          · by_cases hw128 : (width == .w128) = true
            · simp only [hw128, ↓reduceIte]
              have hv : isClean clean d = true → (a[vid.toNat].readMasked128 (rdReg r idx) disp).2 = 0 := fun hd => by
                have hw' : width = .w128 := beq_iff_eq.mp hw128
                subst hw'; simp [hd] at hcl
              exact .next (.exact hm hn eq clean hc
                (by rw [Dce.size_wr]; exact size_wrRegHi hu d _)
                (by rw [Dce.size_wr]; exact size_wrRegHi hw d _)
                (hiEq_wrRegHi hu hw heq d _) (maskHolds_wrRegHi hu hmask d _ hv) stk)
            · simp only [hw128, Bool.false_eq_true, ↓reduceIte]
              exact .next (.exact hm hn eq clean hc
                (by rw [Dce.size_wr]; exact size_wrRegHi hu d 0)
                (by rw [Dce.size_wr]; exact size_wrRegHi hw d 0)
                (hiEq_wrRegHi hu hw heq d 0) (maskHolds_wrRegHi hu hmask d 0 (fun _ => rfl)) stk)
          · exact .trap ..
        case sliceStore width _ vid _ valReg _ _ =>
          by_cases h : vid.toNat < a.size <;> simp only [h,↓reduceDIte]
          · rw [← heq valReg]
            exact advKeep rfl
          · exact .trap ..
        case atomicLoad64 _ _ _ vid _ _ _ | atomicRmw64 _ _ _ _ vid _ _ _ _ | viewLen _ vid _ =>
          by_cases h : vid.toNat < a.size <;> simp only [h,↓reduceDIte]
          · exact advKeep (Dce.size_wr ..)
          · exact .trap ..
        case atomicCas64 _ _ _ vid _ _ _ _ _ =>
          by_cases h : vid.toNat < a.size <;> simp only [h,↓reduceDIte]
          · exact advKeep (Dce.size_wr ..)
          · exact .trap ..
        case atomicStore64 _ _ vid _ _ _ _ | atomicOr64 _ vid _ _ =>
          by_cases h : vid.toNat < a.size <;> simp only [h,↓reduceDIte]
          · exact advKeep rfl
          · exact .trap ..
        case atomicFence | observePt => exact advKeep rfl
        case fpSimd opCode d s1 s2 s3 imm32 =>
          rw [← heq s1]
          have hs2 : (if s2 == noReg then 0 else rdReg w s2) = (if s2 == noReg then 0 else rdReg u s2) := by
            split <;> first | rfl | exact (heq s2).symm
          have hs3 : (if s3 == noReg then 0 else rdReg w s3) = (if s3 == noReg then 0 else rdReg u s3) := by
            split <;> first | rfl | exact (heq s3).symm
          rw [hs2, hs3]
          cases hev : Sinter.Isa.FloatSimd.evalFpSimdCode opCode (rdReg r s1) (rdReg u s1)
              (if s2 == noReg then 0 else rdReg r s2) (if s2 == noReg then 0 else rdReg u s2)
              (if s3 == noReg then 0 else rdReg r s3) (if s3 == noReg then 0 else rdReg u s3) imm32 with
          | none => exact .trap ..
          | some p =>
            obtain ⟨dLo, dHi⟩ := p
            have hv : isClean clean d = true → dHi = 0 := fun hd => by
              simp only [Bool.or_eq_true, Bool.not_eq_true'] at hcl
              exact evalFpSimdCode_hi_zero (hcl.resolve_left (by simp [hd])) hev
            exact .next (.exact hm hn eq clean hc
              (by rw [Dce.size_wr]; exact size_wrRegHi hu d dHi)
              (by rw [Dce.size_wr]; exact size_wrRegHi hw d dHi)
              (hiEq_wrRegHi hu hw heq d dHi) (maskHolds_wrRegHi hu hmask d dHi hv) stk)
        case br tgt aOff aCnt _ =>
          exact exact_branch a sn hm hn eq clean hc hu hw heq hmask stk hcl
        case brCond cond tb tOff tCnt fb fOff fCnt _ =>
          obtain ⟨htc, hfc⟩ := Bool.and_eq_true_iff.mp hcl
          by_cases test : (rdReg r cond != 0) = true <;> simp only [test,↓reduceIte,Bool.false_eq_true]
          · exact exact_branch a sn hm hn eq clean hc hu hw heq hmask stk htc
          · exact exact_branch a sn hm hn eq clean hc hu hw heq hmask stk hfc
        case brTable idx off cnt d _ =>
          cases m.funcs[id.toNat].getTable off cnt with
          | none => exact .stuck
          | some ts =>
            by_cases ht : (tableTarget ts d (rdReg r idx)).toNat < m.funcs[id.toNat].blocks.size
            · simp only [ht,↓reduceDIte]
              split
              · exact .next (.exact hm hn eq clean hc hu hw heq hmask stk)
              · exact .stuck
            · simp only [ht,↓reduceDIte]; exact .stuck
        case trap => exact .trap ..
        case shapeGuard | shapeLoad | shapeStore => exact .stuck
        case ret _ valReg _ =>
          have h0u : rdReg u valReg = 0 := hmask valReg hcl
          have h0w : rdReg w valReg = 0 := (heq valReg).symm.trans h0u
          rw [h0u, h0w]
          exact return_move stk
        case call ty d tok c o cnt tin | tailCall c o cnt tin =>
          rcases pairs c with ⟨bad,bad'⟩ | entry
          · simp only [Nat.not_lt.mpr bad,Nat.not_lt.mpr bad',↓reduceDIte]
            exact .stuck
          cases entry with
          | opt f' g' P' callee =>
            simp only [callee.hm,callee.hn,↓reduceDIte,callee.src,callee.dst,gt_iff_lt]
            by_cases he : 0 < f'.blocks.size
            · have he' := callee.blocks ▸ he
              obtain ⟨off,len⟩ := callee.params he he'
              simp only [he,he',↓reduceDIte,↓reduceIte,getElem!_pos f'.blocks 0 he,getElem!_pos g'.blocks 0 he',
                ← callee.args,← off,← len,← callee.regs,← callee.entry he he']
              cases hrs : m.funcs[id.toNat].getArgs o cnt with
              | none => exact .stuck
              | some rs =>
                rw [hrs] at hcl; simp only [Option.all_some, List.all_eq_true] at hcl
                cases hds : f'.getArgs f'.blocks[0].paramsOff f'.blocks[0].paramsCnt with
                | none => exact .stuck
                | some ds =>
                  have hzu' : ZeroHi (bindParamsHi f'.numRegs.toNat (Array.replicate f'.numRegs.toNat 0) ds (rs.map (rdReg u))) :=
                    zeroHi_bindParamsHi (by simp) (zeroHi_replicate _) ds _ (by intro q hq; simp only [List.mem_map] at hq; obtain ⟨x,hx,rfl⟩ := hq; exact hmask x (hcl x hx))
                  have hzw' : ZeroHi (bindParamsHi f'.numRegs.toNat (Array.replicate f'.numRegs.toNat 0) ds (rs.map (rdReg w))) :=
                    zeroHi_bindParamsHi (by simp) (zeroHi_replicate _) ds _ (by intro q hq; simp only [List.mem_map] at hq; obtain ⟨x,hx,rfl⟩ := hq; exact (heq x).symm.trans (hmask x (hcl x hx)))
                  have hsu' : (bindParamsHi f'.numRegs.toNat (Array.replicate f'.numRegs.toNat 0) ds (rs.map (rdReg u))).size ≤
                      (bindParams (Array.replicate f'.numRegs.toNat 0) ds (rs.map (rdReg r))).size := by
                    rw [Dce.size_bind, Array.size_replicate]; exact size_bindParamsHi (by simp) _ _
                  have hsw' : (bindParamsHi f'.numRegs.toNat (Array.replicate f'.numRegs.toNat 0) ds (rs.map (rdReg w))).size ≤
                      (bindParams (Array.replicate f'.numRegs.toNat 0) ds (rs.map (rdReg r))).size := by
                    rw [Dce.size_bind, Array.size_replicate]; exact size_bindParamsHi (by simp) _ _
                  apply Move.next
                  apply Rel.mk (b := 0) callee he he' hsu' hsw' hzu' hzw'
                  · apply callee.init; simp [Dce.size_bind]
                  · first | exact stk | exact .pushExact hm hn eq clean hc hu hw heq hmask stk
            · have he' := callee.blocks ▸ he
              simp only [he,he',↓reduceDIte,↓reduceIte]; exact .stuck
          | exact hm' hn' eq' clean' hc' =>
            simp only [hm',hn',↓reduceDIte,← eq',gt_iff_lt]
            by_cases he : 0 < m.funcs[c.toNat].blocks.size
            · simp only [he,↓reduceDIte,↓reduceIte,getElem!_pos m.funcs[c.toNat].blocks 0 he]
              cases hrs : m.funcs[id.toNat].getArgs o cnt with
              | none => exact .stuck
              | some rs =>
                rw [hrs] at hcl; simp only [Option.all_some, List.all_eq_true] at hcl
                cases hds : m.funcs[c.toNat].getArgs (m.funcs[c.toNat].blocks[0]).paramsOff
                    (m.funcs[c.toNat].blocks[0]).paramsCnt with
                | none => exact .stuck
                | some ds =>
                  dsimp only
                  have hzu' : ZeroHi (bindParamsHi m.funcs[c.toNat].numRegs.toNat (Array.replicate m.funcs[c.toNat].numRegs.toNat 0) ds (rs.map (rdReg u))) :=
                    zeroHi_bindParamsHi (by simp) (zeroHi_replicate _) ds _ (by intro q hq; simp only [List.mem_map] at hq; obtain ⟨x,hx,rfl⟩ := hq; exact hmask x (hcl x hx))
                  have hzw' : ZeroHi (bindParamsHi m.funcs[c.toNat].numRegs.toNat (Array.replicate m.funcs[c.toNat].numRegs.toNat 0) ds (rs.map (rdReg w))) :=
                    zeroHi_bindParamsHi (by simp) (zeroHi_replicate _) ds _ (by intro q hq; simp only [List.mem_map] at hq; obtain ⟨x,hx,rfl⟩ := hq; exact (heq x).symm.trans (hmask x (hcl x hx)))
                  have hsu' : (bindParamsHi m.funcs[c.toNat].numRegs.toNat (Array.replicate m.funcs[c.toNat].numRegs.toNat 0) ds (rs.map (rdReg u))).size ≤
                      (bindParams (Array.replicate m.funcs[c.toNat].numRegs.toNat 0) ds (rs.map (rdReg r))).size := by
                    rw [Dce.size_bind, Array.size_replicate]; exact size_bindParamsHi (by simp) _ _
                  have hsw' : (bindParamsHi m.funcs[c.toNat].numRegs.toNat (Array.replicate m.funcs[c.toNat].numRegs.toNat 0) ds (rs.map (rdReg w))).size ≤
                      (bindParams (Array.replicate m.funcs[c.toNat].numRegs.toNat 0) ds (rs.map (rdReg r))).size := by
                    rw [Dce.size_bind, Array.size_replicate]; exact size_bindParamsHi (by simp) _ _
                  apply Move.next
                  apply Rel.exact hm' hn' eq' clean' hc' hsu' hsw' (hiEq_of_zeroHi hzu' hzw') (maskHolds_of_zeroHi hzu')
                  first | exact stk | exact .pushExact hm hn eq clean hc hu hw heq hmask stk
            · simp only [he,↓reduceDIte,↓reduceIte]; exact .stuck
    · simp only [hb,↓reduceDIte]; exact .stuck

def finish (m : SinterModule) (k : Nat) : Option StepOutcome → Option StepOutcome
  | some (.next x) => runSteps k m x
  | o => o

theorem finish_step (m : SinterModule) (x : ExecState) (k : Nat) :
    finish m k (stepState m x) = runSteps (k+1) m x := by
  rw [runSteps]
  cases stepState m x with
  | none => rfl
  | some o => cases o <;> rfl

def Both (m n : SinterModule) (k : Nat) (o : StepOutcome)
    (x y : Option StepOutcome) :=
  (∃ i ≤ k, finish m i x = some o) → (∃ j, finish n j y = some o)

theorem move_sim {o : StepOutcome} {k : Nat}
    (ih : ∀ {x y}, Rel m n x y → Both m n k o (some (.next x)) (some (.next y)) ∧
      Both n m k o (some (.next y)) (some (.next x))) {x y} (h : Move m n x y) :
    Both m n k o x y ∧ Both n m k o y x := by
  have cut (m : SinterModule) (x : ExecState)
      (h : ∃ i ≤ k, finish m i (some (.next x)) = some o) :
      ∃ i ≤ k, finish m i (stepState m x) = some o := by
    obtain ⟨i,hi,h⟩ := h
    cases i with
    | zero => contradiction
    | succ i => exact ⟨i,by omega,(finish_step ..).trans h⟩
  have push (m : SinterModule) (x : ExecState)
      (h : ∃ i, finish m i (stepState m x) = some o) :
      ∃ i, finish m i (some (.next x)) = some o := by
    obtain ⟨i,h⟩ := h
    exact ⟨i+1,(finish_step ..).symm.trans h⟩
  induction h with
  | next r => exact ih r
  | left _ t => exact ⟨fun h => t.1 (cut _ _ h),fun h => push _ _ (t.2 h)⟩
  | right _ t => exact ⟨fun h => push _ _ (t.1 h),fun h => t.2 (cut _ _ h)⟩
  | stuck | ret | trap =>
    constructor <;> rintro ⟨i,_,e⟩ <;> exact ⟨i,e⟩

theorem runs (pairs : Pairs m n) (o : StepOutcome) (k : Nat) {x y} (rel : Rel m n x y) :
    Both m n k o (some (.next x)) (some (.next y)) ∧
    Both n m k o (some (.next y)) (some (.next x)) := by
  induction k generalizing x y with
  | zero => simp [Both,finish,runSteps]
  | succ k ih =>
    have h := move_sim ih (transition pairs rel)
    constructor
    · rintro ⟨i,hi,e⟩
      cases i with
      | zero => contradiction
      | succ i =>
        obtain ⟨j,hj⟩ := h.1 ⟨i,by omega,(finish_step ..).trans e⟩
        exact ⟨j+1,(finish_step ..).symm.trans hj⟩
    · rintro ⟨i,hi,e⟩
      cases i with
      | zero => contradiction
      | succ i =>
        obtain ⟨j,hj⟩ := h.2 ⟨i,by omega,(finish_step ..).trans e⟩
        exact ⟨j+1,(finish_step ..).symm.trans hj⟩

theorem module_sound (pairs : Pairs m n) (eq : m.entryFunc = n.entryFunc)
    (args : List UInt64) (mem : Mem) (o : StepOutcome) :
    (∃ k, evalModule k m args mem = some o) ↔ (∃ k, evalModule k n args mem = some o) := by
  unfold evalModule
  rw [← eq]
  rcases pairs m.entryFunc with ⟨bad,bad'⟩ | entry
  · simp [Nat.not_lt.mpr bad,Nat.not_lt.mpr bad']
  cases entry with
  | opt f g P pair =>
    simp only [pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst]
    by_cases hf : 0 < f.blocks.size
    · have hg := pair.blocks ▸ hf
      obtain ⟨off,cnt⟩ := pair.params hf hg
      simp only [hf,hg,↓reduceDIte,← pair.args,← off,← cnt,← pair.regs,← pair.entry hf hg]
      cases f.getArgs f.blocks[0].paramsOff f.blocks[0].paramsCnt with
      | none => rfl
      | some ds =>
        by_cases len : (ds.length == args.length) = true
        · simp only [len,↓reduceIte]
          have init := pair.init hf (bindParams (Array.replicate f.numRegs.toNat 0) ds args)
            mem (by simp [Dce.size_bind])
          have r := Rel.mk (b := 0) (u := #[]) (w := #[]) (sn := []) pair hf hg
            (Nat.zero_le _) (Nat.zero_le _) zeroHi_empty zeroHi_empty init .nil
          constructor
          · rintro ⟨k,hk⟩; exact (runs pairs o k r).1 ⟨k,Nat.le_refl _,hk⟩
          · rintro ⟨k,hk⟩; exact (runs pairs o k r).2 ⟨k,Nat.le_refl _,hk⟩
        · simp [len]
    · have hg := pair.blocks ▸ hf
      simp [hf,hg]
  | exact hm hn eqf clean hc =>
    simp only [hm,hn,↓reduceDIte,← eqf]
    by_cases hf : 0 < m.funcs[m.entryFunc.toNat].blocks.size
    · simp only [hf,↓reduceDIte]
      cases m.funcs[m.entryFunc.toNat].getArgs
          (m.funcs[m.entryFunc.toNat].blocks[0]).paramsOff
          (m.funcs[m.entryFunc.toNat].blocks[0]).paramsCnt with
      | none => rfl
      | some ds =>
        by_cases len : (ds.length == args.length) = true
        · simp only [len,↓reduceIte]
          let r0 := bindParams (Array.replicate m.funcs[m.entryFunc.toNat].numRegs.toNat 0) ds args
          have r : Rel m n
              (atPC m.entryFunc 0 (m.funcs[m.entryFunc.toNat].blocks[0]).startOp r0 #[] [] mem [])
              (atPC m.entryFunc 0 (m.funcs[m.entryFunc.toNat].blocks[0]).startOp r0 #[] [] mem []) :=
            Rel.exact hm hn eqf clean hc
              (Nat.zero_le _) (Nat.zero_le _) (hiEq_of_zeroHi zeroHi_empty zeroHi_empty)
              (maskHolds_of_zeroHi zeroHi_empty) .nil
          constructor
          · rintro ⟨k,hk⟩; exact (runs pairs o k r).1 ⟨k,Nat.le_refl _,hk⟩
          · rintro ⟨k,hk⟩; exact (runs pairs o k r).2 ⟨k,Nat.le_refl _,hk⟩
        · simp [len]
    · simp [hf]

def targets : SinterSlot → List Edge
  | .br b o n _ => [⟨b,o,n⟩]
  | .brCond _ b o n c k l _ => [⟨b,o,n⟩,⟨c,k,l⟩]
  | _ => []

def picked (r : Words) : SinterSlot → Option Edge
  | .br b o n _ => some ⟨b,o,n⟩
  | .brCond d b o n c k l _ => some (choose r d ⟨b,o,n⟩ ⟨c,k,l⟩)
  | _ => none

theorem picked_mem {e : Edge} (h : picked r s = some e) : e ∈ targets s := by
  cases s <;> simp only [picked,targets,choose] at * <;> try contradiction
  · cases h; simp
  · split at h <;> cases h <;> simp

def isCall : SinterSlot → Bool
  | .call .. => true
  | _ => false

theorem ordinary (s : SinterSlot)
    (jumps : ∀ e, picked r s = some e → edge f g P r a e)
    (more : s.isTerminator = false → ∀ u b, effect s r u a b → P (p+1) u b)
    (call : isCall s = true → ∀ d z b, d ∈ dsts s → P (p+1) (wrReg r d z) b) :
    post f g P p r a s := by
  cases s <;> simp only [post] <;> first
    | exact more rfl
    | exact jumps _ rfl
    | trivial
    | exact more rfl _ _ (written _ _ _ _ _ (by simp [dsts]))
    | exact fun _ _ => call rfl _ _ _ (by simp [dsts])

def correct (f g : SinterFunc) := ∃ P, Law f g P

theorem unchanged (f : SinterFunc) : correct f f := by
  refine ⟨fun _ _ _ => True,⟨⟨rfl,rfl,rfl,fun _ _ => ⟨rfl,rfl⟩,fun _ _ => rfl⟩,
    fun _ _ _ _ => trivial,?_⟩⟩
  intro p r a _
  cases f.getSlot? p.toNat with
  | none => exact .bad
  | some s =>
    exact .keep (ordinary s (fun _ _ _ _ _ _ _ _ => .same rfl trivial)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial))

theorem bind_read (r : Words) (ds : List VReg) (vs : List UInt64) (x : VReg)
    (hx : x ∉ ds) : rdReg (bindParams r ds vs) x = rdReg r x := by
  induction ds generalizing r vs with
  | nil => rfl
  | cons d ds ih =>
    cases vs with
    | nil => rfl
    | cons v vs =>
      simp only [List.mem_cons,not_or] at hx
      exact (ih (wrReg r d v) vs hx.2).trans (rd_other _ _ _ _ hx.1).symm

theorem rd_set {d : VReg} (h : d.toNat < r.size) (z : UInt64) :
    rdReg (wrReg r d z) d = z := by
  change AeGraph.Strict.rd (AeGraph.Strict.wr r d z) d = z
  rw [AeGraph.Strict.rd_wr _ _ _ _ h,ite_eq_left rfl]

def avoids (ds : List VReg) (xs : List VReg) : Bool := xs.all fun x => !ds.contains x

theorem avoids_ok {ds xs : List VReg} (h : avoids ds xs = true) :
    ∀ x ∈ xs, x ∉ ds := by simpa [avoids] using h

end Sinter.Opt.LoopOpt
