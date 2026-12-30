/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.Sem

/-!
# Verified NaN-Boxed Dynamic Values, `Shape` Transition DAGs, C4 `[primary, around]` Vtables & Linear-Token `ShapeGuard` Soundness (`Sinter.Vat.Shape`)

Step 4.1 of the `Mach` 1 kHz Multi-Vat Engine:
1. **64-Bit NaN-Boxed Dynamic Values (`DynVal`)**:
   - Encodes canonical IEEE-754 `f64` doubles (`(bits >>> 48) < 0xFFF8`, covering all finite doubles,
     `±0.0`, `±∞`, and canonical positive quiet NaN `0x7FF8_0000_0000_0000`) alongside tagged 48-bit
     payloads in the negative quiet-NaN range `0xFFF8 .. 0xFFFC` (`null`, `undef`, `bool`, `i32`,
     `objRef`, `capHandle`).
   - `unbox_box` proved in pure kernel arithmetic (`0 bv_decide`, `#trjitt_verify_axioms`), plus
     `#tooth` proof that raw negative-NaN `f64` bit patterns are canonicalized on `boxDynVal` and can
     never forge `objRef` or `capHandle` authority.
2. **Deterministic `Shape` Transition DAGs & C4 `[primary, around]` Vtable Flattening**:
   - Acyclic, prefix-preserving `ShapeDag` mapping `(shapeId, propId) → dense slotIdx` (`2`-op inline
     cache hit) with `shapeTransition_preserves_slots_and_acyclic`.
   - C3/C4 linearization (`c4LinearizeU32`, `c4LinearizeU32_nodup`) + 2-band `[primary, around]`
     method composition flattened into dense integer `FlatVtable` dispatch chains (`0` AST-copy blowup)
     with `around_vtable_intercepts_leaf_override` and inconsistent-diamond `#tooth` refusal.
3. **Linear-Token `ShapeGuard` Soundness (`shapeGuard_linear_tok_sound`)**:
   - Proves both the universal static token-invalidation theorem directly over `Sinter.Ir.checkBlockOps`
     (`stale_guard_after_tok_advance_rejected`) and dynamic `ObjHeap` execution soundness
     (`shapeGuard_linear_tok_sound`) with `PreservesShape` callee summaries: every `shapeLoad` and
     `shapeStore` executes strictly while the target object's live `shapeId` equals the guarded shape
     and `slotIdx < obj.slots.size`, killing across-call / across-mutation shape confusion by construction.
-/

set_option autoImplicit false

namespace Sinter.Vat

open Sinter.Ir

/-! ## 1. 64-Bit NaN-Boxed Dynamic Values (`DynVal`) -/

/-- Canonical positive IEEE-754 binary64 quiet NaN (`top16 = 0x7FF8 < 0xFFF8`). -/
def canonQNaN64 : UInt64 := 0x7FF8000000000000

/-- Dynamic value tags occupying the IEEE-754 negative quiet-NaN prefix space `0xFFF8 .. 0xFFFC`. -/
def tagNullUndef : UInt16 := 0xFFF8
def tagBool      : UInt16 := 0xFFF9
def tagI32       : UInt16 := 0xFFFA
def tagObjRef    : UInt16 := 0xFFFB
def tagCapHandle : UInt16 := 0xFFFC

/-- 64-bit NaN-boxed dynamic values shared across JS/Shape-script, Wasm, and Lean micro-vats. -/
inductive DynVal where
  | f64       (bits : UInt64)
  | i32       (val : UInt32)
  | bool      (b : Bool)
  | null
  | undef
  | objRef    (slabIdx : UInt32) (gen : UInt16)
  | capHandle (capSlot : UInt32) (gen : UInt16)
  deriving DecidableEq, Repr, Inhabited

namespace DynVal

/-- Well-formedness of a canonical `DynVal`: `f64` bits lie outside the negative-qNaN tag space. -/
@[inline] def isCanonF64Bits (bits : UInt64) : Bool :=
  (bits >>> 48) < 0xFFF8

@[inline] def wf : DynVal → Bool
  | .f64 bits => isCanonF64Bits bits
  | _         => true

/-- Pack `(tag16, hi16, lo32)` into `[63:48] = tag16`, `[47:32] = hi16`, `[31:0] = lo32`. -/
@[inline] def packTag48 (tag16 hi16 : UInt16) (lo32 : UInt32) : UInt64 :=
  lo32.toUInt64 ||| (hi16.toUInt64 <<< 32) ||| (tag16.toUInt64 <<< 48)

@[inline] def unpackTop16 (w : UInt64) : UInt16 :=
  (w >>> 48).toUInt16

@[inline] def unpackMid16 (w : UInt64) : UInt16 :=
  ((w >>> 32) &&& 0xFFFF).toUInt16

@[inline] def unpackLo32 (w : UInt64) : UInt32 :=
  (w &&& 0xFFFFFFFF).toUInt32

private theorem unpack_packTag48 (tag16 hi16 : UInt16) (lo32 : UInt32) :
    unpackTop16 (packTag48 tag16 hi16 lo32) = tag16 ∧
    unpackMid16 (packTag48 tag16 hi16 lo32) = hi16 ∧
    unpackLo32 (packTag48 tag16 hi16 lo32) = lo32 := by
  have hshl (x y : UInt64) : (x <<< y).toNat = x.toNat * 2 ^ (y.toNat % 64) % 2 ^ 64 :=
    (UInt64.toNat_shiftLeft x y).trans (congrArg (· % 2 ^ 64) (Nat.shiftLeft_eq _ _))
  have hshr (x y : UInt64) : (x >>> y).toNat = x.toNat / 2 ^ (y.toNat % 64) :=
    (UInt64.toNat_shiftRight x y).trans (Nat.shiftRight_eq_div_pow _ _)
  have ht := tag16.toNat_lt
  have hh := hi16.toNat_lt
  have hl := lo32.toNat_lt
  have hpack : (packTag48 tag16 hi16 lo32).toNat =
      lo32.toNat + hi16.toNat * 4294967296 + tag16.toNat * 281474976710656 := by
    unfold packTag48
    simp only [UInt64.toNat_or, hshl, UInt16.toNat_toUInt64, UInt32.toNat_toUInt64]
    rw [show (32 : UInt64).toNat % 64 = 32 from rfl,
        show (48 : UInt64).toNat % 64 = 48 from rfl,
        Nat.mod_eq_of_lt (by omega : hi16.toNat * 2 ^ 32 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : tag16.toNat * 2 ^ 48 < 2 ^ 64)]
    have h1 : lo32.toNat ||| hi16.toNat * 2 ^ 32 = lo32.toNat + hi16.toNat * 2 ^ 32 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
    have h2 : (lo32.toNat + hi16.toNat * 2 ^ 32) ||| tag16.toNat * 2 ^ 48 =
        lo32.toNat + hi16.toNat * 2 ^ 32 + tag16.toNat * 2 ^ 48 := by
      rw [Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.shiftLeft_eq]; omega
    rw [h1, h2]
  have hmask16 (x : Nat) : x &&& 65535 = x % 65536 := by
    change x &&& (2 ^ 16 - 1) = x % 2 ^ 16
    exact Nat.and_two_pow_sub_one_eq_mod x 16
  have hmask32 (x : Nat) : x &&& 4294967295 = x % 4294967296 := by
    change x &&& (2 ^ 32 - 1) = x % 2 ^ 32
    exact Nat.and_two_pow_sub_one_eq_mod x 32
  refine ⟨?_, ?_, ?_⟩
  · apply UInt16.toNat_inj.mp
    unfold unpackTop16
    rw [UInt64.toNat_toUInt16, hshr, show (48 : UInt64).toNat % 64 = 48 from rfl, hpack]
    omega
  · apply UInt16.toNat_inj.mp
    unfold unpackMid16
    rw [UInt64.toNat_toUInt16, UInt64.toNat_and, hshr, show (32 : UInt64).toNat % 64 = 32 from rfl, hpack,
        show (0xFFFF : UInt64).toNat = 65535 from rfl, hmask16]
    omega
  · apply UInt32.toNat_inj.mp
    unfold unpackLo32
    rw [UInt64.toNat_toUInt32, UInt64.toNat_and, hpack,
        show (0xFFFFFFFF : UInt64).toNat = 4294967295 from rfl, hmask32]
    omega

/-- Box a `DynVal` into an unboxed 64-bit NaN-boxed word. Any non-canonical `f64` NaN in the
    reserved `>= 0xFFF8` tag range is canonicalized to `canonQNaN64`, preventing tag spoofing. -/
@[inline] def box (v : DynVal) : UInt64 :=
  match v with
  | .f64 bits          => if isCanonF64Bits bits then bits else canonQNaN64
  | .null              => packTag48 tagNullUndef 0 0
  | .undef             => packTag48 tagNullUndef 0 1
  | .bool b            => packTag48 tagBool 0 (if b then 1 else 0)
  | .i32 x             => packTag48 tagI32 0 x
  | .objRef idx gen    => packTag48 tagObjRef gen idx
  | .capHandle slt gen => packTag48 tagCapHandle gen slt

/-- Unbox a 64-bit NaN-boxed word back to `DynVal` in branchless tag dispatch. -/
@[inline] def unbox (w : UInt64) : DynVal :=
  if (w >>> 48) < 0xFFF8 then
    .f64 w
  else
    let top := unpackTop16 w
    let mid := unpackMid16 w
    let lo  := unpackLo32 w
    if top == tagNullUndef then
      if lo == 0 then .null else .undef
    else if top == tagBool then
      .bool (lo != 0)
    else if top == tagI32 then
      .i32 lo
    else if top == tagObjRef then
      .objRef lo mid
    else if top == tagCapHandle then
      .capHandle lo mid
    else
      .f64 canonQNaN64

private theorem packTag48_not_f64 {tag16 hi16 : UInt16} {lo32 : UInt32}
    (htag : 0xFFF8 ≤ tag16.toNat) :
    ¬ ((packTag48 tag16 hi16 lo32 >>> 48) < 0xFFF8) := by
  obtain ⟨htop, _, _⟩ := unpack_packTag48 tag16 hi16 lo32
  have hshr : ((packTag48 tag16 hi16 lo32) >>> 48).toNat = tag16.toNat := by
    have hlt64 : ((packTag48 tag16 hi16 lo32) >>> 48).toNat < 65536 := by
      rw [UInt64.toNat_shiftRight, show (48 : UInt64).toNat % 64 = 48 from rfl, Nat.shiftRight_eq_div_pow]
      have hw := (packTag48 tag16 hi16 lo32).toNat_lt
      omega
    have hu16 : unpackTop16 (packTag48 tag16 hi16 lo32) = tag16 := htop
    unfold unpackTop16 at hu16
    have h2 := congrArg UInt16.toNat hu16
    rw [UInt64.toNat_toUInt16, Nat.mod_eq_of_lt hlt64] at h2
    exact h2
  intro hlt
  rw [UInt64.lt_iff_toNat_lt, hshr, show (0xFFF8 : UInt64).toNat = 0xFFF8 from rfl] at hlt
  omega

/-- **Inhabited multi-type NaN-box vector witness** exercising all 7 `DynVal` constructors
    (`+3.14` double, `-0.0` double, `i32`, `bool`, `null`, `undef`, `objRef`, `capHandle`). -/
def sampleDynVals : List DynVal :=
  [.f64 0x40091EB851EB851F, .f64 0x8000000000000000, .i32 0xDEADBEEF,
   .bool true, .bool false, .null, .undef, .objRef 1024 7, .capHandle 42 19]

theorem sampleDynVals_all_wf_and_roundtrip :
    (sampleDynVals.all fun v => v.wf && (unbox (box v) == v)) = true := rfl

#trjitt_verify_axioms sampleDynVals_all_wf_and_roundtrip

/-- **64-Bit NaN-Box Round-Trip Bijection Theorem (`0 bv_decide`, `#trjitt_verify_axioms`)**:
    Every well-formed `DynVal` (`f64`, `i32`, `bool`, `null`, `undef`, `objRef`, `capHandle`)
    unboxes losslessly from its 64-bit `box` representation. -/
theorem unbox_box (v : DynVal) (hwf : v.wf = true) :
    unbox (box v) = v := by
  cases v with
  | f64 bits =>
    unfold wf isCanonF64Bits at hwf
    have hlt : (bits >>> 48) < 0xFFF8 := of_decide_eq_true hwf
    simp [box, unbox, isCanonF64Bits, hlt]
  | null =>
    have hnf := packTag48_not_f64 (tag16 := tagNullUndef) (hi16 := 0) (lo32 := 0) (by decide)
    obtain ⟨ht, _, hl⟩ := unpack_packTag48 tagNullUndef 0 0
    dsimp only [box, unbox]
    rw [ite_eq_right hnf, ht, hl]
    rfl
  | undef =>
    have hnf := packTag48_not_f64 (tag16 := tagNullUndef) (hi16 := 0) (lo32 := 1) (by decide)
    obtain ⟨ht, _, hl⟩ := unpack_packTag48 tagNullUndef 0 1
    dsimp only [box, unbox]
    rw [ite_eq_right hnf, ht, hl]
    rfl
  | bool b =>
    cases b <;> rfl
  | i32 x =>
    have hnf := packTag48_not_f64 (tag16 := tagI32) (hi16 := 0) (lo32 := x) (by decide)
    obtain ⟨ht, _, hl⟩ := unpack_packTag48 tagI32 0 x
    dsimp only [box, unbox]
    rw [ite_eq_right hnf, ht, hl]
    rfl
  | objRef idx gen =>
    have hnf := packTag48_not_f64 (tag16 := tagObjRef) (hi16 := gen) (lo32 := idx) (by decide)
    obtain ⟨ht, hm, hl⟩ := unpack_packTag48 tagObjRef gen idx
    dsimp only [box, unbox]
    rw [ite_eq_right hnf, ht, hm, hl]
    rfl
  | capHandle slt gen =>
    have hnf := packTag48_not_f64 (tag16 := tagCapHandle) (hi16 := gen) (lo32 := slt) (by decide)
    obtain ⟨ht, hm, hl⟩ := unpack_packTag48 tagCapHandle gen slt
    dsimp only [box, unbox]
    rw [ite_eq_right hnf, ht, hm, hl]
    rfl

#trjitt_verify_axioms unbox_box

/-- `#tooth` negative witness: raw IEEE-754 negative-qNaN payload bits passed to `DynVal.f64`
    are scrubbed to `canonQNaN64` upon boxing and can NEVER forge a `capHandle` or `objRef`! -/
theorem tooth_forged_nan_bits_cannot_spoof_capHandle :
    unbox (box (.f64 (packTag48 tagCapHandle 19 42))) = .f64 canonQNaN64 ∧
    unbox (box (.f64 (packTag48 tagCapHandle 19 42))) ≠ .capHandle 42 19 := by
  decide

#trjitt_verify_axioms tooth_forged_nan_bits_cannot_spoof_capHandle

end DynVal

/-! ## 2. Deterministic `Shape` Transition DAGs & 2-Instruction Inline Cache -/

/-- Hidden-class `Shape` descriptor mapping `propIds` to dense 64-bit slot offsets `0 .. slotCount - 1`. -/
structure ShapeDesc where
  shapeId     : UInt32
  parentId?   : Option UInt32
  propIds     : Array UInt32
  transitions : Array (UInt32 × UInt32)
  vtableId    : UInt32
  deriving DecidableEq, Repr, Inhabited

namespace ShapeDesc

@[inline] def slotCount (s : ShapeDesc) : Nat := s.propIds.size

/-- Find dense `slotIdx < s.slotCount` for `propId`. -/
def lookupPropSlot (s : ShapeDesc) (propId : UInt32) : Option UInt32 :=
  let rec go : List UInt32 → Nat → Option UInt32
    | [], _ => none
    | p :: ps, idx => if p == propId then some idx.toUInt32 else go ps (idx + 1)
  go s.propIds.toList 0

end ShapeDesc

/-- Heap object backed by a hidden-class `shapeId` and dense unboxed 64-bit `slots`. -/
structure ShapeObj where
  shapeId : UInt32
  slots   : Array UInt64
  deriving DecidableEq, Repr, Inhabited

/-- 2-instruction inline cache entry `(expectedShape, slotIdx)`. -/
structure InlineCacheEntry where
  expectedShape : UInt32
  slotIdx       : UInt32
  deriving DecidableEq, Repr, Inhabited

/-- Fast 2-op IC hit path: compare `obj.shapeId == ic.expectedShape`, then indexed slot read. -/
@[inline] def icFastLoad (ic : InlineCacheEntry) (obj : ShapeObj) : Option UInt64 :=
  if obj.shapeId == ic.expectedShape then
    if h : ic.slotIdx.toNat < obj.slots.size then some obj.slots[ic.slotIdx.toNat] else none
  else
    none

/-- Acyclic deterministic `Shape` transition table. -/
structure ShapeDag where
  shapes : Array ShapeDesc
  deriving DecidableEq, Repr, Inhabited

def nodupU32 : List UInt32 → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupU32 xs

theorem nodupU32_iff (xs : List UInt32) : nodupU32 xs = true ↔ xs.Nodup := by
  induction xs with
  | nil => simp [nodupU32]
  | cons x tl ih =>
    simp only [nodupU32, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
               decide_eq_false_iff_not, List.nodup_cons, ih]

/-- Validate a `ShapeDag`:
    1. `shapes[i].shapeId == i` and `propIds` are duplicate-free (`< 65536` slots).
    2. Transition keys `(addedProp, nextShapeId)` are duplicate-free (deterministic transitions!).
    3. Every transition `i --addedProp--> nxt` is strictly forward (`i < nxt < shapes.size`, so the
       graph is a strict DAG with zero cycles!), `addedProp` is fresh, and `shapes[nxt].propIds`
       equals `shapes[i].propIds ++ [addedProp]` (prefix slot invariance!). -/
def checkShapeDagWf (dag : ShapeDag) : Bool :=
  let n := dag.shapes.size
  (List.range n).all fun i =>
    let s := dag.shapes[i]!
    s.shapeId.toNat == i &&
    s.propIds.size < 65536 &&
    nodupU32 s.propIds.toList &&
    nodupU32 (s.transitions.toList.map Prod.fst) &&
    (match s.parentId? with
     | none => true
     | some pid => pid.toNat < i) &&
    s.transitions.toList.all fun (prop, nxt) =>
      let ni := nxt.toNat
      i < ni && ni < n &&
      !s.propIds.toList.contains prop &&
      dag.shapes[ni]!.propIds.toList == s.propIds.toList ++ [prop]

/-- Deterministic property-addition shape transition lookup. -/
def transitionShape? (dag : ShapeDag) (curShapeId propId : UInt32) : Option UInt32 :=
  if h : curShapeId.toNat < dag.shapes.size then
    match dag.shapes[curShapeId.toNat].transitions.toList.find? (fun p => p.1 == propId) with
    | some (_, nxt) => some nxt
    | none          => none
  else
    none

/-- **Prefix-Slot Preservation & Strict DAG Acyclicity Theorem (`#trjitt_verify_axioms`)**:
    In any `checkShapeDagWf dag = true`, every transition `transitionShape? dag sid prop = some nxt`
    strictly increases `shapeId` (`sid.toNat < nxt.toNat < dag.shapes.size`, ruling out cycles),
    preserves every existing property ID at its exact dense `slotIdx < src.slotCount`, and places
    `prop` at dense `slotIdx = src.slotCount`! -/
theorem shapeTransition_preserves_slots_and_acyclic (dag : ShapeDag)
    (hwf : checkShapeDagWf dag = true) {sid prop nxt : UInt32}
    (htr : transitionShape? dag sid prop = some nxt) :
    sid.toNat < nxt.toNat ∧
    nxt.toNat < dag.shapes.size ∧
    dag.shapes[nxt.toNat]!.propIds.toList = dag.shapes[sid.toNat]!.propIds.toList ++ [prop] ∧
    ∀ k, k < dag.shapes[sid.toNat]!.propIds.toList.length →
      (dag.shapes[nxt.toNat]!.propIds.toList)[k]? = (dag.shapes[sid.toNat]!.propIds.toList)[k]? := by
  unfold transitionShape? at htr
  by_cases hsid : sid.toNat < dag.shapes.size
  · simp only [hsid, ↓reduceDIte] at htr
    cases hfind : dag.shapes[sid.toNat].transitions.toList.find? (fun p => p.1 == prop) with
    | none => simp [hfind] at htr
    | some pair =>
      rcases pair with ⟨pFound, nxtFound⟩
      simp only [hfind, Option.some.injEq] at htr
      subst htr
      have hmem := List.mem_of_find?_eq_some hfind
      have hpBeq : (pFound == prop) = true := List.find?_some (p := fun p : UInt32 × UInt32 => p.1 == prop) hfind
      have hpEq : pFound = prop := beq_iff_eq.mp hpBeq
      subst hpEq
      unfold checkShapeDagWf at hwf
      have hi := List.all_eq_true.mp hwf sid.toNat (List.mem_range.mpr hsid)
      have hGet : dag.shapes[sid.toNat]! = dag.shapes[sid.toNat] := getElem!_pos dag.shapes sid.toNat hsid
      rw [hGet] at hi
      simp only [Bool.and_eq_true] at hi
      have hEdge := List.all_eq_true.mp hi.2 (pFound, nxtFound) hmem
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hEdge
      rw [hGet]
      refine ⟨hEdge.1.1.1, hEdge.1.1.2, hEdge.2, ?_⟩
      intro k hk
      rw [hEdge.2, List.getElem?_append_left hk]
  · simp [hsid] at htr

#trjitt_verify_axioms shapeTransition_preserves_slots_and_acyclic

/-! ## 3. C4 `[primary, around]` Open-Object Vtables Flattened to Dense Slots (`0` AST-Copy Blowup) -/

/-- One open-object class/mixin layer with C4 parents and 2-band `[primary, around]` method bindings. -/
structure MethodLayer where
  classId : UInt32
  parents : List UInt32
  primary : List (UInt32 × UInt32)  -- `(methodSlot, funcId)`
  around  : List (UInt32 × UInt32)  -- `(methodSlot, wrapperFuncId)`
  deriving DecidableEq, Repr, Inhabited

/-- Pick the first head `c` in `seqs` that never appears in the tail of any list in `seqs`. -/
def c4PickHead (seqs : List (List UInt32)) : Option UInt32 :=
  seqs.findSome? fun l =>
    match l with
    | [] => none
    | c :: _ => if seqs.any (fun l' => l'.tail.contains c) then none else some c

/-- Strip `c` from the head of every list in `seqs`. -/
def c4PopHead (c : UInt32) (seqs : List (List UInt32)) : List (List UInt32) :=
  seqs.map fun l =>
    match l with
    | h :: tl => if h == c then tl else h :: tl
    | []      => []

/-- Fuel-bounded pure structural C3/C4 merge (`0` `WellFounded.fix`). -/
def c4MergeFuel : Nat → List (List UInt32) → Option (List UInt32)
  | 0, seqs => if seqs.all List.isEmpty then some [] else none
  | fuel + 1, seqs =>
    if seqs.all List.isEmpty then
      some []
    else
      match c4PickHead seqs with
      | none => none
      | some c =>
        match c4MergeFuel fuel (c4PopHead c seqs) with
        | some rest => if rest.contains c then none else some (c :: rest)
        | none => none

def c4TotalLen : List (List UInt32) → Nat
  | [] => 0
  | l :: ls => l.length + c4TotalLen ls

def c4MergeU32 (seqs : List (List UInt32)) : Option (List UInt32) :=
  c4MergeFuel (c4TotalLen seqs + 1) seqs

/-- Linearize class `cid` against `layers` using pure fuel-bounded structural recursion. -/
def c4LinearizeFuel (layers : List MethodLayer) : Nat → UInt32 → Option (List UInt32)
  | 0, _ => none
  | fuel + 1, cid =>
    match layers.find? (fun L => L.classId == cid) with
    | none => none
    | some L =>
      if !nodupU32 L.parents then none else
      let parentMros? : Option (List (List UInt32)) :=
        L.parents.foldr (fun p acc? =>
          match c4LinearizeFuel layers fuel p, acc? with
          | some mroP, some acc => some (mroP :: acc)
          | _, _ => none) (some [])
      match parentMros? with
      | none => none
      | some pmros =>
        let inputs := pmros ++ [L.parents]
        if inputs.any (fun s => s.contains cid) then none else
        match c4MergeU32 inputs with
        | some merged => if merged.contains cid then none else some (cid :: merged)
        | none => none

def c4LinearizeU32 (layers : List MethodLayer) (cid : UInt32) : Option (List UInt32) :=
  c4LinearizeFuel layers layers.length cid

private theorem c4MergeFuel_nodup : ∀ (fuel : Nat) (seqs : List (List UInt32)) (out : List UInt32),
    c4MergeFuel fuel seqs = some out → out.Nodup
  | 0, seqs, out, h => by
    unfold c4MergeFuel at h
    split at h
    · injection h with hEq; subst hEq; exact List.nodup_nil
    · nomatch h
  | fuel + 1, seqs, out, h => by
    unfold c4MergeFuel at h
    cases hAll : seqs.all List.isEmpty with
    | true =>
      rw [hAll] at h; simp only [↓reduceIte, Option.some.injEq] at h
      subst h; exact List.nodup_nil
    | false =>
      rw [hAll] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases hp : c4PickHead seqs with
      | none => rw [hp] at h; nomatch h
      | some c =>
        rw [hp] at h; dsimp only at h
        cases hm : c4MergeFuel fuel (c4PopHead c seqs) with
        | none => rw [hm] at h; nomatch h
        | some rest =>
          rw [hm] at h; dsimp only at h
          cases hc : rest.contains c with
          | true => rw [hc] at h; simp at h
          | false =>
            rw [hc] at h
            simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
            subst h
            refine List.nodup_cons.mpr ⟨?_, c4MergeFuel_nodup fuel _ rest hm⟩
            intro hmem
            have ht : rest.contains c = true := List.contains_iff_mem.mpr hmem
            rw [hc] at ht; nomatch ht

/-- **C4 Linearization Duplicate-Freeness Theorem (`#trjitt_verify_axioms`)**:
    Every diamond ancestor appears at most once in any accepted C4 MRO (`mro.Nodup`). -/
theorem c4LinearizeU32_nodup (layers : List MethodLayer) (cid : UInt32) (mro : List UInt32)
    (h : c4LinearizeU32 layers cid = some mro) :
    mro.Nodup := by
  unfold c4LinearizeU32 at h
  cases hLen : layers.length with
  | zero => rw [hLen] at h; nomatch h
  | succ fuel =>
    rw [hLen] at h
    unfold c4LinearizeFuel at h
    cases hf : layers.find? (fun L => L.classId == cid) with
    | none => rw [hf] at h; nomatch h
    | some L =>
      rw [hf] at h; dsimp only at h
      cases hnd : (!nodupU32 L.parents) with
      | true => rw [hnd] at h; simp at h
      | false =>
        rw [hnd] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases hPm : (L.parents.foldr (fun p acc? =>
            match c4LinearizeFuel layers fuel p, acc? with
            | some mroP, some acc => some (mroP :: acc)
            | _, _ => none) (some [])) with
        | none => rw [hPm] at h; nomatch h
        | some pmros =>
          rw [hPm] at h; dsimp only at h
          cases hAny : ((pmros ++ [L.parents]).any fun s => s.contains cid) with
          | true => rw [hAny] at h; simp at h
          | false =>
            rw [hAny] at h; simp only [Bool.false_eq_true, ↓reduceIte] at h
            cases hm : c4MergeU32 (pmros ++ [L.parents]) with
            | none => rw [hm] at h; nomatch h
            | some merged =>
              rw [hm] at h; dsimp only at h
              cases hmc : merged.contains cid with
              | true => rw [hmc] at h; simp at h
              | false =>
                rw [hmc] at h
                simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h
                subst h
                refine List.nodup_cons.mpr ⟨?_, c4MergeFuel_nodup _ _ merged hm⟩
                intro hIn
                have ht : merged.contains cid = true := List.contains_iff_mem.mpr hIn
                rw [hmc] at ht; nomatch ht

#trjitt_verify_axioms c4LinearizeU32_nodup

/-- `#tooth` witness: inconsistent diamond hierarchy (`Left` wants `[A, B]`, `Right` wants `[B, A]`)
    is deterministically rejected by `c4LinearizeU32`! -/
def inconsistentDiamondLayers : List MethodLayer :=
  [ { classId := 1, parents := [], primary := [], around := [] },
    { classId := 2, parents := [], primary := [], around := [] },
    { classId := 3, parents := [1, 2], primary := [], around := [] },
    { classId := 4, parents := [2, 1], primary := [], around := [] },
    { classId := 5, parents := [3, 4], primary := [], around := [] } ]

theorem tooth_c4_inconsistent_diamond_refused :
    c4LinearizeU32 inconsistentDiamondLayers 5 = none := rfl

#trjitt_verify_axioms tooth_c4_inconsistent_diamond_refused

/-- Dense dispatch target in a flattened `[primary, around]` vtable (`0` AST duplication!). -/
inductive VtableEntry where
  | unimplemented
  | directFn  (fnId : UInt32)
  | aroundRef (chainIdx : UInt32)
  deriving DecidableEq, Repr, Inhabited

/-- One node in the flat `around` wrapper chain (`wrapperFn` receives `nextTarget` as `super`). -/
structure AroundChainNode where
  wrapperFn  : UInt32
  nextTarget : VtableEntry
  deriving DecidableEq, Repr, Inhabited

/-- Flattened fixed-width vtable + flat `around` chain arena. -/
structure FlatVtable where
  slots      : Array VtableEntry
  chainArena : Array AroundChainNode
  deriving DecidableEq, Repr, Inhabited

/-- Flatten a 2-band `[primary, around]` MRO (`mro` ordered most-specific `C_0` first) into a dense
    `FlatVtable` of width `numMethods` in $O(|mro| + |bindings|)$ space with **zero** AST copying:
    - Band 1 folds `primary` from `mro.reverse` (least-specific to most-specific, so leaf `override` wins).
    - Band 2 wraps `around` from `mro.reverse` outside Band 1 (so ancestor `around` wrappers intercept
      even leaf subclass `primary` overrides, while `super` dispatches to the leaf override!). -/
def flattenTwoBandVtable (layers : List MethodLayer) (mro : List UInt32) (numMethods : Nat) : FlatVtable :=
  let revLayers : List MethodLayer :=
    mro.reverse.filterMap fun cid => layers.find? (fun L => L.classId == cid)
  -- Band 1: primary method overrides (most-specific overwrites least-specific)
  let slotsAfterPrimary := revLayers.foldl (init := Array.replicate numMethods VtableEntry.unimplemented)
    fun slots L =>
      L.primary.foldl (fun acc (mSlot, fnId) =>
        if mSlot.toNat < acc.size then acc.set! mSlot.toNat (.directFn fnId) else acc) slots
  -- Band 2: around wrappers pushed onto flat `chainArena`
  revLayers.foldl (init := ({ slots := slotsAfterPrimary, chainArena := #[] } : FlatVtable))
    fun vt L =>
      L.around.foldl (fun cur (mSlot, wrapFn) =>
        if h : mSlot.toNat < cur.slots.size then
          let prev := cur.slots[mSlot.toNat]
          let idx := cur.chainArena.size.toUInt32
          let node : AroundChainNode := { wrapperFn := wrapFn, nextTarget := prev }
          { slots := cur.slots.set! mSlot.toNat (.aroundRef idx)
            chainArena := cur.chainArena.push node }
        else cur) vt

/-- Evaluate a `VtableEntry` against an interpretation of primary functions `evalPrim : UInt32 → UInt64`
    and around wrappers `evalWrap : UInt32 → UInt64 → UInt64` (`wrapperFn` applied to `superResult`). -/
def evalVtableEntry (chainArena : Array AroundChainNode)
    (evalPrim : UInt32 → UInt64) (evalWrap : UInt32 → UInt64 → UInt64) :
    Nat → VtableEntry → Option UInt64
  | _, .unimplemented => none
  | _, .directFn fnId => some (evalPrim fnId)
  | 0, .aroundRef _   => none
  | fuel + 1, .aroundRef idx =>
    if h : idx.toNat < chainArena.size then
      let node := chainArena[idx.toNat]
      (evalVtableEntry chainArena evalPrim evalWrap fuel node.nextTarget).map (evalWrap node.wrapperFn)
    else none

def dispatchFlatVtable (vt : FlatVtable) (methodSlot : UInt32)
    (evalPrim : UInt32 → UInt64) (evalWrap : UInt32 → UInt64 → UInt64) : Option UInt64 :=
  if h : methodSlot.toNat < vt.slots.size then
    evalVtableEntry vt.chainArena evalPrim evalWrap (vt.chainArena.size + 1) vt.slots[methodSlot.toNat]
  else none

/-- **`around` Interception Over Subclass `primary` Override in Flattened Vtables (`#trjitt_verify_axioms`)**:
    When `Base` (`classId = 1`) defines `primary(0) := baseFn` AND `around(0) := wrapFn`, and leaf
    subclass `Sub` (`classId = 2`, parent `[1]`) overrides `primary(0) := subFn`:
    1. `c4LinearizeU32` produces `some [2, 1]`;
    2. `flattenTwoBandVtable` allocates **exactly 1** `AroundChainNode` (`0` AST-copy blowup);
    3. Dispatching slot `0` invokes `wrapFn` around `subFn` (`evalWrap wrapFn (evalPrim subFn)`),
       so `Base`'s capability/membrane `around` wrapper cannot be bypassed by `Sub`'s override,
       while `super` inside `wrapFn` resolves to `Sub`'s override `subFn`! -/
theorem around_vtable_intercepts_leaf_override (baseFn subFn wrapFn : UInt32)
    (evalPrim : UInt32 → UInt64) (evalWrap : UInt32 → UInt64 → UInt64) :
    let layers : List MethodLayer :=
      [ { classId := 1, parents := [],  primary := [(0, baseFn)], around := [(0, wrapFn)] },
        { classId := 2, parents := [1], primary := [(0, subFn)],  around := [] } ]
    c4LinearizeU32 layers 2 = some [2, 1] ∧
    (flattenTwoBandVtable layers [2, 1] 2).chainArena.size = 1 ∧
    dispatchFlatVtable (flattenTwoBandVtable layers [2, 1] 2) 0 evalPrim evalWrap =
      some (evalWrap wrapFn (evalPrim subFn)) := by
  refine ⟨rfl, rfl, rfl⟩

#trjitt_verify_axioms around_vtable_intercepts_leaf_override

/-! ## 4. Linear-Token `ShapeGuard` Static & Dynamic Soundness -/

/-- **Static Linear-Token Invalidation Theorem Directly Over `Sinter.Ir.checkBlockOps`
    (`#trjitt_verify_axioms`)**:
    Whenever `curTok ∉ guards.map GuardFact.tokReg` AND every guard's token belongs to the already-seen
    `defined` set (`∀ gf ∈ guards, gf.tokReg ∈ defined`), NO operation anywhere in `ops` can ever
    validate against ANY old `gf ∈ guards`!
    In particular, the moment ANY `sliceStore`, `call`, or `shapeStore` transitions `tok → tok'`
    (`tok' ∉ defined`), every pre-existing `ShapeGuard` bound to `tok` becomes permanently dead for
    the remainder of the basic block unless re-guarded under `tok'`! -/
theorem checkBlockOps_fresh_tok_never_returns {mods : Array SinterFunc} {fn : SinterFunc} :
    ∀ (ops : List SinterSlot) (curTok : VReg) (defined : List VReg) (guards : List GuardFact)
      (oldGuard : VReg),
      (∀ gf ∈ guards, gf.guardReg = oldGuard → gf.tokReg ∈ defined ∧ gf.tokReg ≠ curTok) →
      ¬ defined.contains oldGuard = false →
      (∀ pre s post, ops = pre ++ s :: post →
        (∃ dst obj tok idx, s = .shapeLoad dst obj oldGuard tok idx) ∨
        (∃ tOut obj vr tIn idx, s = .shapeStore tOut obj vr oldGuard tIn idx) →
        checkBlockOps mods fn ops curTok defined guards = none)
  | [], _, _, _, _, _, _, pre, _, _, hEq, _ => by
    cases pre <;> simp at hEq
  | op :: rest, curTok, defined, guards, oldGuard, hDead, hOldInDef, pre, s, post, hEq, hUse => by
    cases pre with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      rcases hUse with ⟨dst, obj, tok, idx, rfl⟩ | ⟨tOut, obj, vr, tIn, idx, rfl⟩
      · unfold checkBlockOps
        dsimp [SinterSlot.isTerminator]
        by_cases htc : tok == curTok
        · have htokEq : tok = curTok := beq_iff_eq.mp htc
          subst htokEq
          have hvg : (guards.any fun gf => gf.guardReg == oldGuard && gf.objReg == obj && gf.tokReg == tok) = false := by
            rw [Bool.eq_false_iff]
            intro hany
            obtain ⟨gf, hmem, hp⟩ := List.any_eq_true.mp hany
            simp only [Bool.and_eq_true, beq_iff_eq] at hp
            exact (hDead gf hmem hp.1.1).2 hp.2
          simp [hvg]
        · simp [htc]
      · unfold checkBlockOps
        dsimp [SinterSlot.isTerminator]
        by_cases htc : tIn == curTok
        · have htokEq : tIn = curTok := beq_iff_eq.mp htc
          subst htokEq
          have hvg : (guards.any fun gf => gf.guardReg == oldGuard && gf.objReg == obj && gf.tokReg == tIn) = false := by
            rw [Bool.eq_false_iff]
            intro hany
            obtain ⟨gf, hmem, hp⟩ := List.any_eq_true.mp hany
            simp only [Bool.and_eq_true, beq_iff_eq] at hp
            exact (hDead gf hmem hp.1.1).2 hp.2
          simp [hvg]
        · simp [htc]
    | cons hd preTail =>
      simp only [List.cons_append, List.cons.injEq] at hEq
      rcases hEq with ⟨hOpEq, hRestEq⟩
      subst op
      have hOldMem : defined.contains oldGuard = true := by
        cases hc : defined.contains oldGuard
        · exfalso; exact hOldInDef hc
        · rfl
      -- Helper: adding any non-oldGuard registers to `defined` preserves `hDead` and `oldGuard ∈ defined`
      have stepSameTok : ∀ (def' : List VReg),
          (∀ r ∈ defined, r ∈ def') →
          checkBlockOps mods fn rest curTok def' guards = none := by
        intro def' hSub
        refine checkBlockOps_fresh_tok_never_returns rest curTok def' guards oldGuard ?_ ?_ preTail s post hRestEq hUse
        · intro gf hmem hg
          obtain ⟨h1, h2⟩ := hDead gf hmem hg
          exact ⟨hSub _ h1, h2⟩
        · intro hFalse
          have hm : oldGuard ∈ def' := hSub oldGuard (List.contains_iff_mem.mp hOldMem)
          rw [List.contains_iff_mem.mpr hm] at hFalse
          nomatch hFalse
      have stepFreshTok : ∀ (tokOut : VReg) (defBase : List VReg),
          (∀ r ∈ defined, r ∈ defBase) →
          defBase.contains tokOut = false →
          checkBlockOps mods fn rest tokOut (tokOut :: defBase) guards = none := by
        intro tokOut defBase hSub hNotIn
        refine checkBlockOps_fresh_tok_never_returns rest tokOut (tokOut :: defBase) guards oldGuard ?_ ?_ preTail s post hRestEq hUse
        · intro gf hmem hg
          obtain ⟨h1, _⟩ := hDead gf hmem hg
          have hInBase : gf.tokReg ∈ defBase := hSub _ h1
          have hNe : gf.tokReg ≠ tokOut := by
            intro heq; subst heq
            rw [List.contains_iff_mem.mpr hInBase] at hNotIn
            nomatch hNotIn
          exact ⟨List.mem_cons_of_mem _ hInBase, hNe⟩
        · intro hFalse
          have hm : oldGuard ∈ tokOut :: defBase :=
            List.mem_cons_of_mem _ (hSub oldGuard (List.contains_iff_mem.mp hOldMem))
          rw [List.contains_iff_mem.mpr hm] at hFalse
          nomatch hFalse
      cases hChk : checkBlockOps mods fn (hd :: rest) curTok defined guards with
      | none => rfl
      | some outVal =>
        exfalso
        unfold checkBlockOps at hChk
        by_cases hTerm : hd.isTerminator
        · simp [hTerm] at hChk
        · simp only [hTerm, Bool.false_eq_true, ↓reduceIte] at hChk
          have hDefNonTok : ∀ {dst ty defBase d'},
              checkDefineNonTok fn defBase dst ty = some d' → d' = dst :: defBase := by
            intro dst ty defBase d' h1
            unfold checkDefineNonTok at h1
            split at h1 <;> cases h1; rfl
          have hDefFreshTok : ∀ {tOut defBase d'},
              checkDefineFreshTok fn defBase tOut = some d' →
              defBase.contains tOut = false ∧ d' = tOut :: defBase := by
            intro tOut defBase d' h1
            unfold checkDefineFreshTok at h1
            cases hc : defBase.contains tOut
            · rw [hc] at h1
              by_cases hr : (regTy? fn tOut == some .tok)
              · simp [hr] at h1; exact ⟨rfl, h1.symm⟩
              · simp [hr] at h1
            · rw [hc] at h1; simp at h1
          cases hd <;> dsimp only at hChk
          case br | brCond | brTable | tailCall | ret | trap =>
            simp [SinterSlot.isTerminator] at hTerm
          case observePt _ tok =>
            split at hChk
            · rw [stepSameTok defined (fun _ h => h)] at hChk; nomatch hChk
            · nomatch hChk
          case const64 ty dst _ =>
            cases hD : checkDefineNonTok fn defined dst ty with
            | none => rw [hD] at hChk; nomatch hChk
            | some def' =>
              rw [hD] at hChk; dsimp only at hChk
              rw [hDefNonTok hD, stepSameTok (dst :: defined) (fun _ h => List.mem_cons_of_mem _ h)] at hChk
              nomatch hChk
          case mov _ dst _ | select _ dst _ _ _ | cmp _ _ dst _ _ | sliceLoad _ _ dst _ _ _ _ | viewLen dst _ _ | shapeLoad dst _ _ _ _ =>
            split at hChk
            · cases hD : checkDefineNonTok fn defined dst _ with
              | none => rw [hD] at hChk; nomatch hChk
              | some def' =>
                rw [hD] at hChk; dsimp only at hChk
                rw [hDefNonTok hD, stepSameTok (dst :: defined) (fun _ h => List.mem_cons_of_mem _ h)] at hChk
                nomatch hChk
            · nomatch hChk
          case alu _ dst _ _ | aluImm _ dst _ _ | fpSimd _ dst _ _ _ _ =>
            split at hChk
            · cases hR : regTy? fn dst with
              | none => rw [hR] at hChk; nomatch hChk
              | some ty =>
                rw [hR] at hChk; dsimp only at hChk
                cases hD : checkDefineNonTok fn defined dst ty with
                | none => rw [hD] at hChk; nomatch hChk
                | some def' =>
                  rw [hD] at hChk; dsimp only at hChk
                  rw [hDefNonTok hD, stepSameTok (dst :: defined) (fun _ h => List.mem_cons_of_mem _ h)] at hChk
                  nomatch hChk
            · nomatch hChk
          case wide _ dLo dHi _ _ _ =>
            split at hChk
            · cases hD1 : checkDefineNonTok fn defined dLo .i64 with
              | none => rw [hD1] at hChk; nomatch hChk
              | some def1 =>
                rw [hD1] at hChk; dsimp only at hChk
                cases hD2 : checkDefineNonTok fn def1 dHi .i64 with
                | none => rw [hD2] at hChk; nomatch hChk
                | some def2 =>
                  rw [hD2] at hChk; dsimp only at hChk
                  rw [hDefNonTok hD2, hDefNonTok hD1,
                      stepSameTok (dHi :: dLo :: defined) (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))] at hChk
                  nomatch hChk
            · nomatch hChk
          case sliceStore w tokOut _ idx valReg tokIn _ =>
            cases hC : (tokIn == curTok && isDefinedTy fn defined idx .i64 &&
                if w == .w128 then isDefinedTy fn defined valReg .v128 else isDefinedNonTok fn defined valReg) with
            | false => rw [hC] at hChk; nomatch hChk
            | true =>
              rw [hC] at hChk; simp only [↓reduceIte] at hChk
              cases hF : checkDefineFreshTok fn defined tokOut with
              | none => simp [hF] at hChk
              | some def' =>
                simp only [hF] at hChk
                obtain ⟨hFr, rfl⟩ := hDefFreshTok hF
                rw [stepFreshTok tokOut defined (fun _ h => h) hFr] at hChk
                nomatch hChk
          case atomicLoad64 dst tokOut _ _ _ _ _ | atomicCas64 dst tokOut _ _ _ _ _ _ _
             | atomicRmw64 _ dst tokOut _ _ _ _ _ _ =>
            split at hChk
            · cases hd : checkDefineNonTok fn defined dst .i64 with
              | none => simp [hd] at hChk
              | some ds =>
                cases ht : checkDefineFreshTok fn ds tokOut with
                | none => simp [hd,ht] at hChk
                | some ts =>
                  simp only [hd,ht,Option.bind,Bind.bind] at hChk
                  obtain ⟨hf,rfl⟩ := hDefFreshTok ht
                  have sub : ∀ r ∈ defined, r ∈ ds := fun _ h => hDefNonTok hd ▸ List.mem_cons_of_mem _ h
                  rw [stepFreshTok tokOut ds sub hf] at hChk
                  nomatch hChk
            · nomatch hChk
          case atomicStore64 tokOut _ _ _ _ _ _ | atomicFence tokOut _ _ =>
            split at hChk
            · cases ht : checkDefineFreshTok fn defined tokOut with
              | none => simp [ht] at hChk
              | some ts =>
                simp only [ht,Option.bind,Bind.bind] at hChk
                obtain ⟨hf,rfl⟩ := hDefFreshTok ht
                rw [stepFreshTok tokOut defined (fun _ h => h) hf] at hChk
                nomatch hChk
            · nomatch hChk
          case atomicOr64 tokOut _ _ _ | shapeStore tokOut _ _ _ _ _ =>
            split at hChk
            · cases hF : checkDefineFreshTok fn defined tokOut with
              | none => simp [hF] at hChk
              | some def' =>
                simp only [hF] at hChk
                obtain ⟨hFr, rfl⟩ := hDefFreshTok hF
                rw [stepFreshTok tokOut defined (fun _ h => h) hFr] at hChk
                nomatch hChk
            · nomatch hChk
          case call retTy dst tokOut calleeId argsOff argsCnt tokIn =>
            by_cases hc : calleeId.toNat < mods.size
            · simp only [hc, ↓reduceDIte] at hChk
              cases hA : fn.getArgs argsOff argsCnt with
              | none => simp [hA] at hChk
              | some argRegs =>
                simp only [hA] at hChk
                cases hCallOk : (tokIn == curTok && mods[calleeId.toNat].arity == argsCnt &&
                    mods[calleeId.toNat].retTy == retTy && argRegs.all (isDefinedNonTok fn defined)) with
                | false => simp [hCallOk] at hChk
                | true =>
                  simp only [hCallOk, ↓reduceIte] at hChk
                  cases hD1 : checkDefineNonTok fn defined dst retTy with
                  | none => simp [hD1] at hChk
                  | some def1 =>
                    simp only [hD1] at hChk
                    cases hF2 : checkDefineFreshTok fn def1 tokOut with
                    | none => simp [hF2] at hChk
                    | some def2 =>
                      simp only [hF2] at hChk
                      obtain ⟨hFr2, rfl⟩ := hDefFreshTok hF2
                      have hSub1 : ∀ r ∈ defined, r ∈ def1 := fun _ h => hDefNonTok hD1 ▸ List.mem_cons_of_mem _ h
                      rw [stepFreshTok tokOut def1 hSub1 hFr2] at hChk
                      nomatch hChk
            · simp [hc] at hChk
          case shapeGuard dstGuard obj tok shapeId =>
            cases hcTrue : (tok == curTok && isDefinedTy fn defined obj .i64 &&
                !defined.contains dstGuard && (regTy? fn dstGuard == some .shapeGuard)) with
            | false => rw [hcTrue] at hChk; nomatch hChk
            | true =>
              rw [hcTrue] at hChk; simp only [↓reduceIte] at hChk
              have hNeGuard : dstGuard ≠ oldGuard := by
                intro heq
                rw [heq, hOldMem] at hcTrue
                simp [Bool.not_true] at hcTrue
              let gfNew : GuardFact := { guardReg := dstGuard, objReg := obj, tokReg := curTok, shapeId }
              have hNext := checkBlockOps_fresh_tok_never_returns (mods := mods) (fn := fn)
                rest curTok (dstGuard :: defined) (gfNew :: guards) oldGuard
                (fun gf hmem hg => by
                  rcases List.mem_cons.mp hmem with rfl | hTail
                  · exact absurd hg hNeGuard
                  · obtain ⟨h1, h2⟩ := hDead gf hTail hg
                    exact ⟨List.mem_cons_of_mem _ h1, h2⟩)
                (fun hFalse => by
                  have hm : oldGuard ∈ dstGuard :: defined := List.mem_cons_of_mem _ (List.contains_iff_mem.mp hOldMem)
                  rw [List.contains_iff_mem.mpr hm] at hFalse; nomatch hFalse)
                preTail s post hRestEq hUse
              rw [hNext] at hChk; nomatch hChk

#trjitt_verify_axioms checkBlockOps_fresh_tok_never_returns

/-! ### Shape-Aware Verifier with `PreservesShape` Callee Summaries & Dynamic Heap Soundness -/

/-- Callee heap-shape effect summary:
    - `mayMutateShapes`: arbitrary heap/shape transitions possible (`tok → tok'` kills caller `ShapeGuard`s).
    - `preservesAllShapes`: verified pure/slot-only procedure that never alters any live object's `shapeId`
      or `slots.size` (allowing caller `ShapeGuard`s to re-bind cleanly to `tokOut`). -/
inductive CalleeShapeSummary where
  | mayMutateShapes
  | preservesAllShapes
  deriving DecidableEq, Repr, Inhabited

abbrev ObjHeap := Array ShapeObj

/-- `heap` conforms to `dag`: every object's `shapeId` exists in `dag` and its dense `slots` array has
    exact length `dag.shapes[shapeId].slotCount`. -/
def checkObjHeapWf (dag : ShapeDag) (heap : ObjHeap) : Bool :=
  heap.toList.all fun obj =>
    if h : obj.shapeId.toNat < dag.shapes.size then
      obj.slots.size == dag.shapes[obj.shapeId.toNat].propIds.size
    else
      false

/-- Semantic contract of a `.preservesAllShapes` callee: existing objects in `heap` remain present in
    `heap'` with identical `shapeId` and `slots.size`. -/
def PreservesHeapShapes (heap heap' : ObjHeap) : Prop :=
  heap.size ≤ heap'.size ∧
  ∀ i (hi : i < heap.size) (hi' : i < heap'.size),
    (heap'[i]'hi').shapeId = (heap[i]'hi).shapeId ∧
    (heap'[i]'hi').slots.size = (heap[i]'hi).slots.size

/-- Static check that `fn` satisfies `.preservesAllShapes`: contains no `sliceStore` or `atomicOr64` (raw memory write
    that could overwrite headers) and every `call`/`tailCall` targets a `.preservesAllShapes` callee. -/
def verifyFuncPreservesShapes (summaries : Array CalleeShapeSummary) (fn : SinterFunc) : Bool :=
  (List.range fn.numOps.toNat).all fun i =>
    match fn.getSlot? i with
    | none => false
    | some (.atomicStore64 ..) | some (.atomicRmw64 ..) | some (.atomicCas64 ..)
    | some (.sliceStore ..) | some (.atomicOr64 ..) => false
    | some (.call _ _ _ cid ..) | some (.tailCall cid ..) =>
      if h : cid.toNat < summaries.size then summaries[cid.toNat] == .preservesAllShapes else false
    | some _ => true

def shapeRegTy (fn : SinterFunc) (r : VReg) : Option ValTy :=
  if h : r.toNat < fn.regTypes.size then some fn.regTypes[r.toNat] else none

def shapeDefNonTok (fn : SinterFunc) (defined : List VReg) (r : VReg) : Bool :=
  defined.contains r && match shapeRegTy fn r with | some ty => ty != .tok && ty != .shapeGuard | none => false

def shapeDefTy (fn : SinterFunc) (defined : List VReg) (r : VReg) (ty : ValTy) : Bool :=
  defined.contains r && (shapeRegTy fn r == some ty)

def shapeBindVal (fn : SinterFunc) (defined : List VReg) (dst : VReg) (ty : ValTy) : Option (List VReg) :=
  if ty != .tok && ty != .shapeGuard && !defined.contains dst && (shapeRegTy fn dst == some ty) then
    some (dst :: defined)
  else none

def shapeBindTok (fn : SinterFunc) (defined : List VReg) (tOut : VReg) : Option (List VReg) :=
  if !defined.contains tOut && (shapeRegTy fn tOut == some .tok) then some (tOut :: defined) else none

/-- Shape- and slot-bound-checked block verifier over `ShapeDag` + `CalleeShapeSummary`s. -/
def checkBlockShapeOps (dag : ShapeDag) (summaries : Array CalleeShapeSummary)
    (mods : Array SinterFunc) (fn : SinterFunc) :
    List SinterSlot → VReg → List VReg → List GuardFact → Option (VReg × List VReg × List GuardFact)
  | [], curTok, defined, guards => some (curTok, defined, guards)
  | s :: rest, curTok, defined, guards =>
    if s.isTerminator then none else
    match s with
    | .const64 ty dst _ =>
      (shapeBindVal fn defined dst ty).bind fun d' => checkBlockShapeOps dag summaries mods fn rest curTok d' guards
    | .mov ty dst src =>
      if shapeDefTy fn defined src ty then
        (shapeBindVal fn defined dst ty).bind fun d' => checkBlockShapeOps dag summaries mods fn rest curTok d' guards
      else none
    | .alu _ dst s1 s2 =>
      if shapeDefNonTok fn defined s1 && shapeDefNonTok fn defined s2 then
        (shapeRegTy fn dst).bind fun ty => (shapeBindVal fn defined dst ty).bind fun d' =>
          checkBlockShapeOps dag summaries mods fn rest curTok d' guards
      else none
    | .aluImm _ dst s1 _ =>
      if shapeDefNonTok fn defined s1 then
        (shapeRegTy fn dst).bind fun ty => (shapeBindVal fn defined dst ty).bind fun d' =>
          checkBlockShapeOps dag summaries mods fn rest curTok d' guards
      else none
    | .cmp _ _ dst s1 s2 =>
      if shapeDefNonTok fn defined s1 && shapeDefNonTok fn defined s2 then
        (shapeBindVal fn defined dst .i64).bind fun d' => checkBlockShapeOps dag summaries mods fn rest curTok d' guards
      else none
    | .select ty dst c vt vf =>
      if shapeDefNonTok fn defined c && shapeDefTy fn defined vt ty && shapeDefTy fn defined vf ty then
        (shapeBindVal fn defined dst ty).bind fun d' => checkBlockShapeOps dag summaries mods fn rest curTok d' guards
      else none
    | .sliceLoad w _ dst _ idx tok _ =>
      let rTy : ValTy := if w == .w128 then .v128 else .i64
      if tok == curTok && shapeDefTy fn defined idx .i64 then
        (shapeBindVal fn defined dst rTy).bind fun d' => checkBlockShapeOps dag summaries mods fn rest curTok d' guards
      else none
    | .atomicOr64 tokOut _ val tokIn =>
      if tokIn == curTok && shapeDefTy fn defined val .i64 then
        (shapeBindTok fn defined tokOut).bind fun d' => checkBlockShapeOps dag summaries mods fn rest tokOut d' guards
      else none
    | .sliceStore w tokOut _ idx valReg tokIn _ =>
      let okV := if w == .w128 then shapeDefTy fn defined valReg .v128 else shapeDefNonTok fn defined valReg
      if tokIn == curTok && shapeDefTy fn defined idx .i64 && okV then
        -- Arbitrary memory store advances `curTok → tokOut` and does NOT re-stamp `guards`!
        (shapeBindTok fn defined tokOut).bind fun d' => checkBlockShapeOps dag summaries mods fn rest tokOut d' guards
      else none
    | .viewLen dst _ tok =>
      if tok == curTok then
        (shapeBindVal fn defined dst .i64).bind fun d' => checkBlockShapeOps dag summaries mods fn rest curTok d' guards
      else none
    | .observePt _ tok =>
      if tok == curTok then checkBlockShapeOps dag summaries mods fn rest curTok defined guards else none
    | .call retTy dst tokOut calleeId argsOff argsCnt tokIn =>
      if h : calleeId.toNat < mods.size then
        let callee := mods[calleeId.toNat]
        match fn.getArgs argsOff argsCnt with
        | some argRegs =>
          if tokIn == curTok && callee.arity == argsCnt && callee.retTy == retTy && argRegs.all (shapeDefNonTok fn defined) then
            (shapeBindVal fn defined dst retTy).bind fun d1 =>
              if !d1.contains tokOut && (shapeRegTy fn tokOut == some .tok) then
                let preserves :=
                  if hs : calleeId.toNat < summaries.size then
                    summaries[calleeId.toNat] == .preservesAllShapes
                  else false
                -- Re-bind active guards to `tokOut` ONLY when callee has a verified `preservesAllShapes` summary!
                let guards' :=
                  if preserves then
                    guards.map fun gf => if gf.tokReg == curTok then { gf with tokReg := tokOut } else gf
                  else
                    guards
                checkBlockShapeOps dag summaries mods fn rest tokOut (tokOut :: d1) guards'
              else none
          else none
        | none => none
      else none
    | .shapeGuard dstGuard obj tok shapeId =>
      if tok == curTok && shapeDefTy fn defined obj .i64 && !defined.contains dstGuard &&
         (shapeRegTy fn dstGuard == some .shapeGuard) && shapeId.toNat < dag.shapes.size then
        let gf : GuardFact := { guardReg := dstGuard, objReg := obj, tokReg := curTok, shapeId }
        checkBlockShapeOps dag summaries mods fn rest curTok (dstGuard :: defined) (gf :: guards)
      else none
    | .shapeLoad dst obj guardReg tok slotIdx =>
      let matchingGuard? := guards.find? fun gf =>
        gf.guardReg == guardReg && gf.objReg == obj && gf.tokReg == curTok
      match matchingGuard? with
      | some gf =>
        if tok == curTok && shapeDefTy fn defined obj .i64 && gf.shapeId.toNat < dag.shapes.size then
          if slotIdx.toNat < dag.shapes[gf.shapeId.toNat]!.propIds.size then
            (shapeBindVal fn defined dst .i64).bind fun d' => checkBlockShapeOps dag summaries mods fn rest curTok d' guards
          else none
        else none
      | none => none
    | .shapeStore tokOut obj valReg guardReg tokIn slotIdx =>
      let matchingGuard? := guards.find? fun gf =>
        gf.guardReg == guardReg && gf.objReg == obj && gf.tokReg == curTok
      match matchingGuard? with
      | some gf =>
        if tokIn == curTok && shapeDefTy fn defined obj .i64 && shapeDefNonTok fn defined valReg && gf.shapeId.toNat < dag.shapes.size then
          if slotIdx.toNat < dag.shapes[gf.shapeId.toNat]!.propIds.size then
            (shapeBindTok fn defined tokOut).bind fun d' =>
              -- In-place store to an existing dense slot preserves every object's `shapeId` & `slots.size`!
              let guards' := guards.map fun g => if g.tokReg == curTok then { g with tokReg := tokOut } else g
              checkBlockShapeOps dag summaries mods fn rest tokOut d' guards'
          else none
        else none
      | none => none
    | _ => none

/-- Dynamic execution outcome of a straight-line block prefix over `(regs, arenas, heap)`.
    `shapeConfusionBug` is reached ONLY if a `shapeLoad` or `shapeStore` executes when the target
    object is missing from `heap` or `slotIdx ≥ liveObj.slots.size` or its live `shapeId` disagrees
    with the statically assumed guard! -/
inductive ShapeExecOutcome where
  | ok               (regs : Array UInt64) (arenas : Array ArenaView) (heap : ObjHeap)
  | trapped          (code : UInt32)
  | deoptShapeGuard  (objIdx : Nat) (expectedShapeId : UInt32)
  | shapeConfusionBug

@[inline] private def rdR (regs : Array UInt64) (r : VReg) : UInt64 :=
  if h : r.toNat < regs.size then regs[r.toNat] else 0

@[inline] private def wrR (regs : Array UInt64) (r : VReg) (v : UInt64) : Array UInt64 :=
  if r.toNat < regs.size then regs.set! r.toNat v else regs

/-- Reference operational evaluator for block operations with explicit shape-confusion fault detection.
    Notice `expectedShapeOfGuard : VReg → Option UInt32` records the shape ID asserted by each `guardReg`
    so `shapeConfusionBug` triggers immediately if an object's live `shapeId` ever drifted! -/
def execBlockShapeOps (fn : SinterFunc)
    (callOracle : UInt16 → List UInt64 → ObjHeap → Option (UInt64 × ObjHeap)) :
    List SinterSlot → (VReg → Option UInt32) → Array UInt64 → Array ArenaView → ObjHeap → ShapeExecOutcome
  | [], _, regs, arenas, heap => .ok regs arenas heap
  | s :: rest, gEnv, regs, arenas, heap =>
    match s with
    | .const64 _ dst imm =>
      execBlockShapeOps fn callOracle rest gEnv (wrR regs dst imm) arenas heap
    | .mov _ dst src =>
      execBlockShapeOps fn callOracle rest gEnv (wrR regs dst (rdR regs src)) arenas heap
    | .alu op dst s1 s2 =>
      match evalAlu op (rdR regs s1) (rdR regs s2) with
      | some v => execBlockShapeOps fn callOracle rest gEnv (wrR regs dst v) arenas heap
      | none   => .trapped 1
    | .aluImm op dst s1 imm32 =>
      let imm64 := UInt64.ofBitVec ((Int32.ofBitVec imm32.toBitVec).toBitVec.signExtend 64)
      match evalAlu op (rdR regs s1) imm64 with
      | some v => execBlockShapeOps fn callOracle rest gEnv (wrR regs dst v) arenas heap
      | none   => .trapped 1
    | .cmp cc is32 dst s1 s2 =>
      execBlockShapeOps fn callOracle rest gEnv (wrR regs dst (evalCmp cc is32 (rdR regs s1) (rdR regs s2))) arenas heap
    | .select _ dst c vt vf =>
      let v := if rdR regs c != 0 then rdR regs vt else rdR regs vf
      execBlockShapeOps fn callOracle rest gEnv (wrR regs dst v) arenas heap
    | .sliceLoad w zext dst vid idx _ disp =>
      if h : vid.toNat < arenas.size then
        let v := arenas[vid.toNat].readMasked w zext (rdR regs idx) disp
        execBlockShapeOps fn callOracle rest gEnv (wrR regs dst v) arenas heap
      else .trapped 2
    | .atomicOr64 _ vid val _ =>
      if h : vid.toNat < arenas.size then
        let a' := arenas[vid.toNat].atomicOr64 (rdR regs val)
        execBlockShapeOps fn callOracle rest gEnv regs (arenas.set! vid.toNat a') heap
      else .trapped 2
    | .sliceStore w _ vid idx valReg _ disp =>
      if h : vid.toNat < arenas.size then
        let a' := arenas[vid.toNat].writeMasked w (rdR regs idx) disp (rdR regs valReg)
        execBlockShapeOps fn callOracle rest gEnv regs (arenas.set! vid.toNat a') heap
      else .trapped 2
    | .viewLen dst vid _ =>
      if h : vid.toNat < arenas.size then
        execBlockShapeOps fn callOracle rest gEnv (wrR regs dst arenas[vid.toNat].byteLen) arenas heap
      else .trapped 2
    | .observePt _ _ =>
      execBlockShapeOps fn callOracle rest gEnv regs arenas heap
    | .call _ dst _ calleeId aOff aCnt _ =>
      match fn.getArgs aOff aCnt with
      | some actuals =>
        match callOracle calleeId (actuals.map (rdR regs)) heap with
        | some (rv, heap') =>
          execBlockShapeOps fn callOracle rest gEnv (wrR regs dst rv) arenas heap'
        | none => .trapped 3
      | none => .trapped 3
    | .shapeGuard dstGuard obj _ shapeId =>
      let oIdx := (rdR regs obj).toNat
      if h : oIdx < heap.size then
        if heap[oIdx].shapeId == shapeId then
          let gEnv' := fun r => if r == dstGuard then some shapeId else gEnv r
          execBlockShapeOps fn callOracle rest gEnv' regs arenas heap
        else
          .deoptShapeGuard oIdx shapeId
      else
        .deoptShapeGuard oIdx shapeId
    | .shapeLoad dst obj guardReg _ slotIdx =>
      let oIdx := (rdR regs obj).toNat
      match gEnv guardReg with
      | some expSid =>
        if hO : oIdx < heap.size then
          let liveObj := heap[oIdx]
          if hEq : liveObj.shapeId == expSid then
            if hSl : slotIdx.toNat < liveObj.slots.size then
              let v := liveObj.slots[slotIdx.toNat]
              execBlockShapeOps fn callOracle rest gEnv (wrR regs dst v) arenas heap
            else .shapeConfusionBug
          else .shapeConfusionBug
        else .shapeConfusionBug
      | none => .shapeConfusionBug
    | .shapeStore _ obj valReg guardReg _ slotIdx =>
      let oIdx := (rdR regs obj).toNat
      match gEnv guardReg with
      | some expSid =>
        if hO : oIdx < heap.size then
          let liveObj := heap[oIdx]
          if hEq : liveObj.shapeId == expSid then
            if hSl : slotIdx.toNat < liveObj.slots.size then
              let obj' : ShapeObj := { liveObj with slots := liveObj.slots.set! slotIdx.toNat (rdR regs valReg) }
              execBlockShapeOps fn callOracle rest gEnv regs arenas (heap.set! oIdx obj')
            else .shapeConfusionBug
          else .shapeConfusionBug
        else .shapeConfusionBug
      | none => .shapeConfusionBug
    | _ => .trapped 4

/-- Semantic meaning of an active `GuardFact` valid under live token `curTok`. -/
def ActiveGuardsHold (dag : ShapeDag) (curTok : VReg) (defined : List VReg)
    (gEnv : VReg → Option UInt32) (regs : Array UInt64) (heap : ObjHeap) (guards : List GuardFact) : Prop :=
  ∀ gf ∈ guards,
    gf.tokReg ∈ defined ∧
    gf.objReg ∈ defined ∧
    gf.guardReg ∈ defined ∧
    (gf.tokReg = curTok →
      gEnv gf.guardReg = some gf.shapeId ∧
      ∃ hO : (rdR regs gf.objReg).toNat < heap.size,
        (heap[(rdR regs gf.objReg).toNat]'hO).shapeId = gf.shapeId ∧
        gf.shapeId.toNat < dag.shapes.size ∧
        (heap[(rdR regs gf.objReg).toNat]'hO).slots.size =
          dag.shapes[gf.shapeId.toNat]!.propIds.size)

private theorem rdR_wrR_ne (regs : Array UInt64) {dst r : VReg} (v : UInt64) (hne : dst ≠ r) :
    rdR (wrR regs dst v) r = rdR regs r := by
  unfold rdR wrR
  by_cases hd : dst.toNat < regs.size
  · simp only [hd, ↓reduceIte, Array.size_set!]
    by_cases hr : r.toNat < regs.size
    · simp only [hr, ↓reduceDIte]
      have hneNat : dst.toNat ≠ r.toNat := fun h => hne (UInt16.toNat_inj.mp h)
      change (regs.setIfInBounds dst.toNat v)[r.toNat]'_ = regs[r.toNat]'hr
      exact Array.getElem_setIfInBounds_ne hr hneNat
    · simp [hr]
  · simp [hd]

private theorem setBang_getElem {α : Type} (arr : Array α) (i j : Nat) (v : α)
    (hi : i < arr.size) (hj : j < (arr.set! i v).size) (hj0 : j < arr.size) :
    (arr.set! i v)[j]'hj = if i = j then v else arr[j]'hj0 := by
  change (arr.setIfInBounds i v)[j]'(by change j < (arr.setIfInBounds i v).size at hj; exact hj) = _
  by_cases hij : i = j
  · subst hij; simp [Array.getElem_setIfInBounds, hi]
  · simp [Array.getElem_setIfInBounds_ne hj0 hij, hij]

private theorem checkObjHeapWf_get (dag : ShapeDag) (heap : ObjHeap)
    (hwf : checkObjHeapWf dag heap = true) (i : Nat) (hi : i < heap.size) :
    (heap[i]'hi).shapeId.toNat < dag.shapes.size ∧
    (heap[i]'hi).slots.size = dag.shapes[(heap[i]'hi).shapeId.toNat]!.propIds.size := by
  have hmem : heap[i]'hi ∈ heap.toList := Array.mem_toList_iff.mpr (Array.getElem_mem hi)
  have hp := List.all_eq_true.mp hwf _ hmem
  by_cases hlt : (heap[i]'hi).shapeId.toNat < dag.shapes.size
  · simp only [hlt, ↓reduceDIte] at hp
    rw [getElem!_pos dag.shapes _ hlt]
    exact ⟨hlt, beq_iff_eq.mp hp⟩
  · simp [hlt] at hp

/-- **Linear-Token `ShapeGuard` Soundness Theorem (`#trjitt_verify_axioms`)**:
    In any `SinterSSA` operation sequence passing `checkBlockShapeOps dag summaries mods fn`,
    starting from a well-formed `ObjHeap` (`checkObjHeapWf dag heap = true`) where active guards
    hold and `.preservesAllShapes` callees satisfy `PreservesHeapShapes` and return well-formed heaps:
    1. Execution **never** incurs shape confusion or out-of-bounds slot access
       (`execBlockShapeOps ... ≠ .shapeConfusionBug`) — every `shapeLoad` and `shapeStore` executes
       strictly while the live object's `shapeId` equals the guarded shape and `slotIdx < slots.size`!
    2. If execution completes with `.ok regs' arenas' heap'`, `checkObjHeapWf dag heap' = true`! -/
theorem shapeGuard_linear_tok_sound
    (dag : ShapeDag) (summaries : Array CalleeShapeSummary)
    (mods : Array SinterFunc) (fn : SinterFunc)
    (callOracle : UInt16 → List UInt64 → ObjHeap → Option (UInt64 × ObjHeap))
    (hOracleWf : ∀ cid args h rv h',
      checkObjHeapWf dag h = true →
      callOracle cid args h = some (rv, h') →
      checkObjHeapWf dag h' = true ∧
      ((∃ hs : cid.toNat < summaries.size, summaries[cid.toNat]'hs = .preservesAllShapes) →
        PreservesHeapShapes h h')) :
    ∀ (ops : List SinterSlot) (curTok : VReg) (defined : List VReg) (guards : List GuardFact)
      (outState : VReg × List VReg × List GuardFact)
      (gEnv : VReg → Option UInt32) (regs : Array UInt64) (arenas : Array ArenaView) (heap : ObjHeap),
      checkBlockShapeOps dag summaries mods fn ops curTok defined guards = some outState →
      curTok ∈ defined →
      checkObjHeapWf dag heap = true →
      ActiveGuardsHold dag curTok defined gEnv regs heap guards →
      execBlockShapeOps fn callOracle ops gEnv regs arenas heap ≠ .shapeConfusionBug ∧
      (∀ r' a' h', execBlockShapeOps fn callOracle ops gEnv regs arenas heap = .ok r' a' h' →
        checkObjHeapWf dag h' = true)
  | [], _, _, _, _, _, _, _, heap, _, _, hHeapWf, _ =>
    ⟨by simp [execBlockShapeOps], fun _ _ _ hEq => by cases hEq; exact hHeapWf⟩
  | s :: rest, curTok, defined, guards, outState, gEnv, regs, arenas, heap, hChk, hTokIn, hHeapWf, hHold => by
    unfold checkBlockShapeOps at hChk
    by_cases hTerm : s.isTerminator
    · simp [hTerm] at hChk
    · simp only [hTerm, Bool.false_eq_true, ↓reduceIte] at hChk
      -- Helper for pure register-defining ops (`dst ∉ defined`) that leave `curTok` and `heap` unchanged
      have stepValReg : ∀ (dst : VReg) (v : UInt64),
          defined.contains dst = false →
          checkBlockShapeOps dag summaries mods fn rest curTok (dst :: defined) guards = some outState →
          execBlockShapeOps fn callOracle rest gEnv (wrR regs dst v) arenas heap ≠ .shapeConfusionBug ∧
          (∀ r' a' h', execBlockShapeOps fn callOracle rest gEnv (wrR regs dst v) arenas heap = .ok r' a' h' →
            checkObjHeapWf dag h' = true) := by
        intro dst v hNotIn hRest
        apply shapeGuard_linear_tok_sound dag summaries mods fn callOracle hOracleWf
          rest curTok (dst :: defined) guards outState gEnv (wrR regs dst v) arenas heap hRest
          (List.mem_cons_of_mem _ hTokIn) hHeapWf
        intro gf hgm
        obtain ⟨h1, h2, h3, h4⟩ := hHold gf hgm
        have hNeObj : dst ≠ gf.objReg := by
          intro heq; subst heq; rw [List.contains_iff_mem.mpr h2] at hNotIn; nomatch hNotIn
        refine ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3, fun hEq => ?_⟩
        rw [rdR_wrR_ne regs v hNeObj]
        exact h4 hEq
      have extractBindVal : ∀ {dst : VReg} {ty : ValTy} {d' : List VReg},
          shapeBindVal fn defined dst ty = some d' →
          defined.contains dst = false ∧ d' = dst :: defined := by
        intro dst ty d' hB
        unfold shapeBindVal at hB
        cases hCond : (ty != .tok && ty != .shapeGuard && !defined.contains dst &&
            (shapeRegTy fn dst == some ty)) with
        | false => rw [hCond] at hB; nomatch hB
        | true =>
          rw [hCond] at hB
          simp only [↓reduceIte, Option.some.injEq] at hB
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
          exact ⟨hCond.1.2, hB.symm⟩
      have extractBindTok : ∀ {tOut : VReg} {d' : List VReg},
          shapeBindTok fn defined tOut = some d' →
          defined.contains tOut = false ∧ d' = tOut :: defined := by
        intro tOut d' hB
        unfold shapeBindTok at hB
        cases hCond : (!defined.contains tOut && (shapeRegTy fn tOut == some .tok)) with
        | false => rw [hCond] at hB; nomatch hB
        | true =>
          rw [hCond] at hB
          simp only [↓reduceIte, Option.some.injEq] at hB
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hCond
          exact ⟨hCond.1, hB.symm⟩
      cases s <;> dsimp only at hChk
      case const64 ty dst imm =>
        cases hB : shapeBindVal fn defined dst ty with
        | none => rw [hB] at hChk; nomatch hChk
        | some d' =>
          rw [hB] at hChk; dsimp only [Bind.bind, Option.bind] at hChk
          obtain ⟨hNotIn, rfl⟩ := extractBindVal hB
          simpa [execBlockShapeOps] using stepValReg dst imm hNotIn hChk
      case mov ty dst src =>
        split at hChk
        · cases hB : shapeBindVal fn defined dst ty with
          | none => rw [hB] at hChk; nomatch hChk
          | some d' =>
            rw [hB] at hChk; dsimp only [Bind.bind, Option.bind] at hChk
            obtain ⟨hNotIn, rfl⟩ := extractBindVal hB
            simpa [execBlockShapeOps] using stepValReg dst (rdR regs src) hNotIn hChk
        · nomatch hChk
      case alu op dst s1 s2 =>
        split at hChk
        · cases hR : shapeRegTy fn dst with
          | none => rw [hR] at hChk; nomatch hChk
          | some ty =>
            rw [hR] at hChk; dsimp only [Bind.bind, Option.bind] at hChk
            cases hB : shapeBindVal fn defined dst ty with
            | none => rw [hB] at hChk; nomatch hChk
            | some d' =>
              rw [hB] at hChk; dsimp only [Bind.bind, Option.bind] at hChk
              obtain ⟨hNotIn, rfl⟩ := extractBindVal hB
              unfold execBlockShapeOps; dsimp only
              cases hEv : evalAlu op (rdR regs s1) (rdR regs s2) with
              | none => simp
              | some v => exact stepValReg dst v hNotIn hChk
        · nomatch hChk
      case aluImm op dst s1 imm32 =>
        split at hChk
        · cases hR : shapeRegTy fn dst with
          | none => rw [hR] at hChk; nomatch hChk
          | some ty =>
            rw [hR] at hChk; dsimp only [Bind.bind, Option.bind] at hChk
            cases hB : shapeBindVal fn defined dst ty with
            | none => rw [hB] at hChk; nomatch hChk
            | some d' =>
              rw [hB] at hChk; dsimp only [Bind.bind, Option.bind] at hChk
              obtain ⟨hNotIn, rfl⟩ := extractBindVal hB
              unfold execBlockShapeOps; dsimp only
              let imm64 := UInt64.ofBitVec ((Int32.ofBitVec imm32.toBitVec).toBitVec.signExtend 64)
              cases hEv : evalAlu op (rdR regs s1) imm64 with
              | none => simp
              | some v => exact stepValReg dst v hNotIn hChk
        · nomatch hChk
      case cmp cc is32 dst s1 s2 =>
        split at hChk
        · cases hB : shapeBindVal fn defined dst .i64 with
          | none => rw [hB] at hChk; nomatch hChk
          | some d' =>
            rw [hB] at hChk; dsimp only [Bind.bind, Option.bind] at hChk
            obtain ⟨hNotIn, rfl⟩ := extractBindVal hB
            simpa [execBlockShapeOps] using stepValReg dst (evalCmp cc is32 (rdR regs s1) (rdR regs s2)) hNotIn hChk
        · nomatch hChk
      case select ty dst c vt vf =>
        split at hChk
        · cases hB : shapeBindVal fn defined dst ty with
          | none => rw [hB] at hChk; nomatch hChk
          | some d' =>
            rw [hB] at hChk; dsimp only [Bind.bind, Option.bind] at hChk
            obtain ⟨hNotIn, rfl⟩ := extractBindVal hB
            simpa [execBlockShapeOps] using
              stepValReg dst (if rdR regs c != 0 then rdR regs vt else rdR regs vf) hNotIn hChk
        · nomatch hChk
      case sliceLoad w zext dst vid idx tok disp =>
        split at hChk
        · cases hB : shapeBindVal fn defined dst (if w == .w128 then .v128 else .i64) with
          | none => rw [hB] at hChk; nomatch hChk
          | some d' =>
            rw [hB] at hChk; dsimp only [Bind.bind, Option.bind] at hChk
            obtain ⟨hNotIn, rfl⟩ := extractBindVal hB
            unfold execBlockShapeOps
            by_cases hv : vid.toNat < arenas.size
            · simp only [hv, ↓reduceDIte]
              exact stepValReg dst (arenas[vid.toNat].readMasked w zext (rdR regs idx) disp) hNotIn hChk
            · simp [hv]
        · nomatch hChk
      case atomicLoad64 | atomicStore64 | atomicCas64 | atomicRmw64 | atomicFence => nomatch hChk
      case atomicOr64 tokOut vid val tokIn =>
        split at hChk
        · cases hB : shapeBindTok fn defined tokOut with
          | none => rw [hB] at hChk; nomatch hChk
          | some d' =>
            rw [hB] at hChk; dsimp only [Bind.bind, Option.bind] at hChk
            obtain ⟨hFresh, rfl⟩ := extractBindTok hB
            unfold execBlockShapeOps
            by_cases hv : vid.toNat < arenas.size
            · simp only [hv, ↓reduceDIte]
              apply shapeGuard_linear_tok_sound dag summaries mods fn callOracle hOracleWf
                rest tokOut (tokOut :: defined) guards outState gEnv regs _ heap hChk
                (List.mem_cons_self ..) hHeapWf
              intro gf hgm
              obtain ⟨h1, h2, h3, _⟩ := hHold gf hgm
              have hNe : gf.tokReg ≠ tokOut := by
                intro heq; subst heq; rw [List.contains_iff_mem.mpr h1] at hFresh; nomatch hFresh
              exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3,
                     fun heq => absurd heq hNe⟩
            · simp [hv]
        · nomatch hChk
      case sliceStore w tokOut vid idx valReg tokIn disp =>
        cases hC : (tokIn == curTok && shapeDefTy fn defined idx .i64 &&
            if w == .w128 then shapeDefTy fn defined valReg .v128 else shapeDefNonTok fn defined valReg) with
        | false => rw [hC] at hChk; nomatch hChk
        | true =>
          rw [hC] at hChk; simp only [↓reduceIte] at hChk
          cases hB : shapeBindTok fn defined tokOut with
          | none => rw [hB] at hChk; nomatch hChk
          | some d' =>
            rw [hB] at hChk; dsimp only [Bind.bind, Option.bind] at hChk
            obtain ⟨hFresh, rfl⟩ := extractBindTok hB
            unfold execBlockShapeOps; dsimp only
            by_cases hv : vid.toNat < arenas.size
            · simp only [hv, ↓reduceDIte]
              let arenas' := arenas.set! vid.toNat (arenas[vid.toNat].writeMasked w (rdR regs idx) disp (rdR regs valReg))
              apply shapeGuard_linear_tok_sound dag summaries mods fn callOracle hOracleWf
                rest tokOut (tokOut :: defined) guards outState gEnv regs arenas' heap hChk
                (List.mem_cons_self ..) hHeapWf
              intro gf hgm
              obtain ⟨h1, h2, h3, _⟩ := hHold gf hgm
              have hNe : gf.tokReg ≠ tokOut := by
                intro heq; subst heq; rw [List.contains_iff_mem.mpr h1] at hFresh; nomatch hFresh
              exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3,
                     fun heq => absurd heq hNe⟩
            · simp [hv]
      case viewLen dst vid tok =>
        split at hChk
        · cases hB : shapeBindVal fn defined dst .i64 with
          | none => rw [hB] at hChk; nomatch hChk
          | some d' =>
            rw [hB] at hChk; dsimp only [Bind.bind, Option.bind] at hChk
            obtain ⟨hNotIn, rfl⟩ := extractBindVal hB
            unfold execBlockShapeOps
            by_cases hv : vid.toNat < arenas.size
            · simp only [hv, ↓reduceDIte]
              exact stepValReg dst arenas[vid.toNat].byteLen hNotIn hChk
            · simp [hv]
        · nomatch hChk
      case observePt _ tok =>
        split at hChk
        · simpa [execBlockShapeOps] using
            shapeGuard_linear_tok_sound dag summaries mods fn callOracle hOracleWf
              rest curTok defined guards outState gEnv regs arenas heap hChk hTokIn hHeapWf hHold
        · nomatch hChk
      case call retTy dst tokOut calleeId argsOff argsCnt tokIn =>
        by_cases hc : calleeId.toNat < mods.size
        · simp only [hc, ↓reduceDIte] at hChk
          cases hArgs : fn.getArgs argsOff argsCnt with
          | none => rw [hArgs] at hChk; nomatch hChk
          | some actuals =>
            rw [hArgs] at hChk; dsimp only at hChk
            split at hChk
            · cases hB1 : shapeBindVal fn defined dst retTy with
              | none => rw [hB1] at hChk; nomatch hChk
              | some d1 =>
                rw [hB1] at hChk; dsimp only [Bind.bind, Option.bind] at hChk
                obtain ⟨hDstFresh, rfl⟩ := extractBindVal hB1
                split at hChk
                · rename_i hTokFreshCond
                  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hTokFreshCond
                  unfold execBlockShapeOps
                  simp only [hArgs]
                  cases hOr : callOracle calleeId (actuals.map (rdR regs)) heap with
                  | none => exact ⟨by simp, fun _ _ _ h => by nomatch h⟩
                  | some pair =>
                    rcases pair with ⟨rv, heap'⟩
                    obtain ⟨hHeapWf', hPresImp⟩ := hOracleWf calleeId _ heap rv heap' hHeapWf hOr
                    let preserves : Bool :=
                      if hs : calleeId.toNat < summaries.size then summaries[calleeId.toNat] == .preservesAllShapes else false
                    let guards' : List GuardFact :=
                      if preserves then
                        guards.map fun gf => if gf.tokReg == curTok then { gf with tokReg := tokOut } else gf
                      else guards
                    apply shapeGuard_linear_tok_sound dag summaries mods fn callOracle hOracleWf
                      rest tokOut (tokOut :: dst :: defined) guards' outState gEnv (wrR regs dst rv) arenas heap'
                      hChk (List.mem_cons_self ..) hHeapWf'
                    intro gf' hgm'
                    by_cases hPres : preserves = true
                    · have hPresHyp : ∃ hs : calleeId.toNat < summaries.size, summaries[calleeId.toNat]'hs = .preservesAllShapes := by
                        dsimp [preserves] at hPres
                        split at hPres
                        · rename_i hs; exact ⟨hs, beq_iff_eq.mp hPres⟩
                        · nomatch hPres
                      have hPresHeap := hPresImp hPresHyp
                      simp only [guards', hPres, ↓reduceIte, List.mem_map] at hgm'
                      rcases hgm' with ⟨gf0, hgm0, hgfEq⟩
                      obtain ⟨h1, h2, h3, h4⟩ := hHold gf0 hgm0
                      have hNeObj : dst ≠ gf0.objReg := by
                        intro heq; subst heq; rw [List.contains_iff_mem.mpr h2] at hDstFresh; nomatch hDstFresh
                      by_cases hTokMatch : gf0.tokReg == curTok
                      · simp only [hTokMatch, ↓reduceIte] at hgfEq
                        subst hgfEq
                        refine ⟨List.mem_cons_self ..,
                                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2),
                                List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3),
                                fun _ => ?_⟩
                        obtain ⟨hgEnv, hO, hSidEq, hSidLt, hSlotSz⟩ := h4 (beq_iff_eq.mp hTokMatch)
                        rw [rdR_wrR_ne regs rv hNeObj]
                        have hO' : (rdR regs gf0.objReg).toNat < heap'.size :=
                          Nat.lt_of_lt_of_le hO hPresHeap.1
                        obtain ⟨hSameSid, hSameSz⟩ := hPresHeap.2 _ hO hO'
                        exact ⟨hgEnv, hO', hSameSid.trans hSidEq, hSidLt, hSameSz.trans hSlotSz⟩
                      · simp only [hTokMatch, Bool.false_eq_true, ↓reduceIte] at hgfEq
                        subst hgfEq
                        have hNeTok : gf0.tokReg ≠ tokOut := by
                          intro heq; subst heq
                          have hInD1 : gf0.tokReg ∈ dst :: defined := List.mem_cons_of_mem _ h1
                          rw [List.contains_iff_mem.mpr hInD1] at hTokFreshCond
                          nomatch hTokFreshCond.1
                        exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1),
                               List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2),
                               List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3),
                               fun heq => absurd heq hNeTok⟩
                    · have hPresFalse : preserves = false := Bool.eq_false_iff.mpr hPres
                      simp only [guards', hPresFalse, Bool.false_eq_true, ↓reduceIte] at hgm'
                      obtain ⟨h1, h2, h3, _⟩ := hHold gf' hgm'
                      have hNeTok : gf'.tokReg ≠ tokOut := by
                        intro heq; subst heq
                        have hInD1 : gf'.tokReg ∈ dst :: defined := List.mem_cons_of_mem _ h1
                        rw [List.contains_iff_mem.mpr hInD1] at hTokFreshCond
                        nomatch hTokFreshCond.1
                      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h1),
                             List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h2),
                             List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3),
                             fun heq => absurd heq hNeTok⟩
                · nomatch hChk
            · nomatch hChk
        · simp [hc] at hChk
      case shapeGuard dstGuard obj tok shapeId =>
        split at hChk
        · rename_i hGCond
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hGCond
          rcases hGCond with ⟨⟨⟨⟨hTokEq, hObjDef⟩, hGuardFresh⟩, _⟩, hSidLt⟩
          have hObjIn : defined.contains obj = true := by
            unfold shapeDefTy at hObjDef
            simp only [Bool.and_eq_true] at hObjDef
            exact hObjDef.1
          unfold execBlockShapeOps
          by_cases hO : (rdR regs obj).toNat < heap.size
          · simp only [hO, ↓reduceDIte]
            by_cases hMatch : (heap[(rdR regs obj).toNat]'hO).shapeId == shapeId
            · simp only [hMatch, ↓reduceIte]
              let gEnv' := fun r => if r == dstGuard then some shapeId else gEnv r
              let gfNew : GuardFact := { guardReg := dstGuard, objReg := obj, tokReg := curTok, shapeId }
              apply shapeGuard_linear_tok_sound dag summaries mods fn callOracle hOracleWf
                rest curTok (dstGuard :: defined) (gfNew :: guards) outState gEnv' regs arenas heap
                hChk (List.mem_cons_of_mem _ hTokIn) hHeapWf
              intro gf hgm
              rcases List.mem_cons.mp hgm with rfl | hTail
              · have hObjMem : obj ∈ defined := List.contains_iff_mem.mp hObjIn
                have hLiveSid : (heap[(rdR regs obj).toNat]'hO).shapeId = shapeId := beq_iff_eq.mp hMatch
                obtain ⟨_, hSlotsEq⟩ := checkObjHeapWf_get dag heap hHeapWf _ hO
                refine ⟨List.mem_cons_of_mem _ hTokIn,
                        List.mem_cons_of_mem _ hObjMem,
                        List.mem_cons_self ..,
                        fun _ => ⟨by simp [gEnv', gfNew], hO, hLiveSid, hSidLt, ?_⟩⟩
                simpa [hLiveSid] using hSlotsEq
              · obtain ⟨h1, h2, h3, h4⟩ := hHold gf hTail
                have hNeG : gf.guardReg ≠ dstGuard := by
                  intro heq; subst heq; rw [List.contains_iff_mem.mpr h3] at hGuardFresh; nomatch hGuardFresh
                refine ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3, fun hEq => ?_⟩
                obtain ⟨hgE, hRestHold⟩ := h4 hEq
                have hNeBeq : (gf.guardReg == dstGuard) = false := beq_false_of_ne hNeG
                exact ⟨by dsimp [gEnv']; rw [hNeBeq]; exact hgE, hRestHold⟩
            · simp [hMatch]
          · simp [hO]
        · nomatch hChk
      case shapeLoad dst obj guardReg tok slotIdx =>
        cases hFind : guards.find? (fun gf => gf.guardReg == guardReg && gf.objReg == obj && gf.tokReg == curTok) with
        | none => rw [hFind] at hChk; nomatch hChk
        | some gf =>
          rw [hFind] at hChk; dsimp only at hChk
          split at hChk
          · rename_i hS
            split at hChk
            · rename_i hSlotLt
              cases hB : shapeBindVal fn defined dst .i64 with
              | none => rw [hB] at hChk; nomatch hChk
              | some d' =>
                rw [hB] at hChk; dsimp only [Bind.bind, Option.bind] at hChk
                obtain ⟨hNotIn, rfl⟩ := extractBindVal hB
                have hMemGf := List.mem_of_find?_eq_some hFind
                have hPredGf := List.find?_some (p := fun gf : GuardFact => gf.guardReg == guardReg && gf.objReg == obj && gf.tokReg == curTok) hFind
                simp only [Bool.and_eq_true, beq_iff_eq] at hPredGf
                rcases hPredGf with ⟨⟨hGReg, hOReg⟩, hTReg⟩
                subst hGReg; subst hOReg
                obtain ⟨_, _, _, hLive⟩ := hHold gf hMemGf
                obtain ⟨hgEnvEq, hO, hLiveSid, hSidLt, hSlotsEq⟩ := hLive hTReg
                have hSl : slotIdx.toNat < (heap[(rdR regs gf.objReg).toNat]'hO).slots.size := by
                  rw [hSlotsEq]; exact hSlotLt
                have hSidBeq : ((heap[(rdR regs gf.objReg).toNat]'hO).shapeId == gf.shapeId) = true :=
                  beq_iff_eq.mpr hLiveSid
                unfold execBlockShapeOps
                simp only [hgEnvEq, hO, ↓reduceDIte, hSidBeq, hSl]
                exact stepValReg dst _ hNotIn hChk
            · nomatch hChk
          · nomatch hChk
      case shapeStore tokOut obj valReg guardReg tokIn slotIdx =>
        cases hFind : guards.find? (fun gf => gf.guardReg == guardReg && gf.objReg == obj && gf.tokReg == curTok) with
        | none => rw [hFind] at hChk; nomatch hChk
        | some gf =>
          rw [hFind] at hChk; dsimp only at hChk
          split at hChk
          · rename_i hS
            split at hChk
            · rename_i hSlotLt
              cases hB : shapeBindTok fn defined tokOut with
              | none => rw [hB] at hChk; nomatch hChk
              | some d' =>
                rw [hB] at hChk; dsimp only [Bind.bind, Option.bind] at hChk
                obtain ⟨hTokFresh, rfl⟩ := extractBindTok hB
                have hMemGf := List.mem_of_find?_eq_some hFind
                have hPredGf := List.find?_some (p := fun gf : GuardFact => gf.guardReg == guardReg && gf.objReg == obj && gf.tokReg == curTok) hFind
                simp only [Bool.and_eq_true, beq_iff_eq] at hPredGf
                rcases hPredGf with ⟨⟨hGReg, hOReg⟩, hTReg⟩
                subst hGReg; subst hOReg
                obtain ⟨_, _, _, hLive⟩ := hHold gf hMemGf
                obtain ⟨hgEnvEq, hO, hLiveSid, hSidLt, hSlotsEq⟩ := hLive hTReg
                have hSl : slotIdx.toNat < (heap[(rdR regs gf.objReg).toNat]'hO).slots.size := by
                  rw [hSlotsEq]; exact hSlotLt
                have hSidBeq : ((heap[(rdR regs gf.objReg).toNat]'hO).shapeId == gf.shapeId) = true :=
                  beq_iff_eq.mpr hLiveSid
                unfold execBlockShapeOps
                simp only [hgEnvEq, hO, ↓reduceDIte, hSidBeq, hSl]
                have hObj' : ({ (heap[(rdR regs gf.objReg).toNat]'hO) with
                    slots := (heap[(rdR regs gf.objReg).toNat]'hO).slots.set! slotIdx.toNat (rdR regs valReg) } : ShapeObj).shapeId =
                    gf.shapeId := hLiveSid
                have hObjSz' : ({ (heap[(rdR regs gf.objReg).toNat]'hO) with
                    slots := (heap[(rdR regs gf.objReg).toNat]'hO).slots.set! slotIdx.toNat (rdR regs valReg) } : ShapeObj).slots.size =
                    dag.shapes[gf.shapeId.toNat]!.propIds.size := by
                  simp [hSlotsEq]
                have hHeapWf' : checkObjHeapWf dag
                    (heap.set! (rdR regs gf.objReg).toNat
                      { (heap[(rdR regs gf.objReg).toNat]'hO) with
                        slots := (heap[(rdR regs gf.objReg).toNat]'hO).slots.set! slotIdx.toNat (rdR regs valReg) }) = true := by
                  unfold checkObjHeapWf
                  rw [List.all_eq_true]
                  intro x hx
                  obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hx)
                  dsimp only
                  have hi0 : i < heap.size := by
                    have hi' : i < (heap.setIfInBounds (rdR regs gf.objReg).toNat
                      { (heap[(rdR regs gf.objReg).toNat]'hO) with
                        slots := (heap[(rdR regs gf.objReg).toNat]'hO).slots.set! slotIdx.toNat (rdR regs valReg) }).size := hi
                    rwa [Array.size_setIfInBounds] at hi'
                  rw [setBang_getElem heap _ i _ hO hi hi0]
                  by_cases hio : (rdR regs gf.objReg).toNat = i
                  · simp only [hio, ↓reduceIte]
                    obtain ⟨h1, h2⟩ := checkObjHeapWf_get dag heap hHeapWf i hi0
                    rw [dite_eq_left h1, beq_iff_eq, ← getElem!_pos dag.shapes _ h1, Array.size_set!]
                    exact h2
                  · simp only [hio, ↓reduceIte]
                    obtain ⟨h1, h2⟩ := checkObjHeapWf_get dag heap hHeapWf i hi0
                    rw [dite_eq_left h1, beq_iff_eq, ← getElem!_pos dag.shapes _ h1]
                    exact h2
                let guards' := guards.map fun g => if g.tokReg == curTok then { g with tokReg := tokOut } else g
                apply shapeGuard_linear_tok_sound dag summaries mods fn callOracle hOracleWf
                  rest tokOut (tokOut :: defined) guards' outState gEnv regs arenas
                  (heap.set! (rdR regs gf.objReg).toNat
                    { (heap[(rdR regs gf.objReg).toNat]'hO) with
                      slots := (heap[(rdR regs gf.objReg).toNat]'hO).slots.set! slotIdx.toNat (rdR regs valReg) })
                  hChk (List.mem_cons_self ..) hHeapWf'
                intro gf' hgm'
                simp only [guards', List.mem_map] at hgm'
                rcases hgm' with ⟨g0, hgm0, hgEq⟩
                obtain ⟨h1, h2, h3, h4⟩ := hHold g0 hgm0
                by_cases htm : g0.tokReg == curTok
                · simp only [htm, ↓reduceIte] at hgEq
                  subst hgEq
                  refine ⟨List.mem_cons_self .., List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3, fun _ => ?_⟩
                  obtain ⟨hgE0, hO0, hSid0, hLt0, hSz0⟩ := h4 (beq_iff_eq.mp htm)
                  have hO0' : (rdR regs g0.objReg).toNat <
                      (heap.set! (rdR regs gf.objReg).toNat
                        { (heap[(rdR regs gf.objReg).toNat]'hO) with
                          slots := (heap[(rdR regs gf.objReg).toNat]'hO).slots.set! slotIdx.toNat (rdR regs valReg) }).size := by
                    change (rdR regs g0.objReg).toNat < (heap.setIfInBounds _ _).size
                    rwa [Array.size_setIfInBounds]
                  refine ⟨hgE0, hO0', ?_, hLt0, ?_⟩
                  · dsimp only
                    rw [setBang_getElem heap _ _ _ hO hO0' hO0]
                    by_cases hSameIdx : (rdR regs gf.objReg).toNat = (rdR regs g0.objReg).toNat
                    · simp only [hSameIdx, ↓reduceIte]
                      exact hSid0
                    · simp only [hSameIdx, ↓reduceIte, hSid0]
                  · dsimp only
                    rw [setBang_getElem heap _ _ _ hO hO0' hO0]
                    by_cases hSameIdx : (rdR regs gf.objReg).toNat = (rdR regs g0.objReg).toNat
                    · simp only [hSameIdx, ↓reduceIte, Array.size_set!]
                      exact hSz0
                    · simp only [hSameIdx, ↓reduceIte, hSz0]
                · simp only [htm, Bool.false_eq_true, ↓reduceIte] at hgEq
                  subst hgEq
                  have hNeTok : g0.tokReg ≠ tokOut := by
                    intro heq; subst heq; rw [List.contains_iff_mem.mpr h1] at hTokFresh; nomatch hTokFresh
                  exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3,
                         fun heq => absurd heq hNeTok⟩
            · nomatch hChk
          · nomatch hChk
      case wide => nomatch hChk
      case fpSimd => nomatch hChk
      case br => nomatch hChk
      case brCond | brTable => nomatch hChk
      case tailCall => nomatch hChk
      case ret => nomatch hChk
      case trap => nomatch hChk

#trjitt_verify_axioms shapeGuard_linear_tok_sound

/-! ## 5. Concrete Inhabited Multi-Step Witnesses & `#tooth` Mutation Refusals (`Rule 14`) -/

/-- Concrete 3-shape transition DAG:
    `Shape 0 ({}) --prop 10--> Shape 1 ({x: slot 0}) --prop 20--> Shape 2 ({x: slot 0, y: slot 1})`. -/
def sampleShapeDag : ShapeDag :=
  { shapes := #[
      { shapeId := 0, parentId? := none,   propIds := #[],       transitions := #[(10, 1)], vtableId := 0 },
      { shapeId := 1, parentId? := some 0, propIds := #[10],     transitions := #[(20, 2)], vtableId := 0 },
      { shapeId := 2, parentId? := some 1, propIds := #[10, 20], transitions := #[],        vtableId := 0 }
    ] }

theorem sampleShapeDag_wf : checkShapeDagWf sampleShapeDag = true := rfl

/-- Inhabited multi-step `ShapeGuard` + `PreservesShape` call + `shapeLoad` + `shapeStore` block:
    1. `shapeGuard g2, obj0, tok1, shapeId=2`
    2. `shapeLoad r3, obj0, g2, tok1, slotIdx=0` (reads `x = 40`)
    3. `call r4, tok5 := pureHelper(r3)` (`PreservesShape` summary transports `g2` to `tok5`!)
    4. `shapeLoad r6, obj0, g2, tok5, slotIdx=1` (reads `y = 60` without redundant re-guard!)
    5. `alu add64 r7 := r4 + r6` (`41 + 60 = 101`)
    6. `shapeStore tok8, obj0, r7, g2, tok5, slotIdx=1` (writes `101` into `y`) -/
def samplePureHelper : SinterFunc :=
  SinterFunc.ofSlots "pure_inc" 1 .i64
    #[.i64, .tok, .i64]
    #[{ startOp := 0, endOp := 2, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.aluImm .add64 2 0 1, .ret .i64 2 1]
    #[0]

def sampleShapeMain : SinterFunc :=
  SinterFunc.ofSlots "shape_ic_main" 1 .i64
    #[.i64, .tok, .shapeGuard, .i64, .i64, .tok, .i64, .i64, .tok]
    #[{ startOp := 0, endOp := 7, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    #[.shapeGuard 2 0 1 2,
      .shapeLoad 3 0 2 1 0,
      .call .i64 4 5 0 1 1 1,
      .shapeLoad 6 0 2 5 1,
      .alu .add64 7 4 6,
      .shapeStore 8 0 7 2 5 1,
      .ret .i64 7 8]
    #[0, 3]

def sampleShapeOps : List SinterSlot :=
  [ .shapeGuard 2 0 1 2,
    .shapeLoad 3 0 2 1 0,
    .call .i64 4 5 0 1 1 1,
    .shapeLoad 6 0 2 5 1,
    .alu .add64 7 4 6,
    .shapeStore 8 0 7 2 5 1 ]

theorem sampleShapeOps_typechecks_and_runs :
    verifyFuncPreservesShapes #[.preservesAllShapes] samplePureHelper = true ∧
    (checkBlockShapeOps sampleShapeDag #[.preservesAllShapes] #[samplePureHelper] sampleShapeMain
      sampleShapeOps 1 [1, 0] []).isSome = true ∧
    (let initHeap : ObjHeap := #[{ shapeId := 2, slots := #[40, 60] }]
     let initRegs : Array UInt64 := #[0, 0, 0, 0, 0, 0, 0, 0, 0]
     let oracle : UInt16 → List UInt64 → ObjHeap → Option (UInt64 × ObjHeap) :=
       fun _ args h => some ((args.head?.getD 0) + 1, h)
     match execBlockShapeOps sampleShapeMain oracle sampleShapeOps (fun _ => none) initRegs #[] initHeap with
     | .ok regs' _ heap' => regs'[7]! == 101 && heap'[0]!.slots[1]! == 101
     | _ => false) = true := ⟨rfl, rfl, rfl⟩

/-- `#tooth` #1: Inserting a `sliceStore` (`tok 1 → tok 5`) between `shapeGuard` and `shapeLoad`
    is statically rejected! -/
theorem tooth_heap_mutation_between_shapeGuard_and_load_rejected :
    checkBlockShapeOps sampleShapeDag #[.preservesAllShapes] #[samplePureHelper] sampleShapeMain
      [ .shapeGuard 2 0 1 2,
        .const64 .i64 3 0,
        .sliceStore .w64 5 0 3 3 1 0,
        .shapeLoad 6 0 2 5 0 ]
      1 [1, 0] [] = none := rfl

/-- `#tooth` #2: Calling an unknown / `.mayMutateShapes` procedure (`tok 1 → tok 5`) between
    `shapeGuard` and `shapeLoad` is statically rejected (defeating V8 across-call shape confusion)! -/
theorem tooth_unknown_call_between_shapeGuard_and_load_rejected :
    checkBlockShapeOps sampleShapeDag #[.mayMutateShapes] #[samplePureHelper] sampleShapeMain
      [ .shapeGuard 2 0 1 2,
        .const64 .i64 3 10,
        .call .i64 4 5 0 1 1 1,
        .shapeLoad 6 0 2 5 1 ]
      1 [1, 0] [] = none := rfl

/-- `#tooth` #3: Accessing `slotIdx = 2` on `Shape 2` (which only has `slotCount = 2` slots `0, 1`)
    is statically rejected! -/
theorem tooth_oob_shape_slot_rejected :
    checkBlockShapeOps sampleShapeDag #[.preservesAllShapes] #[samplePureHelper] sampleShapeMain
      [ .shapeGuard 2 0 1 2,
        .shapeLoad 3 0 2 1 2 ]
      1 [1, 0] [] = none := rfl

#trjitt_verify_axioms sampleShapeDag_wf
#trjitt_verify_axioms sampleShapeOps_typechecks_and_runs
#trjitt_verify_axioms tooth_heap_mutation_between_shapeGuard_and_load_rejected
#trjitt_verify_axioms tooth_unknown_call_between_shapeGuard_and_load_rejected
#trjitt_verify_axioms tooth_oob_shape_slot_rejected

end Sinter.Vat
