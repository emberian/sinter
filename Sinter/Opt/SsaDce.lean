/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Ir.RegisterFacts
import Sinter.Ir.WfFast
import Sinter.Refine.BitSet

/-! Backwards demand over SSA definitions. A two-PC simulation relates
    the compacted slab to its source. Both the simulation invariant and
    SSA well-formedness are proved for the output of compaction. Register numbers stay stable for the allocator.
    Observation exposes both PC and the entire low register array. -/
set_option autoImplicit false
namespace Sinter.Opt
open Sinter.Ir Sinter.Ir.RegisterFacts Sinter.Refine
namespace Dce

def totalAlu : AluOp → Bool
  | .udiv64 | .sdiv64 | .urem64 | .srem64
  | .udiv32 | .sdiv32 | .urem32 | .srem32 => false
  | _ => true

theorem alu_total {op : AluOp} (h : totalAlu op = true) (a b : UInt64) :
    ∃ v, evalAlu op a b = some v := by
  cases op <;> first | contradiction | exact ⟨_,rfl⟩

def removable : SinterSlot → Option VReg
  | .const64 _ d _ | .mov _ d _ | .cmp _ _ d .. | .select _ d .. => some d
  | .alu op d .. | .aluImm op d .. => if totalAlu op then some d else none
  | _ => none

def inputs (f : SinterFunc) : SinterSlot → List VReg
  | .const64 .. | .viewLen .. | .observePt .. | .trap .. => []
  | .mov _ _ x | .aluImm _ _ x _ | .sliceLoad _ _ _ _ x .. | .ret _ x _
  | .atomicOr64 _ _ x _ | .atomicLoad64 _ _ _ _ x .. => [x]
  | .atomicStore64 _ _ _ x y .. | .atomicRmw64 _ _ _ _ _ x y .. => [x,y]
  | .atomicCas64 _ _ _ _ i x y .. => [i,x,y]
  | .atomicFence .. => []
  | .alu _ _ x y | .cmp _ _ _ x y | .sliceStore _ _ _ x y .. => [x,y]
  | .wide _ _ _ x y z | .fpSimd _ _ x y z _ | .select _ _ x y z => [x,y,z]
  | .br _ o n _ | .tailCall _ o n _ | .call _ _ _ _ o n _ => (f.getArgs o n).getD []
  | .brCond x _ o n _ p k _ => x :: ((f.getArgs o n).getD [] ++ (f.getArgs p k).getD [])
  | .brTable x .. => [x]
  | .shapeGuard _ x .. => [x]
  | .shapeLoad _ x g .. => [x,g]
  | .shapeStore _ x y g .. => [x,y,g]

abbrev Bits := Array UInt64

def emptyBits (nr : Nat) : Bits := (BitSet.empty ((nr + 63) / 64)).words

structure Live where
  pin : Bool
  bits : Bits

-- DCE derives the width from the procedure. The view borrows its buffer.
@[inline] private def row (a : Bits) : BitSet a.size := ⟨a,rfl⟩

@[inline] def mark (bits : Bits) (i : VReg) : Bits :=
  if i == noReg then bits else ((row bits).insert i).words

@[inline] def Live.has (l : Live) (i : VReg) : Bool :=
  l.pin || i == noReg || (row l.bits).mem i

theorem tooth_high_registers :
    let l := Live.mk false (mark (mark (emptyBits 128) 64) 127)
    l.has 64 && l.has 127 && !l.has 0 && !l.has 63 && !l.has 128 := by decide +kernel

def dropSlot (l : Live) (s : SinterSlot) : Bool :=
  (removable s).any fun d => !l.has d

def special (f : SinterFunc) (l : Live) (fresh : Bool) (p q : UInt32) : SinterSlot → Bool
  | .observePt .. => (fresh || l.pin) && p == q
  | .brTable _ o n d _ => (f.tableEdges o n d).all fun b => l.pin || b != 0
  | .br b .. => l.pin || b.toNat != 0
  | .brCond _ t _ _ b .. => (l.pin || t.toNat != 0) && (l.pin || b.toNat != 0)
  | _ => true

-- Track growth as we go. No copy of the incoming bitset is retained for
-- an end-of-sweep equality test. An out-of-domain operand never stabilizes.
private def demand (f : SinterFunc) (state : Bits × Bool) (s : SinterSlot) : Bits × Bool :=
  let l : Live := ⟨false, state.1⟩
  if dropSlot l s then state else
  let xs := inputs f s
  if xs.all l.has then state else (xs.foldl mark state.1, true)

private def close (f : SinterFunc) (rev : List SinterSlot) : Nat → Bits → Live
  | 0, _ => ⟨true,#[]⟩
  | k+1, live =>
    let next := rev.foldl (demand f) (live,false)
    if next.2 then close f rev k next.1 else ⟨false, live⟩

private def unpinned (f : SinterFunc) (xs : List SinterSlot) : Bool :=
  match xs with
  | [] => false
  | x :: rest =>
    special f ⟨false,#[]⟩ true 0 0 x && rest.all (special f ⟨false,#[]⟩ false 0 0)

def liveness (f : SinterFunc) : Live :=
  match f.decodeAllSlots with
  | none => ⟨true,#[]⟩
  | some ss =>
    if unpinned f ss then
      let l := close f ss.reverse (f.numRegs.toNat+1) (emptyBits f.numRegs.toNat)
      if ss.any (dropSlot l) then l else ⟨true,#[]⟩
    else ⟨true,#[]⟩

private def retain (l : Live) (s : SinterSlot) := !dropSlot l s

private def offset (l : Live) (ss : List SinterSlot) (p : Nat) :=
  ((ss.take p).filter (retain l)).length

-- Both endpoints use exactly the same monotone PC map, even for
-- overlapping or non-contiguous block windows.
private def moveBlock (pc : Nat → Nat) (b : SinterBlock) :=
  { b with startOp := (pc b.startOp.toNat).toUInt32, endOp := (pc b.endOp.toNat).toUInt32 }

private def relocate (l : Live) (ss : List SinterSlot) (bs : Array SinterBlock) :=
  bs.map (moveBlock (offset l ss))

private def relocateExec (l : Live) (ss : List SinterSlot) (bs : Array SinterBlock) :=
  let counts := (ss.scanl (fun n s => if retain l s then n+1 else n) 0).toArray
  bs.map (moveBlock (fun p => match counts[p]? with | some n => n | none => offset l ss p))

private theorem relocate_eq : @relocate = @relocateExec := by
  funext l ss bs
  have count (xs : List SinterSlot) (n : Nat) :
      xs.foldl (fun n s => if retain l s then n+1 else n) n = n + (xs.filter (retain l)).length := by
    induction xs generalizing n with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons, ih, List.filter_cons]
      split <;> simp <;> omega
  have eq : (fun p => match (ss.scanl (fun n s => if retain l s then n+1 else n) 0).toArray[p]? with
      | some n => n | none => offset l ss p) = offset l ss := by
    funext p
    simp only [List.getElem?_toArray, List.getElem?_scanl]
    by_cases h : p ≤ ss.length <;> simp [h,count,offset]
  simp only [relocate, relocateExec, eq]

private def windows (f : SinterFunc) (ss : List SinterSlot) : Bool :=
  let slots := ss.toArray
  (List.range f.blocks.size).all fun i =>
    let b := f.blocks[i]!
    b.startOp < b.endOp && (i == 0 || b.startOp != 0) &&
      slots[b.endOp.toNat-1]?.any SinterSlot.isTerminator

private def pack (f : SinterFunc) (l : Live) (ss : List SinterSlot) : SinterFunc :=
  let slots := (ss.filter (retain l)).toArray
  let ops := SinterFunc.encodeOps slots.toList
  let ext := SinterSlot.extensions slots
  { f with
    blocks := relocate l ss f.blocks, numOps := slots.size.toUInt32,
    opsSlab := ops, opExt := ext, decoded := SinterFunc.fromSlots slots ops ext rfl rfl }

/-- Once an SSA image is published we keep the exact call rows and CFG
    liveness commitments. Compact the other cases at initial construction. -/
def leaf (f : SinterFunc) : Bool :=
  f.blocks.size == 1 && f.decodeAllSlots.any fun ss =>
    ss.all fun
      | .call .. | .br .. | .brCond .. | .brTable .. => false
      | _ => true

def compactSpec (f : SinterFunc) : SinterFunc :=
  let l := liveness f
  if l.pin then f else
  match f.decodeAllSlots with
  | some ss => if windows f ss then pack f l ss else f
  | none => f

@[inline] private def pushWord (out : ByteArray) (w : UInt64) : ByteArray :=
  let out := (out.push w.toUInt8).push (w >>> 8).toUInt8
  let out := (out.push (w >>> 16).toUInt8).push (w >>> 24).toUInt8
  let out := (out.push (w >>> 32).toUInt8).push (w >>> 40).toUInt8
  (out.push (w >>> 48).toUInt8).push (w >>> 56).toUInt8

private def emitKept (l : Live) (ss : List SinterSlot) : List SinterSlot × ByteArray :=
  let (rev,bytes) := ss.foldl (init := ([], ByteArray.emptyWithCapacity (16*ss.length)))
    fun (rev,bytes) s =>
      if retain l s then
        let (a,b) := s.encodeSlot
        (s :: rev,pushWord (pushWord bytes a) b)
      else (rev,bytes)
  (rev.reverse,bytes)

private def keptSpec (l : Live) (ss : List SinterSlot) :=
  let kept := ss.filter (retain l)
  (kept,SinterFunc.encodeOps kept)

private theorem emitKept_eq (l : Live) (ss : List SinterSlot) :
    emitKept l ss = keptSpec l ss := by
  let step := fun (p : List SinterSlot × ByteArray) (s : SinterSlot) =>
    if retain l s then
      let (a,b) := s.encodeSlot
      (s :: p.1, pushWord (pushWord p.2 a) b)
    else p
  have aux (xs rev : List SinterSlot) (bytes : ByteArray) :
      let p := xs.foldl step (rev,bytes)
      p.1.reverse = rev.reverse ++ (xs.filter (retain l)) ∧
      p.2.data.toList = bytes.data.toList ++ (SinterFunc.encodeOps (xs.filter (retain l))).data.toList := by
    induction xs generalizing rev bytes with
    | nil => simp [SinterFunc.encodeOps]
    | cons s xs ih =>
      rw [List.foldl_cons, List.filter_cons]
      by_cases h : retain l s = true
      · simp only [step,h,↓reduceIte] at ih ⊢
        rw [(ih _ _).1, (ih _ _).2]
        simp [pushWord, ByteArray.data_push, SinterFunc.encodeOps, SinterFunc.prependWord]
      · simpa only [step,h,Bool.false_eq_true,↓reduceIte] using ih rev bytes
  obtain ⟨h,k⟩ := aux ss [] (ByteArray.emptyWithCapacity (16*ss.length))
  exact Prod.ext h (ByteArray.ext (Array.ext' k))

private def assemble (f : SinterFunc) (l : Live) (ss : List SinterSlot)
    (p : List SinterSlot × ByteArray) (ok : p = keptSpec l ss) : SinterFunc :=
  let slots := p.1.toArray
  let ext := SinterSlot.extensions slots
  have enc : SinterFunc.encodeOps slots.toList = p.2 := by simp [slots,ok,keptSpec]
  { f with
    blocks := relocateExec l ss f.blocks, numOps := slots.size.toUInt32,
    opsSlab := p.2, opExt := ext, decoded := SinterFunc.fromSlots slots p.2 ext enc rfl }

def compact (f : SinterFunc) : SinterFunc :=
  let l := liveness f
  if l.pin then f else
  match f.decodeAllSlots with
  | some ss => if windows f ss then assemble f l ss (emitKept l ss) (emitKept_eq ..) else f
  | none => f

theorem compact_eq : @compactSpec = @compact := by
  have aux (f : SinterFunc) (l : Live) (ss : List SinterSlot)
      (p : List SinterSlot × ByteArray) (ok : p = keptSpec l ss) :
      assemble f l ss p ok = pack f l ss := by
    subst p
    unfold assemble pack
    rw [relocate_eq]
    rfl
  funext f
  simp only [compactSpec,compact,aux]

theorem compact_refines : (Eq ⇒ᵣ Eq) compactSpec compact := Arrow.of_eq compact_eq

def check (f g : SinterFunc) (l : Live) : Nat → Bool → UInt32 → UInt32 → Bool
  | 0, _, _, _ => false
  | k+1, fresh, p, q =>
    match f.slotReader p.toNat with
    | none => false
    | some s =>
      if dropSlot l s then check f g l k false (p+1) q
      else
        (g.slotReader q.toNat).any (slotEq s) &&
        (inputs f s).all l.has && special f l fresh p q s &&
        (s.isTerminator || check f g l k false (p+1) (q+1))

/-- Pointer identity followed by the primitive byte comparison. -/
def byteArrayEq (a b : ByteArray) : Bool :=
  withPtrEq a b (fun _ => ByteArray.beq a b) (by
    rintro rfl
    exact beq_self_eq_true _)

theorem byteArrayEq_refl (a : ByteArray) : byteArrayEq a a = true := by
  unfold byteArrayEq withPtrEq
  exact beq_self_eq_true _

theorem byteArrayEq_eq {a b : ByteArray} (h : byteArrayEq a b = true) : a = b :=
  beq_iff_eq.mp h

/-- Exact procedure equality with O(1) pointer-identity fast path at runtime
    and zero `Array.beq` `WellFounded.fix` loops in the kernel. -/
def exactFuncEq (f g : SinterFunc) : Bool :=
  withPtrEq f g (fun _ =>
    decide (f.opExt.toList = g.opExt.toList) && f.name == g.name && f.numRegs == g.numRegs && f.arity == g.arity &&
    f.retTy == g.retTy && f.numOps == g.numOps &&
    byteArrayEq f.opsSlab g.opsSlab && byteArrayEq f.argsSlab g.argsSlab &&
    decide (f.blocks.toList = g.blocks.toList) && decide (f.regTypes.toList = g.regTypes.toList) &&
    decide (f.nativeOrder.toList = g.nativeOrder.toList)) (by
    rintro rfl
    simp [byteArrayEq_refl])

theorem exactFuncEq_refl (f : SinterFunc) : exactFuncEq f f = true := by
  unfold exactFuncEq withPtrEq
  simp [byteArrayEq_refl]

theorem exactFuncEq_eq {f g : SinterFunc} (h : exactFuncEq f g = true) : f = g := by
  unfold exactFuncEq withPtrEq at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hext, hn⟩, hr⟩, ha⟩, hrt⟩, ho⟩, hops⟩, hargs⟩, hb⟩, ht⟩, order⟩ := h
  have eo := Array.ext' order
  have eext := Array.ext' hext
  have eops := byteArrayEq_eq hops
  have eargs := byteArrayEq_eq hargs
  have eb := Array.ext' hb
  have et := Array.ext' ht
  cases f; cases g
  simp only at eext hn hr ha hrt ho eops eargs eb et eo
  subst eext hn hr ha hrt ho eops eargs eb et eo
  congr 1
  exact Subsingleton.elim _ _

/-- An identical slab with every register live needs no per-PC decode.
    Check the actual bytes, not a hash, and keep the ordinary replay for
    any function which may have removed an instruction. -/
def identityCode (f g : SinterFunc) : Bool :=
  decide (f.opExt.toList = g.opExt.toList) && f.numOps == g.numOps && byteArrayEq f.opsSlab g.opsSlab

def effectiveLive (f g : SinterFunc) : Live :=
  if exactFuncEq f g then ⟨true,#[]⟩ else liveness f

def cursor (f g : SinterFunc) (l : Live) (k : Nat) (fresh : Bool) (p q : UInt32) : Bool :=
  ((l.pin && identityCode f g) && k != 0 && p == q) || check f g l k fresh p q

@[simp] theorem cursor_zero (f g : SinterFunc) (l : Live) (fresh : Bool) (p q : UInt32) :
    cursor f g l 0 fresh p q = false := by simp [cursor,check]

theorem fromCheck {f g : SinterFunc} {l : Live} {k : Nat} {fresh : Bool} {p q : UInt32}
    (h : check f g l k fresh p q = true) : cursor f g l k fresh p q = true :=
  Bool.or_eq_true_iff.mpr (.inr h)

theorem sameSlab {f g : SinterFunc} (h : identityCode f g = true) :
    f.getSlot? = g.getSlot? := by
  simp only [identityCode, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have eext : f.opExt = g.opExt := Array.ext' h.1.1
  have e : f.opsSlab = g.opsSlab := byteArrayEq_eq h.2
  funext x
  simp only [SinterFunc.getSlot?, e, eext, h.1.2]

theorem cursorStep {f g : SinterFunc} {l : Live} {k : Nat} {fresh : Bool} {p q : UInt32}
    (h : cursor f g l (k+1) fresh p q = true) :
    (f.getSlot? p.toNat = none ∧ g.getSlot? q.toNat = none) ∨
    ∃ s, f.getSlot? p.toNat = some s ∧
      ((dropSlot l s = true ∧ cursor f g l k false (p+1) q = true) ∨
        (g.getSlot? q.toNat = some s ∧ (∀ x ∈ inputs f s, l.has x = true) ∧
         special f l fresh p q s = true ∧
         ∃ j, (s.isTerminator || cursor f g l j false (p+1) (q+1)) = true)) := by
  rcases Bool.or_eq_true_iff.mp h with fast|slow
  · simp only [Bool.and_eq_true,beq_iff_eq] at fast
    obtain ⟨⟨⟨pin,same⟩,_⟩,rfl⟩ := fast
    rw [← sameSlab same]
    cases f.getSlot? p.toNat with
    | none => exact .inl ⟨rfl,rfl⟩
    | some s =>
      refine .inr ⟨s,rfl,.inr ⟨rfl,fun i _ => by simp [Live.has,pin],?_,1,?_⟩⟩
      · cases s <;> simp [special,pin]
      · simp [cursor,pin,same]
  · rw [check, SinterFunc.slotReader_eq] at slow
    split at slow <;> try contradiction
    rename_i s hs
    refine .inr ⟨s,hs,?_⟩
    split at slow
    · exact .inl ⟨by assumption,fromCheck slow⟩
    · simp only [Bool.and_eq_true,Option.any_eq_true,slotEq_iff,List.all_eq_true] at slow
      obtain ⟨⟨⟨⟨_,ho,rfl⟩,reads⟩,spec⟩,more⟩ := slow
      exact .inr ⟨ho,reads,spec,k,Bool.or_eq_true_iff.mpr
        ((Bool.or_eq_true_iff.mp more).imp_right fromCheck)⟩

def layoutOk (f g : SinterFunc) : Bool :=
  f.name == g.name && f.retTy == g.retTy && f.arity == g.arity &&
    f.regTypes.toList == g.regTypes.toList &&
    (f.blocks.toList.zip g.blocks.toList).all (fun (x,y) => x.tokParam == y.tokParam)

def checkFn (f g : SinterFunc) : Bool :=
  exactFuncEq f g ||
  ((layoutOk f g && f.numRegs == g.numRegs) && byteArrayEq f.argsSlab g.argsSlab &&
  f.blocks.size == g.blocks.size &&
  let l := liveness f
  let fast := l.pin && identityCode f g
  (List.range f.blocks.size).all fun b =>
    if hf : b < f.blocks.size then
      if hg : b < g.blocks.size then
        let x := f.blocks[b]
        let y := g.blocks[b]
        x.paramsOff == y.paramsOff && x.paramsCnt == y.paramsCnt &&
          let k := x.endOp.toNat - x.startOp.toNat
          ((fast && k != 0 && x.startOp == y.startOp) ||
            check f g l k (b == 0) x.startOp y.startOp)
      else false
    else false)

private def Closed (f : SinterFunc) (xs : List SinterSlot) (l : Live) : Prop :=
  ∀ s ∈ xs, dropSlot l s ≠ true → (inputs f s).all l.has = true

private theorem stable (f : SinterFunc) (xs : List SinterSlot) (st : Bits × Bool)
    (ok : (xs.foldl (demand f) st).2 = false) :
    st.2 = false ∧ Closed f xs ⟨false,st.1⟩ := by
  induction xs generalizing st with
  | nil => exact ⟨ok, by simp [Closed]⟩
  | cons x xs ih =>
    obtain ⟨flag,tail⟩ := ih _ ok
    unfold demand at flag tail
    dsimp only at flag tail
    split at flag
    next hd =>
      simp only [hd, ↓reduceIte] at tail
      exact ⟨flag, fun s hs h => tail s ((List.mem_cons.mp hs).resolve_left (by rintro rfl; contradiction)) h⟩
    next hd =>
      split at flag
      next yes =>
        simp only [hd, yes, ↓reduceIte] at tail
        refine ⟨flag, fun s hs h => ?_⟩
        rcases List.mem_cons.mp hs with rfl | hs
        · exact yes
        · exact tail _ hs h
      · contradiction

private theorem close_closed (f : SinterFunc) (xs : List SinterSlot) (n : Nat) (bits : Bits) :
    Closed f xs (close f xs n bits) := by
  induction n generalizing bits with
  | zero => simp [close, Closed, Live.has]
  | succ n ih =>
    rw [close]
    dsimp only
    split
    · exact ih _
    next no => exact (stable f xs (bits,false) (by simpa using no)).2

private theorem live_spec {f : SinterFunc} {ss : List SinterSlot}
    (h : f.decodeAllSlots = some ss) (unp : (liveness f).pin ≠ true) :
    unpinned f ss = true ∧ Closed f ss (liveness f) := by
  simp only [liveness, h] at unp ⊢
  split
  next ok =>
    split
    · exact ⟨ok, fun s hs => close_closed f ss.reverse _ _ s (List.mem_reverse.mpr hs)⟩
    next no => simp [ok,no] at unp
  next no => simp [no] at unp

private theorem decode_pack {f : SinterFunc} {ss : List SinterSlot}
    (h : f.decodeAllSlots = some ss) (l : Live) :
    (pack f l ss).decodeAllSlots = some (ss.filter (retain l)) := by
  have bound : (ss.filter (retain l)).length < 2^32 :=
    Nat.lt_of_le_of_lt (List.length_filter_le _ _) (by rw [SinterFunc.length_of_decode h]; exact f.numOps.toNat_lt)
  have size : (ss.filter (retain l)).toArray.size.toUInt32.toNat =
      (ss.filter (retain l)).toArray.size := by
    simp [Nat.toUInt32, Nat.mod_eq_of_lt bound]
  simp only [pack, SinterFunc.decodeAllSlots, SinterFunc.fromSlots, size, ↓reduceDIte,
    Option.map_some, List.toList_toArray]

private theorem offset_le (l : Live) (ss : List SinterSlot) (p : Nat) :
    offset l ss p ≤ p :=
  Nat.le_trans (List.length_filter_le _ _) (by simp; omega)

private theorem kept_at {l : Live} {ss : List SinterSlot} {p : Nat} (hp : p < ss.length)
    (hd : dropSlot l ss[p] ≠ true) :
    (ss.filter (retain l))[offset l ss p]? = some ss[p] := by
  have e : ss.filter (retain l) =
      (ss.take p).filter (retain l) ++ ss[p] :: ((ss.drop (p+1)).filter (retain l)) := by
    conv => lhs; arg 2; rw [← List.take_append_drop (p+1) ss]
    rw [List.take_succ_eq_append_getElem hp, List.filter_append, List.filter_append]
    simp [retain,hd]
  rw [e, List.getElem?_append_right (by exact Nat.le_refl _)]
  simp [offset]

private theorem allowed {f : SinterFunc} {ss : List SinterSlot} {l : Live}
    (u : unpinned f ss = true) (pin : l.pin ≠ true)
    (p : Nat) (hp : p < ss.length) (fresh : Bool) (first : p = 0 → fresh = true) :
    special f l fresh p.toUInt32 (offset l ss p).toUInt32 ss[p] = true := by
  cases ss with
  | nil => simp at hp
  | cons s ss =>
    have off : l.pin = false := by simpa using pin
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp u
    cases p with
    | zero =>
      rw [first rfl]
      cases s <;> simp [special, off, offset] at head ⊢ <;> assumption
    | succ p =>
      have hp' : p < ss.length := by simpa using hp
      have h := List.all_eq_true.mp tail ss[p] (List.getElem_mem _)
      simp only [List.getElem_cons_succ]
      generalize ss[p] = x at h ⊢
      cases x <;> simp [special, off] at h ⊢ <;> assumption

private theorem term_kept (s : SinterSlot) (l : Live) (h : s.isTerminator = true) :
    dropSlot l s ≠ true := by
  cases s <;> simp [SinterSlot.isTerminator,dropSlot,removable] at *

private theorem check_range {f : SinterFunc} {ss : List SinterSlot} {l : Live}
    (h : f.decodeAllSlots = some ss) (u : unpinned f ss = true)
    (pin : l.pin ≠ true) (reads : Closed f ss l)
    (k p : Nat) (fresh : Bool) (first : p = 0 → fresh = true)
    (pos : 0 < k) (endOk : p + k ≤ ss.length)
    (term : ss[p+k-1].isTerminator = true) :
    check f (pack f l ss) l k fresh p.toUInt32 (offset l ss p).toUInt32 = true := by
  induction k generalizing p fresh with
  | zero => omega
  | succ k ih =>
    have hp : p < ss.length := by omega
    have lt : p < 2^32 := Nat.lt_trans hp (by rw [SinterFunc.length_of_decode h]; exact f.numOps.toNat_lt)
    have le := offset_le l ss p
    have pnat : p.toUInt32.toNat = p := by simp [Nat.toUInt32,Nat.mod_eq_of_lt lt]
    have qnat : (offset l ss p).toUInt32.toNat = offset l ss p := by
      simp [Nat.toUInt32,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt le lt)]
    have here : f.slotReader p.toUInt32.toNat = some ss[p] := by
      rw [SinterFunc.slotReader_eq, pnat, SinterFunc.getSlot?_eq_getElem? h, List.getElem?_eq_getElem hp]
    have next (hk : 0 < k) :
        check f (pack f l ss) l k false (p.toUInt32+1) (offset l ss (p+1)).toUInt32 = true := by
      have e : p.toUInt32 + 1 = (p+1).toUInt32 := by simp [Nat.toUInt32, UInt32.ofNat_add]
      rw [e]
      apply ih _ _ (by omega) hk (by omega)
      simpa only [show p+1+k = p+(k+1) by omega] using term
    have atEnd (hk : k = 0) : ss[p].isTerminator = true := by
      subst k
      simpa using term
    have advance : offset l ss (p+1) =
        offset l ss p + (if dropSlot l ss[p] then 0 else 1) := by
      unfold offset
      rw [List.take_succ_eq_append_getElem hp, List.filter_append, List.length_append]
      cases d : dropSlot l ss[p] <;> simp [retain,d]
    simp only [check, here]
    split
    next hd =>
      have hk : 0 < k := Nat.pos_of_ne_zero fun e => term_kept _ l (atEnd e) hd
      simpa only [advance, hd, ↓reduceIte, Nat.add_zero] using next hk
    next hd =>
      have there : (pack f l ss).slotReader (offset l ss p).toUInt32.toNat = some ss[p] := by
        rw [SinterFunc.slotReader_eq, qnat, SinterFunc.getSlot?_eq_getElem? (decode_pack h l)]
        exact kept_at hp hd
      refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
        ⟨by rw [there]; exact (slotEq_iff ..).mpr rfl, reads _ (List.getElem_mem hp) hd⟩,
        allowed u pin p hp fresh first⟩, ?_⟩
      by_cases hk : k = 0
      · exact Bool.or_eq_true_iff.mpr (.inl (atEnd hk))
      · have e : (offset l ss (p+1)).toUInt32 = (offset l ss p).toUInt32 + 1 := by
          simp only [advance, hd]; simp [Nat.toUInt32, UInt32.ofNat_add]
        exact Bool.or_eq_true_iff.mpr (.inr (e ▸ next (by omega)))

private theorem pack_layout (f : SinterFunc) (l : Live) (ss : List SinterSlot) :
    layoutOk f (pack f l ss) = true := by
  simp only [layoutOk, pack, relocate, Array.toList_map, beq_self_eq_true, Bool.true_and]
  generalize f.blocks.toList = bs
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [moveBlock] at ih ⊢; exact ih

private theorem check_pack {f : SinterFunc} {ss : List SinterSlot}
    (h : f.decodeAllSlots = some ss) (pin : (liveness f).pin ≠ true)
    (w : windows f ss = true) : checkFn f (pack f (liveness f) ss) = true := by
  obtain ⟨u,reads⟩ := live_spec h pin
  have sz : (pack f (liveness f) ss).blocks.size = f.blocks.size := by
    simp [pack,relocate]
  apply Bool.or_eq_true_iff.mpr
  right
  refine Bool.and_eq_true_iff.mpr ⟨?_, List.all_eq_true.mpr ?_⟩
  · rw [pack_layout,sz]
    simp [pack,byteArrayEq_refl]
  intro i hi
  have hf := List.mem_range.mp hi
  have hg : i < (pack f (liveness f) ss).blocks.size := sz.symm ▸ hf
  have info := List.all_eq_true.mp w i hi
  simp only [getElem!_pos f.blocks i hf, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    beq_iff_eq,bne_iff_ne,List.getElem?_toArray,Option.any_eq_true] at info
  obtain ⟨⟨lt,first⟩,s,hs,term⟩ := info
  obtain ⟨last,eq⟩ := List.getElem?_eq_some_iff.mp hs
  subst s
  let b := f.blocks[i]
  have lt' : b.startOp.toNat < b.endOp.toNat := lt
  have last' : b.endOp.toNat - 1 < ss.length := last
  have ok := check_range h u pin reads (b.endOp.toNat - b.startOp.toNat) b.startOp.toNat
    (i == 0) (by intro hz; simp only [beq_iff_eq]; exact first.resolve_right (fun ne => ne (UInt32.toNat_inj.mp hz)))
    (by omega) (by omega) (by simpa only [Nat.add_sub_of_le (Nat.le_of_lt lt')] using term)
  simp only [Nat.toUInt32, UInt32.ofNat_toNat] at ok
  simp only [hf,hg,↓reduceDIte]
  refine Bool.and_eq_true_iff.mpr ⟨?_, Bool.or_eq_true_iff.mpr (.inr ?_)⟩
  · simp [pack,relocate,moveBlock]
  · simpa only [pack,relocate,Array.getElem_map,moveBlock,b,Nat.toUInt32] using ok

/-- Even for malformed inputs, each block's two PCs are related by the
    rank of its retained slots. No dynamic replay of the image is needed. -/
theorem checkFn_compact (f : SinterFunc) : checkFn f (compact f) = true := by
  have same : checkFn f f = true := Bool.or_eq_true_iff.mpr (.inl (exactFuncEq_refl f))
  rw [← compact_eq]
  unfold compactSpec
  dsimp only
  split
  · exact same
  next pin =>
    cases h : f.decodeAllSlots with
    | none => exact same
    | some ss =>
      dsimp only
      split
      next ok => exact check_pack h pin ok
      · exact same

theorem compact_signature (f : SinterFunc) :
    (compact f).arity = f.arity ∧ (compact f).retTy = f.retTy ∧
    (compact f).numRegs = f.numRegs ∧ (compact f).argsSlab = f.argsSlab := by
  rw [← compact_eq]
  unfold compactSpec
  dsimp only
  split
  · exact ⟨rfl,rfl,rfl,rfl⟩
  · split
    · split <;> exact ⟨rfl,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl⟩

/-! ## Preservation of SSA well-formedness

Definitions shrink by deletion of dead values. At each block boundary
we relate the two sets in both directions on live registers, and by
inclusion on all registers. This also handles joins and cyclic CFGs.
The same invariant then discharges the operand and freshness checks.
-/
open Liveness in
theorem inputs_single (b : Flow) (h : b.succs = []) : ∃ ins, Liveness.inputs [b] = some ins := by
  simp only [Liveness.inputs,List.length_cons,List.length_nil,List.replicate_succ,List.replicate_zero]
  rw [solveLive_eq,solveList]
  simp only [List.map_cons,List.map_nil,h,List.foldl_nil,List.filter_nil,Cert.joinRegs]
  split
  · exact ⟨_,rfl⟩
  rw [solveList]
  simp [h,Cert.joinRegs]

namespace Typing

private abbrev Ds := List VReg
private abbrev Rows := Array Ds

-- Removing definitions may make more names fresh. Every name still
-- read by a kept instruction must retain its original availability.
private structure Sub (l : Live) (a b : Ds) : Prop where
  sub : b ⊆ a
  live : ∀ r, l.has r = true → r ∈ a → r ∈ b

variable {l : Live} {a b c d : Ds} {x : VReg}

private theorem Sub.refl (a : Ds) : Sub l a a := ⟨fun _ h => h,fun _ _ h => h⟩

private theorem Sub.cons (h : Sub l a b) (x : VReg) : Sub l (x :: a) (x :: b) :=
  ⟨List.cons_subset_cons _ h.sub,fun r hr hx => List.mem_cons.mpr
    ((List.mem_cons.mp hx).imp_right (h.live r hr))⟩

private theorem Sub.skip (h : Sub l a b) (hx : l.has x = false) : Sub l (x :: a) b := by
  refine ⟨fun r hr => List.mem_cons.mpr (.inr (h.sub hr)), fun r hr hm => ?_⟩
  exact h.live r hr ((List.mem_cons.mp hm).resolve_left (by rintro rfl; simp [hr] at hx))

private theorem Sub.fresh (h : Sub l a b) (hx : a.contains x = false) : b.contains x = false := by
  simp only [← Bool.not_eq_true,List.contains_iff_mem] at *
  exact fun hm => hx (h.sub hm)

private theorem Sub.read (h : Sub l a b) (hx : l.has x = true) : b.contains x = a.contains x := by
  rw [Bool.eq_iff_iff, List.contains_iff_mem,List.contains_iff_mem]
  exact ⟨fun hm => h.sub hm, h.live _ hx⟩

private theorem Sub.append (h : Sub l a b) (k : Sub l c d) : Sub l (a++c) (b++d) :=
  ⟨fun _ hm => List.mem_append.mpr ((List.mem_append.mp hm).imp (fun h' => h.sub h') (fun h' => k.sub h')),
   fun _ hr hm => List.mem_append.mpr ((List.mem_append.mp hm).imp (h.live _ hr) (k.live _ hr))⟩

private theorem Sub.meet (h : Sub l a b) (k : Sub l c d) :
    Sub l (a.filter c.contains) (b.filter d.contains) := by
  constructor
  · intro r hr
    simp only [List.mem_filter,List.contains_iff_mem] at *
    exact ⟨h.sub hr.1,k.sub hr.2⟩
  · intro r hr hm
    simp only [List.mem_filter,List.contains_iff_mem] at *
    exact ⟨h.live _ hr hm.1,k.live _ hr hm.2⟩

private structure SubRows (l : Live) (a b : Rows) : Prop where
  size : a.size = b.size
  atIdx : ∀ i : Nat, Sub l a[i]! b[i]!

private theorem SubRows.refl (a : Rows) : SubRows l a a := ⟨rfl,fun _ => Sub.refl _⟩

private theorem SubRows.push {u v : Rows} (h : SubRows l u v) (h' : Sub l a b) :
    SubRows l (u.push a) (v.push b) := by
  refine ⟨by simp [h.size],fun i => ?_⟩
  have t := h.atIdx i
  simp only [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_push,h.size] at *
  split
  · exact h'
  · exact t

private theorem foldRel {α β : Type} (R : α → α → Prop) {f g : α → β → α}
    (xs : List β) (step : ∀ a b i, R a b → R (f a i) (g b i))
    {u v : α} (h : R u v) : R (xs.foldl f u) (xs.foldl g v) := by
  induction xs generalizing u v with
  | nil => exact h
  | cons i xs ih => exact ih (step _ _ i h)

private def Both {α : Type} (R : α → α → Prop) (x y : Option α) :=
  match x,y with
  | none,none => True
  | some a,some b => R a b
  | _,_ => False

private theorem foldBoth {α β : Type} (R : α → α → Prop) {f g : α → β → Option α}
    (xs : List β) (step : ∀ a b i, i ∈ xs → R a b → Both R (f a i) (g b i))
    {u v : α} (h : R u v) :
    Both R (xs.foldlM f u) (xs.foldlM g v) := by
  induction xs generalizing u v with
  | nil => exact h
  | cons i xs ih =>
    have rel := step _ _ i (by simp) h
    rw [List.foldlM_cons,List.foldlM_cons]
    cases left : f u i <;> cases right : g v i <;> simp only [left,right,Both] at rel
    · trivial
    · exact ih (fun a b j hj => step a b j (by simp [hj])) rel

private theorem SubRows.get {u v : Rows} (h : SubRows l u v) (i : Nat) :
    Both (Sub l) u[i]? v[i]? := by
  have hh := h.atIdx i
  by_cases lt : i < u.size
  · have lt' := h.size ▸ lt
    simpa [Both,lt,lt'] using hh
  · have le := Nat.le_of_not_gt lt
    rw [Array.getElem?_eq_none le, Array.getElem?_eq_none (h.size ▸ le)]
    trivial

private theorem forward {u v : Rows} (defs : SubRows l u v) (n : Nat) (ps : Array (List Nat)) :
    Both (SubRows l) (domForward? n ps u) (domForward? n ps v) := by
  let R := fun a b : Rows × Rows => SubRows l a.1 b.1 ∧ SubRows l a.2 b.2
  let step : Rows → Rows × Rows → Nat → Option (Rows × Rows) := fun ds z i => do
    let incoming ← match ps[i]! with
      | [] => some []
      | p :: preds => do
        let first ← z.2[p]?
        preds.foldlM (init := first) fun shared q => do
          let other ← z.2[q]?
          return shared.filter other.contains
    return (z.1.push incoming,z.2.push (ds[i]! ++ incoming))
  have pass : ∀ a b i, i ∈ List.range n → R a b → Both R (step u a i) (step v b i) := by
    rintro ⟨ai,ao⟩ ⟨bi,bo⟩ i _ ⟨ins,outs⟩
    let read : Rows → Ds → Nat → Option Ds := fun os acc q => do
      let other ← os[q]?
      return acc.filter other.contains
    have one (a b : Ds) (q : Nat) (ab : Sub l a b) :
        Both (Sub l) (read ao a q) (read bo b q) := by
      have eq := outs.get q
      unfold read
      cases ha : ao[q]? <;> cases hb : bo[q]? <;> simp only [ha,hb,Both] at eq
      · trivial
      · exact ab.meet eq
    have push (a b : Option Ds) (rel : Both (Sub l) a b) :
        Both R (a.bind fun x => some (ai.push x,ao.push (u[i]! ++ x)))
          (b.bind fun x => some (bi.push x,bo.push (v[i]! ++ x))) := by
      cases a <;> cases b <;> simp only [Both] at rel
      · trivial
      · exact ⟨ins.push rel,outs.push ((defs.atIdx i).append rel)⟩
    unfold step
    cases ps[i]! with
    | nil => exact push (some []) (some []) (Sub.refl _)
    | cons p preds =>
      have eq := outs.get p
      dsimp only
      cases ha : ao[p]? <;> cases hb : bo[p]? <;> simp only [ha,hb,Both] at eq
      · trivial
      · exact push _ _ (foldBoth (Sub l) preds (fun a b q _ => one a b q) eq)
  have pair := foldBoth R (f := step u) (g := step v) _ pass
    (u := (#[],#[])) (v := (#[],#[])) ⟨SubRows.refl _,SubRows.refl _⟩
  change Both (SubRows l) (((List.range n).foldlM (step u) (#[],#[])).bind fun p => some p.1)
    (((List.range n).foldlM (step v) (#[],#[])).bind fun p => some p.1)
  generalize (List.range n).foldlM (step u) (#[],#[]) = x at pair ⊢
  generalize (List.range n).foldlM (step v) (#[],#[]) = y at pair ⊢
  cases x <;> cases y <;> simp only [Both] at pair
  · trivial
  · exact pair.1

private def domStep (n : Nat) (ps : Array (List Nat)) (defs old : Rows) :=
  (List.range n).foldl (init := ((#[] : Rows),(#[] : Rows))) fun (ins,outs) i =>
    if i == 0 then (ins.push [],outs.push defs[0]!)
    else match ps[i]! with
    | [] => (ins.push [],outs.push defs[i]!)
    | p :: qs =>
      let get (j : Nat) := if j < i then outs[j]! else old[j]!
      let acc := qs.foldl (fun a q => a.filter (get q).contains) (get p)
      (ins.push acc,outs.push (defs[i]! ++ acc))

private theorem fix_step (n : Nat) (ps : Array (List Nat)) (defs : Rows) (k : Nat)
    (ins outs : Rows) :
    domFixLoopSpec n ps defs (k+1) ins outs =
      domFixLoopSpec n ps defs k (domStep n ps defs outs).1 (domStep n ps defs outs).2 := by
  have eq : domFixLoopSpec n ps defs (k+1) ins outs =
      if (domStep n ps defs outs).2 == outs then (domStep n ps defs outs).1
      else domFixLoopSpec n ps defs k (domStep n ps defs outs).1 (domStep n ps defs outs).2 := by
    rw [domFixLoopSpec]
    rfl
  rw [eq]
  split
  next h =>
    rw [beq_iff_eq.mp h]
    cases k with
    | zero => rfl
    | succ k =>
      rw [domFixLoopSpec]
      change _ = if (domStep n ps defs outs).2 == outs then (domStep n ps defs outs).1 else _
      rw [ite_eq_left h]
  · rfl

private theorem fix {u v : Rows} (defs : SubRows l u v) (n : Nat) (ps : Array (List Nat))
    (k : Nat) {a b c d : Rows} (ins : SubRows l a b) (outs : SubRows l c d) :
    SubRows l (domFixLoopSpec n ps u k a c) (domFixLoopSpec n ps v k b d) := by
  induction k generalizing a b c d with
  | zero => exact ins
  | succ k ih =>
    let R := fun x y : Rows × Rows => SubRows l x.1 y.1 ∧ SubRows l x.2 y.2
    have step : R (domStep n ps u c) (domStep n ps v d) := by
      unfold domStep
      apply foldRel R
      · rintro ⟨ai,ao⟩ ⟨bi,bo⟩ i ⟨hi,ho⟩
        dsimp only at *
        split
        · exact ⟨hi.push (Sub.refl _),ho.push (defs.atIdx 0)⟩
        cases ps[i]! with
        | nil => exact ⟨hi.push (Sub.refl _),ho.push (defs.atIdx i)⟩
        | cons p qs =>
          have get (j : Nat) : Sub l (if j < i then ao[j]! else c[j]!)
              (if j < i then bo[j]! else d[j]!) := by
            split
            · exact ho.atIdx j
            · exact outs.atIdx j
          have shared := foldRel (Sub l)
            (f := fun acc q => acc.filter (if q < i then ao[q]! else c[q]!).contains)
            (g := fun acc q => acc.filter (if q < i then bo[q]! else d[q]!).contains)
            qs (fun _ _ q h => h.meet (get q)) (get p)
          exact ⟨hi.push shared,ho.push ((defs.atIdx i).append shared)⟩
      · exact ⟨SubRows.refl _,SubRows.refl _⟩
    rw [fix_step,fix_step]
    exact ih step.1 step.2

-- A retained terminator anchors every window and keeps the edges fixed.
private def body (xs : List SinterSlot) := xs.take (xs.length-1)

private theorem parts {xs : List SinterSlot} {t : SinterSlot} (last : xs.getLast? = some t) :
    xs = body xs ++ [t] := by
  have h := List.getLast?_eq_some_iff.mp last
  obtain ⟨ys,rfl⟩ := h
  simp [body]

private theorem body_filter {xs : List SinterSlot} {t : SinterSlot}
    (last : xs.getLast? = some t) (term : t.isTerminator = true) (l : Live) :
    body (xs.filter (retain l)) = (body xs).filter (retain l) ∧
    (xs.filter (retain l)).getLast? = some t := by
  conv => lhs; lhs; arg 1; arg 2; rw [parts last]
  conv => rhs; lhs; arg 1; arg 2; rw [parts last]
  simp [body, retain, term_kept t l term]

private inductive Thin (l : Live) : Ds → Ds → Prop
  | nil : Thin l [] []
  | keep (x : VReg) {a b : Ds} : Thin l a b → Thin l (x::a) (x::b)
  | skip (x : VReg) {a b : Ds} : l.has x = false → Thin l a b → Thin l (x::a) b

private theorem Thin.refl (xs : Ds) : Thin l xs xs := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact .keep x ih

private theorem Thin.rel (h : Thin l a b) : Sub l a b := by
  induction h with
  | nil => exact .refl _
  | keep x _ ih => exact ih.cons x
  | skip x hx _ ih => exact ih.skip hx

private theorem unique (h : Thin l a b) (sub : Sub l c d) {r : Ds} (e : addUniqueRegs a c = some r) :
    ∃ s, addUniqueRegs b d = some s ∧ Sub l r s := by
  induction h generalizing c d with
  | nil =>
    simp only [addUniqueRegs,Option.some.injEq] at e
    exact ⟨_,rfl,e ▸ sub⟩
  | keep x h ih =>
    rw [addUniqueRegs] at e ⊢
    split at e
    · contradiction
    next fresh =>
      simp only [sub.fresh (by simpa using fresh),Bool.false_eq_true,↓reduceIte]
      exact ih (sub.cons x) e
  | skip x hx h ih =>
    rw [addUniqueRegs] at e
    split at e
    · contradiction
    · exact ih (sub.skip hx) e

private def Sim {α : Type} (R : α → α → Prop) (x y : Option α) : Prop :=
  ∀ a, x = some a → ∃ b, y = some b ∧ R a b

private theorem foldSim {α β : Type} (R : α → α → Prop) {f g : α → β → Option α}
    (xs : List β) (step : ∀ a b i, i ∈ xs → R a b → Sim R (f a i) (g b i))
    {u v : α} (h : R u v) :
    Sim R (xs.foldlM f u) (xs.foldlM g v) := by
  induction xs generalizing u v with
  | nil =>
    intro z hz
    cases hz
    exact ⟨_,rfl,h⟩
  | cons i xs ih =>
    intro z hz
    rw [List.foldlM_cons] at hz ⊢
    cases he : f u i with
    | none => rw [he] at hz; contradiction
    | some t =>
      obtain ⟨t',eq,rel⟩ := step _ _ i (by simp) h _ he
      rw [he] at hz
      rw [eq]
      exact ih (fun a b j hj => step a b j (by simp [hj])) rel z hz

private theorem filterSim {α : Type} (R : α → α → Prop) (p : SinterSlot → Bool)
    {step : α → SinterSlot → Option α} (xs : List SinterSlot)
    (ok : ∀ a b i, R a b → Sim R (step a i) (if p i then step b i else some b))
    {a b : α} (rel : R a b) :
    Sim R (xs.foldlM step a) ((xs.filter p).foldlM step b) := by
  have eq (ys : List SinterSlot) (init : α) :
      (ys.filter p).foldlM step init =
      ys.foldlM (fun z i => if p i then step z i else some z) init := by
    induction ys generalizing init with
    | nil => rfl
    | cons y ys ih =>
      rw [List.filter_cons,List.foldlM_cons]
      split
      · rw [List.foldlM_cons]; simp only [ih]
      · exact ih init
  rw [eq]
  exact foldSim _ _ (fun u v i _ => ok u v i) rel

private theorem locals (l : Live) (f : SinterFunc) (blk : SinterBlock) (xs : List SinterSlot)
    {t : SinterSlot} (last : xs.getLast? = some t) (term : t.isTerminator = true) :
    Sim (Thin l) (blockLocalNonTokDefsSlice f blk xs)
      (blockLocalNonTokDefsSlice f blk (xs.filter (retain l))) := by
  unfold blockLocalNonTokDefsSlice
  cases f.getArgs blk.paramsOff blk.paramsCnt with
  | none => intro _ h; contradiction
  | some ps =>
    simp only [show (xs.filter (retain l)).take ((xs.filter (retain l)).length-1) =
      (body xs).filter (retain l) from (body_filter last term l).1]
    refine filterSim (Thin l) (retain l) (body xs) ?_ (Thin.refl _)
    intro a b s h x hx
    cases s <;> simp only [retain,dropSlot,removable,Option.any_none,Option.any_some,
      Bool.not_false,Bool.not_not,↓reduceIte] at hx ⊢ <;>
      repeat' first | contradiction | split at hx
    all_goals
      simp only [Option.some.injEq] at hx
      subst x
      first
      | exact ⟨_,rfl,h⟩
      | (rename_i ha
         have hb := (h.rel.fresh (by simpa using ha))
         rw [hb]
         simp only [Bool.false_eq_true,↓reduceIte]
         repeat' split
         all_goals first | exact ⟨_,rfl,.keep _ h⟩ | exact ⟨_,rfl,.skip _ (by simp_all) h⟩)
      | (rename_i ha
         simp only [Bool.or_eq_true, not_or] at ha
         simp only [ha.1.1, h.rel.fresh (by simpa using ha.1.2), h.rel.fresh (by simpa using ha.2),
           Bool.or_self,Bool.false_eq_true,↓reduceIte]
         exact ⟨_,rfl,.keep _ (.keep _ h)⟩)

private theorem tokens {xs : List SinterSlot} {t : SinterSlot}
    (last : xs.getLast? = some t) (term : t.isTerminator = true) (h : Sub l a b) :
    Sim (Sub l) (addBlockTokAndGuardDefsSlice xs a)
      (addBlockTokAndGuardDefsSlice (xs.filter (retain l)) b) := by
  unfold addBlockTokAndGuardDefsSlice
  simp only [show (xs.filter (retain l)).take ((xs.filter (retain l)).length-1) =
    (body xs).filter (retain l) from (body_filter last term l).1]
  refine filterSim (Sub l) (retain l) (body xs) ?_ h
  intro a b s h x hx
  cases s <;> simp only [ite_self,retain,dropSlot,removable,Option.any_none,Option.any_some,
    Bool.not_not,Bool.not_false,↓reduceIte] at hx ⊢ <;> repeat' first | contradiction | split at hx
  all_goals
    simp only [Option.some.injEq] at hx
    subst x
    first
    | exact ⟨_,rfl,h⟩
    | (refine ⟨b, ?_, h⟩; split <;> simp)
    | (rename_i op dst _ _
       cases he : totalAlu op <;> simp [he,h])
    | (rename_i ha
       rw [h.fresh (by simpa using ha)]
       exact ⟨_,rfl,h.cons _⟩)

private abbrev Slices := Array (List SinterSlot)

private structure Frame (f g : SinterFunc) (l : Live) (xs ys : Slices) : Prop where
  size : f.blocks.size = g.blocks.size
  args : f.getArgs = g.getArgs
  edges : f.tableEdges = g.tableEdges
  block : ∀ i : Nat, i < f.blocks.size →
    g.blocks[i]!.paramsOff = f.blocks[i]!.paramsOff ∧
    g.blocks[i]!.paramsCnt = f.blocks[i]!.paramsCnt ∧
    g.blocks[i]!.tokParam = f.blocks[i]!.tokParam
  count : xs.size = ys.size
  slot : ∀ i : Nat, i < f.blocks.size → ys[i]! = xs[i]!.filter (retain l)
  last : ∀ i : Nat, i < f.blocks.size → ∃ t, xs[i]!.getLast? = some t ∧ t.isTerminator = true

variable {f g : SinterFunc} {xs ys : Slices}

private theorem Frame.term (fr : Frame f g l xs ys) {i : Nat} (hi : i < f.blocks.size) :
    ys[i]!.getLast? = xs[i]!.getLast? := by
  obtain ⟨t,last,term⟩ := fr.last i hi
  rw [fr.slot i hi,last]
  exact (body_filter last term l).2

private theorem Frame.preds (fr : Frame f g l xs ys) :
    blockPredsFromSlices g f.blocks.size ys = blockPredsFromSlices f f.blocks.size xs := by
  unfold blockPredsFromSlices
  have aux {α : Type} (xs : List Nat) {s t : α → Nat → α} (z : α)
      (h : ∀ a i, i ∈ xs → s a i = t a i) : xs.foldl s z = xs.foldl t z := by
    induction xs generalizing z with
    | nil => rfl
    | cons i xs ih =>
      rw [List.foldl_cons,List.foldl_cons,h z i (by simp)]
      exact ih _ fun a j hj => h a j (by simp [hj])
  apply aux
  intro a i hi
  rw [fr.term (List.mem_range.mp hi),fr.edges]

private abbrev State := Ds × List Ds
private def Gather (l : Live) (p q : State) :=
  Sub l p.1 q.1 ∧ SubRows l p.2.reverse.toArray q.2.reverse.toArray

private def gather (f : SinterFunc) (xs : Slices) (p : State) (i : Nat) : Option State :=
  let b := f.blocks[i]!
  match blockLocalNonTokDefsSlice f b xs[i]! with
  | none => none
  | some ds =>
    if p.1.contains b.tokParam || ds.contains b.tokParam then none else
    match addUniqueRegs ds (b.tokParam :: p.1) with
    | none => none
    | some next =>
      match addBlockTokAndGuardDefsSlice xs[i]! next with
      | none => none
      | some out => some (out,ds :: p.2)

private theorem Frame.gather (fr : Frame f g l xs ys) (a b : State) (i : Nat)
    (hi : i ∈ List.range f.blocks.size) (rel : Gather l a b) :
    Sim (Gather l) (gather f xs a i) (gather g ys b i) := by
  have bound := List.mem_range.mp hi
  obtain ⟨off,cnt,tok⟩ := fr.block i bound
  obtain ⟨t,last,term⟩ := fr.last i bound
  have eq : blockLocalNonTokDefsSlice g g.blocks[i]! ys[i]! =
      blockLocalNonTokDefsSlice f f.blocks[i]! (xs[i]!.filter (retain l)) := by
    unfold blockLocalNonTokDefsSlice
    rw [off,cnt,fr.args,fr.slot i bound]
  intro z ok
  simp only [Typing.gather] at ok ⊢
  rw [eq,tok,fr.slot i bound]
  split at ok <;> try contradiction
  rename_i ds hd
  obtain ⟨ds',hd',thin⟩ := locals l f f.blocks[i]! xs[i]! last term ds hd
  rw [hd']
  split at ok <;> try contradiction
  rename_i fresh
  simp only [Bool.or_eq_true,not_or] at fresh
  simp only [rel.1.fresh (by simpa using fresh.1),thin.rel.fresh (by simpa using fresh.2),
    Bool.or_self,Bool.false_eq_true,↓reduceIte]
  split at ok <;> try contradiction
  rename_i next he
  obtain ⟨next',he',mid⟩ := unique thin (rel.1.cons _) he
  rw [he']
  split at ok <;> try contradiction
  rename_i out ho
  obtain ⟨out',ho',final⟩ := tokens last term mid _ ho
  rw [ho']
  cases ok
  refine ⟨_,rfl,final,?_⟩
  simpa only [List.reverse_cons,List.push_toArray] using rel.2.push thin.rel

private def result (n : Nat) (pred : Array (List Nat)) (p : State) : Rows :=
  let ds := p.2.reverse.toArray
  match domForward? n pred ds with
  | some ins => ins
  | none =>
    let init := (List.range n).foldl (init := (#[] : Rows)) fun a i =>
      a.push (if i == 0 then ds[0]! else p.1)
    domFixLoop n pred ds n (Array.replicate n []) init

private theorem result_sub (n : Nat) (pred : Array (List Nat)) (u v : State) (h : Gather l u v) :
    SubRows l (result n pred u) (result n pred v) := by
  have pass := forward h.2 n pred
  unfold result
  dsimp only
  cases he : domForward? n pred u.2.reverse.toArray <;>
    cases he' : domForward? n pred v.2.reverse.toArray <;> simp only [he,he',Both] at pass
  case some.some => exact pass
  · rw [domFixLoop_eq,domFixLoop_eq]
    apply fix h.2 _ _ _ (SubRows.refl _)
    apply foldRel (SubRows l)
    · intro a b i rel
      apply rel.push
      split
      · exact h.2.atIdx _
      · exact h.1
    · exact SubRows.refl _

private theorem dom_eq (f : SinterFunc) (xs : Slices) :
    computeDomDefsFromSlices f xs =
      if f.blocks.size == 0 || xs.size != f.blocks.size then none else
      ((List.range f.blocks.size).foldlM (gather f xs) ([],[])).map
        (result f.blocks.size (blockPredsFromSlices f f.blocks.size xs)) := by
  simp only [computeDomDefsFromSlices]
  split
  · rfl
  · split <;> rename_i h
    · rw [show (List.range f.blocks.size).foldlM (gather f xs) ([],[]) = none from h]; rfl
    · rename_i all ds
      rw [show (List.range f.blocks.size).foldlM (gather f xs) ([],[]) = some (all,ds) from h]
      simp only [Option.map_some,result]
      cases domForward? f.blocks.size (blockPredsFromSlices f f.blocks.size xs) ds.reverse.toArray <;> rfl

private theorem Frame.dom (fr : Frame f g l xs ys) :
    Sim (SubRows l) (computeDomDefsFromSlices f xs) (computeDomDefsFromSlices g ys) := by
  rw [dom_eq,dom_eq,← fr.size,← fr.count,fr.preds]
  intro rows h
  split at h <;> try contradiction
  rename_i no
  rw [ite_eq_right no]
  obtain ⟨p,he,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨q,hq,rel⟩ := foldSim (Gather l) _ fr.gather
    (u := ([],[])) (v := ([],[])) ⟨Sub.refl _,SubRows.refl _⟩ _ he
  rw [hq]
  exact ⟨_,rfl,result_sub _ _ _ _ rel⟩

private theorem Sub.val (h : Sub l a b) (f : SinterFunc) {r : VReg} (hr : l.has r = true) :
    isDefinedNonTok f b r = isDefinedNonTok f a r := by
  simp only [isDefinedNonTok,h.read hr]

private theorem Sub.ty (h : Sub l a b) (f : SinterFunc) {r : VReg} (hr : l.has r = true) (ty : ValTy) :
    isDefinedTy f b r ty = isDefinedTy f a r ty := by
  simp only [isDefinedTy,h.read hr]

private theorem Sub.args (h : Sub l a b) (f : SinterFunc) {rs : Ds} (hr : rs.all l.has = true) :
    rs.all (isDefinedNonTok f b) = rs.all (isDefinedNonTok f a) := by
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true] at hr ⊢
  exact ⟨fun ok r hm => (h.val f (hr r hm)) ▸ ok r hm,
         fun ok r hm => (h.val f (hr r hm)).symm ▸ ok r hm⟩

private theorem ifsome {α : Type} (p : Prop) [Decidable p] (x y : α) :
    (if p then some x else none) = some y ↔ p ∧ y = x := by
  split <;> simp_all [eq_comm]

set_option maxHeartbeats 4000000 in
private theorem ops (mods : Array SinterFunc) (f : SinterFunc) (ss : List SinterSlot)
    {tok t : VReg} {gs zs : List GuardFact}
    (h : Sub l a b) (reads : Closed f ss l)
    (ok : checkBlockOps mods f ss tok a gs = some (t,c,zs)) :
    ∃ d, checkBlockOps mods f (ss.filter (retain l)) tok b gs = some (t,d,zs) ∧ Sub l c d := by
  induction ss generalizing tok a b gs with
  | nil =>
    simp only [checkBlockOps,Option.some.injEq,Prod.mk.injEq] at ok
    obtain ⟨rfl,rfl,rfl⟩ := ok
    exact ⟨_,rfl,h⟩
  | cons s ss ih =>
    have rest : Closed f ss l := fun x hx => reads _ (List.mem_cons_of_mem _ hx)
    have use := reads s (by simp)
    by_cases dead : dropSlot l s = true
    · rw [List.filter_cons_of_neg (by simp [retain,dead])]
      cases s <;> simp [dropSlot,removable] at dead
      all_goals
        try split at dead <;> simp at dead
        simp only [checkBlockOps,SinterSlot.isTerminator,Bool.false_eq_true,↓reduceIte,
          checkDefineNonTok] at ok
        repeat' first | contradiction | split at ok
        simp_all only [ifsome]
        exact ih (h.skip dead) trivial ok
    rw [List.filter_cons_of_pos (by simp [retain,dead])]
    specialize use dead
    cases s <;> simp only [checkBlockOps,SinterSlot.isTerminator,Bool.false_eq_true,
      ↓reduceIte,checkDefineNonTok,checkDefineFreshTok,bind,Option.bind] at ok ⊢ <;> try contradiction
    all_goals
      simp only [inputs,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true] at use
      repeat' first | contradiction | split at ok | simp only at ok
    all_goals
      simp_all only [ifsome, Option.getD_some,List.contains_cons,Bool.and_eq_true,
        Bool.not_eq_true',Bool.or_eq_false_iff]
      try simp (disch := grind) only [*,h.val f,h.ty f,h.args f,h.fresh,List.contains_cons,Bool.or_eq_false_iff,ite_eq_left,↓reduceIte]
      first
      | exact ih h trivial ok
      | exact ih (h.cons _) trivial ok
      | exact ih ((h.cons _).cons _) trivial ok

variable {ss : List SinterSlot}

private theorem ops_pack (mods : Array SinterFunc) (f : SinterFunc) (l : Live) (ss : List SinterSlot) :
    checkBlockOps mods (pack f l ss) = checkBlockOps mods f := by
  funext slots
  induction slots with
  | nil => rfl
  | cons s xs ih =>
    funext tok ds gs
    simp only [checkBlockOps,ih]
    rfl

private theorem jump (h : Sub l a b) (f : SinterFunc) (ss : List SinterSlot) (t o : UInt16) (n : UInt8)
    (read : ((f.getArgs o n).getD []).all l.has = true) :
    checkJumpEdge (pack f l ss) b t o n = checkJumpEdge f a t o n := by
  have args : (pack f l ss).getArgs = f.getArgs := rfl
  have reg : regTy? (pack f l ss) = regTy? f := rfl
  have non : isDefinedNonTok (pack f l ss) = isDefinedNonTok f := rfl
  have bs : (pack f l ss).blocks = f.blocks.map (moveBlock (offset l ss)) := rfl
  simp only [checkJumpEdge,args,reg,non,bs,Array.size_map,Array.getElem_map,moveBlock]
  split <;> try rfl
  split <;> try rfl
  cases he : f.getArgs o n <;> try rfl
  rename_i actual
  simp only [he, Option.getD_some] at read
  cases f.getArgs f.blocks[t.toNat].paramsOff f.blocks[t.toNat].paramsCnt <;> try rfl
  rw [Bool.eq_iff_iff,Bool.and_eq_true, Bool.and_eq_true]
  apply and_congr_right
  intro _
  rw [List.all_eq_true,List.all_eq_true]
  apply forall_congr'
  rintro ⟨x,y⟩
  apply forall_congr'
  intro hm
  rw [h.val f ((List.all_eq_true.mp read) _ ((List.of_mem_zip hm).1))]

private theorem table (f : SinterFunc) (l : Live) (ss : List SinterSlot) :
    (pack f l ss).validTable = f.validTable := by
  have eq : (pack f l ss).getTable = f.getTable := rfl
  funext o n d
  simp only [SinterFunc.validTable,eq]
  have same (t : UInt16) :
      ((pack f l ss).blocks[t.toNat]?).any (fun b => b.paramsCnt == 0) =
        (f.blocks[t.toNat]?).any (fun b => b.paramsCnt == 0) := by
    simp only [pack,relocate,Array.getElem?_map]
    cases f.blocks[t.toNat]? <;> rfl
  simp only [same]

private def Valid (f : SinterFunc) (b : SinterBlock) (xs : List SinterSlot) : Prop :=
  b.startOp.toNat < b.endOp.toNat ∧ b.endOp.toNat ≤ f.numOps.toNat ∧
    xs.length = b.endOp.toNat - b.startOp.toNat

set_option maxHeartbeats 1800000 in
private theorem block (mods : Array SinterFunc) (ss : List SinterSlot)
    (fr : Frame f (pack f l ss) l xs ys) (i : Nat) (hi : i < f.blocks.size)
    (good : Valid (pack f l ss) (pack f l ss).blocks[i]! ys[i]!)
    (reads : Closed f xs[i]! l) (sub : Sub l a b)
    (ok : checkBlockWfSlice mods f i f.blocks[i]! xs[i]! a = true) :
    checkBlockWfSlice mods (pack f l ss) i (pack f l ss).blocks[i]! ys[i]! b = true := by
  obtain ⟨off,cnt,tok⟩ := fr.block i hi
  obtain ⟨t,last,term⟩ := fr.last i hi
  have reg : regTy? (pack f l ss) = regTy? f := rfl
  have non : isDefinedNonTok (pack f l ss) = isDefinedNonTok f := rfl
  have ty : isDefinedTy (pack f l ss) = isDefinedTy f := rfl
  have ar : (pack f l ss).arity = f.arity := rfl
  have ret : (pack f l ss).retTy = f.retTy := rfl
  obtain ⟨lt,le,len⟩ := good
  simp only [checkBlockWfSlice,last,term,Bool.not_true,Bool.false_eq_true,↓reduceIte] at ok
  simp only [checkBlockWfSlice,lt,le,len,decide_true,beq_self_eq_true,Bool.and_self,
    Bool.not_true,Bool.false_eq_true,↓reduceIte,fr.term hi,last,term,reg,non,ty,
    off,cnt,tok,ar,ret,← fr.args,ops_pack,table]
  have bodyEq := (body_filter last term l).1
  unfold body at bodyEq
  rw [← len,fr.slot i hi,bodyEq]
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i bad1 bad2 bad3 _ params hp
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i bad4 bad5 bad6
  have disj : ¬params.any b.contains = true := by
    simp only [List.any_eq_true] at bad5 ⊢
    rintro ⟨r,hr,he⟩
    exact bad5 ⟨r,hr,List.contains_iff_mem.mpr (sub.sub (List.contains_iff_mem.mp he))⟩
  simp only [bad2,bad3,bad4,disj,bad6]
  split at ok <;> try contradiction
  rename_i _ k ds gs pass
  have init := ((Sub.refl params).append sub).cons f.blocks[i]!.tokParam
  obtain ⟨d,hd,h⟩ := ops mods f _ init
    (fun s hs => reads s (List.mem_of_mem_take hs)) pass
  rw [hd]
  have read := reads t (by rw [parts last]; simp) (term_kept t l term)
  cases t <;> simp only [SinterSlot.isTerminator] at term <;> try contradiction
  all_goals
    simp only [inputs,List.all_cons,List.all_append,List.all_nil,Bool.and_true,Bool.and_eq_true] at read
    simp only [Bool.false_eq_true,↓reduceIte] at ok ⊢
    try simp (disch := grind) only [h.val f,h.ty f,jump h f ss]
    try exact ok
  all_goals
    repeat' first | contradiction | split at ok
    simp_all only [Option.getD_some,↓reduceDIte]
    rw [h.args f read]
    exact ok

private theorem observe_filter (l : Live) (ss : List SinterSlot) :
    sliceHasObservePt (ss.filter (retain l)) = sliceHasObservePt ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    unfold sliceHasObservePt at *
    cases s <;> simp only [List.filter_cons,List.any_cons] <;>
      split <;> simp_all [List.any_cons,retain,dropSlot,removable]

private theorem Frame.observe (fr : Frame f g l xs ys)
    (ok : checkObserveBoundedSlices f xs = true) :
    checkObserveBoundedSlices g ys = true := by
  simp only [checkObserveBoundedSlices,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    ← fr.size,← fr.count] at ok ⊢
  have obs (i : Nat) : sliceHasObservePt ys[i]! = sliceHasObservePt xs[i]! := by
    by_cases hi : i < f.blocks.size
    · rw [fr.slot i hi,observe_filter]
    · have h₁ : ¬ i < xs.size := by rw [ok.1]; exact hi
      have h₂ : ¬ i < ys.size := by rw [← fr.count]; exact h₁
      simp [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,Array.getElem?_eq_none (Nat.le_of_not_lt h₁),
        Array.getElem?_eq_none (Nat.le_of_not_lt h₂)]
  refine ⟨ok.1,fun i hi => ?_⟩
  have orig := ok.2 i hi
  have bound := List.mem_range.mp hi
  obtain ⟨t,last,term⟩ := fr.last i bound
  split at orig <;> try contradiction
  rename_i valid
  have nz : ys[i]!.length ≠ 0 := by
    have he := (fr.term bound).trans last
    intro h
    simp [List.length_eq_zero_iff.mp h] at he
  have le : ys[i]!.length ≤ xs[i]!.length := by
    rw [fr.slot i bound]
    exact List.length_filter_le _ _
  simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at valid
  simp only [beq_eq_false_iff_ne.mpr nz,show ¬ ys[i]!.length > 2048 by omega,decide_false,Bool.or_self,Bool.false_eq_true,
    ↓reduceIte,fr.term bound,obs,← fr.edges]
  exact orig

private def cut (ss : List SinterSlot) (b : SinterBlock) :=
  (ss.drop b.startOp.toNat).take (b.endOp.toNat-b.startOp.toNat)

private def slicesOf (f : SinterFunc) (ss : List SinterSlot) : Slices :=
  ((List.range f.blocks.size).map (fun i => cut ss f.blocks[i]!)).toArray

private theorem slices_at (f : SinterFunc) (ss : List SinterSlot) {i : Nat} (hi : i < f.blocks.size) :
    (slicesOf f ss)[i]! = cut ss f.blocks[i]! := by
  simp [slicesOf,Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?,hi]

private theorem slices_eq (dec : f.decodeAllSlots = some ss)
    (good : ∀ i : Nat, i < f.blocks.size → Valid f f.blocks[i]! (cut ss f.blocks[i]!)) :
    f.blockSlices = some (slicesOf f ss) := by
  rw [← SinterFunc.blockSlices_eq_windows]
  simp only [SinterFunc.blockSlicesList,SinterFunc.slicesList,dec,slicesOf]
  have aux (step : Slices → Nat → Option Slices) (is : List Nat)
      (ok : ∀ a i, i ∈ is → step a i = some (a.push (cut ss f.blocks[i]!))) (a : Slices) :
      is.foldlM step a = some (a ++ (is.map fun i => cut ss f.blocks[i]!).toArray) := by
    induction is generalizing a with
    | nil => simp
    | cons i is ih =>
      rw [List.foldlM_cons,ok a i (by simp)]
      simp only [bind,Option.bind]
      rw [ih (by intro a j hj; apply ok; simp [hj])]
      simp
  rw [aux]
  · simp; rfl
  · intro a i hi
    obtain ⟨lt,le,len⟩ := good i (List.mem_range.mp hi)
    unfold cut at len ⊢
    simp [lt,le,len]

private theorem window (dec : f.decodeAllSlots = some ss) (w : windows f ss = true)
    (i : Nat) (hi : i < f.blocks.size) :
    Valid f f.blocks[i]! (cut ss f.blocks[i]!) ∧
    ∃ t, (cut ss f.blocks[i]!).getLast? = some t ∧ t.isTerminator = true := by
  have info := List.all_eq_true.mp w i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true,decide_eq_true_eq,List.getElem?_toArray,Option.any_eq_true] at info
  obtain ⟨⟨lt,_⟩,s,hs,term⟩ := info
  have lt' : f.blocks[i]!.startOp.toNat < f.blocks[i]!.endOp.toNat := lt
  have bound := (List.getElem?_eq_some_iff.mp hs).choose
  have le : f.blocks[i]!.endOp.toNat ≤ ss.length := by omega
  have len : (cut ss f.blocks[i]!).length =
      f.blocks[i]!.endOp.toNat - f.blocks[i]!.startOp.toNat := by
    simp only [cut,List.length_take,List.length_drop]; omega
  refine ⟨⟨lt',by rwa [← SinterFunc.length_of_decode dec],len⟩,s,?_,term⟩
  rw [List.getLast?_eq_getElem?,len]
  simp only [cut,List.getElem?_take,List.getElem?_drop]
  split
  · rw [show f.blocks[i]!.startOp.toNat +
        (f.blocks[i]!.endOp.toNat - f.blocks[i]!.startOp.toNat - 1) =
          f.blocks[i]!.endOp.toNat - 1 by omega,hs]
  · omega

private theorem offset_nat (l : Live) (ss : List SinterSlot) (p : UInt32) :
    (offset l ss p.toNat).toUInt32.toNat = offset l ss p.toNat := by
  have h := Nat.lt_of_le_of_lt (offset_le l ss _) p.toNat_lt
  simp [Nat.toUInt32,Nat.mod_eq_of_lt h]

private theorem cut_move (b : SinterBlock) (l : Live) (dec : f.decodeAllSlots = some ss)
    (good : Valid f b (cut ss b)) (term : ∃ t, (cut ss b).getLast? = some t ∧ t.isTerminator = true) :
    let g := pack f l ss
    let v := moveBlock (offset l ss) b
    let us := cut (ss.filter (retain l)) v
    Valid g v us ∧ us = (cut ss b).filter (retain l) := by
  obtain ⟨lt,le,_⟩ := good
  obtain ⟨t,last,term⟩ := term
  have kept := (body_filter last term l).2
  have pos : 0 < ((cut ss b).filter (retain l)).length := by
    apply Nat.pos_of_ne_zero
    exact fun h => by simp [List.length_eq_zero_iff.mp h] at kept
  have parts : ss.take b.endOp.toNat = ss.take b.startOp.toNat ++ cut ss b := by
    unfold cut
    rw [← List.take_add,Nat.add_sub_of_le (Nat.le_of_lt lt)]
  have all : ss.filter (retain l) = (ss.take b.startOp.toNat).filter (retain l) ++
      (cut ss b).filter (retain l) ++ (ss.drop b.endOp.toNat).filter (retain l) := by
    conv => lhs; arg 2; rw [← List.take_append_drop b.endOp.toNat ss,parts]
    rw [List.filter_append,List.filter_append]
  have sum : offset l ss b.endOp.toNat = offset l ss b.startOp.toNat +
      ((cut ss b).filter (retain l)).length := by
    simp only [offset,parts,List.filter_append,List.length_append]
  have diff := Nat.add_sub_cancel_left (offset l ss b.startOp.toNat)
    ((cut ss b).filter (retain l)).length
  have sub : offset l ss b.endOp.toNat - offset l ss b.startOp.toNat =
      ((cut ss b).filter (retain l)).length := by rw [sum,diff]
  dsimp only
  have eq : cut (ss.filter (retain l)) (moveBlock (offset l ss) b) =
      (cut ss b).filter (retain l) := by
    simp only [cut,moveBlock,offset_nat,sub]
    rw [all,List.append_assoc]
    simp [offset,cut]
  rw [eq]
  refine ⟨?_,rfl⟩
  simp only [Valid,moveBlock,offset_nat,sub,← SinterFunc.length_of_decode (decode_pack dec l)]
  refine ⟨by omega,?_,trivial⟩
  rw [all,List.length_append,List.length_append,sum]
  exact Nat.le_add_right _ _

set_option maxHeartbeats 600000 in
private theorem pack_wf {mods : Array SinterFunc} (dec : f.decodeAllSlots = some ss)
    (w : windows f ss = true) (localOnly : leaf f = true) (reads : Closed f ss l) (ok : checkFuncWf mods f = true) :
    checkFuncWf mods (pack f l ss) = true := by
  let g := pack f l ss
  let kept := ss.filter (retain l)
  let xs := slicesOf f ss
  let ys := slicesOf g kept
  have sz : g.blocks.size = f.blocks.size := by simp [g,pack,relocate]
  have moved (i : Nat) (hi : i < f.blocks.size) :
      g.blocks[i]! = moveBlock (offset l ss) f.blocks[i]! := by
    rw [getElem!_pos g.blocks i (sz.symm ▸ hi),getElem!_pos f.blocks i hi]
    simp [g,pack,relocate]
  have geo (i : Nat) (hi : i < f.blocks.size) :
      Valid g g.blocks[i]! (cut kept g.blocks[i]!) ∧
      cut kept g.blocks[i]! = (cut ss f.blocks[i]!).filter (retain l) := by
    rw [moved i hi]
    exact cut_move _ l dec (window dec w i hi).1 (window dec w i hi).2
  have sliceF : f.blockSlices = some xs :=
    slices_eq dec fun i hi => (window dec w i hi).1
  have decode : g.decodeAllSlots = some kept := decode_pack dec l
  have sliceG : g.blockSlices = some ys :=
    slices_eq decode fun i hi => (geo i (sz ▸ hi)).1
  have fr : Frame f g l xs ys := by
    refine ⟨sz.symm,rfl,rfl,?_,?_,?_,?_⟩
    · intro i hi
      rw [moved i hi]
      exact ⟨rfl,rfl,rfl⟩
    · simp [xs,ys,slicesOf,sz]
    · intro i hi
      rw [slices_at g kept (sz.symm ▸ hi),slices_at f ss hi]
      exact (geo i hi).2
    · intro i hi
      rw [slices_at f ss hi]
      exact (window dec w i hi).2
  have bytes : g.opsSlab.size = 16 * g.numOps.toNat := by
    have len := SinterFunc.decoded_length _ _ _ (g.decode_spec.symm.trans decode)
    rw [Array.length_toList] at len
    exact len
  have ext : (g.opExt.isEmpty || g.opExt.size == g.numOps.toNat) = true := by
    rw [← SinterFunc.length_of_decode decode]
    change ((SinterSlot.extensions kept.toArray).isEmpty ||
      (SinterSlot.extensions kept.toArray).size == kept.length) = true
    unfold SinterSlot.extensions
    split <;> simp
  change checkFuncWf mods g = true
  simp only [checkFuncWf,sliceF,checkFuncSlices,Bool.and_eq_true] at ok
  simp only [checkFuncWf,sliceG,checkFuncSlices,Bool.and_eq_true,sz]
  refine ⟨⟨⟨⟨ok.1.1.1.1,ok.1.1.1.2⟩,ext⟩,beq_iff_eq.mpr bytes⟩,⟨fr.observe ok.2.1.1,?_⟩,?_⟩
  · have source := ok.2.1.2
    simp only [Liveness.valid,dec] at source
    cases hs : Liveness.inputs (Liveness.flows f xs) <;> rw [hs] at source <;> try contradiction
    have ranges := List.all_eq_true.mp (Bool.and_eq_true_iff.mp source).1
    simp only [leaf,dec,Bool.and_eq_true,beq_iff_eq,Option.any_some,List.all_eq_true] at localOnly
    have num : g.blocks.size = 1 := sz.trans localOnly.1
    have blocks : g.blocks.toList = [g.blocks[0]!] := by
      have eq : g.blocks = #[g.blocks[0]!] := by
        apply Array.ext (by simp [num])
        intro i hi _
        have z : i = 0 := by omega
        subst i
        rw [getElem!_pos g.blocks 0 (by omega)]
        rfl
      exact congrArg Array.toList eq
    let b := g.blocks[0]!
    have slices : ys.toList = [cut kept b] := by simp [ys,slicesOf,num,List.range_succ,b]
    have flows : Liveness.flows g ys = [Liveness.flowOf g b (cut kept b)] := by
      rw [Liveness.flows,slices,blocks]; rfl
    have mem (s) (h : s ∈ kept) : s ∈ ss := (List.mem_filter.mp h).1
    have empty : (Liveness.flowOf g b (cut kept b)).succs = [] := by
      simp only [Liveness.flowOf]
      cases hl : (cut kept b).getLast? with
      | none => rfl
      | some sl =>
        have allowed := localOnly.2 sl (mem sl (List.mem_of_mem_drop
          (List.mem_of_mem_take (List.mem_of_getLast? hl))))
        cases sl <;> first | rfl | contradiction
    obtain ⟨ins,sol⟩ := inputs_single _ empty
    simp only [Liveness.valid,decode,flows,sol]
    refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_,?_⟩
    · intro sl hm
      have reads : Backend.slotUses g sl = Backend.slotUses f sl := by cases sl <;> rfl
      rw [reads]
      exact ranges _ (mem _ hm)
    · simp only [Bool.not_eq_true']
      refine Bool.and_eq_false_iff.mpr (.inl ?_)
      apply Bool.eq_false_iff.mpr
      intro hc
      obtain ⟨sl,hsl,call⟩ := List.any_eq_true.mp hc
      have allowed := localOnly.2 sl (mem sl hsl)
      cases sl <;> first | exact Bool.false_ne_true call | exact Bool.false_ne_true allowed
  have pass := ok.2.2
  split at pass <;> try contradiction
  rename_i dom he
  obtain ⟨dom',he',rel⟩ := fr.dom _ he
  rw [he']
  apply List.all_eq_true.mpr
  intro i hi
  have bound := List.mem_range.mp hi
  have valid : Valid g g.blocks[i]! ys[i]! := by
    rw [slices_at g kept (sz.symm ▸ bound)]
    exact (geo i bound).1
  refine block mods ss fr i bound valid ?_ (rel.atIdx i) (List.all_eq_true.mp pass i hi)
  rw [slices_at f ss bound]
  exact fun s hs => reads s (List.mem_of_mem_drop (List.mem_of_mem_take hs))

end Typing

/-- Compaction preserves the checker with the same callee table. Operand
    indices, parameter types and the linear token chain are unchanged. -/
theorem compact_wf {mods : Array SinterFunc} {f : SinterFunc} (localOnly : leaf f = true)
    (ok : checkFuncWf mods f = true) : checkFuncWf mods (compact f) = true := by
  rw [← compact_eq]
  unfold compactSpec
  dsimp only
  split
  · exact ok
  next pin =>
    cases h : f.decodeAllSlots with
    | none => exact ok
    | some ss =>
      dsimp only
      split
      next w => exact Typing.pack_wf h w localOnly (live_spec h pin).2 ok
      · exact ok

/-- Compact a procedure once. A leaf can gain more dead inputs after
    region selection. Finish the remaining procedures during construction. -/
def beforePublish (f : SinterFunc) := if leaf f then f else compact f

def published (f : SinterFunc) := if leaf f then compact f else f

theorem published_wf {mods : Array SinterFunc} {f : SinterFunc}
    (ok : checkFuncWf mods f = true) : checkFuncWf mods (published f) = true := by
  unfold published
  split
  · exact compact_wf (by assumption) ok
  · exact ok

theorem published_signature (f : SinterFunc) :
    (published f).arity = f.arity ∧ (published f).retTy = f.retTy ∧
    (published f).regTypes = f.regTypes := by
  unfold published
  split
  · have sig := compact_signature f
    refine ⟨sig.1,sig.2.1,?_⟩
    rw [← compact_eq]
    unfold compactSpec
    dsimp only
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  · exact ⟨rfl,rfl,rfl⟩

/-- A change of callee table preserving its length, parameter counts
    and return types is invisible to the procedure checker. -/
theorem wf_signatures {m n : Array SinterFunc}
    (size : m.size = n.size)
    (sig : ∀ i (hi : i < m.size) (hj : i < n.size),
      m[i].arity = n[i].arity ∧ m[i].retTy = n[i].retTy)
    (f : SinterFunc) : checkFuncWf m f = checkFuncWf n f := by
  have ops : checkBlockOps m f = checkBlockOps n f := by
    funext ss
    induction ss with
    | nil => rfl
    | cons s ss ih =>
      funext tok ds gs
      cases s <;> simp only [checkBlockOps,ih] <;> try rfl
      rename_i ty dst out c off cnt k
      by_cases h : c.toNat < m.size
      · have h' : c.toNat < n.size := size ▸ h
        simp only [h,h',↓reduceDIte,(sig _ h h').1,(sig _ h h').2]
      · have h' : ¬ c.toNat < n.size := size ▸ h
        simp only [h,h',↓reduceDIte]
  have block : checkBlockWfSlice m f = checkBlockWfSlice n f := by
    funext i b ss ds
    simp only [checkBlockWfSlice,ops]
    cases ss.getLast? with
    | none => rfl
    | some t =>
      cases t <;> try rfl
      rename_i c off cnt k
      by_cases h : c.toNat < m.size
      · have h' : c.toNat < n.size := size ▸ h
        simp only [h,h',↓reduceDIte,(sig _ h h').1,(sig _ h h').2]
      · have h' : ¬ c.toNat < n.size := size ▸ h
        simp only [h,h',↓reduceDIte]
  simp only [checkFuncWf,checkFuncSlices,block]

end Dce

def eliminateDeadPureSlots (m : SinterModule) : SinterModule :=
  { m with funcs := m.funcs.map Dce.compact }

def checkDceSound (m n : SinterModule) : Bool :=
  (Dce.byteArrayEq m.rodata n.rodata && checkModuleWf m) && checkModuleWf n && m.entryFunc == n.entryFunc &&
  m.funcs.size == n.funcs.size &&
  (List.range m.funcs.size).all fun i =>
    if hm : i < m.funcs.size then
      if hn : i < n.funcs.size then Dce.checkFn m.funcs[i] n.funcs[i] else false
    else false

/-- The simulations use matching procedures at the same index, including
    recursive calls. They never need a typing hypothesis on either module. -/
structure ModulePairs (R : SinterFunc → SinterFunc → Bool) (m n : SinterModule) : Prop where
  entry : m.entryFunc = n.entryFunc
  size : m.funcs.size = n.funcs.size
  atIdx : ∀ i (hm : i < m.funcs.size) (hn : i < n.funcs.size), R m.funcs[i] n.funcs[i] = true

theorem ModulePairs.of_check {m n : SinterModule} {R : SinterFunc → SinterFunc → Bool}
    (entry : m.entryFunc = n.entryFunc) (size : m.funcs.size = n.funcs.size)
    (ok : (List.range m.funcs.size).all (fun i =>
      if hm : i < m.funcs.size then
        if hn : i < n.funcs.size then R m.funcs[i] n.funcs[i] else false
      else false) = true) : ModulePairs R m n := by
  refine ⟨entry, size, fun i hm hn => ?_⟩
  simpa only [hm, hn, ↓reduceDIte] using List.all_eq_true.mp ok i (List.mem_range.mpr hm)

namespace Dce


structure Same (l : Live) (a b : Words) : Prop where
  size : a.size = b.size
  read : ∀ i, l.has i = true → rdReg a i = rdReg b i
  pin : l.pin = true → a = b

theorem Same.write {l : Live} {a b : Words} (h : Same l a b) (d : VReg) (v : UInt64) :
    Same l (wrReg a d v) (wrReg b d v) := by
  refine ⟨(wr_size ..).trans (h.size.trans (wr_size ..).symm), ?_, fun p => by rw [h.pin p]⟩
  intro i hi
  change rd (wr a d v) i = rd (wr b d v) i
  by_cases hd : d.toNat < a.size
  · rw [rd_wr _ _ _ _ hd,rd_wr _ _ _ _ (h.size ▸ hd)]
    split
    · rfl
    · exact h.read i hi
  · simpa [wr,wrReg,hd,← h.size] using (show rd a i = rd b i from h.read i hi)

theorem Same.skip {l : Live} {a b : Words} (h : Same l a b) {d : VReg}
    (dead : l.has d = false) (v : UInt64) : Same l (wrReg a d v) b := by
  refine ⟨(wr_size ..).trans h.size, ?_, fun p => by simp [Live.has,p] at dead⟩
  intro i hi
  change rd (wr a d v) i = rd b i
  by_cases hd : d.toNat < a.size
  · rw [rd_wr _ _ _ _ hd, ite_eq_right (by rintro rfl; simp [hi] at dead)]
    exact h.read i hi
  · simpa [wr,wrReg,hd] using (show rd a i = rd b i from h.read i hi)

structure Upper (l : Live) (n : Nat) (u v : Words) : Prop where
  left : u.size ≤ n
  right : v.size ≤ n
  read : ∀ i, l.has i = true → rdReg u i = rdReg v i

@[simp] theorem size_wr (r : Words) (d : VReg) (x : UInt64) :
    (wrReg r d x).size = r.size := wr_size ..

theorem padded {a : Words} {n : Nat} (h : a.size ≤ n) : (pad n a).size = n := by
  unfold pad; split
  · rw [Array.size_append,Array.size_replicate]; omega
  · omega

theorem Upper.update {l : Live} {u v : Words} {n : Nat} (h : Upper l n u v) (d : VReg)
    (x : UInt64) : Upper l n (wrRegHi n u d x) (wrRegHi n v d x) := by
  change Upper l n (wr (pad n u) d x) (wr (pad n v) d x)
  refine ⟨by simp [padded h.left],by simp [padded h.right],?_⟩
  intro i hi
  change rd (wr _ _ _) i = rd (wr _ _ _) i
  by_cases hd : d.toNat < n
  · rw [rd_high _ _ _ _ _ hd,rd_high _ _ _ _ _ hd]
    split
    · rfl
    · exact h.read i hi
  · simpa [wr,wrReg,padded h.left,padded h.right,hd,rd_pad] using
      (show rd u i = rd v i from h.read i hi)

theorem Upper.skip {l : Live} {u v : Words} {n : Nat} (h : Upper l n u v) {d : VReg}
    (dead : l.has d = false) (x : UInt64) : Upper l n (wrRegHi n u d x) v := by
  change Upper l n (wr (pad n u) d x) v
  refine ⟨by simp [padded h.left], h.right,?_⟩
  intro i hi
  change rd (wr _ _ _) i = rd v i
  by_cases hd : d.toNat < n
  · rw [rd_high _ _ _ _ _ hd, ite_eq_right (by rintro rfl; simp [hi] at dead)]
    exact h.read i hi
  · simpa [wr,wrReg,padded h.left,hd,rd_pad] using (show rd u i = rd v i from h.read i hi)

theorem Same.bind {l : Live} {a b : Words} (h : Same l a b) (ds : List VReg) (xs : List UInt64) :
    Same l (bindParams a ds xs) (bindParams b ds xs) := by
  induction ds generalizing a b xs with
  | nil => exact h
  | cons d ds ih =>
    cases xs with
    | nil => exact h
    | cons x xs => exact ih (h.write d x) xs

theorem Upper.bind {l : Live} {u v : Words} {n : Nat} (h : Upper l n u v)
    (ds : List VReg) (xs : List UInt64) :
    Upper l n (bindParamsHi n u ds xs) (bindParamsHi n v ds xs) := by
  induction ds generalizing u v xs with
  | nil => exact h
  | cons d ds ih =>
    cases xs with
    | nil => exact h
    | cons x xs => exact ih (h.update d x) xs

theorem size_bind (r : Words) (ds : List VReg) (xs : List UInt64) :
    (bindParams r ds xs).size = r.size := bind_size ..

theorem size_bindHi (n : Nat) (u : Words) (ds : List VReg) (xs : List UInt64)
    (h : u.size ≤ n) : (bindParamsHi n u ds xs).size ≤ n := by
  induction ds generalizing u xs with
  | nil => exact h
  | cons d ds ih =>
    cases xs with
    | nil => exact h
    | cons x xs =>
      apply ih (wrRegHi n u d x) xs
      change (wr (pad n u) d x).size ≤ n
      simp [padded h]

structure Pair (m n : SinterModule) (i : UInt16) (f g : SinterFunc) : Prop where
  hm : i.toNat < m.funcs.size
  hn : i.toNat < n.funcs.size
  src : m.funcs[i.toNat] = f
  dst : n.funcs[i.toNat] = g
  ok : checkFn f g = true

theorem lookup {m n : SinterModule} (h : ModulePairs checkFn m n) (i : UInt16) :
    (i.toNat ≥ m.funcs.size ∧ i.toNat ≥ n.funcs.size) ∨ ∃ f g, Pair m n i f g := by
  by_cases hm : i.toNat < m.funcs.size
  · have hn := h.size ▸ hm
    exact .inr ⟨_,_,hm,hn,rfl,rfl,h.atIdx _ hm hn⟩
  · exact .inl ⟨by omega, by rw [← h.size]; omega⟩

variable {m n : SinterModule} {i b : UInt16} {f g : SinterFunc}

theorem Pair.info (h : Pair m n i f g) :
    f.numRegs = g.numRegs ∧ f.blocks.size = g.blocks.size ∧ f.getArgs = g.getArgs := by
  have a := h.ok
  unfold checkFn at a
  rcases Bool.or_eq_true_iff.mp a with heq | a
  · cases exactFuncEq_eq heq
    exact ⟨rfl, rfl, rfl⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at a
    refine ⟨a.1.1.1.2, a.1.2, ?_⟩
    have e : f.argsSlab = g.argsSlab := byteArrayEq_eq a.1.1.2
    funext x y
    simp only [SinterFunc.getArgs, SinterFunc.getArgs_eq_window, SinterFunc.getArgsWindow, e]

theorem Pair.table (h : Pair m n i f g) : f.getTable = g.getTable := by
  have a := h.ok
  unfold checkFn at a
  rcases Bool.or_eq_true_iff.mp a with heq | a
  · cases exactFuncEq_eq heq
    rfl
  · simp only [Bool.and_eq_true, beq_iff_eq] at a
    have e : f.argsSlab = g.argsSlab := byteArrayEq_eq a.1.1.2
    funext x y
    simp only [SinterFunc.getTable, e]

theorem Pair.block (h : Pair m n i f g) {j : Nat}
    (hf : j < f.blocks.size) (hg : j < g.blocks.size) :
    f.blocks[j].paramsOff = g.blocks[j].paramsOff ∧
    f.blocks[j].paramsCnt = g.blocks[j].paramsCnt ∧
    ∃ k, cursor f g (effectiveLive f g) k (j == 0) f.blocks[j].startOp g.blocks[j].startOp = true := by
  have a := h.ok
  unfold checkFn at a
  rcases Bool.or_eq_true_iff.mp a with heq | a
  · have hfg := exactFuncEq_eq heq
    subst hfg
    refine ⟨rfl, rfl, 1, ?_⟩
    simp [cursor, effectiveLive, heq, identityCode, byteArrayEq_refl]
  · by_cases heq : exactFuncEq f g = true
    · have hfg := exactFuncEq_eq heq
      subst hfg
      refine ⟨rfl, rfl, 1, ?_⟩
      simp [cursor, effectiveLive, heq, identityCode, byteArrayEq_refl]
    · simp only [Bool.and_eq_true, List.all_eq_true] at a
      have hb := a.2 j (List.mem_range.mpr hf)
      simp only [hf, hg, ↓reduceDIte, Bool.and_eq_true, beq_iff_eq] at hb
      refine ⟨hb.1.1, hb.1.2, f.blocks[j].endOp.toNat - f.blocks[j].startOp.toNat, ?_⟩
      simpa [cursor, effectiveLive, heq] using hb.2

inductive Stack (m n : SinterModule) : List CallFrame → List CallFrame → Prop
  | nil : Stack m n [] []
  | push {i b : UInt16} {f g : SinterFunc} {k : Nat} {p q : UInt32} {r s u v : Words}
      {d : VReg} {xs ys : List CallFrame}
      (pair : Pair m n i f g) (hf : b.toNat < f.blocks.size) (hg : b.toNat < g.blocks.size)
      (valid : cursor f g (effectiveLive f g) k false p q = true)
      (lo : Same (effectiveLive f g) r s) (hi : Upper (effectiveLive f g) r.size u v)
      (tail : Stack m n xs ys) :
      Stack m n (⟨i,b,p,d,r,u⟩ :: xs) (⟨i,b,q,d,s,v⟩ :: ys)

def atPC (i b : UInt16) (p : UInt32) (r u : Words) (xs : List CallFrame)
    (a : RegisterFacts.Memory) (sn : List ObserveSnap) : ExecState :=
  { funcId := i, blkId := b, pc := p, regs := r, regsHi := u, frames := xs, arenas := a, snaps := sn }

inductive Related (m n : SinterModule) : Nat → ExecState → ExecState → Prop
  | mk {i b : UInt16} {f g : SinterFunc} {k : Nat} {fresh : Bool}
      {p q : UInt32} {r s u v : Words} {xs ys : List CallFrame}
      {a : RegisterFacts.Memory} {sn : List ObserveSnap}
      (pair : Pair m n i f g) (hf : b.toNat < f.blocks.size) (hg : b.toNat < g.blocks.size)
      (valid : cursor f g (effectiveLive f g) k fresh p q = true)
      (lo : Same (effectiveLive f g) r s) (hi : Upper (effectiveLive f g) r.size u v)
      (eq : fresh = true → r = s) (stk : Stack m n xs ys) :
      Related m n k (atPC i b p r u xs a sn) (atPC i b q s v ys a sn)

inductive Move (m n : SinterModule) (k : Nat) (t : ExecState) :
    Option StepOutcome → Option StepOutcome → Prop
  | stuck : Move m n k t none none
  | ret (z a sn) : Move m n k t (some (.returned z a sn)) (some (.returned z a sn))
  | trap (z a sn) : Move m n k t (some (.trapped z a sn)) (some (.trapped z a sn))
  | next {j x y} : Related m n j x y → Move m n k t (some (.next x)) (some (.next y))
  | skip {x y} : Related m n k x t → Move m n k t (some (.next x)) y

theorem start (pair : Pair m n i f g)
    (hf : 0 < f.blocks.size) (hg : 0 < g.blocks.size)
    (r u : Words) (hu : u.size ≤ r.size) {xs ys : List CallFrame} (stk : Stack m n xs ys)
    (a : RegisterFacts.Memory) (sn : List ObserveSnap) :
    ∃ j, Related m n j (atPC i 0 f.blocks[0].startOp r u xs a sn)
      (atPC i 0 g.blocks[0].startOp r u ys a sn) := by
  obtain ⟨k,hk⟩ := (pair.block hf hg).2.2
  exact ⟨k,.mk pair hf hg hk ⟨rfl,fun _ _ => rfl,fun _ => rfl⟩
    ⟨hu,hu,fun _ _ => rfl⟩ (fun _ => rfl) stk⟩

variable {l : Live} {r s u v : Words} {xs ys : List CallFrame}

theorem map_eq (lo : Same l r s) (hi : Upper l r.size u v)
    {ds : List VReg} (h : ∀ x ∈ ds, l.has x = true) :
    ds.map (rdReg r) = ds.map (rdReg s) ∧ ds.map (rdReg u) = ds.map (rdReg v) :=
  ⟨List.map_congr_left fun x hx => lo.read x (h x hx),
   List.map_congr_left fun x hx => hi.read x (h x hx)⟩

theorem branch (pair : Pair m n i f g) (hf : b.toNat < f.blocks.size) (hg : b.toNat < g.blocks.size)
    (lo : Same (effectiveLive f g) r s) (hi : Upper (effectiveLive f g) r.size u v)
    (stk : Stack m n xs ys) (ok : ((effectiveLive f g).pin || b.toNat != 0) = true)
    (ds : List VReg) (vs ws : List UInt64) (a : RegisterFacts.Memory) (sn : List ObserveSnap) :
    ∃ j, Related m n j
      (atPC i b f.blocks[b.toNat].startOp (bindParams r ds vs) (bindParamsHi r.size u ds ws) xs a sn)
      (atPC i b g.blocks[b.toNat].startOp (bindParams s ds vs) (bindParamsHi r.size v ds ws) ys a sn) := by
  obtain ⟨k,hk⟩ := (pair.block hf hg).2.2
  refine ⟨k,.mk pair hf hg hk (lo.bind ..) ?_ ?_ stk⟩
  · rw [size_bind]; exact hi.bind ds ws
  · intro hz
    rw [lo.pin (by simpa [beq_iff_eq.mp hz] using ok)]

theorem jumpMove (pair : Pair m n i f g)
    (lo : Same (effectiveLive f g) r s) (hi : Upper (effectiveLive f g) r.size u v) (stk : Stack m n xs ys)
    (k : Nat) (t : ExecState) (a : RegisterFacts.Memory) (sn : List ObserveSnap)
    (b o : UInt16) (c : UInt8) (ok : ((effectiveLive f g).pin || b.toNat != 0) = true)
    (reads : ∀ x ∈ (f.getArgs o c).getD [], (effectiveLive f g).has x = true) :
    Move m n k t
      (if h : b.toNat < f.blocks.size then
        let z := f.blocks[b.toNat]
        match f.getArgs o c, f.getArgs z.paramsOff z.paramsCnt with
        | some as, some ds => some (.next (atPC i b z.startOp
            (bindParams r ds (as.map (rdReg r))) (bindParamsHi r.size u ds (as.map (rdReg u))) xs a sn))
        | _, _ => none
       else none)
      (if h : b.toNat < g.blocks.size then
        let z := g.blocks[b.toNat]
        match g.getArgs o c, g.getArgs z.paramsOff z.paramsCnt with
        | some as, some ds => some (.next (atPC i b z.startOp
            (bindParams s ds (as.map (rdReg s))) (bindParamsHi s.size v ds (as.map (rdReg v))) ys a sn))
        | _, _ => none
       else none) := by
  by_cases hf : b.toNat < f.blocks.size
  · have hg := pair.info.2.1 ▸ hf
    obtain ⟨off,cnt,_⟩ := pair.block hf hg
    simp only [hf,hg,↓reduceDIte,← pair.info.2.2,← off,← cnt,← lo.size]
    cases he : f.getArgs o c with
    | none => exact .stuck
    | some as =>
      rw [he] at reads
      obtain ⟨e,e'⟩ := map_eq lo hi (ds := as) reads
      cases f.getArgs f.blocks[b.toNat].paramsOff f.blocks[b.toNat].paramsCnt with
      | none => exact .stuck
      | some ds =>
        simp only [e,e']
        obtain ⟨_,h⟩ := branch pair hf hg lo hi stk ok ds (as.map (rdReg s)) (as.map (rdReg v)) a sn
        exact .next h
  · have hg := pair.info.2.1 ▸ hf
    simp only [hf,hg,↓reduceDIte]
    exact .stuck

set_option maxHeartbeats 3000000 in
theorem step (h : ModulePairs checkFn m n) {k : Nat} {x y : ExecState}
    (rel : Related m n (k+1) x y) :
    Move m n k y (stepState m x) (stepState n y) := by
  cases rel with
  | @mk i b f g _ fresh p q r s u v xs ys a sn pair hf hg valid lo hi eq stk =>
    unfold atPC
    rcases cursorStep valid with ⟨hs,ho⟩|⟨sl,hs,mv⟩
    · simp only [stepState, stepWith,pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst,hf,hg,hs,ho]
      exact .stuck
    simp only [stepState, stepWith,pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst,hf,hg,hs]
    rcases mv with ⟨dead,cont⟩|⟨ho,reads,spec,j,more⟩
    · have skip (d : VReg) (hd : (effectiveLive f g).has d = false) (x : UInt64) {w : Words}
          (hw : Upper (effectiveLive f g) r.size w v) :
          Related m n k (atPC i b (p+1) (wrReg r d x) w xs a sn) (atPC i b q s v ys a sn) :=
        .mk pair hf hg cont (lo.skip hd x) (by rw [size_wr]; exact hw) (by simp) stk
      cases sl <;> simp only [dropSlot,removable,Option.any,Bool.not_eq_true'] at dead <;>
        try contradiction
      case const64 | mov | select => exact .skip (skip _ dead _ (hi.skip dead _))
      case cmp => exact .skip (skip _ dead _ hi)
      case alu | aluImm =>
        rename_i op d _ _
        by_cases ht : totalAlu op = true <;> simp [ht] at dead
        dsimp only
        generalize ha : evalAlu _ _ _ = z
        cases z
        · exact (show ∀ x y, evalAlu op x y ≠ none from fun x y => by
            obtain ⟨_,hv⟩ := alu_total ht x y
            simp [hv]) _ _ ha |>.elim
        · exact .skip (skip _ dead _ hi)
    · rw [ho]
      have advance (cont : cursor f g (effectiveLive f g) j false (p+1) (q+1) = true)
          {r' s' u' v' : Words} {a' : RegisterFacts.Memory} {sn' : List ObserveSnap}
          (hl : Same (effectiveLive f g) r' s') (hh : Upper (effectiveLive f g) r'.size u' v') :
          Move m n k (atPC i b q s v ys a sn)
            (some (.next (atPC i b (p+1) r' u' xs a' sn')))
            (some (.next (atPC i b (q+1) s' v' ys a' sn'))) :=
        .next (.mk pair hf hg cont hl hh (by simp) stk)
      have write {a' : RegisterFacts.Memory} (cont : cursor f g (effectiveLive f g) j false (p+1) (q+1) = true)
          (d : VReg) (z : UInt64) {u' v' : Words} (hh : Upper (effectiveLive f g) r.size u' v') :
          Move m n k (atPC i b q s v ys a sn)
            (some (.next (atPC i b (p+1) (wrReg r d z) u' xs a' sn)))
            (some (.next (atPC i b (q+1) (wrReg s d z) v' ys a' sn))) :=
        advance cont (lo.write d z) (by rw [size_wr]; exact hh)
      cases sl <;>
        simp only [SinterSlot.isTerminator,Bool.false_or,inputs,special,List.mem_cons,
          List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq, List.mem_append] at more reads spec <;> dsimp only
      case const64 =>
        rw [← lo.size]; exact write more _ _ (hi.update ..)
      case mov =>
        rw [← lo.read _ reads,← hi.read _ reads,← lo.size]; exact write more _ _ (hi.update ..)
      case cmp =>
        rw [← lo.read _ reads.1,← lo.read _ reads.2]; exact write more _ _ hi
      case alu =>
        rw [← lo.read _ reads.1,← lo.read _ reads.2]
        split
        · exact write more _ _ hi
        · exact .trap ..
      case aluImm =>
        rw [← lo.read _ reads]
        split
        · exact write more _ _ hi
        · exact .trap ..
      case select =>
        simp only [← lo.read _ reads.1,← lo.read _ reads.2.1,← lo.read _ reads.2.2,
            ← hi.read _ reads.2.1,← hi.read _ reads.2.2,← lo.size]
        exact write more _ _ (hi.update ..)
      case wide =>
        rw [← lo.read _ reads.1,← lo.read _ reads.2.1,← lo.read _ reads.2.2]
        exact advance more ((lo.write ..).write ..) (by simp only [size_wr]; exact hi)
      case fpSimd =>
        rw [← lo.read _ reads.1,← lo.read _ reads.2.1,← lo.read _ reads.2.2,
            ← hi.read _ reads.1,← hi.read _ reads.2.1,← hi.read _ reads.2.2,← lo.size]
        split
        · exact write more _ _ (hi.update ..)
        · exact .trap ..
      case viewLen _ id _ =>
        by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
        · exact write more _ _ hi
        · exact .trap ..
      case sliceLoad _ _ _ id _ _ _ =>
        rw [← lo.read _ reads,← lo.size]
        by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
        · split <;> exact write more _ _ (hi.update ..)
        · exact .trap ..
      case sliceStore _ _ id _ _ _ _ =>
        rw [← lo.read _ reads.1,← lo.read _ reads.2,← hi.read _ reads.2]
        by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
        · exact advance more lo hi
        · exact .trap ..
      case atomicLoad64 _ _ _ id _ _ _ =>
        rw [← lo.read _ reads]
        by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
        · exact write more _ _ hi
        · exact .trap ..
      case atomicStore64 _ _ id _ _ _ _ =>
        rw [← lo.read _ reads.1, ← lo.read _ reads.2]
        by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
        · exact advance more lo hi
        · exact .trap ..
      case atomicCas64 _ _ _ id _ _ _ _ _ =>
        rw [← lo.read _ reads.1, ← lo.read _ reads.2.1, ← lo.read _ reads.2.2]
        by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
        · exact write more _ _ hi
        · exact .trap ..
      case atomicRmw64 _ _ _ _ id _ _ _ _ =>
        rw [← lo.read _ reads.1, ← lo.read _ reads.2]
        by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
        · exact write more _ _ hi
        · exact .trap ..
      case atomicFence =>
        exact advance more lo hi
      case atomicOr64 _ id _ _ =>
        rw [← lo.read _ reads]
        by_cases hv : id.toNat < a.size <;> simp only [hv,↓reduceDIte]
        · exact advance more lo hi
        · exact .trap ..
      case observePt =>
        obtain ⟨he,hp⟩ := Bool.and_eq_true_iff.mp spec
        have er := (Bool.or_eq_true_iff.mp he).elim eq lo.pin
        have ep := beq_iff_eq.mp hp
        subst s q
        exact advance more lo hi
      case br => exact jumpMove pair lo hi stk _ _ _ _ _ _ _ spec reads
      case brTable idx off count d _ =>
        rw [← lo.read _ reads, ← pair.table]
        cases ht : f.getTable off count with
        | none => exact .stuck
        | some ts =>
          let tgt := tableTarget ts d (rdReg r idx)
          have mem : tgt.toNat ∈ f.tableEdges off count d := by
            unfold SinterFunc.tableEdges
            rw [ht]
            apply List.mem_map.mpr
            refine ⟨tgt, ?_, rfl⟩
            simp only [tgt, tableTarget, Option.getD_some]
            cases he : ts[(rdReg r idx).toNat]? with
            | none => exact List.mem_cons_self
            | some x => exact List.mem_cons_of_mem _ (List.mem_of_getElem? he)
          have ok := List.all_eq_true.mp spec _ mem
          dsimp only
          by_cases ht : tgt.toNat < f.blocks.size
          · have hu := pair.info.2.1 ▸ ht
            have hc := (pair.block ht hu).2.1
            simp only [show tableTarget ts d (rdReg r idx) = tgt from rfl, ht, hu, ↓reduceDIte, hc]
            split
            · obtain ⟨_,rel⟩ := branch pair ht hu lo hi stk ok [] [] [] a sn
              exact .next rel
            · exact .stuck
          · have hu := pair.info.2.1 ▸ ht
            simp only [show tableTarget ts d (rdReg r idx) = tgt from rfl, ht, hu, ↓reduceDIte]
            exact .stuck
      case brCond =>
        simp only [← lo.read _ reads.1]
        obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp spec
        split
        · exact jumpMove pair lo hi stk _ _ _ _ _ _ _ yes (fun x hx => reads.2 x (.inl hx))
        · exact jumpMove pair lo hi stk _ _ _ _ _ _ _ no (fun x hx => reads.2 x (.inr hx))
      case trap => exact .trap ..
      case shapeGuard | shapeLoad | shapeStore => exact .stuck
      case ret =>
        rw [← lo.read _ reads,← hi.read _ reads]
        cases stk with
        | nil => exact .ret ..
        | push pp h1 h2 ok low high tail =>
          dsimp only
          simp only [wrReg_size, ← low.size]
          exact .next (.mk pp h1 h2 ok (low.write ..)
            (by rw [size_wr]; exact high.update ..) (by simp) tail)

      case call ty d tok c o cnt tin | tailCall c o cnt tin =>
        rcases lookup h c with ⟨bad,bad'⟩ | ⟨f',g',callee⟩
        · simp only [Nat.not_lt.mpr bad,Nat.not_lt.mpr bad',↓reduceDIte]
          exact .stuck
        simp only [callee.hm,callee.hn,↓reduceDIte,callee.src,callee.dst,gt_iff_lt]
        by_cases h1 : 0 < f'.blocks.size
        · have h2 := callee.info.2.1 ▸ h1
          obtain ⟨off,len,_⟩ := callee.block h1 h2
          simp only [h1,h2,↓reduceDIte,↓reduceIte,getElem!_pos f'.blocks 0 h1,getElem!_pos g'.blocks 0 h2,
            ← pair.info.2.2,← callee.info.2.2,← off,← len,← callee.info.1]
          cases he : f.getArgs o cnt with
          | none => exact .stuck
          | some as =>
            rw [he] at reads
            obtain ⟨e,e'⟩ := map_eq lo hi (ds := as) reads
            cases f'.getArgs f'.blocks[0].paramsOff f'.blocks[0].paramsCnt with
            | none => exact .stuck
            | some ds =>
              simp only [e,e']
              let z := Array.replicate f'.numRegs.toNat (0 : UInt64)
              have st {x y} (hs : Stack m n x y) := start callee h1 h2 (bindParams z ds (as.map (rdReg s)))
                (bindParamsHi f'.numRegs.toNat z ds (as.map (rdReg v)))
                (by rw [size_bind]; simp only [z,Array.size_replicate]; apply size_bindHi; simp)
                hs a sn
              first
              | obtain ⟨_,hh⟩ := st stk; exact Move.next hh
              | obtain ⟨_,hh⟩ := st (.push (d := d) pair hf hg more lo hi stk); exact Move.next hh
        · have h2 := callee.info.2.1 ▸ h1
          simp only [h1,h2,↓reduceDIte,↓reduceIte]
          exact .stuck

theorem forward {x y : ExecState} {k : Nat} {o : StepOutcome}
    (h : ModulePairs checkFn m n) (rel : Related m n k x y)
    (fuel : Nat) (run : runSteps fuel m x = some o) :
    ∃ j ≤ fuel, runSteps j n y = some o := by
  induction fuel generalizing k x y with
  | zero => contradiction
  | succ fuel ih =>
    cases k with
    | zero => cases rel; rename_i valid; rw [cursor_zero] at valid; contradiction
    | succ k =>
      have mv := step h rel
      rw [runSteps] at run
      generalize hx : stepState m x = a at mv run
      generalize hy : stepState n y = b at mv
      cases mv with
      | stuck => contradiction
      | ret | trap => exact ⟨1, Nat.succ_le_succ (Nat.zero_le _), by rw [runSteps,hy]; exact run⟩
      | skip r =>
        obtain ⟨j,hj,eq⟩ := ih r run
        exact ⟨j,Nat.le_succ_of_le hj,eq⟩
      | next r =>
        obtain ⟨j,hj,eq⟩ := ih r run
        exact ⟨j+1,Nat.succ_le_succ hj,by rw [runSteps,hy]; exact eq⟩

theorem backward {x y : ExecState} {k : Nat} {o : StepOutcome}
    (h : ModulePairs checkFn m n) (rel : Related m n k x y)
    (fuel : Nat) (run : runSteps fuel n y = some o) :
    ∃ j, runSteps j m x = some o := by
  induction fuel generalizing k x y with
  | zero => contradiction
  | succ fuel ih =>
    induction k generalizing x with
    | zero => cases rel; rename_i valid; rw [cursor_zero] at valid; contradiction
    | succ k inner =>
      have mv := step h rel
      generalize hx : stepState m x = a at mv
      generalize hy : stepState n y = b at mv
      cases mv with
      | stuck => rw [runSteps,hy] at run; contradiction
      | ret | trap => rw [runSteps,hy] at run; exact ⟨1,by rw [runSteps,hx]; exact run⟩
      | skip r =>
        obtain ⟨j,eq⟩ := inner r
        exact ⟨j+1,by rw [runSteps,hx]; exact eq⟩
      | next r =>
        rw [runSteps,hy] at run
        obtain ⟨j,eq⟩ := ih r run
        exact ⟨j+1,by rw [runSteps,hx]; exact eq⟩

end Dce

open Dce

/-- Fuel counts individual slots, so exact outcomes (including traps,
    memory and snapshots) are compared up to a change in step count. -/
theorem dcePairs_evalModule {m n : SinterModule} (h : ModulePairs Dce.checkFn m n)
    (args : List UInt64) (mem : Array ArenaView) (o : StepOutcome) :
    (∃ k, evalModule k m args mem = some o) ↔ (∃ k, evalModule k n args mem = some o) := by
  have idEq := h.entry
  unfold evalModule
  rw [← idEq]
  rcases lookup h m.entryFunc with ⟨bad,bad'⟩ | ⟨f,g,pair⟩
  · simp [Nat.not_lt.mpr bad,Nat.not_lt.mpr bad']
  simp only [pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst]
  by_cases hf : 0 < f.blocks.size
  · have hg := pair.info.2.1 ▸ hf
    obtain ⟨off,cnt,_⟩ := pair.block hf hg
    simp only [hf,hg,↓reduceDIte,← pair.info.2.2,← off,← cnt,← pair.info.1]
    cases f.getArgs f.blocks[0].paramsOff f.blocks[0].paramsCnt with
    | none => rfl
    | some ds =>
      by_cases len : (ds.length == args.length) = true
      · simp only [len,↓reduceIte]
        obtain ⟨j,r⟩ := start pair hf hg (bindParams (Array.replicate f.numRegs.toNat 0) ds args)
          #[] (by simp) .nil mem []
        constructor
        · rintro ⟨k,hk⟩
          obtain ⟨l,_,hl⟩ := forward h r k hk
          exact ⟨l,hl⟩
        · rintro ⟨k,hk⟩
          exact backward h r k hk
      · simp [len]
  · have hg := pair.info.2.1 ▸ hf
    simp [hf,hg]

private theorem run_more {j k : Nat} {m : SinterModule} {s : ExecState} {o : StepOutcome}
    (le : j ≤ k) (run : runSteps j m s = some o) : runSteps k m s = some o := by
  induction j generalizing k s with
  | zero => contradiction
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [runSteps] at run ⊢
      cases e : stepState m s with
      | none => rw [e] at run; contradiction
      | some out =>
        rw [e] at run
        cases out with
        | next => exact ih (by omega) run
        | _ => exact run

theorem dcePairs_forward {m n : SinterModule} (h : ModulePairs Dce.checkFn m n)
    (args : List UInt64) (mem : Array ArenaView) (o : StepOutcome) (fuel : Nat) :
    evalModule fuel m args mem = some o → evalModule fuel n args mem = some o := by
  have idEq := h.entry
  unfold evalModule
  rw [← idEq]
  rcases lookup h m.entryFunc with ⟨bad,bad'⟩ | ⟨f,g,pair⟩
  · simp [Nat.not_lt.mpr bad,Nat.not_lt.mpr bad']
  simp only [pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst]
  by_cases hf : 0 < f.blocks.size
  · have hg := pair.info.2.1 ▸ hf
    obtain ⟨off,cnt,_⟩ := pair.block hf hg
    simp only [hf,hg,↓reduceDIte,← pair.info.2.2,← off,← cnt,← pair.info.1]
    cases f.getArgs f.blocks[0].paramsOff f.blocks[0].paramsCnt with
    | none => exact id
    | some ds =>
      by_cases len : (ds.length == args.length) = true
      · simp only [len,↓reduceIte]
        obtain ⟨j,r⟩ := start pair hf hg (bindParams (Array.replicate f.numRegs.toNat 0) ds args)
          #[] (by simp) .nil mem []
        intro run
        obtain ⟨j,hj,eq⟩ := forward h r fuel run
        exact run_more hj eq
      · simp [len]
  · have hg := pair.info.2.1 ▸ hf
    simp [hf,hg]

theorem checkDceSound_evalModule {m n : SinterModule} (h : checkDceSound m n = true)
    (args : List UInt64) (mem : Array ArenaView) (o : StepOutcome) :
    (∃ k, evalModule k m args mem = some o) ↔ (∃ k, evalModule k n args mem = some o) := by
  simp only [checkDceSound,Bool.and_eq_true,beq_iff_eq] at h
  exact dcePairs_evalModule (ModulePairs.of_check h.1.1.2 h.1.2 h.2) args mem o

def mapFrom (start : Nat) (f : SinterFunc → SinterFunc) (m : SinterModule) :=
  let fs := m.funcs.toList
  {m with funcs := (fs.take start ++ (fs.drop start).map f).toArray}

theorem mapFrom_size (start : Nat) (pass : SinterFunc → SinterFunc) (m : SinterModule) :
    (mapFrom start pass m).funcs.size = m.funcs.size := by
  simp only [mapFrom, List.size_toArray, List.length_append, List.length_map, List.length_take,
    List.length_drop, Array.length_toList]
  omega

theorem mapFrom_get (start : Nat) (pass : SinterFunc → SinterFunc) (m : SinterModule)
    (i : Nat) (hm : i < m.funcs.size) (hn : i < (mapFrom start pass m).funcs.size) :
    (mapFrom start pass m).funcs[i] = if i < start then m.funcs[i] else pass m.funcs[i] := by
  simp only [mapFrom, List.getElem_toArray]
  split
  next h =>
    rw [List.getElem_append_left (by simp; omega), List.getElem_take, Array.getElem_toList]
  next h =>
    rw [List.getElem_append_right (by simp; omega), List.getElem_map,List.getElem_drop]
    simp [Nat.min_eq_left (show start ≤ m.funcs.size by omega), Nat.add_sub_of_le (show start ≤ i by omega)]

/-- Callee ordinals stay in range across suffix compaction, including
    calls between compacted and untouched procedures. -/
theorem compactFrom_wf (start : Nat) (m : SinterModule) (ok : checkModuleWf m = true) :
    checkModuleWf (mapFrom start Dce.published m) = true := by
  let n := mapFrom start Dce.published m
  have size : m.funcs.size = n.funcs.size := (mapFrom_size ..).symm
  have sig (i : Nat) (hi : i < m.funcs.size) (hj : i < n.funcs.size) :
      m.funcs[i].arity = n.funcs[i].arity ∧ m.funcs[i].retTy = n.funcs[i].retTy := by
    rw [mapFrom_get _ _ _ i hi hj]
    split
    · exact ⟨rfl,rfl⟩
    · have h := Dce.published_signature m.funcs[i]
      exact ⟨h.1.symm,h.2.1.symm⟩
  change checkModuleWf n = true
  simp only [checkModuleWf,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok ⊢
  refine ⟨size ▸ ok.1,fun f hf => ?_⟩
  obtain ⟨i,hi,he⟩ := List.getElem_of_mem hf
  rw [Array.getElem_toList] at he
  subst f
  have hn : i < n.funcs.size := by simpa using hi
  have hm : i < m.funcs.size := size.symm ▸ hn
  have pass := ok.2 m.funcs[i] (by simp)
  rw [← Dce.wf_signatures size sig,mapFrom_get _ _ _ i hm hn]
  split
  · exact pass
  · exact Dce.published_wf pass

theorem dce_pairs (start : Nat) (m : SinterModule) :
    ModulePairs Dce.checkFn m (mapFrom start Dce.published m) := by
  refine ⟨rfl, (mapFrom_size ..).symm, ?_⟩
  intro i hm hn
  rw [mapFrom_get _ _ _ i hm hn]
  split
  · exact Bool.or_eq_true_iff.mpr (.inl (Dce.exactFuncEq_refl _))
  · unfold Dce.published
    split
    · exact Dce.checkFn_compact _
    · exact Bool.or_eq_true_iff.mpr (.inl (Dce.exactFuncEq_refl _))


/-- Compact each function once. The cursor relation is used only in proofs. -/
def checkedDce (m : SinterModule) : SinterModule := mapFrom 0 Dce.published m

theorem eliminateDeadPureSlots_eval (m : SinterModule) (args : List UInt64)
    (a : Array ArenaView) (o : StepOutcome) :
    (∃ k, evalModule k (eliminateDeadPureSlots m) args a = some o) ↔
    (∃ k, evalModule k m args a = some o) := by
  apply Iff.symm
  apply dcePairs_evalModule
  refine ⟨rfl, by simp [eliminateDeadPureSlots], fun i hi hj => ?_⟩
  simpa only [eliminateDeadPureSlots,Array.getElem_map] using Dce.checkFn_compact m.funcs[i]

theorem checkedDce_eval (m : SinterModule) (args : List UInt64) (a : Array ArenaView) (o : StepOutcome) :
    (∃ k, evalModule k (checkedDce m) args a = some o) ↔ (∃ k, evalModule k m args a = some o) := by
  exact (dcePairs_evalModule (dce_pairs ..) args a o).symm

theorem checkedDce_wf {m : SinterModule} (h : checkModuleWf m = true) :
    checkModuleWf (checkedDce m) = true := by
  exact compactFrom_wf _ _ h

theorem tooth_live_or_effect_refused (l : Live) (s : SinterSlot)
    (protect : ∀ d, removable s = some d → l.has d = true) :
    dropSlot l s = false := by
  unfold dropSlot
  cases hd : removable s with
  | none => rfl
  | some d => simp [protect d hd]

theorem tooth_protected_slots (l : Live) :
    dropSlot l (.sliceStore .w64 3 0 1 2 0 0) = false ∧
    dropSlot l (.atomicOr64 3 0 2 0) = false ∧
    dropSlot l (.call .i64 1 2 0 0 0 0) = false ∧
    dropSlot l (.sliceLoad .w64 true 2 0 1 0 0) = false ∧
    dropSlot l (.observePt 0 1) = false ∧
    dropSlot l (.alu .sdiv64 0 1 2) = false ∧
    dropSlot l (.aluImm .urem32 0 1 0) = false ∧
    dropSlot l (.trap 1) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private def trial (ops : Array SinterSlot) : SinterModule :=
  { entryFunc := 0, funcs := #[SinterFunc.ofSlots "trial" 1 .i64
    #[.i64,.tok,.i64,.i64,.tok]
    #[{ startOp := 0, endOp := ops.size.toUInt32, paramsOff := 0, paramsCnt := 1, tokParam := 1 }]
    ops #[0]] }

private def keep := trial #[.ret .i64 0 1]
private def chain := trial #[.const64 .i64 2 7,.alu .mul64 3 0 2,.ret .i64 0 1]

set_option maxRecDepth 65536 in
theorem tooth_forged_deletions :
    checkDceSound (trial #[.aluImm .udiv64 2 0 0,.ret .i64 0 1]) keep = false ∧
    checkDceSound (trial #[.sliceStore .w64 4 0 0 0 1 0,.ret .i64 0 4]) keep = false ∧
    checkDceSound (trial #[.aluImm .add64 2 0 1,.ret .i64 2 1]) keep = false ∧
    checkDceSound (trial #[.observePt 5 1,.ret .i64 0 1]) keep = false := by decide +kernel

set_option maxRecDepth 65536 in
theorem chain_checked :
    checkDceSound chain (eliminateDeadPureSlots chain) = true ∧
    (checkedDce chain).funcs[0]!.numOps = 1 ∧
    (evalModule 1 chain [11] #[]).isNone = true ∧
    (match evalModule 1 (checkedDce chain) [11] #[] with
     | some (.returned 11 _ []) => true | _ => false) = true := by
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

end Sinter.Opt
