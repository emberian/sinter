/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Opt.AeGraphValSound

/-! Backwards demand over SSA definitions. The validator replays the
    compacted slab with two PCs, checking all kept reads independently
    of the analysis. Register numbers stay stable for the allocator.
    Observation exposes both PC and the entire low register array. -/
set_option autoImplicit false
namespace Sinter.Opt
open Sinter.Ir AeGraph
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

structure Live where
  pin : Bool
  bits : ByteArray

/-- Register numbers are 16-bit. A single machine word cannot hold the
    live set of a large procedure. Address the appropriate byte explicitly. -/
def mark (bits : ByteArray) (i : VReg) : ByteArray :=
  let pos := i.toNat / 8
  if i == noReg || pos ≥ bits.size then bits
  else bits.set! pos (bits[pos]! ||| (1 <<< (i.toNat % 8).toUInt8))

def Live.has (l : Live) (i : VReg) : Bool :=
  let pos := i.toNat / 8
  l.pin || i == noReg || (pos < l.bits.size &&
    l.bits[pos]! &&& (1 <<< (i.toNat % 8).toUInt8) != 0)

theorem tooth_high_registers :
    let l := Live.mk false (mark (mark (ByteArray.mk (Array.replicate 16 0)) 64) 127)
    l.has 64 && l.has 127 && !l.has 0 && !l.has 63 && !l.has 128 := by decide +kernel

#trjitt_verify_axioms tooth_high_registers

def dropSlot (l : Live) (s : SinterSlot) : Bool :=
  (removable s).any fun d => !l.has d

-- A dense demand set makes one reverse sweep cheap both in the kernel
-- and in compiled code. Never allocate bit 65535 for an absent operand.
private def close (f : SinterFunc) (rev : List SinterSlot) : Nat → ByteArray → ByteArray
  | 0, live => live
  | k+1, live =>
    let next := rev.foldl (init := live) fun a s =>
      if dropSlot ⟨false,a⟩ s then a else
        (inputs f s).foldl mark a
    if next.data.toList == live.data.toList then live else close f rev k next

def liveness (f : SinterFunc) : Live :=
  match f.decodeAllSlots with
  | none => ⟨true,.empty⟩
  | some ss =>
    -- An entry observation runs on identical freshly bound arguments.
    -- Other observations can see values on a subsequent iteration.
    if ss.tail.any (fun s => match s with | .observePt .. => true | _ => false) ||
       ss.any (fun s => match s with
          | .brTable _ o n d _ => (f.tableEdges o n d).contains 0
          | .br b .. => b == 0
          | .brCond _ t _ _ b .. => t == 0 || b == 0
          | _ => false) then ⟨true,.empty⟩
    else
      let bits := ByteArray.mk (Array.replicate ((f.numRegs.toNat + 7) / 8) 0)
      let l : Live := ⟨false, close f ss.reverse (f.numRegs.toNat+1) bits⟩
      if ss.any (dropSlot l) then l else ⟨true,.empty⟩

def compact (f : SinterFunc) : SinterFunc := Id.run do
  let l := liveness f
  if l.pin then return f
  let some ss := splitBlockSlices f | return f
  let mut blocks := #[]
  let mut slots := #[]
  for (b,body) in f.blocks.toList.zip ss.toList do
    let start := slots.size
    for s in body do
      unless dropSlot l s do slots := slots.push s
    blocks := blocks.push { b with startOp := start.toUInt32, endOp := slots.size.toUInt32 }
  if slots.size == f.numOps.toNat then return f
  let g := SinterFunc.ofSlots f.name f.arity f.retTy f.regTypes blocks slots #[]
  return { g with argsSlab := f.argsSlab }

def special (f : SinterFunc) (l : Live) (fresh : Bool) (p q : UInt32) : SinterSlot → Bool
  | .observePt .. => (fresh || l.pin) && p == q
  | .brTable _ o n d _ => (f.tableEdges o n d).all fun b => l.pin || b != 0
  | .br b .. => l.pin || b.toNat != 0
  | .brCond _ t _ _ b .. => (l.pin || t.toNat != 0) && (l.pin || b.toNat != 0)
  | _ => true

def check (f g : SinterFunc) (l : Live) : Nat → Bool → UInt32 → UInt32 → Bool
  | 0, _, _, _ => false
  | k+1, fresh, p, q =>
    match f.getSlot? p.toNat with
    | none => false
    | some s =>
      if dropSlot l s then check f g l k false (p+1) q
      else
        (g.getSlot? q.toNat).any (slotEq s) &&
        (inputs f s).all l.has && special f l fresh p q s &&
        (s.isTerminator || check f g l k false (p+1) (q+1))

/-- Zero-allocation byte-array equality: linear `List` comparison in the kernel,
    `O(1)` pointer identity + `ByteArray.beq` (`memcmp`) at runtime via `@[csimp]`. -/
def byteArrayEq (a b : ByteArray) : Bool :=
  decide (a.data.toList = b.data.toList)

private def byteArrayEqExec (a b : ByteArray) : Bool :=
  withPtrEq a b (fun _ => ByteArray.beq a b) (by
    rintro rfl
    exact beq_self_eq_true _)

@[csimp] private theorem byteArrayEq_csimp : @byteArrayEq = @byteArrayEqExec := by
  funext a b
  unfold byteArrayEq byteArrayEqExec withPtrEq
  apply Bool.eq_iff_iff.mpr
  change decide (a.data.toList = b.data.toList) = true ↔ (a == b) = true
  rw [decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun h => ByteArray.ext (Array.ext' h), congrArg (fun x : ByteArray => x.data.toList)⟩

theorem byteArrayEq_refl (a : ByteArray) : byteArrayEq a a = true := by
  simp [byteArrayEq]

theorem byteArrayEq_eq {a b : ByteArray} (h : byteArrayEq a b = true) : a = b :=
  ByteArray.ext (Array.ext' (of_decide_eq_true h))

/-- Exact procedure equality with O(1) pointer-identity fast path at runtime
    and zero `Array.beq` `WellFounded.fix` loops in the kernel. -/
def exactFuncEq (f g : SinterFunc) : Bool :=
  withPtrEq f g (fun _ =>
    decide (f.opExt.toList = g.opExt.toList) && f.name == g.name && f.numRegs == g.numRegs && f.arity == g.arity &&
    f.retTy == g.retTy && f.numOps == g.numOps &&
    byteArrayEq f.opsSlab g.opsSlab && byteArrayEq f.argsSlab g.argsSlab &&
    decide (f.blocks.toList = g.blocks.toList) && decide (f.regTypes.toList = g.regTypes.toList)) (by
    rintro rfl
    simp [byteArrayEq_refl])

theorem exactFuncEq_refl (f : SinterFunc) : exactFuncEq f f = true := by
  unfold exactFuncEq withPtrEq
  simp [byteArrayEq_refl]

theorem exactFuncEq_eq {f g : SinterFunc} (h : exactFuncEq f g = true) : f = g := by
  unfold exactFuncEq withPtrEq at h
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
  rfl

/-- An identical slab with every register live needs no per-PC decode.
    Check the actual bytes, not a hash, and keep the ordinary replay for
    any function which may have removed an instruction. -/
def identityCode (f g : SinterFunc) : Bool :=
  decide (f.opExt.toList = g.opExt.toList) && f.numOps == g.numOps && byteArrayEq f.opsSlab g.opsSlab

def effectiveLive (f g : SinterFunc) : Live :=
  if exactFuncEq f g then ⟨true,.empty⟩ else liveness f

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
  · rw [check] at slow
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

namespace Dce
open AeGraph.Strict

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
  · simpa [wr,hd,← h.size] using (show rd a i = rd b i from h.read i hi)

theorem Same.skip {l : Live} {a b : Words} (h : Same l a b) {d : VReg}
    (dead : l.has d = false) (v : UInt64) : Same l (wrReg a d v) b := by
  refine ⟨(wr_size ..).trans h.size, ?_, fun p => by simp [Live.has,p] at dead⟩
  intro i hi
  change rd (wr a d v) i = rd b i
  by_cases hd : d.toNat < a.size
  · rw [rd_wr _ _ _ _ hd, ite_eq_right (by rintro rfl; simp [hi] at dead)]
    exact h.read i hi
  · simpa [wr,hd] using (show rd a i = rd b i from h.read i hi)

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
  · simpa [wr,padded h.left,padded h.right,hd,rd_pad] using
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
  · simpa [wr,padded h.left,hd,rd_pad] using (show rd u i = rd v i from h.read i hi)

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

theorem lookup {m n : SinterModule} (h : checkDceSound m n = true) (i : UInt16) :
    (i.toNat ≥ m.funcs.size ∧ i.toNat ≥ n.funcs.size) ∨ ∃ f g, Pair m n i f g := by
  simp only [checkDceSound,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  by_cases hm : i.toNat < m.funcs.size
  · have hn := h.1.2 ▸ hm
    have hf := h.2 _ (List.mem_range.mpr hm)
    simp only [hm,hn,↓reduceDIte] at hf
    exact .inr ⟨_,_,hm,hn,rfl,rfl,hf⟩
  · exact .inl ⟨by omega, by rw [← h.1.2]; omega⟩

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
    simp only [SinterFunc.getArgs_eq_window, SinterFunc.getArgsWindow, e]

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

#trjitt_verify_axioms Pair.table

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
    (a : Strict.Memory) (sn : List ObserveSnap) : ExecState :=
  { funcId := i, blkId := b, pc := p, regs := r, regsHi := u, frames := xs, arenas := a, snaps := sn }

inductive Related (m n : SinterModule) : Nat → ExecState → ExecState → Prop
  | mk {i b : UInt16} {f g : SinterFunc} {k : Nat} {fresh : Bool}
      {p q : UInt32} {r s u v : Words} {xs ys : List CallFrame}
      {a : Strict.Memory} {sn : List ObserveSnap}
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
    (a : Strict.Memory) (sn : List ObserveSnap) :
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
    (ds : List VReg) (vs ws : List UInt64) (a : Strict.Memory) (sn : List ObserveSnap) :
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
    (k : Nat) (t : ExecState) (a : Strict.Memory) (sn : List ObserveSnap)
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
theorem step (h : checkDceSound m n = true) {k : Nat} {x y : ExecState}
    (rel : Related m n (k+1) x y) :
    Move m n k y (stepState m x) (stepState n y) := by
  cases rel with
  | @mk i b f g _ fresh p q r s u v xs ys a sn pair hf hg valid lo hi eq stk =>
    unfold atPC
    rcases cursorStep valid with ⟨hs,ho⟩|⟨sl,hs,mv⟩
    · simp only [stepState,pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst,hf,hg,hs,ho]
      exact .stuck
    simp only [stepState,pair.hm,pair.hn,↓reduceDIte,pair.src,pair.dst,hf,hg,hs]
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
          {r' s' u' v' : Words} {a' : Strict.Memory} {sn' : List ObserveSnap}
          (hl : Same (effectiveLive f g) r' s') (hh : Upper (effectiveLive f g) r'.size u' v') :
          Move m n k (atPC i b q s v ys a sn)
            (some (.next (atPC i b (p+1) r' u' xs a' sn')))
            (some (.next (atPC i b (q+1) s' v' ys a' sn'))) :=
        .next (.mk pair hf hg cont hl hh (by simp) stk)
      have write {a' : Strict.Memory} (cont : cursor f g (effectiveLive f g) j false (p+1) (q+1) = true)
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
          rw [← low.size]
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
    (h : checkDceSound m n = true) (rel : Related m n k x y)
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
    (h : checkDceSound m n = true) (rel : Related m n k x y)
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
theorem checkDceSound_evalModule {m n : SinterModule} (h : checkDceSound m n = true)
    (args : List UInt64) (mem : Array ArenaView) (o : StepOutcome) :
    (∃ k, evalModule k m args mem = some o) ↔ (∃ k, evalModule k n args mem = some o) := by
  have e := h
  simp only [checkDceSound,Bool.and_eq_true,beq_iff_eq] at e
  have idEq := e.1.1.2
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

#trjitt_verify_axioms checkDceSound_evalModule

def checkedDce (m : SinterModule) : SinterModule :=
  let n := eliminateDeadPureSlots m
  let changed := (m.funcs.toList.zip n.funcs.toList).any fun (a,b) => b.numOps < a.numOps
  if changed && checkDceSound m n then n else m

theorem checkedDce_eval (m : SinterModule) (args : List UInt64) (a : Array ArenaView) (o : StepOutcome) :
    (∃ k, evalModule k (checkedDce m) args a = some o) ↔ (∃ k, evalModule k m args a = some o) := by
  unfold checkedDce
  dsimp only
  split
  · rename_i ok
    exact (checkDceSound_evalModule (Bool.and_eq_true_iff.mp ok).2 args a o).symm
  · rfl

theorem checkedDce_wf {m : SinterModule} (h : checkModuleWf m = true) :
    checkModuleWf (checkedDce m) = true := by
  unfold checkedDce
  dsimp only
  split
  · rename_i ok
    simp only [checkDceSound,Bool.and_eq_true] at ok
    exact ok.2.1.1.1.2
  · exact h

#trjitt_verify_axioms checkedDce_eval
#trjitt_verify_axioms checkedDce_wf


/-- The only deletion rule needs a dead destination and a total operation. -/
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

set_option maxRecDepth 65536 in
theorem diamond_compacted :
    let m := (optimizeAeGraph diamond).1
    checkDceSound m (eliminateDeadPureSlots m) = true ∧
    (checkedDce m).funcs[0]!.numOps = 5 ∧
    (checkedDce m).funcs[0]!.blocks[3]!.startOp = 4 := by decide +kernel

#trjitt_verify_axioms tooth_live_or_effect_refused
#trjitt_verify_axioms tooth_protected_slots
#trjitt_verify_axioms tooth_forged_deletions
#trjitt_verify_axioms chain_checked
#trjitt_verify_axioms diamond_compacted

end Sinter.Opt
