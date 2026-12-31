/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.StageObligations

/-! The common caller memory for the two native ABIs. A target supplies the
incoming stack words and proves that its word load reconstructs eight lanes.
All offsets and separation guarantees concern bytes, even for unaligned tables. -/

set_option autoImplicit false
namespace Sinter.Assurance.Native
open Sinter.Ir Sinter.Cert

structure Buffer where
  origin : Nat
  img : ByteArray
  vs : Arenas
  reserve : Nat
  table : BitVec 64
  sp : BitVec 64
  count : Nat
  incoming : Nat → BitVec 64

namespace Buffer
abbrev Addr := BitVec 64
abbrev Byte := BitVec 8

variable (L : Buffer)
def file : Placement.Span := ⟨L.origin,L.img.size⟩
def descriptors : Placement.Span := ⟨L.table.toNat,32*L.vs.size⟩
def stack : Placement.Span :=
  ⟨L.sp.toNat - L.reserve,L.reserve + 8 * L.count⟩

def Placed := L.reserve ≤ L.sp.toNat ∧
  ∃ text, Placement.Separated L.vs L.file text L.descriptors L.stack

private def covers (s : Placement.Span) (a : Nat) : Bool :=
  decide (s.start ≤ a ∧ a < s.start + s.bytes)

def viewSpan (v : ArenaView) : Placement.Span := ⟨v.basePtr.toNat,v.bytes.size⟩

private theorem disjoint {s t : Placement.Span} {a : Nat} (sep : s.apart t)
    (hit : covers t a = true) : covers s a = false := by
  simp only [covers,decide_eq_true_eq,decide_eq_false_iff_not] at *
  unfold Placement.Span.apart at sep
  omega

private def region (a : Nat) : Byte :=
  match L.vs.find? (fun v => covers (viewSpan v) a) with
  | none => 0
  | some v => (v.bytes[a - v.basePtr.toNat]?.getD 0).toBitVec

private def descriptor (j : Nat) : Addr :=
  match L.vs[j/4]? with
  | none => 0
  | some v => match j%4 with
    | 0 => v.basePtr.toBitVec
    | 1 => v.maskPow2Minus1.toBitVec
    | 2 => v.byteLen.toBitVec
    | _ => 0

def lane (words : Nat → Addr) (i : Nat) : Byte :=
  (words (i/8) >>> (8*(i%8))).setWidth 8

def byte (a : Nat) : Byte :=
  if covers L.file a then (L.img[a - L.origin]?.getD 0).toBitVec
  else if covers L.descriptors a then lane L.descriptor (a - L.table.toNat)
  else if covers L.stack a then lane L.incoming (a - L.sp.toNat)
  else L.region a

def read : ReadByte := fun a => L.byte a.toNat

theorem image (h : L.Placed) : ImageAt L.read L.origin L.img := by
  intro i b got
  have hi := (getElem?_eq_some_iff.mp got).choose
  obtain ⟨_,sep⟩ := h.2
  have fit : L.origin + L.img.size ≤ 2^64 := sep.image.1
  have hit : covers L.file (L.origin + i) = true := by simp [file,covers,hi]
  rw [read,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),byte,ite_eq_left hit,Nat.add_sub_cancel_left,got]
  rfl

theorem contents (h : L.Placed) (iso : LogicalRelation.Isolated L.vs) :
    Contents L.read L.vs := by
  intro i v atI j b atJ
  have lt := (getElem?_eq_some_iff.mp atJ).choose
  obtain ⟨_,bound,apart⟩ := iso i v atI
  let a := v.basePtr.toNat + j
  have hit : covers (viewSpan v) a = true := by simp [covers,viewSpan,a,lt]
  have found : L.vs.find? (fun u => covers (viewSpan u) a) = some v := by
    have ok := (Array.find?_isSome (xs := L.vs) (p := fun u => covers (viewSpan u) a)).mpr
      ⟨v,Array.mem_of_getElem? atI,hit⟩
    cases e : L.vs.find? (fun u => covers (viewSpan u) a) with
    | none => rw [e] at ok; contradiction
    | some u =>
      obtain ⟨k,atK⟩ := Array.getElem?_of_mem (Array.mem_of_find?_eq_some e)
      by_cases same : i = k
      · subst k; exact atK.symm.trans atI
      have dis := apart k u atK same
      have inU : covers (viewSpan u) a = true := Array.find?_some (p := fun u => covers (viewSpan u) a) e
      have inside := of_decide_eq_true inU
      simp only [viewSpan,a] at inside
      omega
  obtain ⟨_,sep⟩ := h.2
  change L.read (BitVec.ofNat 64 a) = _
  rw [read,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by unfold a; omega),byte,
    disjoint (sep.image.2 i v atI) hit,disjoint (sep.descriptors.2 i v atI) hit,
    disjoint (sep.window.2 i v atI) hit]
  simp only [Bool.false_eq_true,↓reduceIte,region,found,a,Nat.add_sub_cancel_left,atJ]
  rfl

def WordLoad (word : Addr → Addr) :=
  ∀ (base : Addr) (words : Nat → Addr) (j : Nat),
    base.toNat + 8*j + 8 ≤ 2^64 →
    (∀ i < 8, L.byte (base.toNat + 8*j + i) = lane words (8*j + i)) →
    word (base + BitVec.ofNat 64 (8*j)) = words j

theorem tableAt {word : Addr → Addr} (loadWord : L.WordLoad word) (h : L.Placed) : TableAt word L.table L.vs := by
  obtain ⟨_,sep⟩ := h.2
  have fit : L.table.toNat + 32 * L.vs.size ≤ 2^64 := sep.descriptors.1
  have load (j : Nat) (hj : j < 4*L.vs.size) :
      word (L.table + BitVec.ofNat 64 (8*j)) = L.descriptor j := by
    apply loadWord _ _ _ (by omega)
    intro i hi
    have hit : covers L.descriptors (L.table.toNat + 8*j + i) = true := by
      unfold covers; apply decide_eq_true; simp only [descriptors]; omega
    rw [byte,disjoint sep.imageTable hit,hit,Nat.add_assoc _ (8*j) i,Nat.add_sub_cancel_left]
    rfl
  intro i v atI
  have lt := (Array.getElem?_eq_some_iff.mp atI).choose
  have eq (j : Nat) :
      L.table + BitVec.ofNat 64 (32*i) + BitVec.ofNat 64 (8*j) =
        L.table + BitVec.ofNat 64 (8*(4*i+j)) := by
    rw [BitVec.add_assoc,← BitVec.ofNat_add,show 32*i + 8*j = 8*(4*i+j) by omega]
  dsimp only
  constructor
  · rw [show 32*i = 8*(4*i) by omega,load _ (by omega),descriptor,
      show 4*i / 4 = i by omega,atI,show (4*i)%4 = 0 by omega]
    rfl
  constructor
  · rw [show (8 : Addr) = BitVec.ofNat 64 (8*1) from rfl,eq,load _ (by omega),descriptor,
      show (4*i+1)/4 = i by omega,atI,show (4*i+1)%4 = 1 by omega]
    rfl
  · rw [show (16 : Addr) = BitVec.ofNat 64 (8*2) from rfl,eq,load _ (by omega),descriptor,
      show (4*i+2)/4 = i by omega,atI,show (4*i+2)%4 = 2 by omega]
    rfl

theorem stackWord {word : Addr → Addr} (loadWord : L.WordLoad word) (h : L.Placed) (j : Nat) (hj : j < L.count) :
    word (L.sp + BitVec.ofNat 64 (8*j)) = L.incoming j := by
  obtain ⟨_,sep⟩ := h.2
  have enough : L.reserve ≤ L.sp.toNat := h.1
  have fit := sep.window.1
  simp only [stack] at fit
  apply loadWord _ _ _ (by omega)
  intro i hi
  have hit : covers L.stack (L.sp.toNat + 8*j + i) = true := by
    unfold covers; apply decide_eq_true; simp only [stack]; omega
  rw [byte,disjoint sep.imageStack hit,disjoint sep.tableStack hit,hit,Nat.add_assoc _ (8*j) i,Nat.add_sub_cancel_left]
  rfl

end Buffer
end Sinter.Assurance.Native
