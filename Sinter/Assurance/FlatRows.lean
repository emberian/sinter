/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Assurance.PhysicalFlat

/-! The RC evaluator keeps a constructor per row. The slab stores just
its raw fields. Match them through the *same* list of rows, so a projection
has the same value whether the evaluator retains or allocates that row. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
namespace Sinter.Assurance.HeapSim.Flat
open Ir Ir.Slab Perceus Perceus.RcSound Cert Cert.LogicalRelation
open Allocator (rd)
variable {w : World} {p cap : UInt64} {k : Nat} {rows : List AbiWords}
  {h : RcHeap} {R : Counts} {T : Holes} {v : ArenaView}

def contents (k : Nat) (cap : UInt64) (rows : List AbiWords) :=
  rawArrayHeader k :: rows.length.toUInt64 :: cap :: rows.flatten

/-- Lay out any rectangular initialized prefix. The free interval covers
all capacity, including the part that the stores leave unchanged. -/
theorem install (ok : HeapOK w) (slot : Slot w p (span k cap)) (frame : Intact w v)
    (width : 1 ≤ k ∧ k ≤ 8) (shape : ∀ row ∈ rows, row.length = k)
    (size : rows.length ≤ cap.toNat) :
    let t := publish w (writeWords v p.toNat (contents k cap rows)) p (block k)
    HeapOK t ∧ Preserved w.views t.views ∧ t.At p (block k) ∧ t.rc p (block k) = 1 ∧
    RawBuffer t p (block k) k rows := by
  let z := writeWords v p.toNat (contents k cap rows)
  let t := publish w z p (block k)
  have fit := slot.fit
  have limit := w.heap.byteLen.toNat_lt
  have bytes : 8*(contents k cap rows).length ≤ span k cap := by
    have le := Nat.mul_le_mul_right k size
    simp only [contents,List.length_cons,row_length shape,span,← Nat.mul_assoc]
    omega
  have intact : Intact w z := slot.write frame _ bytes
  have st : Stored z p (contents k cap rows) := slot.stored ok frame.1 _ bytes
  have edges : Edges w (block k) :=
    ⟨rfl,by change 0 < 256; decide,by change 0 < 256; decide,
      fun _ mem => False.elim (by change _ ∈ ([] : AbiWords) at mem; simp at mem),fun _ _ => Nat.zero_le _⟩
  have img : Stored z p ((block k).words 1) := by
    intro i y eq
    cases i with
    | zero =>
      cases eq
      exact st 0 _ (congrArg some (header k).symm)
    | succ i => change ([] : AbiWords)[i]? = some y at eq; simp at eq
  have room : 8 ≤ span k cap := by unfold span; omega
  obtain ⟨valid,pres⟩ := slot.heap (b := block k) ok room edges intact img
  refine ⟨valid,pres,at_publish.mpr (.inl ⟨rfl,rfl⟩),slot.one ok room edges,
    rfl,rfl,width.1,width.2,shape,?_,?_⟩
  · have n : baReadU64LE z.bytes (p.toNat+8) = rows.length.toUInt64 := (st 1 _ rfl).1
    have c : baReadU64LE z.bytes (p.toNat+16) = cap := (st 2 _ rfl).1
    have lt := cap.toNat_lt
    unfold Buffer
    rw [show t.heap = z from rfl,n,c,intact.1.len,
      show rows.length.toUInt64.toNat = rows.length from Nat.mod_eq_of_lt (by omega : rows.length < 2^64)]
    refine ⟨rfl,rfl,size,by unfold span at fit; omega,?_⟩
    intro q d hit less
    rw [UInt64.lt_iff_toNat_lt] at less
    rcases at_publish.mp hit with ⟨rfl,_⟩ | old
    · omega
    · have := slot.apart _ _ old _ (.inl rfl)
      unfold span at this; omega
  · intro i x hx
    have read := st (i+3) x hx
    have add : (p+24).toNat = p.toNat+24 := by
      unfold span at fit
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by change p.toNat+24 < 2^64; omega)
    rw [show p.toNat+8*(i+3) = (p+24).toNat+8*i by omega] at read
    exact read

private theorem field {i j : Nat} {row : AbiWords} {x : UInt64}
    (shape : ∀ ys ∈ rows, ys.length = k)
    (hi : rows[i]? = some row) (hj : row[j]? = some x) :
    rows.flatten[i*k+j]? = some x := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons ys rs ih =>
    have len := shape ys (List.mem_cons_self ..)
    rw [List.flatten_cons]
    cases i with
    | zero =>
      cases hi
      rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).1]
      exact hj
    | succ i =>
      rw [Nat.succ_mul,List.getElem?_append_right (by omega),
        show i*k+k+j-ys.length = i*k+j by omega]
      exact ih (fun z hz => shape z (List.mem_cons_of_mem _ hz)) hi

/-- The scaled row offset selected by LowerM.flatSlot. -/
def byteOffset (i : UInt64) : Nat → UInt64
  | 1 => i <<< 3
  | 2 => i <<< 4
  | 4 => i <<< 5
  | 8 => i <<< 6
  | k => i * (8*k).toUInt64

private theorem scale (i : UInt64) (width : 1 ≤ k ∧ k ≤ 8)
    (small : i.toNat*k*8 < 2^64) :
    (byteOffset i k).toNat = i.toNat*k*8 := by
  have hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 := by omega
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [byteOffset,UInt64.toNat_shiftLeft,Nat.shiftLeft_eq,UInt64.toNat_mul] <;> omega

theorem load {i : UInt64} {j : Nat} {row : AbiWords} {x : UInt64} (ok : HeapOK w)
    (raw : RawBuffer w p (block k) k rows) (hi : rows[i.toNat]? = some row)
    (hj : row[j]? = some x) :
    rd w.heap (p + byteOffset i k) (ArrayLayout.dataOff + (8*j).toUInt32) = x := by
  obtain ⟨_,_,lo,high,shape,buf,stored⟩ := raw
  have loc := field shape hi hj
  have len := (List.getElem?_eq_some_iff.mp loc).1
  rw [row_length shape] at len
  have within := Nat.mul_le_mul_right k buf.2.2.1
  have bound := buf.2.2.2.1
  rw [← Nat.mul_assoc] at bound
  have limit := w.heap.byteLen.toNat_lt
  have col := (List.getElem?_eq_some_iff.mp hj).1
  rw [shape row (List.mem_of_getElem? hi)] at col
  have add : (p+24).toNat = p.toNat+24 := by
    rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by change p.toNat+24 < 2^64; omega)
  have off : (p + byteOffset i k).toNat = p.toNat + i.toNat*k*8 := by
    rw [UInt64.toNat_add,scale i ⟨lo,high⟩ (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have disp : (ArrayLayout.dataOff + (8*j).toUInt32).toNat = 24 + 8*j := by
    rw [UInt32.toNat_add]
    change (24 + (8*j) % 2^32) % 2^32 = _
    omega
  have slab : HeapInjection.Slab w.heap w.heap.byteLen.toNat :=
    ⟨(ok.spatial 0 _ ok.arena).1,ok.mask,Nat.le_refl _⟩
  rw [rd,ArenaView.readMasked,slab.address (by omega),off,disp,
    show p.toNat+i.toNat*k*8+(24+8*j) = (p+24).toNat + 8*(i.toNat*k+j) by omega]
  exact (stored _ _ loc).1

def values (rows : List AbiWords) :=
  rows.map fun row => PureVal.ctor 0 (row.map PureVal.scalar)

/-- Keep the virtual row addresses in the RC heap. Only the array
shell has a corresponding header in the physical world. -/
structure Rows (h : RcHeap) (a : Nat) (w : World) (p : UInt64) (k : Nat)
    (rows : List AbiWords) : Prop where
  valid : HeapOK w
  atP : w.At p (block k)
  raw : RawBuffer w p (block k) k rows
  logical : Perceus.ValRel h (.ptr a) (.array (values rows))
  count : ∃ vs, h.getCell a = .live (w.rc p (block k)) (.array vs)

private theorem fresh_count {rs a g} (result : h.retainFlat (.array rs) = .ok (.ptr a,g)) :
    ∃ vs, g.getCell a = .live 1 (.array vs) := by
  rw [RcHeap.retainFlat] at result
  cases retained : h.retainRows rs with
  | error e => rw [retained] at result; contradiction
  | ok pair =>
    obtain ⟨vs,j⟩ := pair
    rw [retained] at result
    cases result
    exact ⟨vs,getCell_allocFresh_self ..⟩

private theorem array_plan {op actual x} (write : ∀ j d, op ≠ .read j d)
    (planned : h.flatPlan k op actual = some (.field x)) : False := by
  unfold RcHeap.flatPlan at planned
  split at planned
  all_goals first
    | contradiction
    | exact write _ _ rfl
    | repeat' first | split at planned | cases planned

/-- Includes literal, replicate and all three update plans. A shared
plan can refer to pre-existing RC rows. All physical fields are still
written inline, and the RC counts include the virtual constructors. -/
theorem materialize {op : FlatOp} {args actual}
    (ok : HeapOK w) (slot : Slot w p (span k cap)) (frame : Intact w v)
    (width : 1 ≤ k ∧ k ≤ 8) (shape : ∀ row ∈ rows, row.length = k)
    (size : rows.length ≤ cap.toNat)
    (bal : Balanced h R T) (rel : ValRelList h actual args)
    (write : ∀ j d, op ≠ .read j d)
    (eval : FlatOp.eval k op args = some (.array (values rows))) :
    let t := publish w (writeWords v p.toNat (contents k cap rows)) p (block k)
    ∃ plan a g, h.flatPlan k op actual = some plan ∧ h.retainFlat plan = .ok (.ptr a,g) ∧
      Balanced g (fun i => ref (.ptr a) i + R i) T ∧ Keeps h g ∧
      Preserved w.views t.views ∧ t.rc p (block k) = 1 ∧ Rows g a t p k rows := by
  obtain ⟨plan,planned,matched⟩ := RcSound.flatPlan rel eval
  obtain ⟨value,g,result,logical,post,keep⟩ := retainFlat bal matched
  obtain ⟨valid,pres,atP,one,raw⟩ := install ok slot frame width shape size
  cases value with
  | scalar x => cases logical
  | ptr a =>
    refine ⟨plan,a,g,planned,result,post,keep,pres,one,valid,atP,raw,logical,?_⟩
    rw [one]
    cases plan with
    | field x => exact False.elim (array_plan write planned)
    | array _ => exact fresh_count result

/-- The read leaves the RC heap unchanged. Its selected scalar is
exactly the untagged word at the masked address computed by the SSA
lowering, even for a value whose bits look like a pointer. -/
theorem Rows.read {a j : Nat} {i : UInt64} {row : AbiWords} {x : UInt64}
    (im : Rows h a w p k rows) (hi : rows[i.toNat]? = some row)
    (hj : row[j]? = some x) (d : Option UInt64) :
    let y := rd w.heap (p + byteOffset i k) (ArrayLayout.dataOff + (8*j).toUInt32)
    y = x ∧ FlatOp.eval k (.read j d) [.array (values rows),.scalar i] = some (.scalar y) ∧
    h.flatPlan k (.read j d) [.ptr a,.scalar i] = some (.field (.scalar y)) ∧
    h.retainFlat (.field (.scalar y)) = .ok (.scalar y,h) := by
  have eval : FlatOp.eval k (.read j d) [.array (values rows),.scalar i] = some (.scalar x) := by
    simp [FlatOp.eval,values,List.getElem?_map,hi,hj]
  obtain ⟨plan,step,good⟩ := RcSound.flatPlan
    (.cons im.logical (.cons (.scalar i) .nil)) eval
  dsimp only
  rw [load im.valid im.raw hi hj]
  cases good with
  | field hv => cases hv; exact ⟨rfl,eval,step,rfl⟩

private theorem literal_rows (shape : ∀ row ∈ rows, row.length = k) :
    flatRows k rows.length (rows.flatten.map PureVal.scalar) = values rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have size : (r.map PureVal.scalar).length = k := by
      rw [List.length_map,shape _ (List.mem_cons_self ..)]
    have take {α : Type} (x y : List α) (eq : x.length = k) :
        (x ++ y).take k = x ∧ (x ++ y).drop k = y := by rw [← eq]; simp
    rw [List.flatten_cons,List.map_append,List.length_cons,flatRows,
      (take _ _ size).1,(take _ _ size).2,ih (fun y hy => shape y (List.mem_cons_of_mem _ hy))]
    rfl

theorem literal (width : 1 ≤ k ∧ k ≤ 8) (shape : ∀ row ∈ rows, row.length = k) :
    FlatOp.eval k .literal (rows.flatten.map PureVal.scalar) = some (.array (values rows)) := by
  rw [FlatOp.eval,List.length_map,row_length shape,Nat.mul_mod_left,
    Nat.mul_div_cancel _ width.1,literal_rows shape]
  rfl

theorem Rows.length {a : Nat} (im : Rows h a w p k rows) :
    (rd w.heap p ArrayLayout.sizeOff).toNat = rows.length := by
  have buf := im.raw.2.2.2.2.2.1
  have bound := buf.2.2.2.1
  have slab : HeapInjection.Slab w.heap w.heap.byteLen.toNat :=
    ⟨(im.valid.spatial 0 _ im.valid.arena).1,im.valid.mask,Nat.le_refl _⟩
  rw [rd,ArenaView.readMasked,slab.address (by change p.toNat+8+8 ≤ _; omega)]
  exact buf.2.1

theorem Rows.fallback {a : Nat} (im : Rows h a w p k rows)
    (i : UInt64) (j : Fin k) (d : UInt64)
    (miss : rd w.heap p ArrayLayout.sizeOff ≤ i) :
    FlatOp.eval k (.read j.val (some d)) [.array (values rows),.scalar i] = some (.scalar d) ∧
    h.flatPlan k (.read j.val (some d)) [.ptr a,.scalar i] = some (.field (.scalar d)) ∧
    h.retainFlat (.field (.scalar d)) = .ok (.scalar d,h) := by
  rw [UInt64.le_iff_toNat_le,im.length] at miss
  have ev : FlatOp.eval k (.read j.val (some d)) [.array (values rows),.scalar i] =
      some (.scalar d) := by
    simp [FlatOp.eval,values,List.getElem?_map,List.getElem?_eq_none miss]
  obtain ⟨plan,step,good⟩ := RcSound.flatPlan
    (.cons im.logical (.cons (.scalar i) .nil)) ev
  cases good with
  | field hv => cases hv; exact ⟨ev,step,rfl⟩

/-- Start with the literal's operands alone. Every valid projection of
the resulting slab agrees with the RC read plan, including its guard. -/
theorem literal_read (ok : HeapOK w) (slot : Slot w p (span k cap)) (frame : Intact w v)
    (width : 1 ≤ k ∧ k ≤ 8) (shape : ∀ row ∈ rows, row.length = k)
    (size : rows.length ≤ cap.toNat) (bal : Balanced h R T) :
    let t := publish w (writeWords v p.toNat (contents k cap rows)) p (block k)
    ∃ plan a g, h.flatPlan k .literal (rows.flatten.map RcVal.scalar) = some plan ∧
      h.retainFlat plan = .ok (.ptr a,g) ∧ Balanced g (fun i => ref (.ptr a) i + R i) T ∧
      Preserved w.views t.views ∧ Rows g a t p k rows ∧
      ∀ (i : UInt64) (j : Fin k), i < rd t.heap p ArrayLayout.sizeOff →
        let y := rd t.heap (p + byteOffset i k) (ArrayLayout.dataOff + (8*j.val).toUInt32)
        g.flatPlan k (.read j.val none) [.ptr a,.scalar i] = some (.field (.scalar y)) ∧
        g.retainFlat (.field (.scalar y)) = .ok (.scalar y,g) := by
  have rel (xs : AbiWords) : ValRelList h (xs.map RcVal.scalar) (xs.map PureVal.scalar) := by
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons (.scalar x) ih
  obtain ⟨plan,a,g,planned,retained,bg,_,pres,_,im⟩ :=
    materialize ok slot frame width shape size bal (rel _) (by simp) (literal width shape)
  refine ⟨plan,a,g,planned,retained,bg,pres,im,?_⟩
  intro i j bound
  rw [UInt64.lt_iff_toNat_lt,im.length] at bound
  have col : j.val < rows[i.toNat].length := by
    rw [shape _ (List.getElem_mem bound)]
    exact j.isLt
  exact (im.read (getElem?_pos rows i.toNat bound) (getElem?_pos rows[i.toNat] j.val col) none).2.2

end Sinter.Assurance.HeapSim.Flat
