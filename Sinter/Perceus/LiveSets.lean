/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf
import Std.Data.TreeMap.Lemmas

/-! The sparse word table reserves a window on its first write. A later
extension of the dense prefix must never obscure an outlying entry.
These are the actual sets used for liveness and duplication planning. -/
set_option autoImplicit false
namespace Sinter.Perceus
namespace VarCells

structure Valid (t : VarCells UInt64) : Prop where
  size : t.cells.size ≤ 4096
  outside : ∀ x, t.cells.size = 0 ∨ (t.base ≤ x ∧ x < t.base + 4096) → t.far[x]? = none

private theorem extSize (n : Nat) (a : Array UInt64) :
    (extend 0 n a).size = a.size + n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [extend, ih, Array.size_push]; omega

private theorem extGet (n i : Nat) (a : Array UInt64) :
    (extend 0 n a)[i]?.getD 0 = a[i]?.getD 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [extend, ih, Array.getElem?_push]
    split
    · subst i; simp
    · rfl

private theorem lookup (t : VarCells UInt64) (i : Nat) :
    t.get i 0 = if t.base ≤ i ∧ i - t.base < t.cells.size then t.cells[i-t.base]?.getD 0
                else t.far[i]?.getD 0 := by
  simp only [get,Bool.and_eq_true,decide_eq_true_eq,ge_iff_le]
  split
  · rfl
  split
  · rename_i e
    rw [Std.TreeMap.getElem?_eq_none (Std.TreeMap.not_mem_of_isEmpty e)]
    rfl
  · rfl

theorem put_valid {t : VarCells UInt64} (ht : t.Valid) (x : Nat) (w : UInt64) :
    (t.put x w 0).Valid ∧ ∀ y, (t.put x w 0).get y 0 = if x = y then w else t.get y 0 := by
  let b := if t.cells.isEmpty then x - x % 16 else t.base
  have base : t.cells.size = 0 ∨ b = t.base := by simp [b,Array.isEmpty]; grind
  have start : t.cells.size = 0 → b = x - x % 16 := by simp [b,Array.isEmpty]; grind
  have width := ht.size
  unfold put
  simp only [show (if t.cells.isEmpty then x - x % 16 else t.base) = b from rfl]
  split
  · rename_i out
    change (decide (x < b) || decide (x-b ≥ 4096)) = true at out
    simp only [Bool.or_eq_true,decide_eq_true_eq] at out
    have pos : t.cells.size ≠ 0 := by intro h; have := start h; omega
    have eq := base.resolve_left pos
    refine ⟨⟨width,fun y hy => ?_⟩,fun y => ?_⟩
    · change (t.far.insert x w)[y]? = none
      change t.cells.size = 0 ∨ (t.base ≤ y ∧ y < t.base + 4096) at hy
      have ne : x ≠ y := by omega
      simp [Std.TreeMap.getElem?_insert,ne,ht.outside y hy]
    · simp only [lookup,Std.TreeMap.getElem?_insert]
      by_cases h : x = y <;> simp [h] <;> intros <;> omega
  · rename_i inside
    change ¬ (decide (x < b) || decide (x-b ≥ 4096)) = true at inside
    simp only [Bool.or_eq_true,decide_eq_true_eq] at inside
    split
    · rename_i lim
      change x-b < t.cells.size at lim
      have eq := base.resolve_left (by omega)
      refine ⟨⟨by simp [width],fun y hy => ht.outside y (by simpa using hy)⟩,fun y => ?_⟩
      simp only [lookup,Array.size_set!,Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds,Array.size_setIfInBounds]
      change (if t.base ≤ y ∧ y-t.base < t.cells.size then
          (if x-b = y-t.base then if x-b < t.cells.size then some w else none
           else t.cells[y-t.base]?).getD 0 else t.far[y]?.getD 0) = _
      (repeat' split) <;> first | rfl | omega
    · rename_i lim
      change ¬ x-b < t.cells.size at lim
      change Valid ⟨b,(extend 0 (x-b-t.cells.size) t.cells).push w,t.far⟩ ∧ _
      refine ⟨⟨by simp only [Array.size_push,extSize]; omega,fun y hy => ?_⟩,fun y => ?_⟩
      · apply ht.outside
        simp only [Array.size_push,extSize] at hy
        omega
      change (VarCells.mk b ((extend 0 (x-b-t.cells.size) t.cells).push w) t.far).get y 0 = _
      simp only [lookup,Array.size_push,Array.getElem?_push,extSize]
      split
      · split
        · have : x = y := by omega
          simp [this]
        · rw [extGet,ite_eq_right (show x ≠ y by omega)]
          split
          · rw [base.resolve_left (by omega)]
          · rw [Array.getElem?_eq_none (by omega), ht.outside y (by omega)]
      · rw [ite_eq_right (show x ≠ y by omega), ite_eq_right (by omega)]

end VarCells

namespace VarBits

structure Valid (s : VarBits) : Prop where
  low : s.low.size = 0 ∨ s.low.size = 16
  high : s.words.Valid

theorem empty_valid : Valid {} := ⟨.inl rfl,by constructor <;> simp⟩

private def mask (x : Nat) := (1 : UInt64) <<< (x % 64).toUInt64

private theorem maskBit (x i : Nat) :
    (mask x).toNat.testBit i = decide (x % 64 = i) := by
  have u : (x % 64).toUInt64.toNat = x % 64 := Nat.mod_eq_of_lt (by omega)
  rw [mask, UInt64.toNat_shiftLeft,u,Nat.mod_mod,Nat.shiftLeft_eq,
    show (1 : UInt64).toNat = 1 from rfl, Nat.one_mul,Nat.testBit_mod_two_pow,Nat.testBit_two_pow]
  by_cases h : x % 64 = i
  · simp [h,show i < 64 by omega]
  · simp [h]

private theorem masked (w : UInt64) (x : Nat) :
    (w &&& mask x != 0) = w.toNat.testBit (x % 64) := by
  apply Bool.eq_iff_iff.mpr
  rw [bne_iff_ne]
  constructor
  · intro h
    apply Decidable.byContradiction
    intro hb
    apply h
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    rw [UInt64.toNat_and,Nat.testBit_and,maskBit]
    by_cases e : x % 64 = i
    · subst i; simp; exact Bool.eq_false_iff.mpr hb
    · simp [e]
  · intro h e
    have he := congrArg (fun a : UInt64 => a.toNat.testBit (x%64)) e
    simp [UInt64.toNat_and,Nat.testBit_and,maskBit,h] at he

theorem contains_empty (x : Nat) : ({} : VarBits).contains x = false := by
  unfold contains
  split
  · simp
  · change ((0 : UInt64) &&& mask x != 0) = false
    rw [masked]; simp

private theorem word_bind (old : UInt64) (x y : Nat) (v : Bool) (eq : x / 64 = y / 64) :
    ((if v then old ||| mask x else old &&& (~~~mask x)) &&& mask y != 0) =
      if x = y then v else (old &&& mask y != 0) := by
  have neg : (~~~mask x).toNat.testBit (y%64) = !(mask x).toNat.testBit (y%64) := by
    change (~~~mask x).toBitVec.getLsbD (y%64) = !(mask x).toBitVec.getLsbD (y%64)
    rw [UInt64.toBitVec_not,BitVec.getLsbD_not,decide_eq_true (by omega),Bool.true_and]
  have iff : x % 64 = y % 64 ↔ x = y := by omega
  rw [masked,masked]
  cases v <;> simp only [Bool.false_eq_true,↓reduceIte,UInt64.toNat_or,UInt64.toNat_and,
    Nat.testBit_or,Nat.testBit_and,neg,maskBit,iff] <;> split <;> simp_all

theorem bind_valid {s : VarBits} (hs : s.Valid) (x : Nat) (v : Bool) :
    (s.bind x v).Valid ∧ ∀ y, (s.bind x v).contains y = if x = y then v else s.contains y := by
  have lo := hs.low
  unfold bind
  split
  · rename_i hx
    split
    · rename_i h
      refine ⟨hs,fun y => ?_⟩
      by_cases e : x = y
      · subst y; simp [contains,hx,eq_of_beq h]
      · simp [e]
    · let a := if s.low.isEmpty then Array.replicate 16 false else s.low
      have ha : a.size = 16 := by simp [a,Array.isEmpty]; split <;> simp_all
      have read (i : Nat) : a[i]?.getD false = s.low[i]?.getD false := by
        unfold a
        split
        · rename_i e
          simp only [Array.isEmpty,decide_eq_true_eq] at e
          rw [Array.getElem?_eq_none (by omega : s.low.size ≤ i)]
          simp [Array.getElem?_replicate]; split <;> rfl
        · rfl
      change Valid {s with low := a.set! x v} ∧ _
      refine ⟨⟨.inr (by simp [ha]),hs.high⟩,fun y => ?_⟩
      change ({s with low := a.set! x v} : VarBits).contains y = _
      simp only [contains,Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,ha]
      by_cases e : x = y
      · subst y; simp [hx]
      · simp [e,read]
  · rename_i hx
    let old := s.words.get (x/64) 0
    let w := if v then old ||| mask x else old &&& (~~~mask x)
    obtain ⟨ok,get⟩ := VarCells.put_valid hs.high (x/64) w
    have step (y : Nat) : ((if x/64 = y/64 then w else s.words.get (y/64) 0) &&& mask y != 0) =
        if x = y then v else (s.words.get (y/64) 0 &&& mask y != 0) := by
      split
      · rename_i eq
        rw [← eq]
        exact word_bind _ x y v eq
      · rw [ite_eq_right (show x ≠ y by omega)]
    change Valid (if w == old then s else {s with words := s.words.put (x/64) w 0}) ∧
      ∀ y, (if w == old then s else {s with words := s.words.put (x/64) w 0}).contains y = _
    split
    · rename_i e
      have eq : w = old := eq_of_beq e
      refine ⟨hs,fun y => ?_⟩
      by_cases hy : y < 16
      · rw [ite_eq_right (show x ≠ y from fun e => hx (e.symm ▸ hy))]
      have h := step y
      rw [eq,show (if x/64 = y/64 then old else s.words.get (y/64) 0) = s.words.get (y/64) 0 by
        split <;> simp_all [old]] at h
      simpa only [contains,hy,↓reduceIte,mask] using h
    · refine ⟨⟨lo,ok⟩,fun y => ?_⟩
      by_cases hy : y < 16
      · simp [contains,hy,show x ≠ y from fun e => hx (e.symm ▸ hy)]
      change ({s with words := s.words.put (x/64) w 0} : VarBits).contains y = _
      simp only [contains,hy,↓reduceIte,get]
      exact step y

end VarBits

private def gather (xs : List AnfVar) (s : VarBits) (acc : List AnfVar) :=
  xs.foldl (fun (seen,ys) x =>
    if seen.contains x then (seen,ys) else (seen.insert x,x::ys)) (s,acc)

private theorem gather_ok (xs acc : List AnfVar) (s : VarBits) (ok : s.Valid)
    (nd : acc.Nodup) (mem : ∀ y, s.contains y = true ↔ y ∈ acc) :
    (gather xs s acc).2.Nodup ∧ ∀ y, y ∈ (gather xs s acc).2 ↔ y ∈ xs ∨ y ∈ acc := by
  induction xs generalizing s acc with
  | nil => simp [gather,nd]
  | cons x xs ih =>
    by_cases hx : s.contains x = true
    · have step := ih acc s ok nd mem
      have eq : gather (x::xs) s acc = gather xs s acc := by simp [gather,hx]
      rw [eq]
      refine ⟨step.1,fun y => ?_⟩
      rw [step.2,List.mem_cons]
      have := (mem x).mp hx
      grind
    · obtain ⟨v,r⟩ := VarBits.bind_valid ok x true
      have step := ih (x::acc) (s.insert x) v (List.nodup_cons.mpr ⟨mt (mem x).mpr hx,nd⟩)
        (by intro y; rw [VarBits.insert,r,List.mem_cons]; split <;> grind)
      have eq : gather (x::xs) s acc = gather xs (s.insert x) (x::acc) := by simp [gather,hx]
      rw [eq]
      exact ⟨step.1,fun y => by rw [step.2,List.mem_cons,List.mem_cons]; grind⟩

theorem dedupVars_spec (xs : List AnfVar) :
    (dedupVars xs).Nodup ∧ ∀ y, y ∈ dedupVars xs ↔ y ∈ xs := by
  have r := gather_ok xs [] {} VarBits.empty_valid .nil (by simp [VarBits.contains_empty])
  rcases xs with _|⟨x,_|⟨y,zs⟩⟩
  · simp [dedupVars]
  · simp [dedupVars]
  change (gather (x::y::zs) {} []).2.reverse.Nodup ∧ _
  refine ⟨(List.reverse_perm _).symm.nodup r.1,fun u => ?_⟩
  change u ∈ (gather (x::y::zs) {} []).2.reverse ↔ _
  rw [List.mem_reverse,r.2]
  simp

theorem countVarOcc_eq (x : AnfVar) (xs : List AnfVar) : countVarOcc x xs = xs.count x := by
  suffices ∀ n, xs.foldl (fun c y => if y == x then c + 1 else c) n = n + xs.count x by
    simpa [countVarOcc] using this 0
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro n
    rw [List.foldl_cons,ih,List.count_cons]
    split <;> omega

end Sinter.Perceus

namespace Sinter.Perceus.VarBits

private def Hit (x i : Nat) (w : UInt64) :=
  16 ≤ x ∧ i = x/64 ∧ w.toNat.testBit (x%64) = true

private theorem high {a : VarBits} {x : Nat} (hx : 16 ≤ x) :
    a.contains x = (a.words.get (x/64) 0).toNat.testBit (x%64) := by
  rw [contains,ite_eq_right (Nat.not_lt.mpr hx)]
  exact masked _ _

private theorem combine_ok {a : VarBits} (ha : a.Valid) (i : Nat) (w : UInt64) :
    (a.combine i w).Valid ∧ ∀ x : Nat, a.contains x = true ∨ Hit x i w →
      (a.combine i w).contains x = true := by
  let old := a.words.get i 0
  let z := old ||| w
  have t : (a.combine i w).Valid ∧ (a.combine i w).low = a.low ∧
      ∀ j, (a.combine i w).words.get j 0 = if i = j then z else a.words.get j 0 := by
    simp only [combine]
    split
    · rename_i eq
      refine ⟨ha,rfl,fun j => ?_⟩
      split
      · subst j; exact eq_of_beq eq
      · rfl
    · obtain ⟨v,h⟩ := VarCells.put_valid ha.high i z
      exact ⟨⟨ha.low,v⟩,rfl,h⟩
  refine ⟨t.1,fun x h => ?_⟩
  by_cases hx : x < 16
  · simpa [contains,hx,t.2.1] using h.resolve_right (fun z => Nat.not_le_of_lt hx z.1)
  have ge := Nat.le_of_not_lt hx
  rw [high ge,t.2.2]
  rw [high ge] at h
  split
  · subst i; simp only [Hit,z,old,UInt64.toNat_or,Nat.testBit_or,Bool.or_eq_true] at *
    exact h.imp_right (fun u => u.2.2)
  · rename_i ne
    exact h.resolve_right (fun u => ne u.2.1)

private theorem dense_ok {a : VarBits} (ha : a.Valid) (b : VarCells UInt64) (n : Nat) :
    (mergeWords b n a).Valid ∧ ∀ x : Nat, a.contains x = true ∨
      (∃ j < n, Hit x (b.base+j) b.cells[j]!) → (mergeWords b n a).contains x = true := by
  induction n generalizing a with
  | zero => exact ⟨ha,fun x h => h.resolve_right (by simp)⟩
  | succ n ih =>
    obtain ⟨v,t⟩ := combine_ok ha (b.base+n) b.cells[n]!
    obtain ⟨u,k⟩ := ih v
    refine ⟨u,fun x h => k x ?_⟩
    rcases h with h | ⟨j,lt,h⟩
    · exact .inl (t x (.inl h))
    by_cases eq : j = n
    · subst j; exact .inl (t x (.inr h))
    · exact .inr ⟨j,by omega,h⟩

private def mergeFar (a : VarBits) (xs : List (Nat × UInt64)) :=
  xs.foldl (fun s (i,w) => s.combine i w) a

private theorem far_ok {a : VarBits} (ha : a.Valid) (xs : List (Nat × UInt64)) :
    (mergeFar a xs).Valid ∧ ∀ x : Nat, a.contains x = true ∨
      (∃ i w, (i,w) ∈ xs ∧ Hit x i w) → (mergeFar a xs).contains x = true := by
  induction xs generalizing a with
  | nil => exact ⟨ha,fun x h => h.resolve_right (by simp)⟩
  | cons iw xs ih =>
    obtain ⟨i,w⟩ := iw
    obtain ⟨v,t⟩ := combine_ok ha i w
    obtain ⟨u,k⟩ := ih v
    refine ⟨u,fun x h => k x ?_⟩
    rcases h with h | ⟨j,b,mem,h⟩
    · exact .inl (t x (.inl h))
    rcases List.mem_cons.mp mem with eq | m
    · cases eq; exact .inl (t x (.inr h))
    · exact .inr ⟨j,b,m,h⟩

private theorem low_ok (b : Array Bool) (n : Nat) {a : Array Bool} (len : a.size = 16) :
    (mergeLow b n a).size = 16 ∧ ∀ x : Nat, x < 16 →
      a[x]?.getD false = true ∨ (x < n ∧ b[x]?.getD false = true) →
      (mergeLow b n a)[x]?.getD false = true := by
  induction n generalizing a with
  | zero => exact ⟨len,fun x _ h => h.resolve_right (by simp)⟩
  | succ n ih =>
    rw [mergeLow]
    split
    · obtain ⟨v,t⟩ := ih (a := a.set! n true) (by simp [len])
      refine ⟨v,fun x hx h => t x hx ?_⟩
      rw [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds]
      split
      · subst x; simp [hx,len] at *
      · rcases h with h | ⟨k,u⟩
        · exact .inl h
        · exact .inr ⟨by omega,u⟩
    · exact ⟨(ih len).1,fun x hx h => (ih len).2 x hx (by grind)⟩

private def lowJoin (a b : VarBits) :=
  if b.low.isEmpty then a else if a.low.isEmpty then {a with low := b.low}
  else {a with low := mergeLow b.low b.low.size a.low}

private theorem lowJoin_ok {a b : VarBits} (ha : a.Valid) (hb : b.Valid) :
    (lowJoin a b).Valid ∧ ∀ x : Nat, a.contains x = true ∨ (x < 16 ∧ b.contains x = true) →
      (lowJoin a b).contains x = true := by
  rcases hb.low with h | h
  · have e : b.low = #[] := Array.eq_empty_of_size_eq_zero h
    simp only [lowJoin,e,Array.isEmpty_empty,↓reduceIte]
    exact ⟨ha,fun x f => f.resolve_right (fun ⟨hx,u⟩ => by simp [contains,hx,e] at u)⟩
  have nb : b.low.isEmpty = false := by simp [Array.isEmpty,h]
  rcases ha.low with l | l
  · have e : a.low = #[] := Array.eq_empty_of_size_eq_zero l
    simp only [lowJoin,nb,e,Array.isEmpty_empty,Bool.false_eq_true,↓reduceIte]
    refine ⟨⟨hb.low,ha.high⟩,fun x f => ?_⟩
    by_cases hx : x < 16 <;> simp_all [contains]
  have na : a.low.isEmpty = false := by simp [Array.isEmpty,l]
  simp only [lowJoin,na,nb,Bool.false_eq_true,↓reduceIte]
  obtain ⟨v,t⟩ := low_ok b.low b.low.size l
  refine ⟨⟨.inr v,ha.high⟩,fun x f => ?_⟩
  by_cases hx : x < 16
  · rw [contains,ite_eq_left hx]
    apply t x hx
    simpa [contains,hx,h] using f
  · simpa [contains,hx] using f

theorem union_valid {a b : VarBits} (ha : a.Valid) (hb : b.Valid) :
    (a.union b).Valid ∧ ∀ x : Nat, a.contains x = true ∨ b.contains x = true →
      (a.union b).contains x = true := by
  unfold union
  split
  · rename_i empty
    simp only [isEmpty,Bool.and_eq_true] at empty
    refine ⟨hb,fun x f => f.resolve_left ?_⟩
    simp [contains,VarCells.get,empty.1.1,empty.1.2,empty.2,
      Array.eq_empty_of_size_eq_zero (of_decide_eq_true empty.1.1),
      Array.eq_empty_of_size_eq_zero (of_decide_eq_true empty.1.2)]
  obtain ⟨l,lo⟩ := lowJoin_ok ha hb
  obtain ⟨m,mid⟩ := dense_ok l b.words b.words.cells.size
  obtain ⟨u,hi⟩ := far_ok m b.words.far.toList
  have run : ∀ x : Nat, a.contains x = true ∨ b.contains x = true →
      (mergeFar (mergeWords b.words b.words.cells.size (lowJoin a b)) b.words.far.toList).contains x = true := by
    intro x f
    apply hi x
    rcases f with h | h
    · exact .inl (mid x (.inl (lo x (.inl h))))
    by_cases low : x < 16
    · exact .inl (mid x (.inl (lo x (.inr ⟨low,h⟩))))
    have hx := Nat.le_of_not_lt low
    rw [high hx,VarCells.lookup] at h
    split at h
    · rename_i d
      refine .inl (mid x (.inr ⟨_,d.2,hx,by omega,?_⟩))
      simpa only [getElem!_pos b.words.cells (x/64 - b.words.base) d.2,Array.getElem?_eq_getElem d.2,Option.getD_some] using h
    · cases e : b.words.far[x/64]? with
      | none => simp [e] at h
      | some w =>
        exact .inr ⟨_,w,Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr e,hx,rfl,by simpa [e] using h⟩
  dsimp only
  split
  · rename_i e
    have nil : b.words.far.toList = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      rintro ⟨i,w⟩ mem
      have none := Std.TreeMap.getElem?_eq_none (Std.TreeMap.not_mem_of_isEmpty (a := i) e)
      rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some,none] at mem
      contradiction
    rw [nil] at run
    exact ⟨m,run⟩
  · exact ⟨u,run⟩

end Sinter.Perceus.VarBits
