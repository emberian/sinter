/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.CheckNative

/-! Allocation correctness for arbitrary color preferences. This includes
both pressure heuristics, saved-register permutations, and zero-sized banks.
The checker is used only in the statement of the result. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Sinter.Backend.TreeScan.Homes
open Sinter.Ir Sinter.Ir.Liveness Sinter.Cert

private theorem insert_rows (rs xs : List VReg) (a : Index) (r : VReg) (h : r.toNat < a.size) :
    let b := xs.foldl (fun t x => t.modify x.toNat (rs :: ·)) a
    b.size = a.size ∧
    ∀ row, row ∈ a[r.toNat]?.getD [] ∨ (row = rs ∧ r ∈ xs) →
      row ∈ b[r.toNat]?.getD [] := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    let t := a.modify x.toNat (rs :: ·)
    have sz : t.size = a.size := by simp [t]
    have rec' := ih t (sz.symm ▸ h)
    refine ⟨rec'.1.trans sz, ?_⟩
    intro row hr
    apply rec'.2
    simp only [List.mem_cons] at hr
    by_cases eq : r = x
    · subst x
      simp only [t, Array.getElem?_modify, ↓reduceIte, Array.getElem?_eq_getElem h,
        Option.map_some, Option.getD_some, List.mem_cons] at hr ⊢
      exact .inl (hr.elim Or.inr (fun h => Or.inl h.1))
    · have ne : x.toNat ≠ r.toNat := fun e => eq (UInt16.toNat_inj.mp e.symm)
      simp only [t, Array.getElem?_modify, ite_eq_right ne, eq, false_or] at hr ⊢
      exact hr

private theorem index_mem (n : Nat) {ps : Phases} {row : List VReg} {r : VReg}
    (hp : row ∈ ps) (hm : r ∈ row) (lt : r.toNat < n) :
    row ∈ (index n ps)[r.toNat]?.getD [] := by
  suffices aux : ∀ (xs : Phases) (a : Index), r.toNat < a.size →
      row ∈ a[r.toNat]?.getD [] ∨ row ∈ xs →
      row ∈ (xs.foldl link a)[r.toNat]?.getD [] from
    aux ps _ (by simpa using lt) (Or.inr hp)
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro a ha hx
    obtain ⟨size,mem⟩ := insert_rows x x a r ha
    apply ih (link a x) (by unfold link; rw [size]; exact ha)
    rcases hx with prev | here
    · exact .inl (mem _ (.inl prev))
    rcases List.mem_cons.mp here with rfl | later
    · exact .inl (mem _ (.inr ⟨rfl,hm⟩))
    · exact .inr later

private theorem fresh_bit (prefs : Array RegLoc) {row : List VReg} {r : VReg}
    (mem : r ∈ row) {seen : UInt64} (ok : distinctBits prefs row seen = true) :
    seen ||| colorBit (prefs[r.toNat]?.getD .erased) ≠ seen := by
  induction row generalizing seen with
  | nil => contradiction
  | cons x xs ih =>
    rw [distinctBits, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp mem with rfl | tail
    · exact bne_iff_ne.mp ok.1
    · intro e
      apply ih tail ok.2
      rw [UInt64.or_assoc,UInt64.or_comm (colorBit _),← UInt64.or_assoc,e]

private theorem peers_mem {p : Pool} {r s : VReg} (same : pref p r = pref p s)
    (k : Nat) {row : List VReg} (hr : r ∈ row) (hs : s ∈ row) :
    ∃ xs ∈ splitPeers p.prefs k row, r ∈ xs ∧ s ∈ xs := by
  induction k generalizing row with
  | zero => exact ⟨row,by simp [splitPeers],hr,hs⟩
  | succ k ih =>
    rw [splitPeers]
    split
    · exact ⟨row,by simp,hr,hs⟩
    · let test := fun a => laneBit k (pref p a)
      have eq : test r = test s := congrArg (laneBit k) same
      change ∃ xs ∈ splitPeers p.prefs k (row.partition test).1 ++
        splitPeers p.prefs k (row.partition test).2, r ∈ xs ∧ s ∈ xs
      rw [List.partition_eq_filter_filter]
      cases h : test s with
      | true =>
        obtain ⟨xs,mem,a,b⟩ := ih (List.mem_filter.mpr ⟨hr,eq.trans h⟩) (List.mem_filter.mpr ⟨hs,h⟩)
        exact ⟨xs,List.mem_append_left _ mem,a,b⟩
      | false =>
        obtain ⟨xs,mem,a,b⟩ := ih (row := row.filter fun x => !test x)
          (by simp [hr,eq,h]) (by simp [hs,h])
        exact ⟨xs,List.mem_append_right _ mem,a,b⟩

private theorem conflict_mem {p : Pool} {ps : Phases} {row : List VReg} {r s : VReg}
    (hp : row ∈ ps) (hr : r ∈ row) (hs : s ∈ row) (ne : r ≠ s)
    (same : pref p r = pref p s) : ∃ xs ∈ conflicts p.prefs ps, r ∈ xs ∧ s ∈ xs := by
  suffices aux : ∀ seen, distinctBits p.prefs row seen ≠ true by
    obtain ⟨xs,mem,a,b⟩ := peers_mem same 5 hr hs
    refine ⟨xs,List.mem_flatMap.mpr ⟨row,hp,?_⟩,a,b⟩
    simp only [ite_eq_right (aux 0),mem]
  clear hp
  induction row with
  | nil => contradiction
  | cons x xs ih =>
    intro seen ok
    rw [distinctBits,Bool.and_eq_true] at ok
    unfold pref at same
    rcases List.mem_cons.mp hr with rfl | a
    · have b := (List.mem_cons.mp hs).resolve_left (Ne.symm ne)
      apply fresh_bit _ b ok.2
      rw [same,UInt64.or_assoc]
      simp
    rcases List.mem_cons.mp hs with rfl | b
    · apply fresh_bit _ a ok.2
      rw [same,UInt64.or_assoc]
      simp
    exact ih a b _ ok.2

private theorem reserve (n k : UInt16) : base n k + n.toNat < 65536 := by
  have h : n.toNat < 65536 := n.toNat_lt
  unfold base
  split <;> omega

private theorem fresh {p : Pool} {r : VReg} (k : UInt16) (lt : r.toNat < p.n.toNat) :
    (base p.n k + r.toNat).toUInt16.toNat = base p.n k + r.toNat ∧
    base p.n k + r.toNat + 1 < 65536 := by
  have := reserve p.n k
  change (base p.n k + r.toNat) % 65536 = _ ∧ _
  rw [Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl, by omega⟩

private theorem choices (p : Pool) (r : VReg) (ty : ValTy) :
    let l := home p r ty
    l = .erased ∨ (l = pref p r ∧ inPool p l = true ∧ priority p r = true) ∨
      l = .spill (base p.n p.stack + r.toNat).toUInt16 ∨
      l = .spill128 (base p.n p.wide + r.toNat).toUInt16 := by
  unfold home
  dsimp only
  split
  · exact .inl rfl
  split
  next h =>
    simp only [Bool.and_eq_true] at h
    exact .inr (.inl ⟨rfl,h.1.1,h.2⟩)
  split
  · exact .inr (.inr (.inr rfl))
  · exact .inr (.inr (.inl rfl))

private theorem disjoint {p : Pool} {r s : VReg} {a b : ValTy} {row : List VReg}
    (hr : r.toNat < p.n.toNat) (hs : s.toNat < p.n.toNat)
    (ir : pref p r = pref p s → row ∈ p.groups[r.toNat]?.getD [])
    (is' : pref p r = pref p s → row ∈ p.groups[s.toNat]?.getD [])
    (mr : r ∈ row) (ms : s ∈ row) (ne : r ≠ s)
    (live : home p r a ≠ .erased) : home p r a ≠ home p s b := by
  intro eq
  have live' := eq ▸ live
  have f := fresh p.stack hr
  have g := fresh p.wide hr
  have u := fresh p.stack hs
  have v := fresh p.wide hs
  rcases choices p r a with e | ⟨e,h,t⟩ | e | e <;>
    rcases choices p s b with d | ⟨d,k,w⟩ | d | d <;>
    try contradiction
  · have same := e.symm.trans (eq.trans d)
    have x := List.all_eq_true.mp (List.all_eq_true.mp t row (ir same)) s ms
    have y := List.all_eq_true.mp (List.all_eq_true.mp w row (is' same)) r mr
    simp [same] at x y
    exact ne (UInt16.le_antisymm x y)
  all_goals
    first
    | rw [eq,d] at h; simp only [inPool,decide_eq_true_eq] at h; omega
    | rw [← eq,e] at k; simp only [inPool,decide_eq_true_eq] at k; omega
    | rw [e,d] at eq; injection eq with ee; exact ne (UInt16.toNat_inj.mp (by have := congrArg UInt16.toNat ee; omega))
    | rw [e,d] at eq; contradiction

private theorem at_reg (fn : SinterFunc) (obs : List Obs) (p : Pool) (r : VReg)
    (lt : r.toNat < fn.numRegs.toNat) :
    (plan fn obs p).locs[r.toNat]?.getD .erased = loc fn p r := by
  simp [plan, lt]

private theorem phase_ok (fn : SinterFunc) (obs : List Obs) (p : Pool)
    (n : p.n = fn.numRegs) (ps : Phases) (idx : p.groups = index fn.numRegs.toNat (conflicts p.prefs ps))
    (row : List VReg) (hp : row ∈ ps) (nd : row.Nodup) :
    noDupLocs (row.map (fun r => (plan fn obs p).locs[r.toNat]?.getD .erased)) = true := by
  let f := fun r : VReg => (plan fn obs p).locs[r.toNat]?.getD .erased
  have bound (r : VReg) (h : f r ≠ .erased) : r.toNat < fn.numRegs.toNat := by
    apply Nat.lt_of_not_ge
    intro ge
    have sz : (plan fn obs p).locs.size = fn.numRegs.toNat := by simp [plan]
    exact h (by simp [f,Array.getElem?_eq_none (show (plan fn obs p).locs.size ≤ r.toNat by omega)])
  have diff (r s : VReg) (a : r ∈ row) (b : s ∈ row) (hne : r ≠ s)
      (live : f r ≠ .erased) : f r ≠ f s := by
    intro eq
    have hr := bound _ live
    have hs := bound s (eq ▸ live)
    unfold f at eq live
    rw [at_reg _ _ _ _ hr,at_reg _ _ _ _ hs] at eq
    rw [at_reg _ _ _ _ hr] at live
    by_cases same : pref p r = pref p s
    · obtain ⟨xs,mem,mr,ms⟩ := conflict_mem hp a b hne same
      exact disjoint (p := p) (n.symm ▸ hr) (n.symm ▸ hs)
        (fun _ => idx.symm ▸ index_mem _ mem mr hr)
        (fun _ => idx.symm ▸ index_mem _ mem ms hs) mr ms hne live eq
    · exact disjoint (p := p) (n.symm ▸ hr) (n.symm ▸ hs)
        (fun h => (same h).elim) (fun h => (same h).elim) a b hne live eq
  change noDupLocs (row.map f) = true
  clear hp
  induction row with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp nd
    have tail := ih unique (fun r s a b => diff _ _ (by simp [a]) (by simp [b]))
    have head (h : f x ≠ .erased) : f x ∉ xs.map f := by
      intro mem
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
      exact diff x y (by simp) (by simp [hy]) (by rintro rfl; contradiction) h eq.symm
    rw [List.map_cons]
    cases hx : f x with
    | erased => exact tail
    | _ =>
      have := head (by simp [hx])
      rw [hx] at this
      simp [noDupLocs, this,tail]


private theorem join_nd {xs : List VReg} (h : xs.Nodup) (ys : List VReg) :
    (joinRegs xs ys).Nodup := by
  induction ys generalizing xs with
  | nil => exact h
  | cons y ys ih =>
    apply ih
    dsimp only
    split
    · exact h
    next hy => exact List.nodup_cons.mpr ⟨by simpa using hy,h⟩

private theorem out_nd (ins : List RegSet) (b : Liveness.Flow) : (liveOut ins b).Nodup := by
  suffices aux : ∀ (xs : List Nat) (acc : RegSet), acc.Nodup →
      (xs.foldl (fun a i => joinRegs a (ins[i]?.getD [])) acc).Nodup from
    aux _ _ .nil
  intro xs
  induction xs with
  | nil => exact fun _ h => h
  | cons i xs ih => exact fun _ h => ih _ (join_nd h _)

private def scan (fn : SinterFunc) (f : VReg → RegLoc)
    (acc : List VReg × Bool) (sl : SinterSlot) : List VReg × Bool :=
  let defs := slotDefs sl
  let before := joinRegs (acc.1.filter fun r => !defs.contains r) (slotUses fn sl)
  (before, acc.2 && noDupLocs ((joinRegs acc.1 defs).map f) && noDupLocs (before.map f))

private theorem scan_ok (fn : SinterFunc) (f : VReg → RegLoc) (xs : List SinterSlot)
    (live : List VReg) (nd : live.Nodup) (ps : Phases)
    (safe : ∀ rs ∈ (xs.foldl (collect fn) (live,ps)).2, rs.Nodup → noDupLocs (rs.map f) = true) :
    let a := xs.foldl (scan fn f) (live,true)
    let b := xs.foldl (collect fn) (live,ps)
    a.1 = b.1 ∧ a.1.Nodup ∧ a.2 = true := by
  induction xs generalizing live ps with
  | nil => exact ⟨rfl,nd,rfl⟩
  | cons sl xs ih =>
    let defs := slotDefs sl
    let before := joinRegs (live.filter fun r => !defs.contains r) (slotUses fn sl)
    let after := joinRegs live defs
    have bn : before.Nodup := join_nd (nd.sublist (List.filter_sublist)) _
    have an : after.Nodup := join_nd nd _
    have keep (ys : List SinterSlot) (s : List VReg × Phases) :
        ∀ rs ∈ s.2, rs ∈ (ys.foldl (collect fn) s).2 := by
      induction ys generalizing s with
      | nil => exact fun _ h => h
      | cons y ys hy =>
        intro rs h
        exact hy _ _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    have a := safe after (keep xs (before,before :: after :: ps) _ (by simp)) an
    have b := safe before (keep xs (before,before :: after :: ps) _ (by simp)) bn
    have step : scan fn f (live,true) sl = (before,true) := by
      change (before, true && noDupLocs (after.map f) && noDupLocs (before.map f)) = _
      rw [a,b]; rfl
    simp only [List.foldl_cons,step]
    exact ih before bn (before :: after :: ps) safe

private theorem block_ok (fn : SinterFunc) (obs : List Obs) (p : Pool)
    (n : p.n = fn.numRegs) (ins : List RegSet) (blocks : List Liveness.Flow)
    (idx : p.groups = index fn.numRegs.toNat (conflicts p.prefs (blocks.flatMap (phases fn ins)))) :
    let f := fun r : VReg => (plan fn obs p).locs[r.toNat]?.getD .erased
    (blocks.all fun b =>
      let t := b.slots.reverse.foldl (scan fn f) (liveOut ins b,true)
      t.2 && noDupLocs ((joinRegs t.1 b.params).map f)) = true := by
  intro f
  apply List.all_eq_true.mpr
  intro b hb
  have safe (rs : RegSet) (hm : rs ∈ phases fn ins b) :=
    phase_ok fn obs p n _ idx rs (List.mem_flatMap.mpr ⟨b,hb,hm⟩)
  obtain ⟨eq,nd,ok⟩ := scan_ok fn f b.slots.reverse _ (out_nd ins b) []
    (fun rs h => safe rs (List.mem_cons_of_mem _ h))
  exact Bool.and_eq_true_iff.mpr ⟨ok, safe _ (by rw [eq]; exact List.mem_cons_self ..) (join_nd nd _)⟩

private theorem slot_bound (p : Pool) (r : VReg) (t : ValTy) (lt : r.toNat < p.n.toNat) :
    let l := home p r t
    (∀ w, slotEnd w l < 65536) ∧
    (∀ i, l = .physGpr i → i < p.gp) ∧ (∀ i, l = .physSimd i → i < p.fp) := by
  have a := fresh p.stack lt
  have b := fresh p.wide lt
  have c := reserve p.n p.stack
  have d := reserve p.n p.wide
  dsimp only
  rcases choices p r t with h | ⟨_,h,_⟩ | h | h
  · simp [h,slotEnd]
  · cases he : home p r t <;> rw [he] at h <;>
      simp [inPool,slotEnd] at h ⊢ <;> first | assumption | omega
  · simp [h,slotEnd]; omega
  · simp [h,slotEnd]; omega

private theorem extent_bound {ls : List RegLoc} (w : Bool)
    (h : ∀ l ∈ ls, slotEnd w l < 65536) {l : RegLoc} (mem : l ∈ ls) :
    slotEnd w l ≤ (extent w ls).toNat := by
  have aux (xs : List RegLoc) (k : Nat) (hk : k < 65536)
      (hs : ∀ t ∈ xs, slotEnd w t < 65536) (hm : slotEnd w l ≤ k ∨ l ∈ xs) :
      let z := xs.foldl (fun n x => max n (slotEnd w x)) k
      z < 65536 ∧ slotEnd w l ≤ z := by
    induction xs generalizing k with
    | nil => exact ⟨hk,hm.resolve_right (by simp)⟩
    | cons x xs ih =>
      apply ih (max k (slotEnd w x))
      · have := hs x (by simp)
        omega
      · exact fun t ht => hs t (by simp [ht])
      · rcases hm with e|e
        · exact .inl (by omega)
        rcases List.mem_cons.mp e with rfl|later
        · exact .inl (by omega)
        · exact .inr later
  obtain ⟨lt,le⟩ := aux ls 0 (by decide) h (.inr mem)
  unfold extent
  exact Nat.le_trans le (Nat.le_of_eq (Nat.mod_eq_of_lt lt).symm)

private theorem to_reg {n : UInt16} {i : Nat} (lt : i < n.toNat) :
    i.toUInt16.toNat = i := by
  have h : n.toNat < 65536 := n.toNat_lt
  exact Nat.mod_eq_of_lt (by omega : i < 65536)

private theorem bounds (fn : SinterFunc) (obs : List Obs) (p : Pool)
    (n : p.n = fn.numRegs) (ng nv : Nat) (gp : p.gp.toNat ≤ ng) (fp : p.fp.toNat ≤ nv) :
    let q := plan fn obs p
    (q.locs.toList.all fun
      | .physGpr i => i < q.numPhysUsed && i.toNat < ng
      | .physSimd i => i < q.numSimdUsed && i.toNat < nv
      | .spill i => i < q.numSpills
      | .spill128 i => i < q.numSpill128
      | .erased => true) = true := by
  intro q
  have h (l : RegLoc) (hl : l ∈ q.locs.toList) :
      (∀ w, slotEnd w l < 65536) ∧
      (∀ i, l = .physGpr i → i < p.gp) ∧ (∀ i, l = .physSimd i → i < p.fp) := by
    simp only [q,plan,List.toList_toArray] at hl
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hl
    have lt := List.mem_range.mp hi
    exact slot_bound _ _ _ (by rw [to_reg lt,n]; exact lt)
  apply List.all_eq_true.mpr
  intro l hl
  have stack := extent_bound false (fun x hx => (h x hx).1 _) hl
  have wide := extent_bound true (fun x hx => (h x hx).1 _) hl
  cases l with
  | erased => rfl
  | physGpr i =>
    have a := (h _ hl).2.1 i rfl
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true a,
      decide_eq_true (Nat.lt_of_lt_of_le (UInt8.lt_iff_toNat_lt.mp a) gp)⟩
  | physSimd i =>
    have a := (h _ hl).2.2 i rfl
    exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true a,
      decide_eq_true (Nat.lt_of_lt_of_le (UInt8.lt_iff_toNat_lt.mp a) fp)⟩
  | spill i =>
    change decide (i < extent false _) = true
    simp only [q,plan,List.toList_toArray] at stack
    exact decide_eq_true (UInt16.lt_iff_toNat_lt.mpr stack)
  | spill128 i =>
    change decide (i < extent true _) = true
    simp only [q,plan,List.toList_toArray] at wide
    exact decide_eq_true (UInt16.lt_iff_toNat_lt.mpr wide)

private def read (fn : SinterFunc) (q : AllocPlan) (r : VReg) : Bool :=
  let l := q.locs[r.toNat]?.getD .erased
  match fn.regTypes[r.toNat]? with
  | none => false
  | some ty => ty == .tok || ty == .shapeGuard || (l != .erased && l.isSimd == vector ty)

private def write (fn : SinterFunc) (q : AllocPlan) (r : VReg) : Bool :=
  let l := q.locs[r.toNat]?.getD .erased
  match fn.regTypes[r.toNat]? with
  | none => false
  | some ty => if l == .erased then true else
    ty != .tok && ty != .shapeGuard && l.isSimd == vector ty

private theorem typed (fn : SinterFunc) (obs : List Obs) (p : Pool)
    (sz : fn.regTypes.size = fn.numRegs.toNat) (r : VReg) (lt : r.toNat < fn.numRegs.toNat) :
    write fn (plan fn obs p) r = true ∧ (r ∈ p.uses → read fn (plan fn obs p) r = true) := by
  have someTy : r.toNat < fn.regTypes.size := by omega
  simp only [read,write,at_reg _ _ _ _ lt,loc,Array.getElem?_eq_getElem someTy,Option.getD_some]
  generalize fn.regTypes[r.toNat] = ty
  unfold home
  rw [p.used_eq]
  dsimp only
  split
  next h =>
    refine ⟨by simp,fun mem => ?_⟩
    simpa [mem] using h
  next h =>
    simp only [Bool.or_eq_true,not_or,beq_iff_eq] at h
    have a := h.1.1
    have b := h.1.2
    split
    next keep =>
      obtain ⟨⟨hi,eq⟩,_⟩ := Bool.and_eq_true_iff.mp keep |>.imp_left Bool.and_eq_true_iff.mp
      have ne : pref p r ≠ .erased := by intro e; rw [e] at hi; cases hi
      simp [ne,a,b,beq_iff_eq.mp eq]
    split <;> rename_i hv <;> simp [a,b,RegLoc.isSimd,hv]

private theorem cap_le (n : Nat) (k : UInt8) : (cap n k).toNat ≤ n := by
  unfold cap
  split <;> simp_all

private theorem allocated (fn : SinterFunc) {mods : Array SinterFunc}
    (wf : checkFuncWf mods fn = true) (ng nv : Nat) (g v : UInt8) (k w : UInt16)
    (prefs : Array RegLoc) :
    checkAllocNonAliasing fn (plan fn (replayData fn).points.obs (pool fn ng nv g v k w prefs))
      ng nv = true := by
  unfold checkFuncWf checkFuncSlices at wf
  cases hs : fn.blockSlices with
  | none => simp [hs] at wf
  | some slices =>
    rw [hs] at wf
    simp only [Bool.and_eq_true,beq_iff_eq] at wf
    have sz := wf.1.1.1.2
    have src := wf.2.1.2
    unfold valid at src
    cases hd : fn.decodeAllSlots with
    | none => simp [hd] at src
    | some slots =>
      cases hi : inputs (flows fn slices) with
      | none => simp [hi] at src
      | some ins =>
        simp only [hd,hi,Bool.and_eq_true,Bool.not_eq_true'] at src
        let p := pool fn ng nv g v k w prefs
        let obs := (replayData fn).points.obs
        let q := plan fn obs p
        have idx : p.groups = index fn.numRegs.toNat
            (conflicts p.prefs ((flows fn slices).flatMap (phases fn ins))) := by
          simp only [p,pool,poolFrom,solveSlices,hs,Option.getD_some,hi]
        have gp : p.gp.toNat ≤ ng := cap_le ng g
        have fp : p.fp.toNat ≤ nv := cap_le nv v
        have good := bounds fn obs p rfl ng nv gp fp
        have hw : (List.range fn.numRegs.toNat).all (fun i => write fn q i.toUInt16) = true := by
          apply List.all_eq_true.mpr
          intro i him
          have lt := List.mem_range.mp him
          exact (typed fn obs p sz _ (by rw [to_reg lt]; exact lt)).1
        have hr : (slots.all fun sl => (slotUses fn sl).all (read fn q) &&
            (slotDefs sl).all (write fn q)) = true := by
          apply List.all_eq_true.mpr
          intro sl hsl
          have b := Bool.and_eq_true_iff.mp (List.all_eq_true.mp src.1 sl hsl)
          refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mpr ?_, List.all_eq_true.mpr ?_⟩
          · intro r hu
            apply (typed fn obs p sz r (of_decide_eq_true (List.all_eq_true.mp b.1 r hu))).2
            simp only [p,pool,poolFrom,hd,Option.getD_some]
            exact List.mem_flatMap.mpr ⟨sl,hsl,hu⟩
          · intro r hu
            exact (typed fn obs p sz r (of_decide_eq_true (List.all_eq_true.mp b.2 r hu))).1
        have rows : ((replayData fn).calls &&
            !checkCallRows fn (flows fn slices) ins
              (indexCallLive fn.numRegs.toNat (replayData fn).points.calls)) = false := by
          have a : (replayData fn).points =
              TreeScan.points fn (TreeScan.analyzeWithSlices fn (fn.blockSlices.getD (Array.replicate fn.blocks.size []))) := rfl
          rw [a, hs]
          have b : (replayData fn).calls =
              (fn.decodeAllSlots.getD []).any (fun | .call .. => true | _ => false) := rfl
          rw [b, hd]
          exact src.2
        have head : (q.locs.size != fn.numRegs.toNat || q.numPhysUsed.toNat > ng ||
            q.numSimdUsed.toNat > nv) = false := by
          simp [q,plan,Nat.not_lt.mpr gp,Nat.not_lt.mpr fp]
        change checkStorage fn q ng nv (replayData fn) = true
        unfold checkStorage
        simp only [Id.run,pure,Pure.pure,head,Bool.false_eq_true,↓reduceIte]
        split
        · rename_i bad
          simp only [Bool.not_eq_true'] at bad
          exact False.elim (Bool.noConfusion (bad.symm.trans good))
        have hslice : (replayData fn).slices = some slices := hs
        have hslot : (replayData fn).slots = some slots := hd
        rw [hslice]
        dsimp only
        unfold inputs flows at hi
        rw [hi]
        dsimp only
        rw [hslot]
        dsimp only
        split
        · rename_i bad
          simp only [Bool.not_eq_true'] at bad
          exact False.elim (Bool.noConfusion (bad.symm.trans hw))
        split
        · rename_i bad
          simp only [Bool.not_eq_true'] at bad
          exact False.elim (Bool.noConfusion (bad.symm.trans hr))
        split
        · rename_i bad
          exact False.elim ((bne_iff_ne.mp bad) rfl)
        split
        · rename_i bad
          exact False.elim (Bool.noConfusion (rows.symm.trans bad))
        exact block_ok fn obs p rfl ins (flows fn slices) idx

end Sinter.Backend.TreeScan.Homes

namespace Sinter.Backend.RegAlloc
open Sinter.Ir Sinter.Cert TreeScan.Homes

theorem linearScanAlloc_nonAliasing (fn : SinterFunc) {mods : Array SinterFunc}
    (wf : checkFuncWf mods fn = true) (ng nv : Nat) (calleeSaved : List UInt8) :
    checkAllocNonAliasing fn (linearScanAlloc fn ng nv calleeSaved) ng nv = true := by
  unfold linearScanAlloc TreeScan.allocate TreeScan.allocateWith TreeScan.allocateFrom
  dsimp only
  apply allocated fn wf

end Sinter.Backend.RegAlloc
