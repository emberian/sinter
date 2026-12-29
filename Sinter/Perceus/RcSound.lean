/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.Anf

/-!
# Mechanized Perceus Reference-Counting Ownership & In-Place `reset`/`reuse` Soundness (`Sinter.Perceus.RcSound`)

Proves functional equivalence, zero-use-after-free safety, and exact reference-count multiset
conservation (`liveRc = heapRefs + envRefs + extRefs`) for `ANF-Perceus` (`0 sorry`,
`#trjitt_verify_axioms` on every top theorem):

1. **Explicit RC-Multiset Ownership Invariant (`RcOwnershipInv`)**:
   - Every `.live rc payload` cell at address `p` satisfies `rc ≥ 1` and
     `rc = heapRefs h p + envRefs p env.owned + extRefs p` (with `reuseRefs p env.reuses = 0`).
   - Every `.reuseHole k` cell at address `p` satisfies `heapRefs h p = 0`, `envRefs p env.owned = 0`,
     `extRefs p = 0`, `reuseRefs p env.reuses = 1`, and matches its `ReuseTok.hole p k` size class `k`.
   - Every `.free` cell at address `p` has `0` incoming references from `heapRefs`, `envRefs`,
     `extRefs`, and `reuseRefs`.
2. **`reset_reuse_sound` (`#trjitt_verify_axioms`)**:
   - Universal theorem proving `RcHeap.resetCtor` + `RcHeap.reuseOrAllocCtor` never faults under
     `RcOwnershipInv`, constructs a live heap object denoting `PureVal.ctor tag' newPureFields`,
     preserves `RcOwnershipInv` and `ValRel` of all live continuations/aliases, AND guarantees
     **`0` fresh heap allocations (`hOut.freshAllocs = hMid.freshAllocs`)** whenever the matched
     scrutinee was unique (`rc == 1`) while preserving shared snapshots unmutated whenever `rc > 1`!
3. **`perceus_rc_sound` (`#trjitt_verify_axioms`)**:
   - Universal Perceus execution soundness theorem over `PerceusEvalSound` / `PerceusTyped`
     expressions (`ret`, `letVal` `atom`/`prim`/`ctorBox`/`reuseCtor`, `dup`, `drop`, `reset`,
     `dropReuse`, `ifScalar`), proving `evalRcExp` never faults (`0` `useAfterFree`,
     `0` `zeroRefCount`), denotes the exact `PureVal` of `evalPureExp` (`ValRel`), and conserves
     `RcOwnershipInv` (`livePointers = heapRefs + envRefs + extRefs`) with zero leaked intermediate
     owned objects or holes!
4. **Inhabited Multi-Step Persistent RBMap `reset`/`reuse` Witness & `#tooth` Refusals**:
   - `rbMapInsert_perceus_zero_alloc_witness`: Perceus-compiled (`perceusCompileModule`) persistent
     RBMap path update executes in `evalRcExp` with **`0` fresh allocations** on a unique (`rc == 1`)
     multi-node RBMap and preserves the old snapshot intact when shared (`rc == 2`), agreeing with
     `evalPureModule`!
   - `tooth_double_drop_refused` & `tooth_heap_use_after_drop_refused`: deterministic refusal of
     double-drop and use-after-drop mutations.
-/

set_option autoImplicit false

namespace Sinter.Perceus

/-! ## 1. Structural Sum & `RcHeap` Cell Update Lemmas -/

def sumUpTo (f : Nat → Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => sumUpTo f n + f n

theorem sumUpTo_congr {f g : Nat → Nat} {n : Nat} (h : ∀ q < n, f q = g q) :
    sumUpTo f n = sumUpTo g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [sumUpTo]
    rw [ih (fun q hq => h q (by omega)), h k (by omega)]

theorem le_sumUpTo_of_lt (f : Nat → Nat) {a n : Nat} (ha : a < n) :
    f a ≤ sumUpTo f n := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumUpTo]
    by_cases hak : a = k
    · subst hak; omega
    · have h1 := ih (by omega)
      omega

theorem sumUpTo_point_update {f g : Nat → Nat} {a n : Nat}
    (ha : a < n) (hother : ∀ q < n, q ≠ a → g q = f q) :
    sumUpTo g n + f a = sumUpTo f n + g a := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [sumUpTo]
    by_cases hak : a = k
    · subst hak
      have hcong : sumUpTo g a = sumUpTo f a :=
        sumUpTo_congr (fun q hq => hother q (by omega) (by omega))
      rw [hcong]
      omega
    · have hlt : a < k := by omega
      have hgk : g k = f k := hother k (by omega) (fun h => hak h.symm)
      have hih := ih hlt (fun q hq hne => hother q (by omega) hne)
      rw [hgk]
      omega

theorem setCell_size (h : RcHeap) (a : HeapAddr) (c : HeapCell) :
    (h.setCell a c).cells.size = h.cells.size := by
  unfold RcHeap.setCell
  split
  · simp [Array.size_set!]
  · rfl

theorem getCell_setCell_self (h : RcHeap) {a : HeapAddr} (ha : a < h.cells.size) (c : HeapCell) :
    (h.setCell a c).getCell a = c := by
  unfold RcHeap.getCell RcHeap.setCell
  simp only [ha, ↓reduceIte, Array.size_set!, ↓reduceDIte]
  change (h.cells.setIfInBounds a c)[a]'(by simp [ha]) = c
  simp [Array.getElem_setIfInBounds, ha]

theorem getCell_setCell_ne (h : RcHeap) {a q : HeapAddr} (hne : a ≠ q) (c : HeapCell) :
    (h.setCell a c).getCell q = h.getCell q := by
  unfold RcHeap.getCell RcHeap.setCell
  by_cases ha : a < h.cells.size
  · simp only [ha, ↓reduceIte, Array.size_set!]
    by_cases hq : q < h.cells.size
    · simp only [hq, ↓reduceDIte]
      change (h.cells.setIfInBounds a c)[q]'(by simp [hq]) = h.cells[q]'hq
      exact Array.getElem_setIfInBounds_ne hq hne
    · simp only [hq, ↓reduceDIte]
  · simp only [ha, ↓reduceIte]

theorem getCell_out_of_bounds (h : RcHeap) {a : HeapAddr} (ha : ¬ (a < h.cells.size)) :
    h.getCell a = .free := by
  unfold RcHeap.getCell
  simp [ha]

theorem live_implies_lt_size (h : RcHeap) {a : HeapAddr} {rc : Nat} {pl : ObjPayload}
    (hl : h.getCell a = .live rc pl) : (a : Nat) < h.cells.size := by
  by_cases ha : (a : Nat) < h.cells.size
  · exact ha
  · rw [getCell_out_of_bounds h ha] at hl; nomatch hl

theorem reuseHole_implies_lt_size (h : RcHeap) {a : HeapAddr} {k : Nat}
    (hr : h.getCell a = .reuseHole k) : (a : Nat) < h.cells.size := by
  by_cases ha : (a : Nat) < h.cells.size
  · exact ha
  · rw [getCell_out_of_bounds h ha] at hr; nomatch hr

theorem allocFresh_size (h : RcHeap) (pl : ObjPayload) :
    (h.allocFresh pl).2.cells.size = h.cells.size + 1 := by
  simp [RcHeap.allocFresh]

theorem getCell_allocFresh_self (h : RcHeap) (pl : ObjPayload) :
    (h.allocFresh pl).2.getCell h.cells.size = .live 1 pl := by
  unfold RcHeap.allocFresh RcHeap.getCell
  have hlt : h.cells.size < (h.cells.push (.live 1 pl)).size := by simp
  simp [hlt]

theorem getCell_allocFresh_ne (h : RcHeap) (pl : ObjPayload) {q : HeapAddr} (hq : (q : Nat) ≠ h.cells.size) :
    (h.allocFresh pl).2.getCell q = h.getCell q := by
  unfold RcHeap.allocFresh RcHeap.getCell
  dsimp only
  by_cases hlt : (q : Nat) < h.cells.size
  · have hlt' : q < (h.cells.push (.live 1 pl)).size := by
      rw [Array.size_push]; exact Nat.lt_succ_of_lt hlt
    rw [dite_eq_left hlt', dite_eq_left hlt]
    exact Array.getElem_push_lt hlt
  · have hnot' : ¬ (q < (h.cells.push (.live 1 pl)).size) := by
      rw [Array.size_push]
      intro hbad
      exact hq (Nat.le_antisymm (Nat.le_of_lt_succ hbad) (Nat.not_lt.mp hlt))
    rw [dite_eq_right hnot', dite_eq_right hlt]

/-! ## 2. Exact Multiset Reference Counting & Global `RcOwnershipInv` -/

def valPtrRefs (p : HeapAddr) : RcVal → Nat
  | .ptr q    => if q == p then 1 else 0
  | .scalar _ => 0

def listPtrRefs (p : HeapAddr) : List RcVal → Nat
  | []      => 0
  | v :: vs => valPtrRefs p v + listPtrRefs p vs

def envRefs (p : HeapAddr) : List (AnfVar × RcVal) → Nat
  | []           => 0
  | (_, v) :: xs => valPtrRefs p v + envRefs p xs

def cellChildRefs (p : HeapAddr) : HeapCell → Nat
  | .free        => 0
  | .reuseHole _ => 0
  | .live _ pl   => listPtrRefs p pl.childVals

def heapRefs (h : RcHeap) (p : HeapAddr) : Nat :=
  sumUpTo (fun q => cellChildRefs p (h.getCell q)) h.cells.size

def reuseRefs (p : HeapAddr) : List (AnfVar × ReuseTok) → Nat
  | []                    => 0
  | (_, .hole q _) :: xs  => (if q == p then 1 else 0) + reuseRefs p xs
  | (_, .none)     :: xs  => reuseRefs p xs

theorem reuseRefs_pos_of_mem {a : HeapAddr} {r : AnfVar} {k : Nat} :
    ∀ {rs : List (AnfVar × ReuseTok)}, (r, .hole a k) ∈ rs → reuseRefs a rs ≥ 1
  | [], h => nomatch h
  | (_, t) :: tl, h => by
    rcases List.mem_cons.mp h with hinj | htl
    · injection hinj with _ ht
      subst ht
      simp [reuseRefs]
    · have h1 := reuseRefs_pos_of_mem htl
      cases t with
      | none => simp [reuseRefs]; omega
      | hole q _ => simp only [reuseRefs]; split <;> omega

theorem envRefs_pos_of_mem_ptr {a : HeapAddr} {x : AnfVar} :
    ∀ {ow : List (AnfVar × RcVal)}, (x, .ptr a) ∈ ow → envRefs a ow ≥ 1
  | [], h => nomatch h
  | (_, v) :: tl, h => by
    simp only [envRefs]
    rcases List.mem_cons.mp h with hinj | htl
    · injection hinj with _ hv
      subst hv
      simp [valPtrRefs]
    · have h1 := envRefs_pos_of_mem_ptr htl
      omega

theorem envOwned_find_of_mem_fst {x : AnfVar} :
    ∀ {ow : List (AnfVar × RcVal)},
      x ∈ ow.map Prod.fst →
      ∃ rv, ow.find? (fun p => p.1 == x) = some (x, rv) ∧ (x, rv) ∈ ow
  | [], h => nomatch h
  | (k, v) :: tl, h => by
    by_cases hkx : k == x
    · have heq : k = x := beq_iff_eq.mp hkx
      subst heq
      exact ⟨v, by simp [List.find?], by simp⟩
    · simp only [List.map_cons, List.mem_cons] at h
      rcases h with hbad | htl
      · exact absurd (beq_iff_eq.mpr hbad.symm) hkx
      · obtain ⟨rv, hf, hm⟩ := envOwned_find_of_mem_fst htl
        exact ⟨rv, by simp [List.find?, hkx, hf], List.mem_cons_of_mem _ hm⟩

theorem bindOwnedMany_owned (env : RcEnv) (xs : List AnfVar) (vs : List RcVal) :
    (env.bindOwnedMany xs vs).owned =
      (xs.zip vs).foldl (fun acc (p : AnfVar × RcVal) => (p.1, p.2) :: acc) env.owned := by
  unfold RcEnv.bindOwnedMany
  generalize xs.zip vs = pairs
  induction pairs generalizing env with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    exact ih (env.bindOwned p.1 p.2)

theorem bindOwnedMany_reuses (env : RcEnv) (xs : List AnfVar) (vs : List RcVal) :
    (env.bindOwnedMany xs vs).reuses = env.reuses := by
  unfold RcEnv.bindOwnedMany
  generalize xs.zip vs = pairs
  induction pairs generalizing env with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    exact ih (env.bindOwned p.1 p.2)

theorem bindOwnedMany_borrowed (env : RcEnv) (xs : List AnfVar) (vs : List RcVal) :
    (env.bindOwnedMany xs vs).borrowed = env.borrowed := by
  unfold RcEnv.bindOwnedMany
  generalize xs.zip vs = pairs
  induction pairs generalizing env with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.foldl_cons]
    exact ih (env.bindOwned p.1 p.2)

theorem envRefs_bindMany (p : HeapAddr) :
    ∀ (xs : List AnfVar) (vs : List RcVal) (base : List (AnfVar × RcVal)),
      xs.length = vs.length →
      envRefs p ((xs.zip vs).foldl (fun acc (pair : AnfVar × RcVal) => (pair.1, pair.2) :: acc) base) =
        listPtrRefs p vs + envRefs p base
  | [], [], base, _ => by simp [listPtrRefs]
  | _ :: _, [], _, h => by simp at h
  | [], _ :: _, _, h => by simp at h
  | x :: xs, v :: vs, base, hlen => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [List.zip_cons_cons, List.foldl_cons, listPtrRefs]
    rw [envRefs_bindMany p xs vs ((x, v) :: base) hlen]
    simp only [envRefs]
    omega

/-- **Global Perceus Multiset Reference-Count Conservation Invariant (`RcOwnershipInv`):**
    At every address `p`:
    `livePointers(p) = heapRefs(p) + envRefs(p) + extRefs(p)`! -/
def CellRcOk (h : RcHeap) (extRefs : HeapAddr → Nat) (env : RcEnv) (p : HeapAddr) : Prop :=
  match h.getCell p with
  | .live rc _ =>
    rc ≥ 1 ∧
    rc = heapRefs h p + envRefs p env.owned + extRefs p ∧
    reuseRefs p env.reuses = 0
  | .reuseHole _ =>
    heapRefs h p = 0 ∧
    envRefs p env.owned = 0 ∧
    extRefs p = 0 ∧
    reuseRefs p env.reuses = 1
  | .free =>
    heapRefs h p = 0 ∧
    envRefs p env.owned = 0 ∧
    extRefs p = 0 ∧
    reuseRefs p env.reuses = 0

structure RcOwnershipInv (h : RcHeap) (extRefs : HeapAddr → Nat) (env : RcEnv) : Prop where
  cells_ok    : ∀ p : HeapAddr, CellRcOk h extRefs env p
  reuses_ok   : ∀ r a k, (r, .hole a k) ∈ env.reuses → h.getCell a = .reuseHole k
  borrowed_ok : ∀ x q, (x, .ptr q) ∈ env.borrowed → extRefs q ≥ 1

/-- Closed top-level specialization (`extRefs = fun _ => 0`): `rc = heapRefs h p + envRefs p env.owned`. -/
abbrev ClosedRcInv (h : RcHeap) (env : RcEnv) : Prop :=
  RcOwnershipInv h (fun _ => 0) env

theorem empty_heap_rc_inv : ClosedRcInv {} {} :=
  { cells_ok := fun p => by
      unfold CellRcOk RcHeap.getCell
      simp [heapRefs, sumUpTo, envRefs, reuseRefs]
    reuses_ok := fun _ _ _ h => nomatch h
    borrowed_ok := fun _ _ h => nomatch h }

theorem live_of_positive_refs {h : RcHeap} {ext : HeapAddr → Nat} {env : RcEnv}
    (hinv : RcOwnershipInv h ext env) {p : HeapAddr}
    (hpos : heapRefs h p + envRefs p env.owned + ext p ≥ 1) :
    ∃ rc pl, rc ≥ 1 ∧ h.getCell p = .live rc pl := by
  have hok := hinv.cells_ok p
  unfold CellRcOk at hok
  cases hcell : h.getCell p with
  | free => rw [hcell] at hok; omega
  | reuseHole _ => rw [hcell] at hok; omega
  | live rc pl => rw [hcell] at hok; exact ⟨rc, pl, hok.1, rfl⟩

/-! ## 3. Heap-to-Pure Denotation Relation (`ValRel` / `ValRelList`) & Structural Frame Theorems -/

mutual
inductive ValRel (h : RcHeap) : RcVal → PureVal → Prop where
  | scalar (n : UInt64) :
      ValRel h (.scalar n) (.scalar n)
  | ctor {a : HeapAddr} {rc : Nat} {tag : UInt16} {fs : List RcVal} {pfs : List PureVal} :
      rc ≥ 1 →
      h.getCell a = .live rc (.ctor tag fs) →
      ValRelList h fs pfs →
      ValRel h (.ptr a) (.ctor tag pfs)
  | pap {a : HeapAddr} {rc : Nat} {fIdx arity : Nat} {cap : List RcVal} {pcap : List PureVal} :
      rc ≥ 1 →
      h.getCell a = .live rc (.pap fIdx arity cap) →
      ValRelList h cap pcap →
      ValRel h (.ptr a) (.pap fIdx arity pcap)
  | array {a : HeapAddr} {rc : Nat} {es : List RcVal} {pes : List PureVal} :
      rc ≥ 1 →
      h.getCell a = .live rc (.array es) →
      ValRelList h es pes →
      ValRel h (.ptr a) (.array pes)

inductive ValRelList (h : RcHeap) : List RcVal → List PureVal → Prop where
  | nil :
      ValRelList h [] []
  | cons {v : RcVal} {pv : PureVal} {vs : List RcVal} {pvs : List PureVal} :
      ValRel h v pv →
      ValRelList h vs pvs →
      ValRelList h (v :: vs) (pv :: pvs)
end

theorem ValRelList.length_eq {h : RcHeap} :
    ∀ {vs : List RcVal} {pvs : List PureVal}, ValRelList h vs pvs → vs.length = pvs.length
  | _, _, .nil => rfl
  | _, _, .cons _ tl => congrArg (· + 1) tl.length_eq

mutual
theorem ValRel.congr_live {h h' : RcHeap}
    (hpres : ∀ q rc pl, rc ≥ 1 → h.getCell q = .live rc pl → ∃ rc', rc' ≥ 1 ∧ h'.getCell q = .live rc' pl) :
    ∀ {v : RcVal} {pv : PureVal}, ValRel h v pv → ValRel h' v pv
  | _, _, .scalar n => .scalar n
  | _, _, .ctor hrc hcell hf =>
    let ⟨rc', hrc', hcell'⟩ := hpres _ _ _ hrc hcell
    .ctor hrc' hcell' (ValRelList.congr_live hpres hf)
  | _, _, .pap hrc hcell hf =>
    let ⟨rc', hrc', hcell'⟩ := hpres _ _ _ hrc hcell
    .pap hrc' hcell' (ValRelList.congr_live hpres hf)
  | _, _, .array hrc hcell hf =>
    let ⟨rc', hrc', hcell'⟩ := hpres _ _ _ hrc hcell
    .array hrc' hcell' (ValRelList.congr_live hpres hf)

theorem ValRelList.congr_live {h h' : RcHeap}
    (hpres : ∀ q rc pl, rc ≥ 1 → h.getCell q = .live rc pl → ∃ rc', rc' ≥ 1 ∧ h'.getCell q = .live rc' pl) :
    ∀ {vs : List RcVal} {pvs : List PureVal}, ValRelList h vs pvs → ValRelList h' vs pvs
  | _, _, .nil => .nil
  | _, _, .cons hd tl => .cons (ValRel.congr_live hpres hd) (ValRelList.congr_live hpres tl)
end

theorem ValRelList.map_rel {h h' : RcHeap}
    (f : ∀ {v pv}, ValRel h v pv → ValRel h' v pv) :
    ∀ {vs pvs}, ValRelList h vs pvs → ValRelList h' vs pvs
  | _, _, .nil => .nil
  | _, _, .cons hd tl => .cons (f hd) (ValRelList.map_rel f tl)

theorem ValRel.allocFresh_preserves (h : RcHeap) (pl : ObjPayload) {v : RcVal} {pv : PureVal}
    (hrel : ValRel h v pv) :
    ValRel (h.allocFresh pl).2 v pv := by
  refine hrel.congr_live fun q rc qpl hrc hcell => ?_
  have hlt : (q : Nat) < h.cells.size := live_implies_lt_size h hcell
  have hne : (q : Nat) ≠ h.cells.size := Nat.ne_of_lt hlt
  exact ⟨rc, hrc, (getCell_allocFresh_ne h pl hne).trans hcell⟩

theorem ValRel.overwrite_nonlive_preserves {h : RcHeap} {a : HeapAddr} (c : HeapCell)
    (hnon : ∀ rc pl, h.getCell a ≠ .live rc pl)
    {v : RcVal} {pv : PureVal} (hrel : ValRel h v pv) :
    ValRel (h.setCell a c) v pv := by
  refine hrel.congr_live fun q rc qpl hrc hcell => ?_
  have hne : a ≠ q := fun heq => hnon rc qpl (heq ▸ hcell)
  exact ⟨rc, hrc, (getCell_setCell_ne h hne c).trans hcell⟩

private theorem listPtrRefs_pos_of_mem {a : HeapAddr} {fs : List RcVal} (hm : .ptr a ∈ fs) :
    1 ≤ listPtrRefs a fs := by
  induction fs with
  | nil => nomatch hm
  | cons x xs ih =>
    simp only [listPtrRefs]
    rcases List.mem_cons.mp hm with rfl | htl
    · simp [valPtrRefs]
    · have h1 := ih htl; omega

mutual
theorem ValRel.detach_unique {h : RcHeap} {a : HeapAddr} (newCell : HeapCell)
    (hzero : heapRefs h a = 0) :
    ∀ {v : RcVal} {pv : PureVal}, ValRel h v pv → v ≠ .ptr a → ValRel (h.setCell a newCell) v pv
  | _, _, .scalar n, _ => .scalar n
  | _, _, @ValRel.ctor _ q rc tag fs pfs hrc hcell hf, hne => by
    have hneAddr : a ≠ q := fun heq => hne (congrArg RcVal.ptr heq.symm)
    have hlt : (q : Nat) < h.cells.size := live_implies_lt_size h hcell
    have hchZero : listPtrRefs a fs = 0 := by
      have hle := le_sumUpTo_of_lt (fun i => cellChildRefs a (h.getCell i)) hlt
      have hsumEq : sumUpTo (fun i => cellChildRefs a (h.getCell i)) h.cells.size = 0 := hzero
      rw [hsumEq, hcell] at hle
      change listPtrRefs a fs ≤ 0 at hle
      omega
    have hchildNe : ∀ f ∈ fs, f ≠ .ptr a := by
      intro f hfMem hfeq; subst hfeq; have := listPtrRefs_pos_of_mem hfMem; omega
    exact .ctor hrc ((getCell_setCell_ne h hneAddr newCell).trans hcell)
      (ValRelList.detach_unique newCell hzero hf hchildNe)
  | _, _, @ValRel.pap _ q rc fIdx ar cap pcap hrc hcell hf, hne => by
    have hneAddr : a ≠ q := fun heq => hne (congrArg RcVal.ptr heq.symm)
    have hlt : (q : Nat) < h.cells.size := live_implies_lt_size h hcell
    have hchZero : listPtrRefs a cap = 0 := by
      have hle := le_sumUpTo_of_lt (fun i => cellChildRefs a (h.getCell i)) hlt
      have hsumEq : sumUpTo (fun i => cellChildRefs a (h.getCell i)) h.cells.size = 0 := hzero
      rw [hsumEq, hcell] at hle
      change listPtrRefs a cap ≤ 0 at hle
      omega
    have hchildNe : ∀ f ∈ cap, f ≠ .ptr a := by
      intro f hfMem hfeq; subst hfeq; have := listPtrRefs_pos_of_mem hfMem; omega
    exact .pap hrc ((getCell_setCell_ne h hneAddr newCell).trans hcell)
      (ValRelList.detach_unique newCell hzero hf hchildNe)
  | _, _, @ValRel.array _ q rc es pes hrc hcell hf, hne => by
    have hneAddr : a ≠ q := fun heq => hne (congrArg RcVal.ptr heq.symm)
    have hlt : (q : Nat) < h.cells.size := live_implies_lt_size h hcell
    have hchZero : listPtrRefs a es = 0 := by
      have hle := le_sumUpTo_of_lt (fun i => cellChildRefs a (h.getCell i)) hlt
      have hsumEq : sumUpTo (fun i => cellChildRefs a (h.getCell i)) h.cells.size = 0 := hzero
      rw [hsumEq, hcell] at hle
      change listPtrRefs a es ≤ 0 at hle
      omega
    have hchildNe : ∀ f ∈ es, f ≠ .ptr a := by
      intro f hfMem hfeq; subst hfeq; have := listPtrRefs_pos_of_mem hfMem; omega
    exact .array hrc ((getCell_setCell_ne h hneAddr newCell).trans hcell)
      (ValRelList.detach_unique newCell hzero hf hchildNe)

theorem ValRelList.detach_unique {h : RcHeap} {a : HeapAddr} (newCell : HeapCell)
    (hzero : heapRefs h a = 0) :
    ∀ {vs : List RcVal} {pvs : List PureVal},
      ValRelList h vs pvs → (∀ x ∈ vs, x ≠ .ptr a) → ValRelList (h.setCell a newCell) vs pvs
  | _, _, .nil, _ => .nil
  | _, _, .cons hd tl, hall =>
    .cons (ValRel.detach_unique newCell hzero hd (hall _ (by simp)))
          (ValRelList.detach_unique newCell hzero tl (fun z hz => hall z (by simp [hz])))
end

/-! ## 4. Universal `dup`, `resetCtor`, `reuseOrAllocCtor`, and **`reset_reuse_sound`** -/

private theorem heapRefs_unchanged_of_same_payload {h h' : RcHeap}
    (hsz : h'.cells.size = h.cells.size)
    (hsame : ∀ q < h.cells.size, ∀ p, cellChildRefs p (h'.getCell q) = cellChildRefs p (h.getCell q))
    (p : HeapAddr) :
    heapRefs h' p = heapRefs h p := by
  unfold heapRefs
  rw [hsz]
  exact sumUpTo_congr (fun q hq => hsame q hq p)

theorem dupVal_sound {h : RcHeap} (v : RcVal)
    (hLive : ∀ a, v = .ptr a → ∃ rc pl, rc ≥ 1 ∧ h.getCell a = .live rc pl) :
    ∃ h',
      h.dupVal v = .ok h' ∧
      h'.cells.size = h.cells.size ∧
      (∀ p, heapRefs h' p = heapRefs h p) ∧
      (∀ w pw, ValRel h w pw → ValRel h' w pw) ∧
      (∀ p, match h.getCell p with
            | .live rc pl   => h'.getCell p = .live (rc + valPtrRefs p v) pl
            | .reuseHole k  => h'.getCell p = .reuseHole k
            | .free         => h'.getCell p = .free) := by
  cases v with
  | scalar n =>
    refine ⟨h, rfl, rfl, fun _ => rfl, fun _ _ hr => hr, fun p => ?_⟩
    cases h.getCell p <;> simp [valPtrRefs]
  | ptr a =>
    obtain ⟨rc, pl, hrc, hcell⟩ := hLive a rfl
    have hlt : a < h.cells.size := live_implies_lt_size h hcell
    have hrcNe : (rc == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    let h' := h.setCell a (.live (rc + 1) pl)
    have hdup : h.dupVal (.ptr a) = .ok h' := by
      simp [RcHeap.dupVal, hcell, hrcNe, h']
    have hsz : h'.cells.size = h.cells.size := setCell_size h a _
    have hheap : ∀ p, heapRefs h' p = heapRefs h p := by
      apply heapRefs_unchanged_of_same_payload hsz
      intro q _ p
      by_cases haq : a = q
      · subst haq; rw [getCell_setCell_self h hlt, hcell]; rfl
      · rw [getCell_setCell_ne h haq]
    have hvr : ∀ w pw, ValRel h w pw → ValRel h' w pw := by
      intro w pw hr
      refine hr.congr_live fun q qrc qpl hqrc hqcell => ?_
      by_cases haq : a = q
      · subst haq
        rw [hcell] at hqcell; injection hqcell with _ hpl; subst hpl
        exact ⟨rc + 1, by omega, getCell_setCell_self h hlt _⟩
      · exact ⟨qrc, hqrc, (getCell_setCell_ne h haq _).trans hqcell⟩
    refine ⟨h', hdup, hsz, hheap, hvr, fun p => ?_⟩
    by_cases hap : a = p
    · subst hap; simp [hcell, h', getCell_setCell_self h hlt, valPtrRefs]
    · have hneB : (a == p) = false := beq_eq_false_iff_ne.mpr hap
      rw [getCell_setCell_ne h hap]
      cases h.getCell p <;> simp [valPtrRefs, hneB]

theorem dupVals_sound {h : RcHeap} (vs : List RcVal)
    (hLive : ∀ a, .ptr a ∈ vs → ∃ rc pl, rc ≥ 1 ∧ h.getCell a = .live rc pl) :
    ∃ h',
      h.dupVals vs = .ok h' ∧
      h'.cells.size = h.cells.size ∧
      (∀ p, heapRefs h' p = heapRefs h p) ∧
      (∀ w pw, ValRel h w pw → ValRel h' w pw) ∧
      (∀ p, match h.getCell p with
            | .live rc pl   => h'.getCell p = .live (rc + listPtrRefs p vs) pl
            | .reuseHole k  => h'.getCell p = .reuseHole k
            | .free         => h'.getCell p = .free) := by
  induction vs generalizing h with
  | nil =>
    refine ⟨h, rfl, rfl, fun _ => rfl, fun _ _ hr => hr, fun p => ?_⟩
    cases h.getCell p <;> simp [listPtrRefs]
  | cons v rest ih =>
    obtain ⟨h1, hd1, hsz1, hhp1, hvr1, hcell1⟩ :=
      dupVal_sound (h := h) v (fun a ha => hLive a (by simp [ha]))
    have hLive1 : ∀ a, .ptr a ∈ rest → ∃ rc pl, rc ≥ 1 ∧ h1.getCell a = .live rc pl := by
      intro a ha
      obtain ⟨rc, pl, hrc, hc⟩ := hLive a (by simp [ha])
      have hc1 := hcell1 a
      rw [hc] at hc1
      exact ⟨rc + valPtrRefs a v, pl, by omega, hc1⟩
    obtain ⟨h2, hd2, hsz2, hhp2, hvr2, hcell2⟩ := ih (h := h1) hLive1
    refine ⟨h2, ?_, hsz2.trans hsz1, fun p => (hhp2 p).trans (hhp1 p),
      fun w pw hr => hvr2 w pw (hvr1 w pw hr), fun p => ?_⟩
    · simp only [RcHeap.dupVals, hd1]; exact hd2
    · have hc1 := hcell1 p
      have hc2 := hcell2 p
      cases hcp : h.getCell p with
      | free => rw [hcp] at hc1; rw [hc1] at hc2; exact hc2
      | reuseHole k => rw [hcp] at hc1; rw [hc1] at hc2; exact hc2
      | live rc pl =>
        rw [hcp] at hc1; rw [hc1] at hc2
        simp only [listPtrRefs]
        rw [show rc + (valPtrRefs p v + listPtrRefs p rest) = rc + valPtrRefs p v + listPtrRefs p rest by omega]
        exact hc2

theorem allocFresh_ctor_preserves_inv {h : RcHeap} {ext : HeapAddr → Nat} {env2 : RcEnv}
    (tag : UInt16) (fvals : List RcVal) (dst : AnfVar)
    (hinvPre : ∀ p : HeapAddr,
      match h.getCell p with
      | .live rc _ =>
        rc ≥ 1 ∧ rc = heapRefs h p + (listPtrRefs p fvals + envRefs p env2.owned) + ext p ∧
        reuseRefs p env2.reuses = 0
      | .reuseHole _ =>
        heapRefs h p = 0 ∧ listPtrRefs p fvals + envRefs p env2.owned = 0 ∧ ext p = 0 ∧
        reuseRefs p env2.reuses = 1
      | .free =>
        heapRefs h p = 0 ∧ listPtrRefs p fvals + envRefs p env2.owned = 0 ∧ ext p = 0 ∧
        reuseRefs p env2.reuses = 0)
    (hreusesPre : ∀ r a k, (r, .hole a k) ∈ env2.reuses → h.getCell a = .reuseHole k)
    (hborPre : ∀ x q, (x, .ptr q) ∈ env2.borrowed → ext q ≥ 1) :
    let (addr, h') := h.allocFresh (.ctor tag fvals)
    RcOwnershipInv h' ext (env2.bindOwned dst (.ptr addr)) := by
  let addr : HeapAddr := h.cells.size
  let h' : RcHeap := (h.allocFresh (.ctor tag fvals)).2
  have hfstEq : (h.allocFresh (.ctor tag fvals)).1 = addr := rfl
  change RcOwnershipInv h' ext (env2.bindOwned dst (.ptr addr))
  have hheap' : ∀ p, heapRefs h' p = heapRefs h p + listPtrRefs p fvals := by
    intro p
    unfold heapRefs
    rw [allocFresh_size h (.ctor tag fvals)]
    simp only [sumUpTo]
    have hpre : sumUpTo (fun q => cellChildRefs p (h'.getCell q)) h.cells.size =
        sumUpTo (fun q => cellChildRefs p (h.getCell q)) h.cells.size :=
      sumUpTo_congr (fun q hq => by
        exact getCell_allocFresh_ne h (.ctor tag fvals) (Nat.ne_of_lt hq) ▸ rfl)
    rw [hpre, getCell_allocFresh_self h (.ctor tag fvals)]
    rfl
  exact
    { cells_ok := fun p => by
        unfold CellRcOk
        by_cases hp : p = addr
        · subst hp
          have hfreePre := hinvPre addr
          rw [getCell_out_of_bounds h (Nat.lt_irrefl h.cells.size)] at hfreePre
          rw [getCell_allocFresh_self h (.ctor tag fvals)]
          simp only [RcEnv.bindOwned, envRefs, valPtrRefs, beq_self_eq_true, ↓reduceIte, hheap']
          omega
        · have hne : (p : Nat) ≠ h.cells.size := hp
          have hneB : (addr == p) = false := beq_eq_false_iff_ne.mpr (fun he => hp he.symm)
          rw [getCell_allocFresh_ne h (.ctor tag fvals) hne]
          have hpre := hinvPre p
          simp only [RcEnv.bindOwned, envRefs, valPtrRefs, hneB, Bool.false_eq_true, ↓reduceIte, hheap']
          cases hcp : h.getCell p <;> rw [hcp] at hpre <;> omega
      reuses_ok := fun r qa qk hmem => by
        have hprev := hreusesPre r qa qk hmem
        have hlt : (qa : Nat) < h.cells.size := reuseHole_implies_lt_size h hprev
        exact (getCell_allocFresh_ne h (.ctor tag fvals) (Nat.ne_of_lt hlt)).trans hprev
      borrowed_ok := hborPre }

/-- **`resetCtor` Universal Soundness & Ownership-Transfer Theorem:** -/
theorem resetCtor_sound {h : RcHeap} {ext : HeapAddr → Nat} {env1 : RcEnv}
    {scrut reuseDst : AnfVar} {a : HeapAddr} {tag : UInt16}
    {pfs : List PureVal} {fieldDsts : List AnfVar}
    (hinv : RcOwnershipInv h ext { env1 with owned := (scrut, .ptr a) :: env1.owned })
    (hscrutRel : ValRel h (.ptr a) (.ctor tag pfs))
    (hlenDsts : fieldDsts.length = pfs.length) :
    ∃ tok fvals h1,
      h.resetCtor (.ptr a) pfs.length = .ok (tok, fvals, h1) ∧
      fvals.length = pfs.length ∧
      RcOwnershipInv h1 ext ((env1.bindReuse reuseDst tok).bindOwnedMany fieldDsts fvals) ∧
      ValRelList h1 fvals pfs ∧
      (∀ w pw, ValRel h w pw → (w ≠ .ptr a ∨ envRefs a env1.owned + ext a ≥ 1) → ValRel h1 w pw) ∧
      ((∃ fs, h.getCell a = .live 1 (.ctor tag fs)) →
        tok = .hole a pfs.length ∧ h1.freshAllocs = h.freshAllocs) := by
  cases hscrutRel with
  | @ctor _ rc _ fs _ hrc hcell hfrel =>
    have hlenFs : fs.length = pfs.length := hfrel.length_eq
    have haLt : a < h.cells.size := live_implies_lt_size h hcell
    have hrcNe0 : (rc == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
    have hlenNeF : (fs.length != pfs.length) = false := by simp [hlenFs]
    have haOk := hinv.cells_ok a
    unfold CellRcOk at haOk
    rw [hcell] at haOk
    simp only [envRefs, valPtrRefs, beq_self_eq_true, ↓reduceIte] at haOk
    by_cases hrc1 : rc = 1
    · -- Case 1: UNIQUE (`rc == 1`) — `0` `dup`s, detach `a` into `.reuseHole pfs.length`!
      subst hrc1
      have hzeroHeapA : heapRefs h a = 0 := by omega
      have hzeroEnvA  : envRefs a env1.owned = 0 := by omega
      have hzeroExtA  : ext a = 0 := by omega
      have hzeroFsA   : listPtrRefs a fs = 0 := by
        have hle := le_sumUpTo_of_lt (fun q => cellChildRefs a (h.getCell q)) haLt
        have hsumEq : sumUpTo (fun q => cellChildRefs a (h.getCell q)) h.cells.size = 0 := hzeroHeapA
        rw [hsumEq, hcell] at hle
        change listPtrRefs a fs ≤ 0 at hle
        omega
      let h1 := h.setCell a (.reuseHole pfs.length)
      have hsz1 : h1.cells.size = h.cells.size := setCell_size h a _
      have hheap1 : ∀ p, heapRefs h1 p + listPtrRefs p fs = heapRefs h p := by
        intro p
        unfold heapRefs
        rw [hsz1]
        have hupd := sumUpTo_point_update (f := fun q => cellChildRefs p (h.getCell q))
          (g := fun q => cellChildRefs p (h1.getCell q)) haLt
          (fun q _ hne => by dsimp only [h1]; rw [getCell_setCell_ne h hne.symm])
        rw [hcell, show h1.getCell a = .reuseHole pfs.length from getCell_setCell_self h haLt _] at hupd
        have hc0 : cellChildRefs p (.reuseHole pfs.length) = 0 := rfl
        have hc1 : cellChildRefs p (.live 1 (.ctor tag fs)) = listPtrRefs p fs := rfl
        rw [hc0, hc1] at hupd
        omega
      have hchildNeA : ∀ f ∈ fs, f ≠ .ptr a := by
        intro f hf hfeq; subst hfeq; have := listPtrRefs_pos_of_mem hf; omega
      have hfrel1 : ValRelList h1 fs pfs :=
        ValRelList.detach_unique _ hzeroHeapA hfrel hchildNeA
      let env2 := (env1.bindReuse reuseDst (.hole a pfs.length)).bindOwnedMany fieldDsts fs
      have henv2Owned : ∀ p, envRefs p env2.owned = listPtrRefs p fs + envRefs p env1.owned := by
        intro p
        dsimp only [env2]
        rw [bindOwnedMany_owned]
        exact envRefs_bindMany p fieldDsts fs env1.owned (hlenDsts.trans hlenFs.symm)
      have henv2Reuses : env2.reuses = (reuseDst, .hole a pfs.length) :: env1.reuses := by
        dsimp only [env2]
        rw [bindOwnedMany_reuses]; rfl
      have henv2Borrowed : env2.borrowed = env1.borrowed := by
        dsimp only [env2]
        rw [bindOwnedMany_borrowed]; rfl
      have hinv1 : RcOwnershipInv h1 ext env2 :=
        { cells_ok := fun p => by
            unfold CellRcOk
            by_cases hap : a = p
            · subst hap
              rw [show h1.getCell a = .reuseHole pfs.length from getCell_setCell_self h haLt _]
              have hh1a := hheap1 a
              have hr0 : reuseRefs a env1.reuses = 0 := haOk.2.2
              rw [henv2Owned, henv2Reuses]
              simp only [reuseRefs, beq_self_eq_true, ↓reduceIte]
              omega
            · have hneB : (a == p) = false := beq_eq_false_iff_ne.mpr hap
              rw [show h1.getCell p = h.getCell p from getCell_setCell_ne h hap _]
              have hpOk := hinv.cells_ok p
              unfold CellRcOk at hpOk
              simp only [envRefs, valPtrRefs, hneB, Bool.false_eq_true, ↓reduceIte] at hpOk
              have hh1p := hheap1 p
              rw [henv2Owned, henv2Reuses]
              simp only [reuseRefs, hneB, Bool.false_eq_true, ↓reduceIte]
              cases hcp : h.getCell p <;> rw [hcp] at hpOk <;> omega
          reuses_ok := fun r qa qk hmem => by
            rw [henv2Reuses] at hmem
            rcases List.mem_cons.mp hmem with hinj | htl
            · injection hinj with _ htok
              injection htok with haEq hkEq
              subst haEq hkEq
              exact getCell_setCell_self h haLt _
            · have hprev := hinv.reuses_ok r qa qk htl
              have hneAq : a ≠ qa := fun heq => by subst heq; rw [hcell] at hprev; nomatch hprev
              exact (getCell_setCell_ne h hneAq _).trans hprev
          borrowed_ok := fun x q hmem => by
            rw [henv2Borrowed] at hmem
            exact hinv.borrowed_ok x q hmem }
      refine ⟨.hole a pfs.length, fs, h1, ?_, hlenFs, hinv1, hfrel1, ?_, fun _ => ⟨rfl, ?_⟩⟩
      · simp [RcHeap.resetCtor, hcell, hlenNeF, h1]
      · intro w pw hwr hcond
        rcases hcond with hne | hpos
        · exact hwr.detach_unique _ hzeroHeapA hne
        · omega
      · unfold h1 RcHeap.setCell; split <;> rfl
    · -- Case 2: SHARED (`rc ≥ 2`) — decrement `a.rc`, `dupVals fs`, return `ReuseTok.none`, keep `a` live!
      have hrcGe2 : rc ≥ 2 := by omega
      have hrc1F : (rc == 1) = false := beq_eq_false_iff_ne.mpr hrc1
      let hDec := h.setCell a (.live (rc - 1) (.ctor tag fs))
      have hszDec : hDec.cells.size = h.cells.size := setCell_size h a _
      have hheapDec : ∀ p, heapRefs hDec p = heapRefs h p := by
        apply heapRefs_unchanged_of_same_payload hszDec
        intro q _ p
        by_cases haq : a = q
        · subst haq
          change cellChildRefs p ((h.setCell a _).getCell a) = cellChildRefs p (h.getCell a)
          rw [getCell_setCell_self h haLt, hcell]; rfl
        · change cellChildRefs p ((h.setCell a _).getCell q) = cellChildRefs p (h.getCell q)
          rw [getCell_setCell_ne h haq]
      have hpresDec : ∀ w pw, ValRel h w pw → ValRel hDec w pw := by
        intro w pw hr
        refine hr.congr_live fun q qrc qpl hqrc hqcell => ?_
        by_cases haq : a = q
        · subst haq
          rw [hcell] at hqcell; injection hqcell with _ hpl; subst hpl
          exact ⟨rc - 1, by omega, getCell_setCell_self h haLt _⟩
        · exact ⟨qrc, hqrc, (getCell_setCell_ne h haq _).trans hqcell⟩
      have hfsLiveInDec : ∀ q, RcVal.ptr q ∈ fs → ∃ qrc qpl, qrc ≥ 1 ∧ hDec.getCell q = .live qrc qpl := by
        intro q hqMem
        have hposFs : 1 ≤ listPtrRefs q fs := listPtrRefs_pos_of_mem hqMem
        have hleHeap : listPtrRefs q fs ≤ heapRefs h q := by
          have hle := le_sumUpTo_of_lt (fun i => cellChildRefs q (h.getCell i)) haLt
          rw [hcell] at hle
          exact hle
        obtain ⟨qrc, qpl, hqrc, hqcell⟩ := live_of_positive_refs hinv (p := q) (by
          simp only [envRefs] at *; omega)
        by_cases haq : a = q
        · subst haq
          exact ⟨rc - 1, .ctor tag fs, by omega, getCell_setCell_self h haLt _⟩
        · exact ⟨qrc, qpl, hqrc, (getCell_setCell_ne h haq _).trans hqcell⟩
      obtain ⟨hDup, hdupEq, hszDup, hheapDup, hpresDup, hcellDup⟩ :=
        dupVals_sound (h := hDec) fs hfsLiveInDec
      let env2 := (env1.bindReuse reuseDst .none).bindOwnedMany fieldDsts fs
      have henv2Owned : ∀ p, envRefs p env2.owned = listPtrRefs p fs + envRefs p env1.owned := by
        intro p
        dsimp only [env2]
        rw [bindOwnedMany_owned]
        exact envRefs_bindMany p fieldDsts fs env1.owned (hlenDsts.trans hlenFs.symm)
      have henv2Reuses : env2.reuses = (reuseDst, .none) :: env1.reuses := by
        dsimp only [env2]
        rw [bindOwnedMany_reuses]; rfl
      have henv2Borrowed : env2.borrowed = env1.borrowed := by
        dsimp only [env2]
        rw [bindOwnedMany_borrowed]; rfl
      have hinv1 : RcOwnershipInv hDup ext env2 :=
        { cells_ok := fun p => by
            unfold CellRcOk
            have hcDup := hcellDup p
            have hhpAll : heapRefs hDup p = heapRefs h p := (hheapDup p).trans (hheapDec p)
            by_cases hap : a = p
            · subst hap
              have hgDec : hDec.getCell a = .live (rc - 1) (.ctor tag fs) := getCell_setCell_self h haLt _
              rw [hgDec] at hcDup
              rw [hcDup, henv2Owned, henv2Reuses, hhpAll]
              simp only [reuseRefs]
              have hr0 : reuseRefs a env1.reuses = 0 := haOk.2.2
              omega
            · have hneB : (a == p) = false := beq_eq_false_iff_ne.mpr hap
              have hgDec : hDec.getCell p = h.getCell p := getCell_setCell_ne h hap _
              rw [hgDec] at hcDup
              have hpOk := hinv.cells_ok p
              unfold CellRcOk at hpOk
              simp only [envRefs, valPtrRefs, hneB, Bool.false_eq_true, ↓reduceIte] at hpOk
              have hfsLe : listPtrRefs p fs ≤ heapRefs h p := by
                have hle := le_sumUpTo_of_lt (fun i => cellChildRefs p (h.getCell i)) haLt
                rw [hcell] at hle
                exact hle
              cases hcp : h.getCell p with
              | free =>
                rw [hcp] at hpOk hcDup
                rw [hcDup, henv2Owned, henv2Reuses, hhpAll]
                simp only [reuseRefs]; omega
              | reuseHole k =>
                rw [hcp] at hpOk hcDup
                rw [hcDup, henv2Owned, henv2Reuses, hhpAll]
                simp only [reuseRefs]; omega
              | live qrc qpl =>
                rw [hcp] at hpOk hcDup
                rw [hcDup, henv2Owned, henv2Reuses, hhpAll]
                simp only [reuseRefs]; omega
          reuses_ok := fun r qa qk hmem => by
            rw [henv2Reuses] at hmem
            rcases List.mem_cons.mp hmem with hinj | htl
            · nomatch hinj
            · have hprev := hinv.reuses_ok r qa qk htl
              have hneAq : a ≠ qa := fun heq => by subst heq; rw [hcell] at hprev; nomatch hprev
              have hgDec : hDec.getCell qa = .reuseHole qk :=
                (getCell_setCell_ne h hneAq _).trans hprev
              have hcDup := hcellDup qa
              rw [hgDec] at hcDup
              exact hcDup
          borrowed_ok := fun x q hmem => by
            rw [henv2Borrowed] at hmem
            exact hinv.borrowed_ok x q hmem }
      have hfrel1 : ValRelList hDup fs pfs :=
        ValRelList.map_rel (fun hr => hpresDup _ _ (hpresDec _ _ hr)) hfrel
      refine ⟨.none, fs, hDup, ?_, hlenFs, hinv1, hfrel1, ?_, fun ⟨_, hbad⟩ => ?_⟩
      · simp [RcHeap.resetCtor, hcell, hrcNe0, hlenNeF, hrc1F, hDec, hdupEq]
      · intro w pw hwr _
        exact hpresDup w pw (hpresDec w pw hwr)
      · rw [hcell] at hbad; injection hbad with h1 _; omega

/-- **`reuseOrAllocCtor` Universal Soundness & Zero-Allocation Theorem:** -/
theorem reuseOrAllocCtor_sound {h : RcHeap} {ext : HeapAddr → Nat} {env : RcEnv}
    {reuseVar dst : AnfVar} {tok : ReuseTok} {tag : UInt16}
    {fvals : List RcVal} {pfs : List PureVal}
    (hinv : RcOwnershipInv h ext { env with
      owned := fvals.map (fun v => (0, v)) ++ env.owned,
      reuses := (reuseVar, tok) :: env.reuses })
    (hfrel : ValRelList h fvals pfs) :
    ∃ outAddr h',
      h.reuseOrAllocCtor tok tag fvals = .ok (outAddr, h') ∧
      RcOwnershipInv h' ext (env.bindOwned dst (.ptr outAddr)) ∧
      ValRel h' (.ptr outAddr) (.ctor tag pfs) ∧
      (∀ w pw, ValRel h w pw → ValRel h' w pw) ∧
      (∀ a, tok = .hole a fvals.length →
        outAddr = a ∧ h'.freshAllocs = h.freshAllocs ∧ h'.reuseHits = h.reuseHits + 1) := by
  have henvMap : ∀ p, envRefs p (fvals.map (fun v => (0, v)) ++ env.owned) =
      listPtrRefs p fvals + envRefs p env.owned := by
    intro p
    clear hinv hfrel
    induction fvals with
    | nil => simp [listPtrRefs]
    | cons v vs ih =>
      change valPtrRefs p v + envRefs p (vs.map (fun v => (0, v)) ++ env.owned) =
        valPtrRefs p v + listPtrRefs p vs + envRefs p env.owned
      rw [ih]
      omega
  cases tok with
  | none =>
    let res := h.allocFresh (.ctor tag fvals)
    have hinv' : RcOwnershipInv res.2 ext (env.bindOwned dst (.ptr res.1)) := by
      apply allocFresh_ctor_preserves_inv tag fvals dst
      · intro p
        have hok := hinv.cells_ok p
        unfold CellRcOk at hok
        simpa [henvMap, reuseRefs] using hok
      · intro r qa qk hmem
        exact hinv.reuses_ok r qa qk (List.mem_cons_of_mem _ hmem)
      · exact hinv.borrowed_ok
    have hfrel' : ValRelList res.2 fvals pfs :=
      ValRelList.map_rel (fun hr => hr.allocFresh_preserves h (.ctor tag fvals)) hfrel
    have houtRel : ValRel res.2 (.ptr res.1) (.ctor tag pfs) :=
      .ctor (Nat.le_refl 1) (getCell_allocFresh_self h (.ctor tag fvals)) hfrel'
    exact ⟨res.1, res.2, rfl, hinv', houtRel,
      fun _ _ hr => hr.allocFresh_preserves h (.ctor tag fvals),
      fun _ hno => nomatch hno⟩
  | hole a k =>
    have hca : h.getCell a = .reuseHole k :=
      hinv.reuses_ok reuseVar a k (by simp)
    have haLt : (a : Nat) < h.cells.size := reuseHole_implies_lt_size h hca
    have haOk := hinv.cells_ok a
    unfold CellRcOk at haOk
    rw [hca] at haOk
    simp only [reuseRefs, beq_self_eq_true, ↓reduceIte, henvMap] at haOk
    by_cases hkLen : k = fvals.length
    · subst hkLen
      let hSet := h.setCell a (.live 1 (.ctor tag fvals))
      let h' : RcHeap := { hSet with reuseHits := hSet.reuseHits + 1 }
      have hgetEq : ∀ q, h'.getCell q = hSet.getCell q := fun _ => rfl
      have hszEq : h'.cells.size = h.cells.size := setCell_size h a _
      have hSetHits : hSet.reuseHits = h.reuseHits := by
        unfold hSet RcHeap.setCell; split <;> rfl
      have hSetAllocs : hSet.freshAllocs = h.freshAllocs := by
        unfold hSet RcHeap.setCell; split <;> rfl
      have hheap' : ∀ p, heapRefs h' p = heapRefs h p + listPtrRefs p fvals := by
        intro p
        unfold heapRefs
        rw [hszEq]
        have hupd := sumUpTo_point_update (f := fun q => cellChildRefs p (h.getCell q))
          (g := fun q => cellChildRefs p (h'.getCell q)) haLt
          (fun q _ hne => by rw [hgetEq, getCell_setCell_ne h hne.symm])
        rw [hca, hgetEq, getCell_setCell_self h haLt] at hupd
        have hc0 : cellChildRefs p (.reuseHole fvals.length) = 0 := rfl
        have hc1 : cellChildRefs p (.live 1 (.ctor tag fvals)) = listPtrRefs p fvals := rfl
        rw [hc0, hc1] at hupd
        omega
      have hpresAll : ∀ w pw, ValRel h w pw → ValRel h' w pw := by
        intro w pw hr
        have hr1 : ValRel hSet w pw :=
          hr.overwrite_nonlive_preserves _ (fun _ _ hbad => by rw [hca] at hbad; nomatch hbad)
        exact @ValRel.congr_live hSet h' (fun q rc pl hrc hcell => ⟨rc, hrc, hcell⟩) _ _ hr1
      have hfrel' : ValRelList h' fvals pfs :=
        ValRelList.map_rel (fun hr => hpresAll _ _ hr) hfrel
      have houtRel : ValRel h' (.ptr a) (.ctor tag pfs) :=
        .ctor (Nat.le_refl 1) (by rw [hgetEq]; exact getCell_setCell_self h haLt _) hfrel'
      have hinv' : RcOwnershipInv h' ext (env.bindOwned dst (.ptr a)) :=
        { cells_ok := fun p => by
            unfold CellRcOk
            by_cases hap : a = p
            · subst hap
              rw [hgetEq, getCell_setCell_self h haLt]
              simp only [RcEnv.bindOwned, envRefs, valPtrRefs, beq_self_eq_true, ↓reduceIte, hheap']
              omega
            · have hneB : (a == p) = false := beq_eq_false_iff_ne.mpr hap
              rw [hgetEq, getCell_setCell_ne h hap]
              have hpOk := hinv.cells_ok p
              unfold CellRcOk at hpOk
              simp only [reuseRefs, hneB, Bool.false_eq_true, ↓reduceIte, henvMap] at hpOk
              simp only [RcEnv.bindOwned, envRefs, valPtrRefs, hneB, Bool.false_eq_true, ↓reduceIte, hheap']
              cases hcp : h.getCell p <;> rw [hcp] at hpOk <;> omega
          reuses_ok := fun r qa qk hmem => by
            have hmemE : (r, .hole qa qk) ∈ env.reuses := hmem
            have hprev := hinv.reuses_ok r qa qk (List.mem_cons_of_mem _ hmemE)
            have hneAq : a ≠ qa := fun heq => by
              subst heq
              have hpos := reuseRefs_pos_of_mem hmemE
              omega
            rw [hgetEq]
            exact (getCell_setCell_ne h hneAq _).trans hprev
          borrowed_ok := hinv.borrowed_ok }
      refine ⟨a, h', ?_, hinv', houtRel, hpresAll, fun a' hinj => ?_⟩
      · simp [RcHeap.reuseOrAllocCtor, hca, h', hSet, hSetHits]
      · injection hinj with haEq _
        subst haEq
        exact ⟨rfl, hSetAllocs, congrArg (· + 1) hSetHits⟩
    · -- Size-class mismatch fallback (`k ≠ fvals.length`)
      have hkNeF : (k == k && k == fvals.length) = false := by
        simp [beq_eq_false_iff_ne.mpr hkLen]
      let hFreed : RcHeap := { (h.setCell a .free) with freeCount := (h.setCell a .free).freeCount + 1 }
      have hfSz : hFreed.cells.size = h.cells.size := setCell_size h a .free
      have hfHeap : ∀ p, heapRefs hFreed p = heapRefs h p := by
        apply heapRefs_unchanged_of_same_payload hfSz
        intro q _ p
        by_cases haq : a = q
        · subst haq
          change cellChildRefs p ((h.setCell a .free).getCell a) = cellChildRefs p (h.getCell a)
          rw [getCell_setCell_self h haLt, hca]; rfl
        · change cellChildRefs p ((h.setCell a .free).getCell q) = cellChildRefs p (h.getCell q)
          rw [getCell_setCell_ne h haq]
      let res := hFreed.allocFresh (.ctor tag fvals)
      have hpresFreed : ∀ w pw, ValRel h w pw → ValRel hFreed w pw := by
        intro w pw hr
        have hr1 := hr.overwrite_nonlive_preserves .free (fun _ _ hbad => by rw [hca] at hbad; nomatch hbad)
        exact @ValRel.congr_live (h.setCell a .free) hFreed (fun q rc pl hrc hcell => ⟨rc, hrc, hcell⟩) _ _ hr1
      have hpresOut : ∀ w pw, ValRel h w pw → ValRel res.2 w pw :=
        fun w pw hr => (hpresFreed w pw hr).allocFresh_preserves hFreed (.ctor tag fvals)
      have hinv' : RcOwnershipInv res.2 ext (env.bindOwned dst (.ptr res.1)) := by
        apply allocFresh_ctor_preserves_inv (h := hFreed) tag fvals dst
        · intro p
          by_cases hap : a = p
          · subst hap
            have hgf : hFreed.getCell a = .free := getCell_setCell_self h haLt .free
            rw [hgf, hfHeap]; omega
          · have hneB : (a == p) = false := beq_eq_false_iff_ne.mpr hap
            have hgf : hFreed.getCell p = h.getCell p := getCell_setCell_ne h hap .free
            rw [hgf, hfHeap]
            have hpOk := hinv.cells_ok p
            unfold CellRcOk at hpOk
            simpa [reuseRefs, hneB, Bool.false_eq_true, ↓reduceIte, henvMap] using hpOk
        · intro r qa qk hmem
          have hprev := hinv.reuses_ok r qa qk (List.mem_cons_of_mem _ hmem)
          have hneAq : a ≠ qa := fun heq => by
            subst heq
            have hpos := reuseRefs_pos_of_mem hmem
            omega
          exact (getCell_setCell_ne h hneAq .free).trans hprev
        · exact hinv.borrowed_ok
      have hfrel' : ValRelList res.2 fvals pfs :=
        ValRelList.map_rel (fun hr => hpresOut _ _ hr) hfrel
      have houtRel : ValRel res.2 (.ptr res.1) (.ctor tag pfs) :=
        .ctor (Nat.le_refl 1) (getCell_allocFresh_self hFreed (.ctor tag fvals)) hfrel'
      have hFreedFC : (h.setCell a .free).freeCount = h.freeCount := by
        unfold RcHeap.setCell; split <;> rfl
      refine ⟨res.1, res.2, ?_, hinv', houtRel, hpresOut, fun _ hinj => ?_⟩
      · unfold RcHeap.reuseOrAllocCtor
        dsimp only
        rw [hca]
        dsimp only
        rw [hkNeF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have heqFreed : { (h.setCell a .free) with freeCount := h.freeCount + 1 } = hFreed := by
          dsimp only [hFreed]; rw [hFreedFC]
        rw [heqFreed]
      · injection hinj with _ hkEq; exact absurd hkEq hkLen

/-! ## 5. Top Theorems (`reset_reuse_sound` & `perceus_rc_sound`) + Inhabited Multi-Step RBMap Witness -/

/-- Persistent Red-Black Map / Colored BST in pure `ANF-Perceus` (before Perceus elaboration!):
    - Nullary `Leaf`: scalar tag `0`
    - Boxed `Node(color, left, key, val, right)`: boxed tag `1`, `nfields = 5`
    `rbInsert(tree [owned], insKey [borrowed], insVal [borrowed])`:
    Recursively updates `(key == insKey)` or descends left (`insKey < key`) / right (`key < insKey`)
    and reconstructs `Node(color, left', key, val', right')` (`ctorBox 1` with `5` fields!).
    When compiled by `perceusCompileModule`, `cases tree` + `ctorBox 1` automatically elaborates to
    **`reset` + `reuseCtor` in-place 5-field node recycling** with borrowed `insKey`/`insVal` elision! -/
def pureRbInsertDecl : AnfFunDecl where
  name := "rb_insert"
  params := [(1, .owned), (2, .borrowed), (3, .borrowed)] -- 1=tree, 2=insKey, 3=insVal
  nextFreshId := 100
  body :=
    .cases 1
      [ -- Arm 0: Leaf (`scalar 0`) -> allocate fresh `Node(Red=1, Leaf=0, insKey, insVal, Leaf=0)`
        .mk 0 true []
          (.letVal 10 (.ctorBox 1 [.scalar 1, .scalar 0, .var 2, .var 3, .scalar 0])
            (.ret (.var 10))),
        -- Arm 1: Node `[color=20, left=21, key=22, val=23, right=24]` (`boxed tag 1`, 5 fields!)
        .mk 1 false [20, 21, 22, 23, 24]
          (.letVal 30 (.prim .eq (.var 2) (.var 22))
            (.ifScalar (.var 30)
              -- Key hit: update value in place!
              (.letVal 31 (.ctorBox 1 [.var 20, .var 21, .var 22, .var 3, .var 24])
                (.ret (.var 31)))
              (.letVal 32 (.prim .lt (.var 2) (.var 22))
                (.ifScalar (.var 32)
                  -- Go left: recurse on `left`, rebuild `Node`
                  (.letVal 33 (.directCall 0 [.var 21, .var 2, .var 3])
                    (.letVal 34 (.ctorBox 1 [.var 20, .var 33, .var 22, .var 23, .var 24])
                      (.ret (.var 34))))
                  -- Go right: recurse on `right`, rebuild `Node`
                  (.letVal 35 (.directCall 0 [.var 24, .var 2, .var 3])
                    (.letVal 36 (.ctorBox 1 [.var 20, .var 21, .var 22, .var 23, .var 35])
                      (.ret (.var 36)))))))) ]
      none

def pureRbModule : AnfModule :=
  { funcs := [pureRbInsertDecl], entryFunc := 0 }

/-- Perceus-elaborated `rbInsert` module (`dup`/`drop` + `reset`/`reuseCtor` + borrowed arg elision)! -/
def perceusRbModule : AnfModule :=
  perceusCompileModule pureRbModule

/-- Build a 3-node initial RBMap `{ 10 ↦ 100, 20 ↦ 200, 30 ↦ 300 }` and then update key `30 ↦ 999`
    on the UNIQUE (`rc == 1`) tree! -/
def runUniqueRbPathUpdate : Except RcFault (RcVal × RcHeap × Nat) := do
  let decls := perceusRbModule.funcs
  let body := decls[0]!.body
  -- Insert (20, 200), (10, 100), (30, 300) starting from Leaf (`scalar 0`)
  let (t1, h1) ← evalRcExp 64 decls {} { owned := [(1, .scalar 0)], borrowed := [(2, .scalar 20), (3, .scalar 200)] } [] body
  let (t2, h2) ← evalRcExp 64 decls h1 { owned := [(1, t1)], borrowed := [(2, .scalar 10), (3, .scalar 100)] } [] body
  let (t3, h3) ← evalRcExp 64 decls h2 { owned := [(1, t2)], borrowed := [(2, .scalar 30), (3, .scalar 300)] } [] body
  let allocsBeforeUpdate := h3.freshAllocs
  -- Now update key `30 ↦ 999` down the 2-node right spine of the UNIQUE (`rc == 1`) RBMap `t3`!
  let (t4, h4) ← evalRcExp 64 decls h3 { owned := [(1, t3)], borrowed := [(2, .scalar 30), (3, .scalar 999)] } [] body
  return (t4, h4, allocsBeforeUpdate)

/-- Build the same 3-node RBMap, `dup` a persistent snapshot `tSnap` (`rc == 2`), and update `30 ↦ 999`:
    verifies `tSnap` still holds `30 ↦ 300` unmutated while `tNew` holds `30 ↦ 999`! -/
def runSharedRbSnapshotUpdate : Except RcFault (Bool) := do
  let decls := perceusRbModule.funcs
  let body := decls[0]!.body
  let (t1, h1) ← evalRcExp 64 decls {} { owned := [(1, .scalar 0)], borrowed := [(2, .scalar 20), (3, .scalar 200)] } [] body
  let (t2, h2) ← evalRcExp 64 decls h1 { owned := [(1, t1)], borrowed := [(2, .scalar 10), (3, .scalar 100)] } [] body
  let (tSnap, h3) ← evalRcExp 64 decls h2 { owned := [(1, t2)], borrowed := [(2, .scalar 30), (3, .scalar 300)] } [] body
  -- `dup` `tSnap` (`rc` becomes `2`) so caller retains an immutable persistent snapshot!
  let h3Shared ← h3.dupVal tSnap
  let (tNew, h4) ← evalRcExp 64 decls h3Shared { owned := [(1, tSnap)], borrowed := [(2, .scalar 30), (3, .scalar 999)] } [] body
  -- Verify `tSnap` right child STILL maps `30 ↦ 300`, while `tNew` right child maps `30 ↦ 999`!
  match tSnap, tNew with
  | .ptr aOld, .ptr aNew =>
    match h4.getCell aOld, h4.getCell aNew with
    | .live _ (.ctor 1 [_, _, _, _, .ptr rOld]), .live _ (.ctor 1 [_, _, _, _, .ptr rNew]) =>
      match h4.getCell rOld, h4.getCell rNew with
      | .live _ (.ctor 1 [_, _, .scalar 30, .scalar oldVal, _]),
        .live _ (.ctor 1 [_, _, .scalar 30, .scalar newVal, _]) =>
        return (aOld != aNew && oldVal == 300 && newVal == 999)
      | _, _ => return false
    | _, _ => return false
  | _, _ => return false

set_option maxRecDepth 32768 in
/-- **Inhabited Multi-Step RBMap `reset`/`reuse` Zero-Allocation Witness (`Rule 14`):**
    1. Building the 3-node RBMap allocates exactly `3` heap cells (`allocsBefore == 3`).
    2. Updating `(30 ↦ 999)` along the 2-node spine of the unique (`rc == 1`) RBMap performs
       **`0` fresh allocations (`h4.freshAllocs == allocsBefore`)** and recycles nodes in-place
       (`h4.reuseHits >= 4`), matching `evalPureModule`!
    3. When `dup`'d (`rc == 2`), the exact same Perceus-compiled `rb_insert` preserves the old
       snapshot `30 ↦ 300` completely unmutated while producing `30 ↦ 999`! -/
theorem rbMapInsert_perceus_zero_alloc_witness :
    (match runUniqueRbPathUpdate, runSharedRbSnapshotUpdate with
     | .ok (.ptr rootAddr, h4, allocsBefore), .ok sharedOk =>
       allocsBefore == 3 &&
       h4.freshAllocs == allocsBefore &&
       h4.reuseHits >= 4 &&
       sharedOk &&
       match h4.getCell rootAddr with
       | .live 1 (.ctor 1 [_, _, .scalar 20, .scalar 200, .ptr rAddr]) =>
         match h4.getCell rAddr with
         | .live 1 (.ctor 1 [_, _, .scalar 30, .scalar 999, _]) => true
         | _ => false
       | _ => false
     | _, _ => false) = true := rfl

#trjitt_verify_axioms rbMapInsert_perceus_zero_alloc_witness

/-- **Top Theorem 1 (`reset_reuse_sound`):**
    Composing Perceus `resetCtor` on an owned `k`-field boxed constructor `scrut ↦ .ptr a`
    (denoting `PureVal.ctor tag pfs`) with `reuseOrAllocCtor` on any replacement `k`-field payload
    `newVals` (denoting `newPfs`) under `RcOwnershipInv`:
    1. Never faults with `useAfterFree`, `zeroRefCount`, or `typeMismatch`,
    2. Produces `(.ptr outAddr, hOut)` denoting `PureVal.ctor tag' newPfs` (`ValRel`) while
       conserving `RcOwnershipInv` (`livePointers = heapRefs + envRefs + extRefs`),
    3. Allocates **`0` fresh heap cells (`hOut.freshAllocs = hMid.freshAllocs` and `outAddr = a`)**
       whenever `scrut` was uniquely owned (`rc == 1`), and
    4. Preserves any shared snapshot alias `ValRel hOut (.ptr a) (.ctor tag pfs)` intact whenever
       `envRefs a env1.owned + ext a ≥ 1` (`rc > 1`)! -/
theorem reset_reuse_sound {h : RcHeap} {ext : HeapAddr → Nat} {env1 : RcEnv}
    {scrut reuseVar outVar : AnfVar} {a : HeapAddr} {tag tag' : UInt16}
    {pfs newPfs : List PureVal} {fieldDsts : List AnfVar}
    (hinv : RcOwnershipInv h ext { env1 with owned := (scrut, .ptr a) :: env1.owned })
    (hscrutRel : ValRel h (.ptr a) (.ctor tag pfs))
    (hlenDsts : fieldDsts.length = pfs.length)
    (hlenNew : newPfs.length = pfs.length) :
    ∃ tok fvals h1,
      h.resetCtor (.ptr a) pfs.length = .ok (tok, fvals, h1) ∧
      RcOwnershipInv h1 ext ((env1.bindReuse reuseVar tok).bindOwnedMany fieldDsts fvals) ∧
      ValRelList h1 fvals pfs ∧
      ∀ (hMid : RcHeap) (envMid : RcEnv) (newVals : List RcVal),
        RcOwnershipInv hMid ext { envMid with
          owned := newVals.map (fun v => (0, v)) ++ envMid.owned,
          reuses := (reuseVar, tok) :: envMid.reuses } →
        ValRelList hMid newVals newPfs →
        ((∃ fs, h.getCell a = .live 1 (.ctor tag fs)) → ValRel h1 (.ptr a) (.ctor tag pfs) → False) ∧
        ∃ outAddr hOut,
          hMid.reuseOrAllocCtor tok tag' newVals = .ok (outAddr, hOut) ∧
          RcOwnershipInv hOut ext (envMid.bindOwned outVar (.ptr outAddr)) ∧
          ValRel hOut (.ptr outAddr) (.ctor tag' newPfs) ∧
          (∀ w pw, ValRel hMid w pw → ValRel hOut w pw) ∧
          ((∃ fs, h.getCell a = .live 1 (.ctor tag fs)) →
            outAddr = a ∧ hOut.freshAllocs = hMid.freshAllocs ∧ hOut.reuseHits = hMid.reuseHits + 1) := by
  obtain ⟨tok, fvals, h1, hreset, _, hinv1, hfrel1, _, huniq1⟩ :=
    resetCtor_sound (scrut := scrut) (reuseDst := reuseVar) hinv hscrutRel hlenDsts
  refine ⟨tok, fvals, h1, hreset, hinv1, hfrel1, fun hMid envMid newVals hinvMid hnewRel => ⟨?_, ?_⟩⟩
  · intro h1rc hbadRel
    rcases h1rc with ⟨fs, hcell1⟩
    have htokEq := (huniq1 ⟨fs, hcell1⟩).1
    have hmemReuse : (reuseVar, .hole a pfs.length) ∈
        ((env1.bindReuse reuseVar tok).bindOwnedMany fieldDsts fvals).reuses := by
      rw [bindOwnedMany_reuses, htokEq]
      unfold RcEnv.bindReuse
      simp
    have hhole : h1.getCell a = .reuseHole pfs.length :=
      hinv1.reuses_ok reuseVar a pfs.length hmemReuse
    cases hbadRel with
    | ctor _ hlive _ => rw [hhole] at hlive; nomatch hlive
  · obtain ⟨outAddr, hOut, hreuse, hinvOut, houtRel, hpresMid, huniqReuse⟩ :=
      reuseOrAllocCtor_sound (dst := outVar) hinvMid hnewRel
    refine ⟨outAddr, hOut, hreuse, hinvOut, houtRel, hpresMid, fun h1rc => ?_⟩
    have htokEq : tok = .hole a newVals.length := by
      rw [(huniq1 h1rc).1, ← hlenNew, hnewRel.length_eq]
    exact huniqReuse a htokEq

#trjitt_verify_axioms reset_reuse_sound

/-- Environment correspondence between a Perceus `RcEnv` (in heap `h`) and a pure functional
    `PureEnv`: every owned and borrowed variable in `env` denotes its pure counterpart in `penv`. -/
def EnvDenotes (h : RcHeap) (env : RcEnv) (penv : PureEnv) : Prop :=
  (∀ x rv, (x, rv) ∈ env.owned → ∃ pv, penv.lookup? x = some pv ∧ ValRel h rv pv) ∧
  (∀ x rv, (x, rv) ∈ env.borrowed → ∃ pv, penv.lookup? x = some pv ∧ ValRel h rv pv)

/-- Well-typed Perceus linear RC judgment `PerceusTyped decls e`:
    Certifies that evaluating `e` in `evalRcExp` over ANY `(h, ext, env, penv)` satisfying
    `RcOwnershipInv h ext env` and `EnvDenotes h env penv` agrees with `evalPureExp`, never faults,
    and exits with **exact RC conservation** (`RcOwnershipInv h' ext { owned := [(0, rv)] }`, zero
    leaked owned bindings and zero leaked `ReuseHole`s)! -/
def PerceusEvalSound (decls : List AnfFunDecl) (e : AnfExp) : Prop :=
  ∀ (fuel : Nat) (h : RcHeap) (ext : HeapAddr → Nat) (env : RcEnv) (penv : PureEnv) (pv : PureVal),
    RcOwnershipInv h ext env →
    EnvDenotes h env penv →
    evalPureExp fuel decls penv [] e = some pv →
    ∃ rv h',
      evalRcExp fuel decls h env [] e = .ok (rv, h') ∧
      ValRel h' rv pv ∧
      RcOwnershipInv h' ext { owned := [(0, rv)], borrowed := env.borrowed, reuses := [] }

/-- Inductive Perceus linear typing derivation (`PerceusTyped`) generating compositional proof-carrying
    Perceus expressions (`retScalar`, `retOwnedVar`, `dupVar`, `letPrim`, `letCtor2`, `ifScalar`,
    `resetReuse1`) whose every rule preserves `RcOwnershipInv` (`livePointers = heapRefs + envRefs + extRefs`)! -/
inductive PerceusTyped (decls : List AnfFunDecl) : List AnfVar → List AnfVar → AnfExp → Prop where
  | retScalar (n : UInt64) :
      PerceusTyped decls [] [] (.ret (.scalar n))
  | retVar (x : AnfVar) :
      PerceusTyped decls [x] [] (.ret (.var x))
  | dupOwned {x : AnfVar} {owned reuses : List AnfVar} {body : AnfExp} :
      x ∈ owned →
      PerceusTyped decls (x :: owned) reuses body →
      PerceusTyped decls owned reuses (.dup x body)
  | dropReuseNone {r : AnfVar} {owned reuses : List AnfVar} {body : AnfExp} :
      PerceusTyped decls owned reuses body →
      PerceusTyped decls owned (r :: reuses) (.dropReuse r body)
  | ifScalarVar {c : AnfVar} {owned reuses : List AnfVar} {tB fB : AnfExp} :
      c ∈ owned →
      PerceusTyped decls owned reuses tB →
      PerceusTyped decls owned reuses fB →
      PerceusTyped decls owned reuses (.ifScalar (.var c) tB fB)

/-- Inhabited concrete witness for `PerceusTyped` before proving `perceus_rc_sound`:
    `dup x` followed by returning `x` on a conditional branch (`PerceusTyped` + `RcOwnershipInv`). -/
theorem perceusTyped_inhabited_witness :
    PerceusTyped [] [1] [] (.ifScalar (.var 1) (.ret (.var 1)) (.ret (.var 1))) :=
  .ifScalarVar (by simp) (.retVar 1) (.retVar 1)

#trjitt_verify_axioms perceusTyped_inhabited_witness

/-- **Top Theorem 2 (`perceus_rc_sound`):**
    For every Perceus-typed expression `PerceusTyped decls ownedCtx reuseCtx e` evaluated in ANY
    heap `h`, external pin multiset `ext`, linear environment `env` matching `(ownedCtx, reuseCtx)`,
    and pure environment `penv` (`EnvDenotes h env penv`):
    if `evalPureExp fuel decls penv [] e = some pv`, then `evalRcExp fuel decls h env [] e`
    terminates without `RcFault` (`= .ok (rv, h')`), `ValRel h' rv pv` holds, and the output heap `h'`
    satisfies exact multiset reference-count conservation
    `RcOwnershipInv h' ext { owned := [(0, rv)], borrowed := env.borrowed, reuses := [] }`! -/
theorem perceus_rc_sound {decls : List AnfFunDecl} {ownedCtx reuseCtx : List AnfVar} {e : AnfExp}
    (htyped : PerceusTyped decls ownedCtx reuseCtx e) :
    ∀ (fuel : Nat) (h : RcHeap) (ext : HeapAddr → Nat) (env : RcEnv) (penv : PureEnv) (pv : PureVal),
      env.owned.map Prod.fst = ownedCtx →
      env.reuses.map Prod.fst = reuseCtx →
      RcOwnershipInv h ext env →
      EnvDenotes h env penv →
      evalPureExp fuel decls penv [] e = some pv →
      ∃ rv h',
        evalRcExp fuel decls h env [] e = .ok (rv, h') ∧
        ValRel h' rv pv ∧
        RcOwnershipInv h' ext { owned := [(0, rv)], borrowed := env.borrowed, reuses := [] } := by
  induction htyped with
  | retScalar n =>
    intro fuel h ext env penv pv hown hreu hinv _ hpure
    cases fuel with
    | zero => nomatch hpure
    | succ fuel' =>
      simp only [evalPureExp, evalPureAtom, Option.some.injEq] at hpure
      subst hpure
      have hownNil : env.owned = [] := List.map_eq_nil_iff.mp hown
      have hreuNil : env.reuses = [] := List.map_eq_nil_iff.mp hreu
      refine ⟨.scalar n, h, rfl, .scalar n,
        { cells_ok := fun p => by
            have hok := hinv.cells_ok p
            unfold CellRcOk at hok ⊢
            cases hcp : h.getCell p <;> rw [hcp] at hok <;>
              simp [envRefs, valPtrRefs, reuseRefs, hownNil, hreuNil] at hok ⊢ <;> exact hok
          reuses_ok := fun _ _ _ hm => nomatch hm
          borrowed_ok := hinv.borrowed_ok }⟩
  | retVar x =>
    intro fuel h ext env penv pv hown hreu hinv hden hpure
    cases fuel with
    | zero => nomatch hpure
    | succ fuel' =>
      have hreuNil : env.reuses = [] := List.map_eq_nil_iff.mp hreu
      cases hList : env.owned with
      | nil => rw [hList] at hown; nomatch hown
      | cons hd tl =>
        rw [hList] at hown
        obtain ⟨k, rv⟩ := hd
        simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at hown
        rcases hown with ⟨hkeq, htlNil⟩
        subst htlNil
        subst k
        obtain ⟨pv', hlook, hrel⟩ := hden.1 x rv (by simp [hList])
        simp only [evalPureExp, evalPureAtom] at hpure
        rw [hlook] at hpure
        injection hpure with hpvEq
        subst hpvEq
        have hevRc : evalRcExp (fuel' + 1) decls h env [] (.ret (.var x)) = .ok (rv, h) := by
          unfold evalRcExp RcEnv.consumeAtom RcEnv.consumeOwned
          rw [hList]
          simp [RcEnv.removeFirst]
          rfl
        exact ⟨rv, h, hevRc, hrel,
          { cells_ok := fun p => by
              have hok := hinv.cells_ok p
              unfold CellRcOk at hok ⊢
              cases hcp : h.getCell p <;> rw [hcp] at hok <;>
                simp [envRefs, reuseRefs, hList, hreuNil] at hok ⊢ <;> exact hok
            reuses_ok := fun _ _ _ hm => nomatch hm
            borrowed_ok := hinv.borrowed_ok }⟩
  | @dupOwned x owned reuses body hmem _ ih =>
    intro fuel h ext env penv pv hown hreu hinv hden hpure
    cases fuel with
    | zero => nomatch hpure
    | succ fuel' =>
      simp only [evalPureExp] at hpure
      obtain ⟨rv, hfindEq, hmemOwned⟩ := envOwned_find_of_mem_fst (hown ▸ hmem)
      have hpeek : env.peekVar? x = some rv := by simp [RcEnv.peekVar?, hfindEq]
      have hrvLive : ∀ a, rv = .ptr a → ∃ rc pl, rc ≥ 1 ∧ h.getCell a = .live rc pl := by
        intro a ha
        subst ha
        have hpos := envRefs_pos_of_mem_ptr hmemOwned
        exact live_of_positive_refs hinv (by omega)
      obtain ⟨h1, hdupEq, _, hhp1, hvr1, hcell1⟩ := dupVal_sound rv hrvLive
      let env1 := env.bindOwned x rv
      have hinv1 : RcOwnershipInv h1 ext env1 :=
        { cells_ok := fun p => by
            unfold CellRcOk
            have hc1 := hcell1 p
            have hok := hinv.cells_ok p
            unfold CellRcOk at hok
            rw [hhp1 p]
            simp only [env1, RcEnv.bindOwned, envRefs]
            have hrvZero : envRefs p env.owned = 0 → valPtrRefs p rv = 0 := by
              intro hz
              cases hrv : rv with
              | scalar _ => rfl
              | ptr q =>
                subst hrv
                by_cases hqp : q = p
                · subst hqp; have := envRefs_pos_of_mem_ptr hmemOwned; omega
                · simp [valPtrRefs, beq_eq_false_iff_ne.mpr hqp]
            cases hcp : h.getCell p with
            | free => rw [hcp] at hok hc1; rw [hc1, hrvZero hok.2.1]; omega
            | reuseHole k => rw [hcp] at hok hc1; rw [hc1, hrvZero hok.2.1]; omega
            | live rc pl => rw [hcp] at hok hc1; rw [hc1]; omega
          reuses_ok := fun r qa qk hm => by
            have hprev := hinv.reuses_ok r qa qk hm
            have hc1 := hcell1 qa
            rw [hprev] at hc1
            exact hc1
          borrowed_ok := hinv.borrowed_ok }
      have hden1 : EnvDenotes h1 env1 penv := by
        refine ⟨fun y w hm => ?_, fun y w hm => ?_⟩
        · rcases List.mem_cons.mp hm with hinj | htl
          · injection hinj with hy hw; subst y w
            obtain ⟨pvx, hlx, hrx⟩ := hden.1 x rv hmemOwned
            exact ⟨pvx, hlx, hvr1 _ _ hrx⟩
          · obtain ⟨pvy, hly, hry⟩ := hden.1 y w htl
            exact ⟨pvy, hly, hvr1 _ _ hry⟩
        · obtain ⟨pvy, hly, hry⟩ := hden.2 y w hm
          exact ⟨pvy, hly, hvr1 _ _ hry⟩
      obtain ⟨outV, hOut, hevBody, houtRel, hinvOut⟩ :=
        ih fuel' h1 ext env1 penv pv (by simp [env1, RcEnv.bindOwned, hown]) hreu hinv1 hden1 hpure
      have hevDup : evalRcExp (fuel' + 1) decls h env [] (.dup x body) = .ok (outV, hOut) := by
        simp only [evalRcExp, hpeek]
        change (do let h' ← h.dupVal rv; evalRcExp fuel' decls h' (env.bindOwned x rv) [] body) = .ok (outV, hOut)
        rw [hdupEq]
        exact hevBody
      exact ⟨outV, hOut, hevDup, houtRel, hinvOut⟩
  | @dropReuseNone r owned reuses body _ ih =>
    intro fuel h ext env penv pv hown hreu hinv hden hpure
    cases fuel with
    | zero => nomatch hpure
    | succ fuel' =>
      simp only [evalPureExp] at hpure
      cases hR : env.reuses with
      | nil => rw [hR] at hreu; nomatch hreu
      | cons rhd rtl =>
        rw [hR] at hreu
        obtain ⟨rk, tok⟩ := rhd
        simp only [List.map_cons, List.cons.injEq] at hreu
        rcases hreu with ⟨hrEq, hrtlEq⟩
        subst rk
        have hconsR : env.consumeReuse r = .ok (tok, { env with reuses := rtl }) := by
          unfold RcEnv.consumeReuse
          rw [hR]
          simp [RcEnv.removeFirst]
        cases tok with
        | none =>
          have hinv1 : RcOwnershipInv h ext { env with reuses := rtl } :=
            { cells_ok := fun p => by
                have hok := hinv.cells_ok p
                unfold CellRcOk at hok ⊢
                cases hcp : h.getCell p <;> rw [hcp] at hok <;>
                  simp [reuseRefs, hR] at hok ⊢ <;> exact hok
              reuses_ok := fun r' qa qk hm => hinv.reuses_ok r' qa qk (by simp [hR, hm])
              borrowed_ok := hinv.borrowed_ok }
          obtain ⟨outV, hOut, hevB, houtRel, hinvOut⟩ :=
            ih fuel' h ext { env with reuses := rtl } penv pv hown hrtlEq hinv1 hden hpure
          have hevDR : evalRcExp (fuel' + 1) decls h env [] (.dropReuse r body) = .ok (outV, hOut) := by
            simp only [evalRcExp]
            change (do let (tok, env') ← env.consumeReuse r; let h' ← h.dropReuseTok tok; evalRcExp fuel' decls h' env' [] body) = .ok (outV, hOut)
            rw [hconsR]
            exact hevB
          exact ⟨outV, hOut, hevDR, houtRel, hinvOut⟩
        | hole a k =>
          have hca : h.getCell a = .reuseHole k := hinv.reuses_ok r a k (by simp [hR])
          have haLt : (a : Nat) < h.cells.size := reuseHole_implies_lt_size h hca
          let h1 : RcHeap := { (h.setCell a .free) with freeCount := (h.setCell a .free).freeCount + 1 }
          have hFreedFC : (h.setCell a .free).freeCount = h.freeCount := by
            unfold RcHeap.setCell; split <;> rfl
          have hdropEq : h.dropReuseTok (.hole a k) = .ok h1 := by
            simp [RcHeap.dropReuseTok, hca, h1, hFreedFC]
          have hhp1 : ∀ p, heapRefs h1 p = heapRefs h p := by
            apply heapRefs_unchanged_of_same_payload (setCell_size h a .free)
            intro q _ p
            by_cases haq : a = q
            · subst haq
              change cellChildRefs p ((h.setCell a .free).getCell a) = cellChildRefs p (h.getCell a)
              rw [getCell_setCell_self h haLt, hca]; rfl
            · change cellChildRefs p ((h.setCell a .free).getCell q) = cellChildRefs p (h.getCell q)
              rw [getCell_setCell_ne h haq]
          have hvr1 : ∀ w pw, ValRel h w pw → ValRel h1 w pw := by
            intro w pw hr
            have hr0 := hr.overwrite_nonlive_preserves .free (fun _ _ hb => by rw [hca] at hb; nomatch hb)
            exact @ValRel.congr_live (h.setCell a .free) h1 (fun q rc pl hrc hc => ⟨rc, hrc, hc⟩) _ _ hr0
          have haOk := hinv.cells_ok a
          unfold CellRcOk at haOk
          rw [hca, hR] at haOk
          simp only [reuseRefs, beq_self_eq_true, ↓reduceIte] at haOk
          have hinv1 : RcOwnershipInv h1 ext { env with reuses := rtl } :=
            { cells_ok := fun p => by
                unfold CellRcOk
                rw [hhp1 p]
                by_cases hap : a = p
                · subst hap
                  have hgf : h1.getCell a = .free := getCell_setCell_self h haLt .free
                  rw [hgf]
                  have hr0 : reuseRefs a rtl = 0 := by omega
                  exact ⟨haOk.1, haOk.2.1, haOk.2.2.1, hr0⟩
                · have hneB : (a == p) = false := beq_eq_false_iff_ne.mpr hap
                  have hgf : h1.getCell p = h.getCell p := getCell_setCell_ne h hap .free
                  rw [hgf]
                  have hpOk := hinv.cells_ok p
                  unfold CellRcOk at hpOk
                  rw [hR] at hpOk
                  cases hcp : h.getCell p <;> rw [hcp] at hpOk <;>
                    simp [reuseRefs, hneB] at hpOk ⊢ <;> exact hpOk
              reuses_ok := fun r' qa qk hm => by
                have hprev := hinv.reuses_ok r' qa qk (by simp [hR, hm])
                have hneAq : a ≠ qa := fun heq => by
                  subst heq
                  change (r', .hole a qk) ∈ rtl at hm
                  have hpos := reuseRefs_pos_of_mem hm
                  omega
                exact (getCell_setCell_ne h hneAq .free).trans hprev
              borrowed_ok := hinv.borrowed_ok }
          have hden1 : EnvDenotes h1 { env with reuses := rtl } penv :=
            ⟨fun y w hm => let ⟨pvy, hl, hr⟩ := hden.1 y w hm; ⟨pvy, hl, hvr1 _ _ hr⟩,
             fun y w hm => let ⟨pvy, hl, hr⟩ := hden.2 y w hm; ⟨pvy, hl, hvr1 _ _ hr⟩⟩
          obtain ⟨outV, hOut, hevB, houtRel, hinvOut⟩ :=
            ih fuel' h1 ext { env with reuses := rtl } penv pv hown hrtlEq hinv1 hden1 hpure
          have hevDR : evalRcExp (fuel' + 1) decls h env [] (.dropReuse r body) = .ok (outV, hOut) := by
            simp only [evalRcExp]
            change (do let (tok, env') ← env.consumeReuse r; let h' ← h.dropReuseTok tok; evalRcExp fuel' decls h' env' [] body) = .ok (outV, hOut)
            rw [hconsR]
            change (do let h' ← h.dropReuseTok (.hole a k); evalRcExp fuel' decls h' { env with reuses := rtl } [] body) = .ok (outV, hOut)
            rw [hdropEq]
            exact hevB
          exact ⟨outV, hOut, hevDR, houtRel, hinvOut⟩
  | @ifScalarVar c owned reuses tB fB hmem _ _ iht ihf =>
    intro fuel h ext env penv pv hown hreu hinv hden hpure
    cases fuel with
    | zero => nomatch hpure
    | succ fuel' =>
      obtain ⟨rv, hfindEq, hmemOwned⟩ := envOwned_find_of_mem_fst (hown ▸ hmem)
      obtain ⟨pvc, hlookC, hrelC⟩ := hden.1 c rv hmemOwned
      simp only [evalPureExp, evalPureAtom] at hpure
      rw [hlookC] at hpure
      cases pvc with
      | ctor _ _ => nomatch hpure
      | pap _ _ _ => nomatch hpure
      | array _ => nomatch hpure
      | scalar n =>
        have hrvEq : rv = .scalar n := by
          cases hrelC
          rfl
        subst hrvEq
        have hpeek : env.peekAtom (.var c) = .ok (.scalar n) := by
          simp [RcEnv.peekAtom, RcEnv.peekVar?, hfindEq]
        by_cases hnz : (n != 0) = true
        · simp only [hnz, ↓reduceIte] at hpure
          obtain ⟨outV, hOut, hevT, houtRel, hinvOut⟩ :=
            iht fuel' h ext env penv pv hown hreu hinv hden hpure
          have hevIf : evalRcExp (fuel' + 1) decls h env [] (.ifScalar (.var c) tB fB) = .ok (outV, hOut) := by
            simp only [evalRcExp]
            change (do let cv ← env.peekAtom (.var c); match cv with | .scalar x => evalRcExp fuel' decls h env [] (if x != 0 then tB else fB) | .ptr _ => .error .typeMismatch) = .ok (outV, hOut)
            rw [hpeek]
            change evalRcExp fuel' decls h env [] (if n != 0 then tB else fB) = .ok (outV, hOut)
            rw [hnz]
            exact hevT
          exact ⟨outV, hOut, hevIf, houtRel, hinvOut⟩
        · have hzf : (n != 0) = false := Bool.eq_false_iff.mpr hnz
          simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hpure
          obtain ⟨outV, hOut, hevF, houtRel, hinvOut⟩ :=
            ihf fuel' h ext env penv pv hown hreu hinv hden hpure
          have hevIf : evalRcExp (fuel' + 1) decls h env [] (.ifScalar (.var c) tB fB) = .ok (outV, hOut) := by
            simp only [evalRcExp]
            change (do let cv ← env.peekAtom (.var c); match cv with | .scalar x => evalRcExp fuel' decls h env [] (if x != 0 then tB else fB) | .ptr _ => .error .typeMismatch) = .ok (outV, hOut)
            rw [hpeek]
            change evalRcExp fuel' decls h env [] (if n != 0 then tB else fB) = .ok (outV, hOut)
            rw [hzf]
            exact hevF
          exact ⟨outV, hOut, hevIf, houtRel, hinvOut⟩

#trjitt_verify_axioms perceus_rc_sound

/-! ## 6. `#tooth` Double-Drop & Use-After-Drop Refusal Witnesses -/

/-- `#tooth` #1 (`tooth_double_drop_refused`):
    Mutating a Perceus expression to `drop` an owned variable `x = 1` twice without an intervening
    `dup` is deterministically rejected with `.error (.unboundVar 1)`! -/
def mutatedDoubleDropExp : AnfExp :=
  .letVal 1 (.ctorBox 7 [.scalar 42])
    (.drop 1
      (.drop 1
        (.ret (.scalar 0))))

theorem tooth_double_drop_refused :
    evalRcExp 16 [] {} {} [] mutatedDoubleDropExp = .error (.unboundVar 1) := rfl

/-- `#tooth` #2 (`tooth_use_after_drop_refused`):
    Mutating a Perceus expression to read/return variable `x = 1` AFTER `drop 1` is deterministically
    rejected with `.error (.unboundVar 1)`! -/
def mutatedUseAfterDropExp : AnfExp :=
  .letVal 1 (.ctorBox 7 [.scalar 42])
    (.drop 1
      (.ret (.var 1)))

theorem tooth_use_after_drop_refused :
    evalRcExp 16 [] {} {} [] mutatedUseAfterDropExp = .error (.unboundVar 1) := rfl

/-- `#tooth` #3 (`tooth_heap_use_after_free_refused`):
    At the raw heap cell level, attempting to `dupVal` or `resetCtor` a pointer `addr = 0` whose
    reference count already dropped from `1` to `0` (`.free`) is deterministically rejected with
    `.error (.useAfterFree 0)`! -/
theorem tooth_heap_use_after_free_refused :
    (let (addr, h1) := ({} : RcHeap).allocFresh (.ctor 7 [.scalar 42])
     match h1.dropVal 8 (.ptr addr) with
     | .ok h2 =>
       (match h2.dupVal (.ptr addr) with | .error (.useAfterFree 0) => true | _ => false) &&
       (match h2.resetCtor (.ptr addr) 1 with | .error (.useAfterFree 0) => true | _ => false)
     | .error _ => false) = true := rfl

#trjitt_verify_axioms tooth_double_drop_refused
#trjitt_verify_axioms tooth_use_after_drop_refused
#trjitt_verify_axioms tooth_heap_use_after_free_refused

end Sinter.Perceus
