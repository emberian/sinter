/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Perceus.RcSound

/-!
# Translation validation for constructor ANF

Use `compile` for checked elaboration, or `checkPerceusModule` for an independently
produced candidate. The producer, validator and proofs all use the original
`AnfExp`, `evalPureExp` and `evalRcExp`. `checkPerceusModule_sound` and
`compile_sound` relate successful pure execution to the closed RC runner.

The validator checks the two programs together. The operational invariant accounts
for suspended callers (including their open holes) and for *all* live cells, even
ones with no direct reference from a register. A closed set containing the roots
must contain every live cell. This last clause rules out disconnected cycles.
-/
set_option autoImplicit false
namespace Sinter.Perceus.CheckPerceusSim

abbrev Counts := Nat → Nat
abbrev Holes := Nat → Nat → Nat
local instance {α β : Type} [Zero β] : Zero (α → β) := ⟨fun _ => 0⟩
local instance {α β : Type} [Add β] : Add (α → β) := ⟨fun f g i => f i + g i⟩
@[simp] private theorem addAt {α β : Type} [Add β] (f g : α → β) (x : α) :
    (f + g) x = f x + g x := rfl
@[simp] private theorem zeroAt {α β : Type} [Zero β] (x : α) : (0 : α → β) x = 0 := rfl
@[simp] private theorem cZero (f : Counts) : f + 0 = f := by funext i; simp
@[simp] private theorem hZero (f : Holes) : f + 0 = f := by funext i j; simp
@[simp] private theorem zCount (f : Counts) : 0 + f = f := by funext i; simp
@[simp] private theorem zHoles (f : Holes) : 0 + f = f := by funext i j; simp
private theorem assocC (x y z : Counts) : x + y + z = x + (y + z) := by
  funext i; simp [Nat.add_assoc]
private theorem assocH (x y z : Holes) : x + y + z = x + (y + z) := by
  funext i j; simp [Nat.add_assoc]
private theorem flipC (x y z : Counts) : x + (y + z) = y + (x + z) := by
  funext i; simp [Nat.add_left_comm]
private theorem flipH (x y z : Holes) : x + (y + z) = y + (x + z) := by
  funext i j; simp [Nat.add_left_comm]

def ref (v : RcVal) : Counts := fun a => valPtrRefs a v
def refs (vs : List RcVal) : Counts := fun a => listPtrRefs a vs
def owns (e : RcEnv) : Counts := fun a => envRefs a e.owned
def ticket : ReuseTok → Holes
  | .none => 0
  | .hole a k => fun b j => if a = b ∧ k = j then 1 else 0

def tickets : List (Nat × ReuseTok) → Holes
  | [] => 0
  | (_, t) :: ts => ticket t + tickets ts

def count : HeapCell → Nat
  | .live n _ => n
  | _ => 0

def holeAt : HeapCell → Nat → Nat
  | .reuseHole n, k => if n = k then 1 else 0
  | _, _ => 0

def Covers (S : Nat → Prop) (R : Counts) := ∀ p, 0 < R p → S p
def Closed (h : RcHeap) (S : Nat → Prop) :=
  ∀ a, S a → ∀ p, 0 < cellChildRefs p (h.getCell a) → S p

structure Balanced (h : RcHeap) (R : Counts) (T : Holes) : Prop where
  exactRC : ∀ p, count (h.getCell p) = heapRefs h p + R p
  positive : ∀ p n pl, h.getCell p = .live n pl → 0 < n
  holes : ∀ p k, holeAt (h.getCell p) k = T p k
  dag : ∀ S : Nat → Prop, (∀ a n pl, h.getCell a = .live n pl →
    (∀ b, 0 < cellChildRefs a (h.getCell b) → S b) → S a) →
    ∀ a n pl, h.getCell a = .live n pl → S a

def Pinned (R : Counts) (v : RcVal) := ∀ a, v = .ptr a → 0 < R a

def Frame (h g : RcHeap) (R : Counts) :=
  ∀ v p, ValRel h v p → Pinned R v → ValRel g v p

variable {h g : RcHeap} {R F : Counts} {T : Holes} {a : Nat} {pl : ObjPayload}
  {v : RcVal} {pv : PureVal} {vs : List RcVal} {ps : List PureVal}

theorem Frame.refl : Frame h h R := fun _ _ hr _ => hr

theorem Frame.left (hf : Frame h g (R + F)) : Frame h g R :=
  fun v p hr hp => hf v p hr fun i hi => Nat.add_pos_left (hp i hi) _

theorem Frame.right (hf : Frame h g (R + F)) : Frame h g F :=
  fun v p hr hp => hf v p hr fun i hi => Nat.add_pos_right _ (hp i hi)

theorem Frame.trans {j : RcHeap} (hf : Frame h g R) (hg : Frame g j R) : Frame h j R :=
  fun v p hr hp => hg v p (hf v p hr hp) hp

theorem pinRef (v : RcVal) : Pinned (ref v) v := by
  rintro a rfl
  simp [ref, valPtrRefs]

theorem refsCons (v : RcVal) (vs : List RcVal) : refs (v :: vs) = ref v + refs vs := rfl
theorem ownsBind (e : RcEnv) (x : Nat) (v : RcVal) :
    owns (e.bindOwned x v) = ref v + owns e := rfl

theorem Frame.list (hf : Frame h g (refs vs)) (hr : ValRelList h vs ps) :
    ValRelList g vs ps := by
  induction vs generalizing ps with
  | nil => cases hr; exact .nil
  | cons v vs ih =>
    cases hr with
    | cons hv ht =>
      rw [refsCons] at hf
      exact .cons (hf.left _ _ hv (pinRef v)) (ih hf.right ht)

private structure Edit (h g : RcHeap) (a : Nat) (old new : HeapCell) : Prop where
  before : h.getCell a = old
  after : g.getCell a = new
  same : ∀ p, a ≠ p → g.getCell p = h.getCell p
  edges : ∀ p, heapRefs g p + cellChildRefs p old = heapRefs h p + cellChildRefs p new

private theorem Edit.counters {c d : HeapCell} {j : RcHeap}
    (e : Edit h g a c d) (hc : j.cells = g.cells) : Edit h j a c d := by
  have eq : ∀ i, j.getCell i = g.getCell i := by intro i; simp [RcHeap.getCell, hc]
  refine ⟨e.before, (eq a).trans e.after, fun p hn => (eq p).trans (e.same p hn), ?_⟩
  intro p; simp only [heapRefs, hc, eq]; exact e.edges p

private theorem editSet {c : HeapCell} (hc : h.getCell a = c)
    (ha : a < h.cells.size) (d : HeapCell) : Edit h (h.setCell a d) a c d := by
  refine ⟨hc, getCell_setCell_self _ ha _, fun _ hn => getCell_setCell_ne h hn d, ?_⟩
  intro p
  unfold heapRefs
  rw [setCell_size]
  have hh := sumUpTo_point_update (f := fun i => cellChildRefs p (h.getCell i))
    (g := fun i => cellChildRefs p ((h.setCell a d).getCell i)) ha
    (fun i _ hn => by rw [getCell_setCell_ne h hn.symm])
  rwa [hc, getCell_setCell_self h ha] at hh

private theorem editPush (h : RcHeap) (pl : ObjPayload) :
    Edit h (h.allocFresh pl).2 h.cells.size .free (.live 1 pl) := by
  refine ⟨getCell_out_of_bounds h (Nat.lt_irrefl _), getCell_allocFresh_self _ _,
    fun _ hn => getCell_allocFresh_ne _ _ hn.symm, ?_⟩
  intro p
  unfold heapRefs
  rw [allocFresh_size, sumUpTo, getCell_allocFresh_self, cellChildRefs, Nat.add_zero]
  exact congrArg (· + _) (sumUpTo_congr fun i hi => by
    rw [getCell_allocFresh_ne _ _ (Nat.ne_of_lt hi)])

private theorem Edit.balance {c d : HeapCell} {U : Holes}
    (m : Edit h g a c d) (b : Balanced h R T)
    (pos : ∀ n q, d = .live n q → 0 < n)
    (delta : ∀ p, (if a = p then count d else 0) + cellChildRefs p c + R p =
      (if a = p then count c else 0) + cellChildRefs p d + F p)
    (tok : ∀ p k, (if a = p then holeAt d k else 0) + T p k =
      (if a = p then holeAt c k else 0) + U p k)
    (reach : ∀ S : Nat → Prop, (∀ i n q, g.getCell i = .live n q →
      (∀ y, 0 < cellChildRefs i (g.getCell y) → S y) → S i) →
      ∀ i n q, g.getCell i = .live n q → S i) :
    Balanced g F U := by
  refine ⟨?_, ?_, ?_, reach⟩
  · intro p
    have e := b.exactRC p
    have l := m.edges p
    have r := delta p
    by_cases hp : a = p
    · subst p; rw [m.before] at e; rw [m.after]; simp only [↓reduceIte] at r; omega
    · rw [m.same p hp]; simp only [hp, ↓reduceIte] at r; omega
  · intro p n q eq
    by_cases hp : a = p
    · subst p; rw [m.after] at eq; exact pos n q eq
    · rw [m.same p hp] at eq; exact b.positive _ _ _ eq
  · intro p k
    have e := b.holes p k
    have r := tok p k
    by_cases hp : a = p
    · subst p; rw [m.before] at e; rw [m.after]; simp only [↓reduceIte] at r; omega
    · rw [m.same p hp]; simp only [hp, ↓reduceIte] at r; omega

private theorem Edit.keep {c d : HeapCell} (m : Edit h g a c d)
    (hc : ∀ n q, c = .live n q → ∃ n', 0 < n' ∧ d = .live n' q) :
    ∀ w p, ValRel h w p → ValRel g w p := by
  intro w p hr
  apply hr.congr_live
  intro i n q hn eq
  by_cases hi : a = i
  · subst i; rw [m.before] at eq; rw [m.after]; exact hc _ _ eq
  · exact ⟨n, hn, (m.same i hi).trans eq⟩

private theorem Edit.changeCount {n m : Nat}
    (e : Edit h g a (.live n pl) (.live m pl)) (b : Balanced h R T) (hm : 0 < m)
    (delta : ∀ p, (if a = p then m else 0) + R p = (if a = p then n else 0) + F p)
    : Balanced g F T := by
  apply e.balance b (by rintro _ _ eq; cases eq; exact hm)
  · intro p; have := delta p; simp only [count, cellChildRefs]; omega
  · intro p k; rfl
  intro S step i j q eq
  have prev : ∀ x n' q', h.getCell x = .live n' q' →
      (∀ y, 0 < cellChildRefs x (h.getCell y) → S y) → S x := by
    intro x n' q' hx par
    have live : ∃ n' q', g.getCell x = .live n' q' := by
      by_cases ex : a = x
      · subst x; exact ⟨_, _, e.after⟩
      · exact ⟨_, _, (e.same _ ex).trans hx⟩
    obtain ⟨k, l, hk⟩ := live
    apply step _ _ _ hk
    intro y hy
    apply par y
    by_cases ey : a = y
    · subst y; rw [e.after] at hy; rw [e.before]; exact hy
    · rwa [e.same _ ey] at hy
  by_cases ei : a = i
  · subst i; exact b.dag S prev _ _ _ e.before
  · rw [e.same _ ei] at eq; exact b.dag S prev _ _ _ eq

theorem childBound (h : RcHeap) (p i : Nat) : cellChildRefs p (h.getCell i) ≤ heapRefs h p := by
  by_cases hi : i < h.cells.size
  · exact le_sumUpTo_of_lt (fun j => cellChildRefs p (h.getCell j)) hi
  · rw [getCell_out_of_bounds _ hi]; exact Nat.zero_le _

private theorem Edit.replace {c d : HeapCell} {U : Holes}
    (e : Edit h g a c d) (b : Balanced h R T)
    (pos : ∀ n q, d = .live n q → 0 < n)
    (root : count d ≤ F a)
    (delta : ∀ p, (if a = p then count d else 0) + cellChildRefs p c + R p =
      (if a = p then count c else 0) + cellChildRefs p d + F p)
    (tok : ∀ p k, (if a = p then holeAt d k else 0) + T p k =
      (if a = p then holeAt c k else 0) + U p k) :
    Balanced g F U := by
  apply e.balance b pos delta tok
  intro S step i j q eq
  have zero : heapRefs g a = 0 := by
    have hh := b.exactRC a
    rw [e.before] at hh
    have := e.edges a
    have dd := delta a
    simp only [↓reduceIte] at dd
    omega
  have sa : ∀ n l, g.getCell a = .live n l → S a := by
    intro n l hl
    apply step _ _ _ hl
    intro y hy
    have := childBound g a y
    omega
  by_cases ei : a = i
  · subst i; exact sa _ _ eq
  rw [e.same _ ei] at eq
  have claim : a = i ∨ S i := by
    apply b.dag (fun x => a = x ∨ S x) _ _ _ _ eq
    intro x n l hl prev
    by_cases ex : a = x
    · exact .inl ex
    right
    apply step _ _ _ ((e.same _ ex).trans hl)
    intro y hy
    by_cases ey : a = y
    · subst y
      rw [e.after] at hy
      cases d with
      | live _ _ => exact sa _ _ e.after
      | free | reuseHole => exact False.elim (Nat.lt_irrefl _ hy)
    rw [e.same _ ey] at hy
    exact (prev y hy).resolve_left ey
  exact claim.resolve_left ei

theorem Balanced.rooted (b : Balanced h R T) (S : Nat → Prop) (hs : Covers S R)
    (cl : Closed h S) : ∀ i n q, h.getCell i = .live n q → S i := by
  apply b.dag
  intro i n q hi prev
  have hp := b.positive _ _ _ hi
  have hh := b.exactRC i
  rw [hi, count] at hh
  by_cases hr : 0 < R i
  · exact hs i hr
  by_cases si : S i
  · exact si
  have none : heapRefs h i = 0 := by
    have hz : ∀ y, cellChildRefs i (h.getCell y) = 0 := by
      intro y
      apply Nat.eq_zero_of_not_pos
      intro pos
      exact si (cl y (prev y pos) i pos)
    unfold heapRefs
    generalize h.cells.size = m
    induction m with
    | zero => rfl
    | succ m ih => rw [sumUpTo, ih, hz, Nat.add_zero]
  omega

private theorem validPtr (hr : ValRel h (.ptr a) pv) :
    ∃ n pl, 0 < n ∧ h.getCell a = .live n pl := by
  cases hr <;> exact ⟨_, _, by assumption, by assumption⟩

abbrev Keeps (h g : RcHeap) := ∀ w p, ValRel h w p → ValRel g w p

theorem duplicate (b : Balanced h R T) (hr : ValRel h v pv) :
    ∃ g, h.dupVal v = .ok g ∧ Balanced g (ref v + R) T ∧ Keeps h g := by
  cases v with
  | scalar n => exact ⟨h, rfl, by change Balanced _ (0 + R) _; rwa [zCount], fun _ _ r => r⟩
  | ptr a =>
    obtain ⟨n, q, hn, he⟩ := validPtr hr
    have e := editSet he (live_implies_lt_size h he) (.live (n+1) q)
    refine ⟨_, ?_, e.changeCount b (by omega) ?_, e.keep ?_⟩
    · simp [RcHeap.dupVal, he, Nat.ne_of_gt hn]
    · intro p; by_cases ep : a = p <;> simp [ref, valPtrRefs, ep] <;> omega
    · rintro _ _ eq; cases eq; exact ⟨_, Nat.succ_pos _, rfl⟩

theorem duplicateMany (b : Balanced h R T) (hr : ValRelList h vs ps) :
    ∃ g, h.dupVals vs = .ok g ∧ Balanced g (refs vs + R) T ∧ Keeps h g := by
  induction vs generalizing h R ps with
  | nil => exact ⟨h, rfl, by change Balanced _ (0 + R) _; rwa [zCount], fun _ _ r => r⟩
  | cons v vs ih =>
    cases hr with
    | cons hv ht =>
      obtain ⟨j, hd, bj, kj⟩ := duplicate b hv
      obtain ⟨g, ds, bg, kg⟩ := ih bj (ht.map_rel (fun hr => kj _ _ hr))
      refine ⟨g, by rw [RcHeap.dupVals, hd]; exact ds, ?_, fun _ _ hr => kg _ _ (kj _ _ hr)⟩
      rwa [refsCons, assocC, flipC]

private theorem decrement {n : Nat} (b : Balanced h (ref (.ptr a) + R) T)
    (he : h.getCell a = .live n pl) (hn : 1 < n) :
    let g := h.setCell a (.live (n-1) pl)
    Balanced g R T ∧ Keeps h g := by
  have e := editSet he (live_implies_lt_size h he) (.live (n-1) pl)
  refine ⟨e.changeCount b (by omega) ?_, e.keep ?_⟩
  · intro p; by_cases ep : a = p <;> simp [ref, valPtrRefs, ep] <;> omega
  · rintro _ _ eq; cases eq; exact ⟨_, by omega, rfl⟩

private theorem detach (b : Balanced h (ref (.ptr a) + R) T)
    (he : h.getCell a = .live 1 pl) (d : HeapCell) (t : ReuseTok)
    (hdead : ∀ n q, d ≠ .live n q)
    (ht : ∀ i k, (if a = i then holeAt d k else 0) = ticket t i k) :
    let g := h.setCell a d
    Balanced g (refs pl.childVals + R) (ticket t + T) ∧
    Frame h g R ∧ ∀ ps, ValRelList h pl.childVals ps → ValRelList g pl.childVals ps := by
  have e := editSet he (live_implies_lt_size h he) d
  have eq := b.exactRC a
  simp [he, count, ref, valPtrRefs] at eq
  have hz : heapRefs h a = 0 := by omega
  have hc := childBound h a a
  rw [he] at hc
  have hn : ∀ x ∈ pl.childVals, x ≠ .ptr a := by
    change listPtrRefs a pl.childVals ≤ heapRefs h a at hc
    have ch : listPtrRefs a pl.childVals = 0 := by omega
    generalize pl.childVals = xs at ch ⊢
    clear hc
    induction xs with
    | nil => simp
    | cons u us ih =>
      simp only [listPtrRefs, Nat.add_eq_zero_iff] at ch
      rintro x hx rfl
      rcases List.mem_cons.mp hx with hu | hu
      · have := ch.1; rw [← hu] at this; simp [valPtrRefs] at this
      · exact ih ch.2 _ hu rfl
  have hd : count d = 0 ∧ ∀ p, cellChildRefs p d = 0 := by
    cases d with
    | live n q => exact (hdead n q rfl).elim
    | _ => exact ⟨rfl, fun _ => rfl⟩
  refine ⟨e.replace b (fun n q hj => (hdead n q hj).elim) (by rw [hd.1]; omega) ?_ ?_,
    fun w p hw hp => hw.detach_unique d hz (fun hh => by have := hp a hh; omega),
    fun _ hr => ValRelList.detach_unique _ hz hr hn⟩
  · intro p; rw [hd.1, hd.2]
    by_cases ep : a = p <;> simp [ep, ref, valPtrRefs, count, cellChildRefs, refs] <;> omega
  · intro p k; rw [ht]; simp [holeAt]

private theorem makeLive {c : HeapCell} {t : ReuseTok}
    (e : Edit h g a c (.live 1 pl))
    (b : Balanced h (refs pl.childVals + R) (ticket t + T))
    (hc : ∀ n q, c ≠ .live n q)
    (ht : ∀ i k, (if a = i then holeAt c k else 0) = ticket t i k) :
    Balanced g (ref (.ptr a) + R) T ∧ Keeps h g := by
  refine ⟨e.replace b (by rintro _ _ eq; cases eq; decide)
    (by simp [count, ref, valPtrRefs]) ?_ ?_, e.keep (fun n q eq => (hc n q eq).elim)⟩
  · intro p
    cases c with
    | live n q => exact (hc n q rfl).elim
    | _ => by_cases ep : a = p <;> simp [ep, ref, valPtrRefs, count, cellChildRefs, refs] <;> omega
  · intro p k; rw [ht]; simp [holeAt]

theorem allocate (b : Balanced h (refs pl.childVals + R) T) :
    let (i,g) := h.allocFresh pl
    Balanced g (ref (.ptr i) + R) T ∧ Keeps h g := by
  exact makeLive (t := .none) (editPush h pl) (by simpa [ticket] using b)
    (by simp) (by simp [holeAt, ticket])

theorem freeHole {t : ReuseTok} (b : Balanced h R (ticket t + T)) :
    ∃ g, h.dropReuseTok t = .ok g ∧ Balanced g R T ∧ Keeps h g := by
  cases t with
  | none => exact ⟨_, rfl, by simpa [ticket] using b, fun _ _ r => r⟩
  | hole a k =>
    have eq := b.holes a k
    have he : h.getCell a = .reuseHole k := by
      cases hq : h.getCell a <;> simp [hq, holeAt, ticket] at eq <;> try omega
      split at eq <;> first | omega | congr 1
    have e := (editSet he (reuseHole_implies_lt_size h he) .free).counters
      (j := { (h.setCell a .free) with freeCount := h.freeCount + 1 }) rfl
    refine ⟨{ (h.setCell a .free) with freeCount := h.freeCount + 1 },
      by simp [RcHeap.dropReuseTok, he],
      e.replace b (by simp) (Nat.zero_le _) ?_ ?_,
      e.keep (by simp)⟩
    · intro p; simp [count, cellChildRefs]
    · intro p j; by_cases ep : a = p <;> simp [ep, holeAt, ticket]

theorem reset {tag : UInt16} (b : Balanced h (ref v + R) T)
    (hr : ValRel h v (.ctor tag ps)) :
    ∃ t fs g, h.resetCtor v ps.length = .ok (t, fs, g) ∧
      Balanced g (refs fs + R) (ticket t + T) ∧ ValRelList g fs ps ∧ Frame h g R ∧
      (∀ i k, t = .hole i k → k = ps.length) := by
  cases hr with
  | @ctor a n _ fs _ hn he hfs =>
    have len := hfs.length_eq
    by_cases un : n = 1
    · subst n
      obtain ⟨bg, fg, rel⟩ := detach b he (.reuseHole ps.length) (.hole a ps.length)
        (by simp) (by intro i k; by_cases hi : a = i <;> simp [hi, holeAt, ticket])
      exact ⟨_, fs, _, by simp [RcHeap.resetCtor, he, len], bg, rel _ hfs, fg,
        by rintro _ _ eq; cases eq; rfl⟩
    · obtain ⟨bj, kj⟩ := decrement b he (by omega)
      obtain ⟨g, hd, bg, kg⟩ := duplicateMany bj (hfs.map_rel (fun hr => kj _ _ hr))
      refine ⟨.none, fs, g, ?_, by simpa [ticket] using bg,
        hfs.map_rel (fun hr => kg _ _ (kj _ _ hr)), fun _ _ hr _ => kg _ _ (kj _ _ hr),
        by intros; contradiction⟩
      simp [RcHeap.resetCtor, he, len, show n ≠ 0 by omega, un, hd]

theorem construct {t : ReuseTok} (tag : UInt16)
    (b : Balanced h (refs vs + R) (ticket t + T)) (hr : ValRelList h vs ps)
    (fit : ∀ i k, t = .hole i k → k = vs.length) :
    ∃ a g, h.reuseOrAllocCtor t tag vs = .ok (a, g) ∧
      Balanced g (ref (.ptr a) + R) T ∧ ValRel g (.ptr a) (.ctor tag ps) ∧ Keeps h g := by
  cases t with
  | none =>
    obtain ⟨bg, kg⟩ := allocate (pl := .ctor tag vs) (R := R) (T := T) (h := h)
      (by simpa [ticket, ObjPayload.childVals] using b)
    exact ⟨_, _, rfl, bg, .ctor (by decide) (getCell_allocFresh_self _ _)
      (hr.map_rel (fun hw => kg _ _ hw)), kg⟩
  | hole a k =>
    have eq := b.holes a k
    have he : h.getCell a = .reuseHole k := by
      cases hq : h.getCell a <;> simp [hq, holeAt, ticket] at eq <;> try omega
      split at eq <;> first | omega | congr 1
    have e := (editSet he (reuseHole_implies_lt_size h he) (.live 1 (.ctor tag vs))).counters
      (j := { (h.setCell a (.live 1 (.ctor tag vs))) with reuseHits := h.reuseHits + 1 }) rfl
    obtain ⟨bg, kg⟩ := makeLive (R := R) e b (by simp)
      (by intro i j; by_cases hi : a = i <;> simp [hi, holeAt, ticket])
    have hk := fit a k rfl
    exact ⟨a, { (h.setCell a (.live 1 (.ctor tag vs))) with reuseHits := h.reuseHits + 1 },
      by simp [RcHeap.reuseOrAllocCtor, he, hk], bg,
      .ctor (by decide) e.after (hr.map_rel (fun hw => kg _ _ hw)), kg⟩

def Eventually (P : Nat → Prop) := ∃ n, ∀ k ≥ n, P k

theorem Eventually.step {P Q : Nat → Prop} (hp : Eventually P) (f : ∀ k, P k → Q (k+1)) :
    Eventually Q := by
  obtain ⟨n, hn⟩ := hp
  refine ⟨n+1, ?_⟩
  rintro (_|k) hk
  · omega
  exact f k (hn k (by omega))

theorem Eventually.both {P Q : Nat → Prop} (hp : Eventually P) (hq : Eventually Q) :
    Eventually fun k => P k ∧ Q k := by
  obtain ⟨n, hn⟩ := hp
  obtain ⟨m, hm⟩ := hq
  exact ⟨n+m, fun k hk => ⟨hn k (by omega), hm k (by omega)⟩⟩

theorem Balanced.copy (b : Balanced h R T) (hc : g.cells = h.cells) : Balanced g R T := by
  have eq : g.getCell = h.getCell := by funext i; simp [RcHeap.getCell, hc]
  constructor
  · simpa only [heapRefs, eq, hc] using b.exactRC
  · rw [eq]; exact b.positive
  · rw [eq]; exact b.holes
  · rw [eq]; exact b.dag

theorem sameCells (hc : g.cells = h.cells) : Keeps h g := by
  intro w p hw
  apply hw.congr_live
  exact fun i n l hn he => ⟨n, hn, by simpa only [RcHeap.getCell, hc] using he⟩

def DropSpec (p : PureVal) : Prop :=
  ∀ {h R T v}, Balanced h (ref v + R) T → ValRel h v p →
    ∃ g, Eventually (fun k => h.dropVal k v = .ok g) ∧ Balanced g R T ∧ Frame h g R

private theorem dropList (b : Balanced h (refs vs + R) T) (hr : ValRelList h vs ps)
    (ih : ∀ p ∈ ps, DropSpec p) :
    ∃ g, Eventually (fun k => h.dropVals k vs = .ok g) ∧ Balanced g R T ∧ Frame h g R := by
  induction vs generalizing h ps with
  | nil =>
    change Balanced _ (0 + R) _ at b
    exact ⟨_, ⟨0, fun _ _ => rfl⟩, by rwa [zCount] at b, .refl⟩
  | cons v vs tl =>
    cases hr with
    | @cons _ p _ qs hv ht =>
      rw [refsCons, assocC] at b
      obtain ⟨j, hd, bj, fj⟩ := ih p (by simp) b hv
      obtain ⟨g, hg, bg, fg⟩ := tl bj (fj.left.list ht) (fun w hw => ih w (by simp [hw]))
      refine ⟨g, ?_, bg, fj.right.trans fg⟩
      obtain ⟨n, hn⟩ := hd.both hg
      refine ⟨n, fun k hk => ?_⟩
      dsimp only
      unfold RcHeap.dropVals
      rw [List.foldlM_cons, (hn k hk).1]
      exact (hn k hk).2

private theorem dropPtr {n : Nat} (b : Balanced h (ref (.ptr a) + R) T)
    (he : h.getCell a = .live n pl) (hr : ValRelList h pl.childVals ps)
    (ih : ∀ p ∈ ps, DropSpec p) :
    ∃ g, Eventually (fun k => h.dropVal k (.ptr a) = .ok g) ∧ Balanced g R T ∧ Frame h g R := by
  have hn := b.positive _ _ _ he
  by_cases un : n = 1
  · subst n
    obtain ⟨bj, fj, rel⟩ := detach b he .free .none (by simp) (by simp [holeAt, ticket])
    rw [ticket, zHoles] at bj
    let j := { (h.setCell a .free) with freeCount := h.freeCount + 1 }
    have copy := sameCells (h := h.setCell a .free) (g := j) rfl
    obtain ⟨g, hg, bg, fg⟩ := dropList (bj.copy (g := j) rfl)
      ((rel _ hr).map_rel (fun hw => copy _ _ hw)) ih
    refine ⟨g, hg.step ?_, bg, fun w p hw hp => fg w p (copy _ _ (fj w p hw hp)) hp⟩
    intro k hk
    simpa only [RcHeap.dropVal, he, beq_iff_eq, Nat.one_ne_zero, ↓reduceIte,
      RcHeap.dropVals, j] using hk
  · obtain ⟨bg, kg⟩ := decrement b he (by omega)
    refine ⟨_, ⟨1, ?_⟩, bg, fun _ _ hw _ => kg _ _ hw⟩
    rintro (_|k) hk
    · omega
    simp [RcHeap.dropVal, he, un, Nat.ne_of_gt hn]

theorem dropSound (p : PureVal) : DropSpec p := by
  induction p using WellFounded.induction (measure (fun p : PureVal => sizeOf p)).wf with
  | h p ih =>
    intro h R T v b hr
    cases hr with
    | scalar n =>
      change Balanced _ (0 + R) _ at b
      exact ⟨h, ⟨0, fun k _ => by cases k <;> rfl⟩, by rwa [zCount] at b, .refl⟩
    | ctor _ he hf | pap _ he hf | array _ he hf =>
      apply dropPtr b he hf
      intro q hq
      apply ih
      have := List.sizeOf_lt_of_mem hq
      show sizeOf q < sizeOf _
      simp <;> omega

/-! ## Linear contexts and structural comparison

A transient loan is readable by the initial sequence of duplications only.
Every other step expires it. Stable borrows are pinned outside the activation.
-/
abbrev Vars := List AnfVar
abbrev Params := List (AnfVar × BorrowMode)
abbrev Decls := List AnfFunDecl

structure Ctx where
  owned : Vars := []
  borrowed : Vars := []
  reuse : List (AnfVar × Nat) := []
  loans : Vars := []
  deriving Repr, Inhabited

def formal : Params → Ctx
  | [] => {}
  | (x,.owned) :: ps =>
    let c := formal ps
    { c with owned := x :: c.owned }
  | (x,.borrowed) :: ps =>
    let c := formal ps
    { c with borrowed := x :: c.borrowed }

structure Join where
  id : Nat
  args : Vars
  cap : Vars
  deriving Inhabited

abbrev Joins := List Join

def reserved (js : Joins) : Vars := js.flatMap (·.cap)
def capture (o : Vars) (js : Joins) (xs : Vars) (body : AnfExp) :=
  o.filter fun x => !xs.contains x && (expMentionsVar x body || (reserved js).contains x)

def Ctx.clear (c : Ctx) : Ctx := { c with loans := [] }
def Ctx.push (c : Ctx) (x : Nat) := { c with owned := x :: c.owned }
def Ctx.sub (c : Ctx) (x : Nat) := { c with owned := c.owned.erase x }
def Ctx.peek (c : Ctx) : AnfAtom → Bool
  | .scalar _ => true
  | .var x => decide (x ∈ c.owned ∨ x ∈ c.borrowed)

def Ctx.fresh (c : Ctx) (js : Joins) (xs : Vars) : Bool :=
  decide (xs.Nodup ∧ ∀ x ∈ xs, x ∉ c.owned ∧ x ∉ c.borrowed ∧ x ∉ reserved js)

def Ctx.take (c : Ctx) : AnfAtom → Option Ctx
  | .scalar _ => some c
  | .var x => if x ∈ c.owned then some (c.sub x) else none

def Ctx.takeAll (c : Ctx) : List AnfAtom → Option Ctx
  | [] => some c
  | x :: xs => (c.take x).bind fun d => d.takeAll xs

/-- A borrowed actual must still be available *after* all transfers. -/
def Ctx.call (c : Ctx) : Params → List AnfAtom → Option Ctx
  | [], [] => some c
  | (_,.owned) :: ps, a :: as => (c.take a).bind fun d => d.call ps as
  | (_,.borrowed) :: ps, a :: as =>
    (c.call ps as).bind fun d => if d.peek a then some d else none
  | _, _ => none

def Ctx.release (c : Ctx) (r : Nat) : Option (Nat × Ctx) :=
  (RcEnv.removeFirst r c.reuse).map fun (k,ts) => (k, { c with reuse := ts })

def Ctx.empty (c : Ctx) := decide (c.owned = [] ∧ c.reuse = [])

def Ctx.doneWith (c : Ctx) (a : AnfAtom) := (c.take a).any Ctx.empty
def Ctx.callTo (D : Decls) (c : Ctx) (i : Nat) (args : List AnfAtom) :=
  D[i]?.bind fun d => c.call d.params args

def eraseRhs : AnfRhs → AnfRhs
  | .reuseCtor _ t as => .ctorBox t as
  | r => r

def checkRhs (D : Decls) (c : Ctx) : AnfRhs → Option Ctx
  | .atom a => c.take a
  | .prim _ a b => if c.peek a && c.peek b then some c else none
  | .ctorBox _ as => c.takeAll as
  | .reuseCtor r _ as => (c.release r).bind fun (k,d) =>
    if k = as.length then d.takeAll as else none
  | .directCall i as => c.callTo D i as
  | _ => none

def joinCtx (b : Vars) (j : Join) : Ctx :=
  { owned := j.args.reverse ++ j.cap, borrowed := b }

def checkJump (c : Ctx) (js : Joins) (i : Nat) (as : List AnfAtom) : Bool :=
  (js.find? (fun j => j.id == i)).any fun j =>
    decide (j.args.length = as.length) &&
    (c.takeAll as).any fun d => decide (d.owned = j.cap ∧ d.reuse = [])

abbrev Next := Joins → Ctx → AnfExp → AnfExp → Bool

/-- Read exactly the consecutive projections of the matched payload. A match
supplies the exact arity that a bare sequence of projections cannot guarantee. -/
def projected (x i : Nat) : Nat → AnfExp → Option (Vars × AnfExp)
  | 0, e => some ([],e)
  | n+1, .letVal y (.projField z j) b =>
    if z = x ∧ i = j ∧ y ≠ x then
      (projected x (i+1) n b).map fun (ys,d) => (y::ys,d)
    else none
  | _, _ => none

def resetSource (x : Nat) (xs ys : Vars) (p : AnfExp) : Option AnfExp :=
  if xs = ys then some p else
    (projected x 0 xs.length p).bind fun (zs,d) => if ys = zs then some d else none

def checkArm (go : Next) (js : Joins) (c : Ctx) (x : Nat) (sc : Bool) (xs : Vars)
    (p r : AnfExp) : Bool :=
  c.fresh js xs &&
  match r with
  | .reset t y k ys body =>
    decide (sc = false ∧ y = x ∧ k = ys.length ∧ ys.length = xs.length ∧ x ∈ c.owned) &&
    c.fresh js ys && (resetSource x xs ys p).any fun d =>
      go js { c with owned := ys.reverse ++ c.owned.erase x,
                      reuse := (t,k) :: c.reuse, loans := [] } d body
  | _ => go js { c with loans := xs.reverse } p r

def checkAlts (go : Next) (js : Joins) (c : Ctx) (x : Nat) (hasDefault : Bool) :
    List AnfAlt → List AnfAlt → Bool
  | [], [] => true
  | .mk t sc xs b :: ps, .mk u s ys d :: rs =>
    decide (t = u ∧ sc = s ∧ xs = ys ∧ (hasDefault = true → sc = true)) &&
    checkArm go js c x sc xs b d && checkAlts go js c x hasDefault ps rs
  | _, _ => false

def checkDefault (go : Next) (js : Joins) (c : Ctx) : Option AnfExp → Option AnfExp → Bool
  | none, none => true
  | some p, some r => go js c.clear p r
  | _, _ => false

def checkLet (D : Decls) (go : Next) (js : Joins) (c : Ctx) (x : Nat)
    (rhs : AnfRhs) (b d : AnfExp) : Bool :=
  c.fresh js [x] &&
  match rhs with
  | .projField y _ => c.peek (.var y) && go js { c with loans := [x] } b d
  | _ => (checkRhs D c.clear rhs).any fun z => go js (z.push x) b d

/-- Lockstep erasure. Administrative instructions advance only the target.
A reset can implement either the implicit projections of the match or an
explicit sequence of projections from the same scrutinee, in field order. -/
def checkStep (D : Decls) (go : Next) (js : Joins) (c : Ctx) (p : AnfExp) :
    AnfExp → Bool
  | .dup x b =>
    decide (x ∈ c.owned ∨ x ∈ c.borrowed ∨ x ∈ c.loans) && go js (c.push x) p b
  | .drop x b => decide (x ∈ c.owned) && go js (c.clear.sub x) p b
  | .dropReuse r b => (c.clear.release r).any fun z => go js z.2 p b
  | .reset .. => false
  | .ret a => match p with
    | .ret u => decide (u = a) && c.doneWith a
    | _ => false
  | .letVal x rhs b => match p with
    | .letVal y s d => decide (y = x ∧ s = eraseRhs rhs) && checkLet D go js c x rhs d b
    | .tailCall i as => decide (rhs = .directCall i as) &&
      checkLet D go js c x rhs (.ret (.var x)) b
    | _ => false
  | .ifScalar a l r => match p with
    | .ifScalar u m n => decide (u = a) && c.peek a &&
      go js c.clear m l && go js c.clear n r
    | _ => false
  | .cases x alts d => match p with
    | .cases y bs f => decide (y = x) && c.peek (.var x) &&
      checkAlts go js c x f.isSome bs alts && checkDefault go js c f d
    | _ => false
  | .tailCall i as => match p with
    | .tailCall j bs => decide (j = i ∧ bs = as) && (c.clear.callTo D i as).any Ctx.empty
    | _ => false
  | .jp i xs d b => match p with
    | .jp j ys f e =>
      let l : Join := ⟨i, xs, capture c.owned js xs f⟩
      decide (j = i ∧ ys = xs ∧ i ∉ js.map Join.id) && c.fresh js xs &&
        go (l :: js) (joinCtx c.borrowed l) f d && go (l :: js) c.clear e b
    | _ => false
  | .jmp i as => match p with
    | .jmp j bs => decide (j = i ∧ bs = as) && checkJump c js i as
    | _ => false

def checkAt (D : Decls) : Nat → Next
  | 0 => fun _ _ _ _ => false
  | n+1 => checkStep D (checkAt D n)

mutual
def height : AnfExp → Nat
  | .letVal _ _ b | .dup _ b | .drop _ b | .dropReuse _ b | .reset _ _ _ _ b => height b + 1
  | .ifScalar _ l r | .jp _ _ l r => max (height l) (height r) + 1
  | .cases _ as d => max (altHeight as) (match d with | some e => height e | none => 0) + 1
  | _ => 1
def altHeight : List AnfAlt → Nat
  | [] => 0
  | .mk _ _ _ b :: as => max (height b) (altHeight as)
end

/-- Compare a pure expression and an RC expression under the given linear
context. Checking follows the target's structural height. There is no arbitrary
cutoff on expression depth or the number of occurrences of an owned name. -/
def checkPerceusExp (D : Decls) (c : Ctx) (p r : AnfExp) :=
  checkAt D (height r) [] c p r

def checkDecl (D : Decls) (p r : AnfFunDecl) : Bool :=
  decide (p.name = r.name ∧ p.params = r.params ∧ (p.params.map Prod.fst).Nodup) &&
  checkPerceusExp D (formal p.params) p.body r.body

def checkDecls (D : Decls) : Decls → Decls → Bool
  | [], [] => true
  | p :: ps, r :: rs => checkDecl D p r && checkDecls D ps rs
  | _, _ => false

def transferred (params : Params) : Params := params.map fun p => (p.1,.owned)
def actuals (params : Params) := params.map fun p => AnfAtom.var p.1

/-- When the entry itself has borrowed parameters, the initial references
belong to an external caller. Model it as an ordinary, separately checked
ANF call. Drop the caller's pins *after* the callee returns. -/
def entryCaller (i : Nat) (params : Params) : AnfExp :=
  let tmp := (params.map Prod.fst).foldl max 0 + 1
  .letVal tmp (.directCall i (actuals params))
    (prependDrops (formal params).borrowed (.ret (.var tmp)))

def checkEntry (p : AnfModule) (d : AnfFunDecl) : Bool :=
  if (formal d.params).borrowed = [] then true
  else checkPerceusExp p.funcs (formal (transferred d.params))
    (.tailCall p.entryFunc (actuals d.params)) (entryCaller p.entryFunc d.params)

/-- Check every declaration, including unreachable ones, with the same arities,
names and calling conventions. Source operands, tags, branches and destinations
are compared while consuming the RC instructions. -/
def checkPerceusModule (p r : AnfModule) : Bool :=
  decide (p.entryFunc = r.entryFunc) &&
  p.funcs[p.entryFunc]?.any (checkEntry p) &&
  checkDecls p.funcs p.funcs r.funcs

/-! ## Producer

Reserve outer roots at join definitions and keep them through intervening lets
and matches. Each incoming edge transfers exactly the declared multiset.
Tokens follow control flow until a matching constructor or a terminal edge.
-/
def atomVars (as : List AnfAtom) : Vars :=
  as.filterMap fun a => match a with | .var x => some x | _ => none

def callUses (D : Decls) (i : Nat) (as : List AnfAtom) : Vars × Vars :=
  match D[i]? with
  | none => (atomVars as, [])
  | some d => (d.params.zip as).foldr (fun item acc =>
    match item with
    | ((_, .owned), .var x) => (x :: acc.1, acc.2)
    | ((_, .borrowed), .var x) => (acc.1, x :: acc.2)
    | _ => acc) ([], [])

def uses (D : Decls) : AnfRhs → Vars × Vars
  | .atom a => (atomVars [a], [])
  | .ctorBox _ as | .reuseCtor _ _ as => (atomVars as, [])
  | .directCall i as => callUses D i as
  | _ => ([], [])

def minus (o xs : Vars) := xs.foldl List.erase o
def balance (o needs : Vars) (b : AnfExp) :=
  (minus needs o).foldr AnfExp.dup (prependDrops (minus o needs) b)

abbrev OpenTokens := List (Nat × Nat)
def finish (ts : OpenTokens) (b : AnfExp) : AnfExp :=
  ts.foldr (fun z => AnfExp.dropReuse z.1) b

def recycle (ts : OpenTokens) (rhs : AnfRhs) : AnfRhs × OpenTokens :=
  match rhs with
  | .ctorBox t as =>
    match ts.find? (fun z => z.2 == as.length) with
    | some z => (.reuseCtor z.1 t as, ts.erase z)
    | none => (rhs, ts)
  | _ => (rhs, ts)

def liveIn (js : Joins) (e : AnfExp) (x : Nat) :=
  (reserved js).contains x || expMentionsVar x e

def payload (js : Joins) (x : Nat) (xs : Vars) (b : AnfExp) : Vars × AnfExp :=
  match projected x 0 xs.length b with
  | some (ys,d) =>
    if xs != ys && !(xs.any (liveIn js d)) then (ys,d) else (xs,b)
  | none => (xs,b)

def elabAt (D : Decls) : Nat → Joins → Vars → OpenTokens → Nat → AnfExp → AnfExp
  | 0, _, _, _, _, e => e
  | n+1, js, o, ts, fresh, e =>
    let go := elabAt D n
    match e with
    | .ret a => finish ts (balance o (atomVars [a]) (.ret a))
    | .jmp i as =>
      let cap := ((js.find? (fun j => j.id == i)).map Join.cap).getD []
      finish ts (balance o (atomVars as ++ cap) (.jmp i as))
    | .tailCall i as =>
      let (move, loans) := callUses D i as
      let hold := o.filter loans.contains
      let result := if hold.isEmpty then AnfExp.tailCall i as else
        .letVal fresh (.directCall i as) (prependDrops hold (.ret (.var fresh)))
      finish ts (balance o (move ++ hold) result)
    | .letVal x s b =>
      let (r, rest) := recycle ts s
      let (move, loans) := uses D r
      let keep := o.filter (liveIn js b)
      let after := o.filter fun y => !keep.contains y &&
        (loans.contains y || (!move.contains y && rhsTouchesVar y r))
      let proj := match r with | .projField .. => true | _ => false
      let promote := proj && expMentionsVar x b
      let o' := if proj && !promote then keep else x :: keep
      let body := prependDrops after (go js o' rest fresh b)
      balance o (move ++ keep ++ after) (.letVal x r (if promote then .dup x body else body))
    | .ifScalar a l r => .ifScalar a (go js o ts fresh l) (go js o ts fresh r)
    | .jp i xs d b =>
      let cap := capture o js xs d
      let next := (⟨i,xs,cap⟩ : Join) :: js
      .jp i xs (go next (xs.reverse ++ cap) [] fresh d) (go next o ts fresh b)
    | .cases x as d =>
      .cases x (as.map fun
        | .mk t sc xs b =>
          let (ys,d) := payload js x xs b
          if !sc && o.contains x && !liveIn js d x then
            .mk t sc xs (.reset fresh x xs.length ys
              (go js (ys.reverse ++ o.erase x) ((fresh,xs.length) :: ts) (fresh+1) d))
          else
            let promote := xs.filter (fun y => expMentionsVar y b)
            .mk t sc xs (promote.foldr AnfExp.dup (go js (promote.reverse ++ o) ts fresh b)))
        (d.map (go js o ts fresh))
    | _ => e

mutual
def maxBinder : AnfExp → Nat
  | .letVal x _ b => max x (maxBinder b)
  | .ifScalar _ l r => max (maxBinder l) (maxBinder r)
  | .jp _ xs d b => xs.foldl max (max (maxBinder d) (maxBinder b))
  | .cases _ as d => max (altBinder as) (match d with | some e => maxBinder e | none => 0)
  | _ => 0
def altBinder : List AnfAlt → Nat
  | [] => 0
  | .mk _ _ xs b :: as => xs.foldl max (max (maxBinder b) (altBinder as))
end

/-- Produce a candidate for pure constructor ANF. The source may be malformed
or use unsupported operations. Use `compile` to validate before execution. -/
def elabPerceusSafe (m : AnfModule) : AnfModule :=
  { m with funcs := m.funcs.map fun d =>
    let fresh := max d.nextFreshId (((d.params.map Prod.fst).foldl max (maxBinder d.body)) + 1)
    let n := height d.body
    { d with body := elabAt m.funcs n [] (formal d.params).owned [] fresh d.body
             nextFreshId := fresh + n } }

/-- The producer is untrusted. This is the checked compilation entry point. -/
def compile (p : AnfModule) : Option AnfModule :=
  let r := elabPerceusSafe p
  if checkPerceusModule p r then some r else none

/-! ## Executable regression tests -/

def tailCallBorrowMod : AnfModule :=
  let callee : AnfFunDecl := { name := "callee", params := [(1, .owned), (2, .borrowed)], body := .ret (.var 1) }
  let caller : AnfFunDecl := { name := "caller", params := [(1, .owned), (2, .owned)], body := .tailCall 0 [.var 1, .var 2] }
  { funcs := [callee, caller], entryFunc := 1 }

def jpFreeOwnedMod : AnfModule :=
  let main : AnfFunDecl := {
    name := "main", params := [(0, .owned)],
    body := .jp 1 [1] (.letVal 2 (.prim .add (.var 1) (.var 0)) (.ret (.var 2)))
              (.jmp 1 [.scalar 5]) }
  { funcs := [main], entryFunc := 0 }

def casesBorrowedFieldUafMod : AnfModule :=
  let consume : AnfFunDecl := { name := "consume", params := [(0, .owned)], body := .ret (.scalar 0) }
  let main : AnfFunDecl := {
    name := "main", params := [],
    body := .letVal 1 (.ctorBox 1 [.scalar 42]) (
            .letVal 2 (.ctorBox 0 [.var 1]) (
            .cases 2 [.mk 0 false [3] (
              .letVal 4 (.directCall 0 [.var 2]) (
              .ret (.var 3)))] none)) }
  { funcs := [consume, main], entryFunc := 1 }

def run (m : AnfModule) (h : RcHeap) (e : RcEnv) :=
  let r := elabPerceusSafe m
  evalRcExp 48 r.funcs h e [] r.funcs[r.entryFunc]!.body

def accepted (p : AnfModule) := checkPerceusModule p (elabPerceusSafe p)

theorem tailCallBorrow_ok :
    accepted tailCallBorrowMod = true ∧
    evalPureModule 16 tailCallBorrowMod [.scalar 42, .scalar 99] = some (.scalar 42) ∧
    run tailCallBorrowMod {} { owned := [(1, .scalar 42), (2, .scalar 99)] } =
      .ok (.scalar 42, {}) := ⟨rfl, rfl, rfl⟩

theorem jpFreeOwned_ok :
    accepted jpFreeOwnedMod = true ∧
    evalPureModule 16 jpFreeOwnedMod [.scalar 37] = some (.scalar 42) ∧
    run jpFreeOwnedMod {} { owned := [(0, .scalar 37)] } = .ok (.scalar 42, {}) :=
  ⟨rfl, rfl, rfl⟩

theorem casesBorrowedField_ok :
    accepted casesBorrowedFieldUafMod = true ∧
    evalPureModule 16 casesBorrowedFieldUafMod [] = some (.ctor 1 [.scalar 42]) ∧
    run casesBorrowedFieldUafMod {} {} = .ok (.ptr 0,
      { cells := #[.live 1 (.ctor 1 [.scalar 42]), .free], freshAllocs := 2, freeCount := 1 }) :=
  ⟨rfl, rfl, rfl⟩

/-- Verifies that the production `Anf.perceusCompileModule` pass ITSELF (not just `elabPerceusSafe`)
    satisfies `checkPerceusModule` and exact leak-free `evalRcExp` on all three Round-1 Perceus fixes:
    (5a) borrowed tail-call demotion, (5b) outer owned capture across `.jp`/`.jmp`, and
    (5c) non-reset boxed `.cases` live-field `dup` before scrutinee consumption! -/
theorem perceusCompileModule_passes_all_three_rc_fixes :
    let rA := perceusCompileModule tailCallBorrowMod
    let rB := perceusCompileModule jpFreeOwnedMod
    let rC := perceusCompileModule casesBorrowedFieldUafMod
    checkPerceusModule tailCallBorrowMod rA = true ∧
    evalRcExp 48 rA.funcs {} { owned := [(1, .scalar 42), (2, .scalar 99)] } [] rA.funcs[rA.entryFunc]!.body =
      .ok (.scalar 42, {}) ∧
    checkPerceusModule jpFreeOwnedMod rB = true ∧
    evalRcExp 48 rB.funcs {} { owned := [(0, .scalar 37)] } [] rB.funcs[rB.entryFunc]!.body =
      .ok (.scalar 42, {}) ∧
    checkPerceusModule casesBorrowedFieldUafMod rC = true ∧
    evalRcExp 48 rC.funcs {} {} [] rC.funcs[rC.entryFunc]!.body = .ok (.ptr 0,
      { cells := #[.live 1 (.ctor 1 [.scalar 42]), .free], freshAllocs := 2, freeCount := 1 }) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

#trjitt_verify_axioms perceusCompileModule_passes_all_three_rc_fixes

def triple (b : AnfExp) : AnfModule :=
  { funcs := [{ name := "triple", params := [(0,.owned), (1,.owned), (2,.owned)], body := b }] }

def sharePair := triple (.letVal 3 (.ctorBox 7 [.var 0, .var 0, .var 1]) (.ret (.var 3)))

theorem sharePair_ok :
    accepted sharePair = true ∧
    (elabPerceusSafe sharePair).funcs[0]!.body =
      .dup 0 (.drop 2 (.letVal 3 (.ctorBox 7 [.var 0, .var 0, .var 1]) (.ret (.var 3)))) ∧
    evalPureModule 16 sharePair [.ctor 2 [], .scalar 4, .ctor 8 []] =
      some (.ctor 7 [.ctor 2 [], .ctor 2 [], .scalar 4]) ∧
    run sharePair { cells := #[.live 1 (.ctor 2 []), .live 1 (.ctor 8 [])] }
      { owned := [(0,.ptr 0), (1,.scalar 4), (2,.ptr 1)] } = .ok (.ptr 2,
        { cells := #[.live 2 (.ctor 2 []), .free, .live 1 (.ctor 7 [.ptr 0, .ptr 0, .scalar 4])],
          freshAllocs := 1, freeCount := 1 }) := ⟨rfl, rfl, rfl, rfl⟩

def mapPairs : AnfModule :=
  { funcs := [
    { name := "mapPairs", params := [(0,.owned)], body := .cases 0 [
      .mk 0 false [] (.ret (.scalar 0)),
      .mk 1 false [1,2]
        (.letVal 3 (.prim .add (.var 1) (.scalar 1))
          (.letVal 4 (.directCall 0 [.var 2])
            (.letVal 5 (.ctorBox 1 [.var 3,.var 4]) (.ret (.var 5)))))] none }] }

theorem mapPairs_ok :
    accepted mapPairs = true ∧
    evalPureModule 32 mapPairs [.ctor 1 [.scalar 5, .ctor 1 [.scalar 7, .ctor 0 []]]] =
      some (.ctor 1 [.scalar 6, .ctor 1 [.scalar 8, .scalar 0]]) ∧
    run mapPairs { cells := #[.live 1 (.ctor 0 []), .live 1 (.ctor 1 [.scalar 7, .ptr 0]),
        .live 1 (.ctor 1 [.scalar 5, .ptr 1])] } { owned := [(0,.ptr 2)] } =
      .ok (.ptr 2, { cells := #[.free, .live 1 (.ctor 1 [.scalar 8, .scalar 0]),
        .live 1 (.ctor 1 [.scalar 6, .ptr 1])], freshAllocs := 0, reuseHits := 2, freeCount := 1 }) :=
  ⟨rfl, rfl, rfl⟩

/-! ### #tooth — erasure-preserving mutations -/
theorem tooth_leak :
    checkPerceusModule (triple (.ret (.var 0)))
      (triple (.drop 1 (.ret (.var 0)))) = false := rfl

theorem tooth_double_drop :
    checkPerceusModule (triple (.ret (.var 0)))
      (triple (.drop 1 (.drop 1 (.drop 2 (.ret (.var 0)))))) = false := rfl

theorem tooth_missing_dup :
    checkPerceusModule sharePair
      (triple (.drop 2 (.letVal 3 (.ctorBox 7 [.var 0,.var 0,.var 1]) (.ret (.var 3))))) =
        false := rfl

def lateDup : AnfModule :=
  { funcs := [
    { name := "consume", params := [(0,.owned)], body := .drop 0 (.ret (.scalar 0)) },
    { name := "main", params := [], body :=
      .letVal 1 (.ctorBox 1 [.scalar 42]) (
      .letVal 2 (.ctorBox 0 [.var 1]) (
      .cases 2 [.mk 0 false [3] (
        .letVal 4 (.directCall 0 [.var 2]) (
          .drop 4 (.dup 3 (.ret (.var 3)))))] none)) }], entryFunc := 1 }

theorem tooth_late_dup :
    checkPerceusModule casesBorrowedFieldUafMod lateDup = false ∧
    evalRcExp 32 lateDup.funcs {} {} [] lateDup.funcs[1]!.body = .error (.useAfterFree 0) :=
  ⟨rfl, rfl⟩

/-! ## Runtime interpretation of the checker state -/
abbrev Store := Nat → RcVal
def bindings (s : Store) (xs : Vars) := xs.map fun x => (x,s x)
def put (s : Store) (x : Nat) (v : RcVal) : Store := fun y => if y = x then v else s y

def Fits (t : ReuseTok) (n : Nat) := ∀ i k, t = .hole i k → k = n
def Tokens : OpenTokens → List (Nat × ReuseTok) → Prop
  | [], [] => True
  | (x,k) :: ts, (y,t) :: us => x = y ∧ Fits t k ∧ Tokens ts us
  | _, _ => False

def Den (h : RcHeap) (pe : PureEnv) (x : Nat) (r : RcVal) :=
  ∃ p, pe.lookup? x = some p ∧ ValRel h r p

def Readable (c : Ctx) (x : Nat) := x ∈ c.owned ∨ x ∈ c.borrowed ∨ x ∈ c.loans

structure Match (h : RcHeap) (R : Counts) (pe : PureEnv) (s : Store) (c : Ctx) (e : RcEnv) :
    Prop where
  own : e.owned = bindings s c.owned
  tok : Tokens c.reuse e.reuses
  loan : ∀ x, x ∈ c.borrowed ∨ x ∈ c.loans →
    e.borrowed.find? (fun z => z.1 == x) = some (x,s x)
  pin : ∀ x ∈ c.borrowed, Pinned R (s x)
  den : ∀ x, Readable c x → Den h pe x (s x)

variable {s : Store} {pe : PureEnv} {c d : Ctx} {e z : RcEnv} {x : Nat} {u : AnfAtom}
  {as : List AnfAtom} {params : Params} {js : Joins} {D E : Decls}

private theorem bindings_mem (s : Store) {xs : Vars} (hx : x ∈ xs) :
    (x,s x) ∈ bindings s xs := List.mem_map.mpr ⟨_, hx, rfl⟩

private theorem removeBinding {xs : Vars} (s : Store) (hx : x ∈ xs) :
    RcEnv.removeFirst x (bindings s xs) = some (s x, bindings s (xs.erase x)) ∧
    ∀ p, envRefs p (bindings s xs) =
      valPtrRefs p (s x) + envRefs p (bindings s (xs.erase x)) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases he : y = x
    · subst y; simp [bindings, RcEnv.removeFirst, envRefs]
    · obtain ⟨rm, eq⟩ := ih ((List.mem_cons.mp hx).resolve_left (Ne.symm he))
      simp only [bindings, List.map_cons, RcEnv.removeFirst, List.erase_cons,
        beq_eq_false_iff_ne.mpr he, Bool.false_eq_true, ↓reduceIte, envRefs] at *
      rw [rm]
      exact ⟨rfl, fun p => by rw [eq p, Nat.add_left_comm]⟩

theorem Match.peekVar (m : Match h R pe s c e) (hx : Readable c x) :
    e.peekVar? x = some (s x) := by
  unfold RcEnv.peekVar?
  rw [m.own]
  cases eq : (bindings s c.owned).find? (fun p => p.1 == x) with
  | none =>
    have hn : x ∉ c.owned := by
      intro hin
      obtain ⟨w, hw, _⟩ := envOwned_find_of_mem_fst (ow := bindings s c.owned)
        (x := x) (by simpa [bindings, Function.comp_def] using hin)
      rw [eq] at hw; contradiction
    rw [m.loan _ (hx.resolve_left hn)]
  | some q =>
    have hm := List.mem_of_find?_eq_some eq
    have hs := List.find?_some eq
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hm
    simp at hs; subst y; rfl

theorem Match.root (m : Match h R pe s c e) (hx : x ∈ c.owned ∨ x ∈ c.borrowed) :
    Pinned (owns e + R) (s x) := by
  intro i eq
  rcases hx with hx | hx
  · have hm := bindings_mem s hx
    rw [eq, ← m.own] at hm
    exact Nat.add_pos_left (envRefs_pos_of_mem_ptr hm) _
  · exact Nat.add_pos_right _ (m.pin x hx i eq)

theorem Match.clear (m : Match h R pe s c e) : Match h R pe s c.clear e :=
  ⟨m.own, m.tok, fun x hx => m.loan x (hx.imp_right (fun hm => nomatch hm)), m.pin,
    fun x hx => m.den x (hx.imp_right (fun hy => hy.imp_right (fun hm => nomatch hm)))⟩

theorem Match.move (m : Match h R pe s c e) (f : Frame h g (owns e + R))
    (hl : c.loans = []) : Match g R pe s c e := by
  refine ⟨m.own, m.tok, m.loan, m.pin, ?_⟩
  intro x hx
  obtain ⟨p, hp, hv⟩ := m.den x hx
  exact ⟨_, hp, f _ _ hv (m.root (by simpa [Readable, hl] using hx))⟩

theorem Match.keep (m : Match h R pe s c e) (f : Keeps h g) : Match g R pe s c e := by
  refine ⟨m.own, m.tok, m.loan, m.pin, ?_⟩
  intro x hx
  obtain ⟨p, hp, hv⟩ := m.den x hx
  exact ⟨_, hp, f _ _ hv⟩

theorem Match.dup (m : Match h R pe s c e) (hx : Readable c x) :
    Match h R pe s (c.push x) (e.bindOwned x (s x)) := by
  refine ⟨by simp [RcEnv.bindOwned, Ctx.push, m.own, bindings], m.tok, m.loan, m.pin, ?_⟩
  intro y hy
  simp only [Readable, Ctx.push, List.mem_cons] at hy
  rcases hy with (rfl | hy) | hy
  · exact m.den _ hx
  · exact m.den _ (.inl hy)
  · exact m.den _ (.inr hy)

def val (s : Store) : AnfAtom → RcVal
  | .scalar n => .scalar n
  | .var x => s x

theorem Match.read (m : Match h R pe s c e) (ha : c.peek u = true) :
    e.peekAtom u = .ok (val s u) ∧ Pinned (owns e + R) (val s u) ∧
    ∃ p, evalPureAtom pe u = some p ∧ ValRel h (val s u) p := by
  cases u with
  | scalar n => exact ⟨rfl, by intro i hi; contradiction, _, rfl, .scalar n⟩
  | var x =>
    simp only [Ctx.peek, decide_eq_true_eq] at ha
    have hx : Readable c x := ha.imp_right Or.inl
    exact ⟨by rw [RcEnv.peekAtom, m.peekVar hx]; rfl, m.root ha, m.den x hx⟩

structure Shrinks (c d : Ctx) : Prop where
  sub : d.owned ⊆ c.owned
  bor : d.borrowed = c.borrowed
  loans : d.loans = c.loans

theorem Shrinks.refl : Shrinks c c := ⟨fun _ h => h, rfl, rfl⟩
theorem Shrinks.trans {a : Ctx} (h : Shrinks c d) (k : Shrinks d a) : Shrinks c a :=
  ⟨fun _ hm => h.sub (k.sub hm), k.bor.trans h.bor, k.loans.trans h.loans⟩

theorem Match.consume (m : Match h R pe s c e) (hx : x ∈ c.owned) :
    ∃ z, e.consumeOwned x = .ok (s x,z) ∧ Match h R pe s (c.sub x) z ∧
      owns e = ref (s x) + owns z ∧ z.reuses = e.reuses := by
  obtain ⟨rm, eq⟩ := removeBinding s hx
  refine ⟨{ e with owned := bindings s (c.owned.erase x) }, by rw [RcEnv.consumeOwned, m.own, rm],
    ⟨rfl, m.tok, m.loan, m.pin, fun y hy => m.den y (hy.imp_left List.mem_of_mem_erase)⟩,
    ?_, rfl⟩
  funext p
  unfold owns
  rw [m.own]
  exact eq p

theorem Match.take (m : Match h R pe s c e) (hc : c.take u = some d) :
    ∃ z p, e.consumeAtom u = .ok (val s u,z) ∧ Match h R pe s d z ∧
      owns e = ref (val s u) + owns z ∧ z.reuses = e.reuses ∧ Shrinks c d ∧
      evalPureAtom pe u = some p ∧ ValRel h (val s u) p := by
  cases u with
  | scalar n =>
    simp [Ctx.take] at hc; subst d
    exact ⟨e, _, rfl, m, (zCount _).symm, rfl, .refl, rfl, .scalar n⟩
  | var x =>
    simp only [Ctx.take] at hc
    split at hc <;> simp_all only [Option.some.injEq, reduceCtorEq]
    rename_i hx
    subst d
    obtain ⟨z, h1,h2,h3,h4⟩ := m.consume hx
    obtain ⟨p, hp, hr⟩ := m.den x (.inl hx)
    exact ⟨z, p, h1,h2,h3,h4, ⟨fun _ hm => List.mem_of_mem_erase hm,rfl,rfl⟩,hp,hr⟩

theorem Match.takeAll (m : Match h R pe s c e) (hc : c.takeAll as = some d) :
    ∃ z vs ps, e.consumeAtoms as = .ok (vs,z) ∧ Match h R pe s d z ∧
      owns e = refs vs + owns z ∧ z.reuses = e.reuses ∧ Shrinks c d ∧
      evalPureAtoms pe as = some ps ∧ ValRelList h vs ps ∧ as.length = ps.length := by
  induction as generalizing c e with
  | nil =>
    simp [Ctx.takeAll] at hc; subst d
    exact ⟨e,[],[],rfl,m,(zCount _).symm,rfl,.refl,rfl,.nil,rfl⟩
  | cons a as ih =>
    simp only [Ctx.takeAll, Option.bind_eq_some_iff] at hc
    obtain ⟨c', h1,h2⟩ := hc
    obtain ⟨e', p, t, m', w, q, l, hp, rel⟩ := m.take h1
    obtain ⟨z, vs, ps, ts, mz, wz, qz, lz, hps, rels, len⟩ := ih m' h2
    refine ⟨z,_,_,?_,mz,?_,qz.trans q,l.trans lz,?_,.cons rel rels, by simp [len]⟩
    · simp [RcEnv.consumeAtoms, t, ts, Bind.bind, Except.bind]
    · rw [w,wz,refsCons,assocC]
    · rw [evalPureAtoms,hp,hps]

private theorem removeTok {r k : Nat} {ts us rest} (ht : Tokens ts us)
    (hr : RcEnv.removeFirst r ts = some (k,rest)) :
    ∃ t rem, RcEnv.removeFirst r us = some (t,rem) ∧ Fits t k ∧ Tokens rest rem ∧
      tickets us = ticket t + tickets rem := by
  induction ts generalizing us rest with
  | nil => cases hr
  | cons pair ts ih =>
    rcases pair with ⟨y,n⟩
    cases us with
    | nil => contradiction
    | cons item us =>
      rcases item with ⟨i,t⟩
      obtain ⟨rfl,fit,tl⟩ := ht
      by_cases hy : y = r
      · subst y; simp [RcEnv.removeFirst] at hr
        obtain ⟨rfl,rfl⟩ := hr
        exact ⟨_,_,by simp [RcEnv.removeFirst],fit,tl,rfl⟩
      · simp [RcEnv.removeFirst,hy] at hr
        cases eq : RcEnv.removeFirst r ts with
        | none => simp [eq] at hr
        | some pair =>
          rcases pair with ⟨m,rs⟩
          simp [eq] at hr
          obtain ⟨rfl,rfl⟩ := hr
          obtain ⟨w,rem,hrm,hw,hm,eqt⟩ := ih tl eq
          exact ⟨w, (y,t)::rem, by simp [RcEnv.removeFirst,hy,hrm],hw,
            ⟨rfl,fit,hm⟩, by rw [tickets,eqt,tickets,flipH]⟩

theorem Match.release {r k : Nat} (m : Match h R pe s c e) (hc : c.release r = some (k,d)) :
    ∃ t z, e.consumeReuse r = .ok (t,z) ∧ Match h R pe s d z ∧ Fits t k ∧
      tickets e.reuses = ticket t + tickets z.reuses ∧ owns e = owns z ∧ Shrinks c d := by
  simp only [Ctx.release, Option.map_eq_some_iff] at hc
  obtain ⟨⟨_,rest⟩,hr,eq⟩ := hc
  cases eq
  obtain ⟨t,rem,he,hf,ht,hw⟩ := removeTok m.tok hr
  exact ⟨t,{e with reuses := rem}, by rw [RcEnv.consumeReuse,he],
    ⟨m.own,ht,m.loan,m.pin,m.den⟩,hf,hw,rfl,⟨fun _ hm => hm,rfl,rfl⟩⟩

private theorem lookupBind (pe : PureEnv) (x y : Nat) (p : PureVal) :
    (pe.bind x p).lookup? y = if y = x then some p else pe.lookup? y := by
  by_cases he : y = x <;> simp [PureEnv.bind,PureEnv.lookup?,he,Ne.symm]

theorem lookupMany {xs : Vars} (ps : List PureVal) (pe : PureEnv) (hn : x ∉ xs) :
    (pe.bindMany xs ps).lookup? x = pe.lookup? x := by
  induction xs generalizing ps pe with
  | nil => cases ps <;> rfl
  | cons y ys ih =>
    cases ps with
    | nil => rfl
    | cons p ps =>
      simp at hn
      exact (ih ps (pe.bind y p) hn.2).trans (by rw [lookupBind, ite_eq_right hn.1])

theorem Match.relabel {qe : PureEnv} (m : Match h R pe s c e)
    (eq : ∀ y, Readable c y → qe.lookup? y = pe.lookup? y) : Match h R qe s c e := by
  refine ⟨m.own,m.tok,m.loan,m.pin,fun y hy => ?_⟩
  unfold Den; rw [eq y hy]; exact m.den y hy

private theorem Match.changeStore (m : Match h R pe s c e) (hn : ¬ Readable c x) (v : RcVal) :
    Match h R pe (put s x v) c e := by
  have same : ∀ i, Readable c i → put s x v i = s i := by
    intro i hi
    exact ite_eq_right (by rintro rfl; contradiction)
  refine ⟨?_,m.tok,?_,?_,?_⟩
  · rw [m.own]; exact List.map_congr_left (fun i hi => by rw [same i (.inl hi)])
  · intro i hi; rw [same i (.inr hi)]; exact m.loan i hi
  · intro i hi; rw [same i (.inr (.inl hi))]; exact m.pin i hi
  · intro i hi; rw [same i hi]; exact m.den i hi

theorem Match.bind (m : Match h R pe s c e) (hn : ¬ Readable c x) (hv : ValRel h v pv) :
    Match h R (pe.bind x pv) (put s x v) (c.push x) (e.bindOwned x v) := by
  have mm := (m.changeStore hn v).relabel (qe := pe.bind x pv) (by
    intro y hy; rw [lookupBind, ite_eq_right (by rintro rfl; contradiction)])
  refine ⟨by simp [RcEnv.bindOwned, Ctx.push, mm.own, bindings, put],
    mm.tok, mm.loan, mm.pin, ?_⟩
  intro y hy
  simp only [Readable, Ctx.push, List.mem_cons] at hy
  rcases hy with (rfl | hy) | hy
  · exact ⟨pv, by simp [lookupBind], by simpa [put] using hv⟩
  · exact mm.den _ (.inl hy)
  · exact mm.den _ (.inr hy)

def lend (e : RcEnv) (x : Nat) (v : RcVal) :=
  {e with borrowed := (x,v) :: e.borrowed}

theorem Match.lend (m : Match h R pe s c e) (hn : ¬ Readable c x) (hv : ValRel h v pv) :
    Match h R (pe.bind x pv) (put s x v) { c with loans := x :: c.loans } (lend e x v) := by
  have mm := (m.changeStore hn v).relabel (qe := pe.bind x pv) (by
    intro y hy; rw [lookupBind, ite_eq_right (by rintro rfl; contradiction)])
  refine ⟨mm.own, mm.tok, ?_, mm.pin, ?_⟩
  · intro y hy
    by_cases he : y = x
    · subst y; simp [CheckPerceusSim.lend, put]
    have hl := mm.loan y (hy.imp_right (fun hm => (List.mem_cons.mp hm).resolve_left he))
    simp [CheckPerceusSim.lend, Ne.symm he,hl]
  · intro y hy
    rcases hy with hy | hy | hy
    · exact mm.den _ (.inl hy)
    · exact mm.den _ (.inr (.inl hy))
    rcases List.mem_cons.mp hy with rfl | hm
    · exact ⟨pv, by simp [lookupBind], by simpa [put] using hv⟩
    · exact mm.den _ (.inr (.inr hm))

def lendMany (e : RcEnv) (xs : Vars) (vs : List RcVal) :=
  { e with borrowed := (xs.zip vs).foldl (fun acc pair => pair :: acc) e.borrowed }

theorem Match.many {xs : Vars} (m : Match h R pe s c e) (nd : xs.Nodup)
    (hn : ∀ x ∈ xs, ¬ Readable c x) (len : xs.length = ps.length) (hr : ValRelList h vs ps) :
    (∃ s', Match h R (pe.bindMany xs ps) s' { c with owned := xs.reverse ++ c.owned }
      (e.bindOwnedMany xs vs)) ∧
    (∃ s', Match h R (pe.bindMany xs ps) s' { c with loans := xs.reverse ++ c.loans }
      (lendMany e xs vs)) := by
  induction xs generalizing c e s pe vs ps with
  | nil =>
    cases hr with
    | nil => exact ⟨⟨_,m⟩,⟨_,m⟩⟩
    | cons => simp at len
  | cons x xs ih =>
    cases hr with
    | nil => simp at len
    | @cons v p vs ps hv ht =>
      simp only [List.nodup_cons] at nd
      simp at len
      have aux (i : Nat) (hi : i ∈ xs) : i ≠ x ∧ ¬ Readable c i :=
        ⟨by rintro rfl; exact nd.1 hi, hn i (List.mem_cons_of_mem _ hi)⟩
      have hx := hn x (by simp)
      have bo := (ih (m.bind hx hv) nd.2 (by
        intro i hi; have := aux i hi; simp [Readable, Ctx.push, this.1]; simpa [Readable] using this.2) len ht).1
      have bl := (ih (m.lend hx hv) nd.2 (by
        intro i hi; have := aux i hi; simp [Readable, this.1]; simpa [Readable] using this.2) len ht).2
      simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
      exact ⟨bo,bl⟩

theorem manyCounts {xs : Vars} (e : RcEnv) (hl : xs.length = vs.length) :
    owns (e.bindOwnedMany xs vs) = refs vs + owns e := by
  funext i
  unfold owns
  rw [bindOwnedMany_owned]; exact envRefs_bindMany i xs vs _ hl

theorem Match.empty (m : Match h R pe s c e) (he : c.empty = true) :
    owns e = 0 ∧ tickets e.reuses = 0 := by
  simp only [Ctx.empty, decide_eq_true_eq] at he
  have ht := m.tok
  rw [he.2] at ht
  constructor
  · funext i; unfold owns; rw [m.own,he.1]; rfl
  · cases hr : e.reuses <;> rw [hr] at ht
    · rfl
    · contradiction

private theorem formal_mem (xs : Params) (hx : Readable (formal xs) x) :
    x ∈ xs.map Prod.fst := by
  induction xs with
  | nil => simp [Readable,formal] at hx
  | cons y ys ih =>
    rcases y with ⟨v, b⟩
    cases b <;> simp only [formal,Readable,List.mem_cons] at hx <;>
      simp only [List.map_cons,List.mem_cons] <;>
      first
      | exact hx.elim (fun h => h.imp_right (fun h' => ih (.inl h'))) (fun h => .inr (ih (.inr h)))
      | rcases hx with hx | (hx | hx) | hx
        · exact .inr (ih (.inl hx))
        · exact .inl hx
        · exact .inr (ih (.inr (.inl hx)))
        · exact .inr (ih (.inr (.inr hx)))

@[simp] theorem formalLoans (xs : Params) : (formal xs).loans = [] := by
  induction xs with
  | nil => rfl
  | cons y ys ih => rcases y with ⟨_,b⟩; cases b <;> exact ih

@[simp] theorem formalReuse (xs : Params) : (formal xs).reuse = [] := by
  induction xs with
  | nil => rfl
  | cons y ys ih => rcases y with ⟨_,b⟩; cases b <;> exact ih

private theorem swapHead (xs : Vars) (hn : x ∉ xs) (ps : List PureVal) (p : PureVal) (y : Nat) :
    (PureEnv.bind (PureEnv.bindMany [] xs ps) x p).lookup? y =
    (PureEnv.bindMany [] (x::xs) (p::ps)).lookup? y := by
  change _ = (PureEnv.bindMany [(x,p)] xs ps).lookup? y
  rw [lookupBind]
  by_cases hy : y = x
  · subst y; rw [ite_eq_left rfl,lookupMany _ _ hn]; simp [PureEnv.lookup?,List.find?]
  rw [ite_eq_right hy]
  suffices ∀ (a b : PureEnv), a.lookup? y = b.lookup? y →
      (a.bindMany xs ps).lookup? y = (b.bindMany xs ps).lookup? y by
    apply this
    exact (show (PureEnv.bind [] x p).lookup? y = PureEnv.lookup? [] y by
      rw [lookupBind, ite_eq_right hy]).symm
  clear hn
  induction xs generalizing ps with
  | nil => intros; assumption
  | cons i is ih =>
    cases ps with
    | nil => intros; assumption
    | cons q qs =>
      intro a b eq; exact ih qs (a.bind i q) (b.bind i q) (by rw [lookupBind,lookupBind,eq])

abbrev initial (params : Params) (ps : List PureVal) :=
  PureEnv.bindMany [] (params.map Prod.fst) ps

theorem extendOwned (m : Match h R (initial params ps) s (formal params) e)
    (hn : x ∉ params.map Prod.fst) (hv : ValRel h v pv) :
    Match h R (initial ((x,.owned)::params) (pv::ps)) (put s x v)
      (formal ((x,.owned)::params)) (e.bindOwned x v) :=
  (m.bind (x := x) (fun hx => hn (formal_mem _ hx)) hv).relabel fun i _ =>
    (swapHead _ hn _ _ i).symm

theorem extendBorrow (m : Match h R (initial params ps) s (formal params) e)
    (hn : x ∉ params.map Prod.fst) (hv : ValRel h v pv) (hp : Pinned R v) :
    Match h R (initial ((x,.borrowed)::params) (pv::ps)) (put s x v)
      (formal ((x,.borrowed)::params)) (lend e x v) := by
  have l := (m.lend (x := x) (fun hx => hn (formal_mem _ hx)) hv).relabel
    (qe := initial ((x,.borrowed)::params) (pv::ps)) (fun i _ => (swapHead _ hn _ _ i).symm)
  refine ⟨l.own,l.tok,fun i hi => l.loan i ?_,?_,fun i hi => l.den i ?_⟩
  · simp only [formal, List.mem_cons] at hi ⊢; grind
  · intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · simpa [put] using hp
    · exact l.pin _ hi
  · simp only [Readable,formal,List.mem_cons] at hi ⊢; grind

private theorem matchNil (h : RcHeap) (R : Counts) :
    Match h R [] (fun _ => .scalar 0) {} {} :=
  ⟨rfl, trivial, by simp, by simp, by simp [Readable]⟩

theorem Match.prepare (m : Match h R pe s c e) (hc : c.call params as = some d)
    (nd : (params.map Prod.fst).Nodup) :
    ∃ ce z ps cs, prepareCallArgs e params as = .ok (ce,z) ∧
      Match h R pe s d z ∧ owns e = owns ce + owns z ∧ z.reuses = e.reuses ∧
      Shrinks c d ∧ evalPureAtoms pe as = some ps ∧
      Match h (owns z + R) (initial params ps) cs (formal params) ce ∧ ce.reuses = [] := by
  induction params generalizing c e as with
  | nil =>
    cases as with
    | nil =>
      simp [Ctx.call] at hc; subst d
      exact ⟨{}, e, [], _, rfl, m, (zCount _).symm, rfl, .refl, rfl, matchNil _ _, rfl⟩
    | cons => simp [Ctx.call] at hc
  | cons y ys ih =>
    rcases y with ⟨i,b⟩
    simp only [List.map_cons, List.nodup_cons] at nd
    cases as with
    | nil => cases b <;> simp [Ctx.call] at hc
    | cons a as =>
      cases b with
      | owned =>
        simp only [Ctx.call,Option.bind_eq_some_iff] at hc
        obtain ⟨u,ha,hl⟩ := hc
        obtain ⟨e',p,t,m',w,q,l,hp,hv⟩ := m.take ha
        obtain ⟨ce,z,ps,cs,tc,mz,wz,qz,lz,hps,mc,ts⟩ := ih m' hl nd.2
        refine ⟨_,z,_,_,?_,mz,?_,qz.trans q,l.trans lz,?_,extendOwned mc nd.1 hv,ts⟩
        · simp [prepareCallArgs,t,tc,Bind.bind,Except.bind]
        · rw [w,wz,ownsBind,assocC]
        · rw [evalPureAtoms,hp,hps]
      | borrowed =>
        simp only [Ctx.call,Option.bind_eq_some_iff] at hc
        obtain ⟨u,hl,ha⟩ := hc
        split at ha <;> simp at ha
        rename_i hk
        subst u
        obtain ⟨ce,z,ps,cs,tc,mz,wz,qz,lz,hps,mc,ts⟩ := ih m hl nd.2
        have ha : c.peek a = true := by
          cases a with
          | scalar => rfl
          | var x =>
            simp only [Ctx.peek,decide_eq_true_eq] at hk ⊢
            rw [lz.bor] at hk
            exact hk.imp_left (fun hi => lz.sub hi)
        obtain ⟨t,_,p,hp,hv⟩ := m.read ha
        have pin := (mz.read hk).2.1
        refine ⟨CheckPerceusSim.lend ce i (val s a),z,_,_,?_,mz,wz,qz,lz,?_,extendBorrow mc nd.1 hv pin,ts⟩
        · simp [prepareCallArgs,t,tc,Bind.bind,Except.bind,CheckPerceusSim.lend]
        · rw [evalPureAtoms,hp,hps]

/-! ## Operational contracts

The two fuel indices need not agree. The same output is obtained at every
sufficiently large target index. The continuation's roots and tickets are
abstract, so in particular a recursive call can run under a detached shell.
-/
def Bank (h : RcHeap) (R : Counts) (T : Holes) (e : RcEnv) :=
  Balanced h (owns e + R) (tickets e.reuses + T)

def Result (E : Decls) (rj : List RcJp) (r : AnfExp) (h : RcHeap) (e : RcEnv)
    (R : Counts) (T : Holes) (p : PureVal) :=
  ∃ v g, Eventually (fun k => evalRcExp k E h e rj r = .ok (v,g)) ∧
    ValRel g v p ∧ Balanced g (ref v + R) T ∧ Frame h g R

def Calls (D E : Decls) (n : Nat) :=
  ∀ {i : Nat} {pd : AnfFunDecl}, D[i]? = some pd →
    ∃ rd, E[i]? = some rd ∧ pd.params = rd.params ∧ (pd.params.map Prod.fst).Nodup ∧
    ∀ {ps : List PureVal} {pv : PureVal} {h R T s e},
      Match h R (initial pd.params ps) s (formal pd.params) e →
      Bank h R T e →
      evalPureExp n D (initial pd.params ps) [] pd.body = some pv →
      Result E [] rd.body h e R T pv

def RhsResult (E : Decls) (r : AnfRhs) (h : RcHeap) (e : RcEnv) (pe : PureEnv)
    (s : Store) (c d : Ctx) (R : Counts) (T : Holes) (p : PureVal) :=
  ∃ v g z, Eventually (fun k => evalRcRhs k E h e r = .ok (v,g,z)) ∧
    ValRel g v p ∧ Balanced g (ref v + (owns z + R)) (tickets z.reuses + T) ∧
    Frame h g R ∧ Match g R pe s d z ∧ Shrinks c d

variable {n : Nat} {pj : List PureJp} {rj : List RcJp} {p r : AnfExp}

private theorem callSound {i : Nat} {pd : AnfFunDecl}
    (calls : Calls D E n) (m : Match h R pe s c e) (b : Bank h R T e)
    (lo : c.loans = []) (hc : c.callTo D i as = some d)
    (hd : D[i]? = some pd) (ha : evalPureAtoms pe as = some ps)
    (ev : evalPureExp n D (initial pd.params ps) [] pd.body = some pv) :
    ∃ rd ce z, E[i]? = some rd ∧ prepareCallArgs e rd.params as = .ok (ce,z) ∧
      Shrinks c d ∧ ∃ v g, Eventually (fun k => evalRcExp k E h ce [] rd.body = .ok (v,g)) ∧
      ValRel g v pv ∧ Balanced g (ref v + (owns z + R)) (tickets z.reuses + T) ∧
      Frame h g R ∧ Match g R pe s d z := by
  obtain ⟨rd,hr,hp,nd,go⟩ := calls hd
  simp only [Ctx.callTo,hd,Option.bind_some] at hc
  obtain ⟨ce,z,qs,cs,tc,mz,wz,qz,lz,hps,mc,ts⟩ := m.prepare hc nd
  rw [ha] at hps; cases hps
  have bc : Bank h (owns z + R) (tickets z.reuses + T) ce := by
    unfold Bank at *
    rw [wz,assocC] at b
    rwa [ts,tickets,zHoles,qz]
  obtain ⟨v,g,hg,rel,bg,fg⟩ := go mc bc ev
  exact ⟨rd,ce,z,hr,by rwa [← hp],lz,v,g,hg,rel,bg,fg.right,mz.move fg (lz.loans.trans lo)⟩

theorem rhsSound {rhs : AnfRhs} (calls : Calls D E n) (m : Match h R pe s c e)
    (b : Bank h R T e) (lo : c.loans = []) (hc : checkRhs D c rhs = some d)
    (ev : evalPureRhs (n+1) D pe (eraseRhs rhs) = some pv) :
    RhsResult E rhs h e pe s c d R T pv := by
  unfold Bank at b
  cases rhs with
  | atom a =>
    obtain ⟨z,p,t,mz,w,q,l,hp,hv⟩ := m.take (u := a) hc
    simp only [eraseRhs,evalPureRhs,hp,Option.some.injEq] at ev; subst pv
    refine ⟨_,_,z,⟨1,?_⟩,hv,?_,.refl,mz,l⟩
    · rintro (_|k) hk
      · omega
      simp [evalRcRhs,t,Bind.bind,Except.bind]
    · rw [w,assocC] at b; rwa [q]
  | prim op a a' =>
    simp only [checkRhs] at hc
    split at hc <;> simp at hc
    rename_i both
    subst d
    obtain ⟨ha, ha'⟩ := Bool.and_eq_true_iff.mp both
    obtain ⟨ta,_,pa,hpa,hva⟩ := m.read ha
    obtain ⟨tb,_,pb,hpb,hvb⟩ := m.read ha'
    simp only [eraseRhs,evalPureRhs,hpa,hpb] at ev
    cases pa <;> cases pb <;> try contradiction
    cases ev
    generalize hv : val s a = va at ta hva
    generalize hw : val s a' = vb at tb hvb
    cases hva; cases hvb
    refine ⟨_,h,e,⟨1,?_⟩,.scalar _,?_,.refl,m,.refl⟩
    · rintro (_|k) hk
      · omega
      simp [evalRcRhs,ta,tb,Bind.bind,Except.bind]
    · change Balanced _ (0 + _) _; rwa [zCount]
  | ctorBox t as =>
    obtain ⟨z,vs,ps,tc,mz,w,q,l,hps,hrel,_⟩ := m.takeAll (as := as) hc
    simp only [eraseRhs,evalPureRhs,hps,Option.map_some,Option.some.injEq] at ev; subst pv
    rw [w,assocC,← q] at b
    obtain ⟨bg,kg⟩ := allocate (pl := .ctor t vs) (R := owns z + R) b
    refine ⟨_,_,z,⟨1,?_⟩,.ctor (by decide) (getCell_allocFresh_self _ _)
      (hrel.map_rel (fun hv => kg _ _ hv)),bg,fun _ _ hr _ => kg _ _ hr,mz.keep kg,l⟩
    rintro (_|k) hk
    · omega
    simp [evalRcRhs,tc,Bind.bind,Except.bind,RcHeap.allocFresh]
  | reuseCtor r t as =>
    simp only [checkRhs, Option.bind_eq_some_iff] at hc
    obtain ⟨⟨k,u⟩,hr,hc⟩ := hc
    dsimp only at hc
    split at hc <;> try contradiction
    rename_i hlen
    obtain ⟨tok,e',ht,me,fit,eq,oe,l⟩ := m.release hr
    obtain ⟨z,vs,ps,tc,mz,w,q,lz,hps,hrel,len⟩ := me.takeAll hc
    simp only [eraseRhs,evalPureRhs,hps,Option.map_some,Option.some.injEq] at ev; subst pv
    rw [oe,w,assocC,eq,assocH,← q] at b
    obtain ⟨i,g,hg,bg,hv,kg⟩ := construct t b hrel (by
      intro i j hj; exact (fit i j hj).trans (hlen.trans (len.trans hrel.length_eq.symm)))
    refine ⟨_,_,z,⟨1,?_⟩,hv,bg,fun _ _ hr _ => kg _ _ hr,mz.keep kg,l.trans lz⟩
    rintro (_|k) hk
    · omega
    simp [evalRcRhs,ht,tc,hg,Bind.bind,Except.bind]
  | directCall i as =>
    simp only [eraseRhs,evalPureRhs] at ev
    split at ev <;> try contradiction
    rename_i pd ps hd ha
    split at ev <;> try contradiction
    obtain ⟨rd,ce,z,hr,tc,l,v,g,hg,hv,bg,fg,mz⟩ :=
      callSound calls m b lo (i := i) (as := as) (d := d) hc hd ha ev
    refine ⟨_,_,_,hg.step ?_,hv,bg,fg,mz,l⟩
    intro k hk
    simp [evalRcRhs,hr,tc,hk,Bind.bind,Except.bind]
  | _ => simp [checkRhs] at hc

/-! ## Lexical join points

The RC machine jumps in the current environment. The pure machine uses a
saved environment. Only the captures and stable borrows must agree. Each
validated join remembers its lexical suffix, including its own back edge.
-/
def Agrees (b : Vars) (js : Joins) (pe qe : PureEnv) :=
  ∀ x, x ∈ b ∨ x ∈ reserved js → pe.lookup? x = qe.lookup? x

def JOk (D : Decls) (b : Vars) (pe : PureEnv) (pj : List PureJp) (rj : List RcJp) :
    Joins → Prop
  | [] => True
  | j :: rest =>
    (∃ pp rr k, pj.find? (fun p => p.jpId == j.id) = some pp ∧
      rj.find? (fun p => p.jpId == j.id) = some rr ∧
      pp.params = j.args ∧ rr.params = j.args ∧
      Agrees b (j::rest) pp.declEnv pe ∧ j.args.Nodup ∧
      (∀ x ∈ j.args, x ∉ b ∧ x ∉ reserved (j::rest)) ∧
      checkAt D k (j::rest) (joinCtx b j) pp.jpBody rr.jpBody = true) ∧
    JOk D b pe pj rj rest

variable {b : Vars} {j : Join}
private theorem protect {rest : Joins} (i : Nat) :
    i ∈ reserved (j :: rest) ↔ i ∈ j.cap ∨ i ∈ reserved rest := by
  simp only [reserved,List.flatMap_cons,List.mem_append]

theorem JOk.agree {qe : PureEnv} (ok : JOk D b pe pj rj js)
    (eq : Agrees b js pe qe) : JOk D b qe pj rj js := by
  induction js with
  | nil => trivial
  | cons j rest ih =>
    obtain ⟨⟨pp,rr,k,a,u,d,f,g,l,t,ck⟩,tl⟩ := ok
    exact ⟨⟨pp,rr,k,a,u,d,f,fun x hx => (g x hx).trans (eq x hx),l,t,ck⟩,
      ih tl (fun x hx => eq x (hx.imp_right (fun hm => (protect x).mpr (.inr hm))))⟩

theorem JOk.bind (ok : JOk D b pe pj rj js) (h1 : x ∉ b) (h2 : x ∉ reserved js) (p : PureVal) :
    JOk D b (pe.bind x p) pj rj js :=
  ok.agree (by
    intro y hy; rw [lookupBind,ite_eq_right]
    rintro rfl; exact hy.elim h1 h2)

theorem JOk.bindMany {xs : Vars} (ok : JOk D b pe pj rj js)
    (hn : ∀ x ∈ xs, x ∉ b ∧ x ∉ reserved js) (ps : List PureVal) :
    JOk D b (pe.bindMany xs ps) pj rj js :=
  ok.agree fun y hy => (lookupMany ps pe (fun hm => hy.elim (hn y hm).1 (hn y hm).2)).symm

private theorem JOk.weaken {i : Nat} {xs : Vars} (ok : JOk D b pe pj rj js)
    (hn : i ∉ js.map Join.id) (f d : AnfExp) :
    JOk D b pe (⟨i,xs,pe,f⟩ :: pj) (⟨i,xs,d⟩ :: rj) js := by
  induction js with
  | nil => trivial
  | cons j rest ih =>
    obtain ⟨⟨pp,rr,k,a,u,hs⟩,tl⟩ := ok
    simp only [List.map_cons,List.mem_cons,not_or] at hn
    exact ⟨⟨pp,rr,k,by simp [List.find?,beq_eq_false_iff_ne.mpr hn.1,a], by simp [List.find?,beq_eq_false_iff_ne.mpr hn.1,u],hs⟩,ih tl hn.2⟩

theorem JOk.find {i : Nat} (ok : JOk D b pe pj rj js)
    (hf : js.find? (fun p => p.id == i) = some j) :
    ∃ rest pp rr k, pj.find? (fun p => p.jpId == i) = some pp ∧
      rj.find? (fun p => p.jpId == i) = some rr ∧
      pp.params = j.args ∧ rr.params = j.args ∧
      Agrees b (j::rest) pp.declEnv pe ∧ j.args.Nodup ∧
      (∀ x ∈ j.args, x ∉ b ∧ x ∉ reserved (j::rest)) ∧
      checkAt D k (j::rest) (joinCtx b j) pp.jpBody rr.jpBody = true ∧
      JOk D b pe pj rj (j::rest) := by
  induction js with
  | nil => contradiction
  | cons l rest ih =>
    by_cases he : l.id = i
    · subst i; simp [List.find?] at hf; subst l
      rw [JOk] at ok
      obtain ⟨pp,rr,k,a,u,d,f,g,l,t,ck⟩ := ok.1
      exact ⟨rest,pp,rr,k,a,u,d,f,g,l,t,ck,by rw [JOk]; exact ok⟩
    · rw [JOk] at ok; exact ih ok.2 (by simpa [List.find?,beq_eq_false_iff_ne.mpr he] using hf)

def Sim (D E : Decls) (n k : Nat) : Prop :=
  ∀ {js c p r h R T pe s e pj rj pv},
    checkAt D k js c p r = true → Match h R pe s c e → Bank h R T e →
    JOk D c.borrowed pe pj rj js →
    evalPureExp n D pe pj p = some pv → Result E rj r h e R T pv

private theorem anyTrue {α : Type} {f : α → Bool} {o : Option α} :
    o.any f = true ↔ ∃ x, o = some x ∧ f x = true := by cases o <;> simp

private theorem jumpSound {i : Nat} (ih : ∀ k, Sim D E n k)
    (m : Match h R pe s c e) (bank : Bank h R T e) (ok : JOk D c.borrowed pe pj rj js)
    (ck : checkJump c js i as = true)
    (ev : evalPureExp (n+1) D pe pj (.jmp i as) = some pv) :
    Result E rj (.jmp i as) h e R T pv := by
  simp only [checkJump,anyTrue,Bool.and_eq_true,decide_eq_true_eq] at ck
  obtain ⟨j,hj,len,d,hd,ho,ht⟩ := ck
  obtain ⟨rest,pp,rr,k,hp,hr,pa,ra,ag,nd,fresh,hc,ok'⟩ := ok.find hj
  obtain ⟨z,vs,ps,tc,mz,w,q,l,hps,rel,len'⟩ := m.takeAll hd
  simp only [evalPureExp,hp,hps,pa,len,len',beq_self_eq_true,↓reduceIte] at ev
  have same : Match h R pp.declEnv s
      { owned := j.cap, borrowed := c.borrowed } z := by
    have eq : d.clear = ({ owned := j.cap, borrowed := c.borrowed } : Ctx) := by
      simp [Ctx.clear,ho,ht,l.bor]
    have mm := mz.clear; rw [eq] at mm
    apply mm.relabel
    intro x hx; simp [Readable] at hx
    exact ag x (hx.elim (fun hm => .inr ((protect _).mpr (.inl hm))) Or.inl)
  obtain ⟨s',m'⟩ := (same.many nd (by
    intro x hx
    have hf := fresh x hx
    simp only [protect,not_or] at hf
    simp [Readable,hf.1,hf.2.1]) (len.trans len') rel).1
  have ok'' := ok'.agree (qe := pp.declEnv) (fun x hx => (ag x hx).symm)
  have bn : Bank h R T (z.bindOwnedMany j.args vs) := by
    unfold Bank at *
    rw [manyCounts z ((len.trans len').trans rel.length_eq.symm),bindOwnedMany_reuses,q,← w]
    exact bank
  obtain ⟨v,g,run,hv,bg,fg⟩ := ih k hc m' bn (ok''.bindMany fresh ps) ev
  refine ⟨_,_,run.step ?_,hv,bg,fg⟩
  intro k hk
  simp [evalRcExp,hr,ra,len,tc,Bind.bind,Except.bind,hk]

private theorem resultPre {z : RcEnv} {j : RcHeap} {d : AnfExp}
    (fg : Frame h j R) (res : Result E rj d j z R T pv)
    (step : ∀ k v g, evalRcExp k E j z rj d = .ok (v,g) →
      evalRcExp (k+1) E h e rj r = .ok (v,g)) :
    Result E rj r h e R T pv := by
  obtain ⟨v,g,run,hv,bg,fr⟩ := res
  exact ⟨v,g,run.step (fun k => step k v g),hv,bg,fg.trans fr⟩

private theorem dupSound {k : Nat} (ih : Sim D E n k)
    (m : Match h R pe s c e) (bank : Bank h R T e) (ok : JOk D c.borrowed pe pj rj js)
    (hx : Readable c x) (ck : checkAt D k js (c.push x) p r = true)
    (ev : evalPureExp n D pe pj p = some pv) :
    Result E rj (.dup x r) h e R T pv := by
  obtain ⟨_,_,rel⟩ := m.den x hx
  obtain ⟨j,hd,bj,kj⟩ := duplicate bank rel
  have bn : Bank j R T (e.bindOwned x (s x)) := by
    unfold Bank; rw [ownsBind,assocC]; exact bj
  apply resultPre (fun _ _ hw _ => kj _ _ hw) (ih ck ((m.dup hx).keep kj) bn ok ev)
  intro k v g hg
  simp [evalRcExp,m.peekVar hx,hd,Bind.bind,Except.bind,hg]

private theorem dropStep {k : Nat} (ih : Sim D E n k)
    (m : Match h R pe s c e) (bank : Bank h R T e) (ok : JOk D c.borrowed pe pj rj js)
    (hx : x ∈ c.owned) (ck : checkAt D k js (c.clear.sub x) p r = true)
    (ev : evalPureExp n D pe pj p = some pv) :
    Result E rj (.drop x r) h e R T pv := by
  obtain ⟨w,_,rel⟩ := m.den x (.inl hx)
  obtain ⟨z,tc,mz,ow,q⟩ := m.clear.consume (x := x) hx
  unfold Bank at bank
  rw [ow,assocC,← q] at bank
  obtain ⟨j,hd,bj,fj⟩ := dropSound w bank rel
  obtain ⟨v,g,hg,hv,bg,fg⟩ := ih ck (mz.move fj rfl) bj ok ev
  refine ⟨v,g,(hd.both hg).step ?_,hv,bg,fj.right.trans fg⟩
  intro k hk
  simp [evalRcExp,tc,hk.1,hk.2,Bind.bind,Except.bind]

private theorem freeStep {k t : Nat} (ih : Sim D E n k)
    (m : Match h R pe s c e) (bank : Bank h R T e) (ok : JOk D c.borrowed pe pj rj js)
    (hc : c.clear.release x = some (t,d)) (ck : checkAt D k js d p r = true)
    (ev : evalPureExp n D pe pj p = some pv) :
    Result E rj (.dropReuse x r) h e R T pv := by
  obtain ⟨tok,z,tc,mz,_,qt,wo,l⟩ := m.clear.release hc
  unfold Bank at bank; rw [wo,qt,assocH] at bank
  obtain ⟨j,hd,bj,kj⟩ := freeHole bank
  have oj : JOk D d.borrowed pe pj rj js := by rw [l.bor]; exact ok
  apply resultPre (fun _ _ hw _ => kj _ _ hw) (ih ck (mz.keep kj) bj oj ev)
  intro k v g hg
  simp [evalRcExp,tc,hd,Bind.bind,Except.bind,hg]

private theorem projectRel {i : Nat} (hr : ValRelList h vs ps) (hp : ps[i]? = some pv) :
    ∃ r, vs[i]? = some r ∧ ValRel h r pv := by
  induction vs generalizing i ps with
  | nil => cases hr; simp at hp
  | cons v vs ih =>
    cases hr with
    | cons hv ht =>
      cases i with
      | zero => simp at hp; subst pv; exact ⟨_,rfl,hv⟩
      | succ i => exact ih ht hp

private theorem projection {i y : Nat} (m : Match h R pe s c e)
    (ha : c.peek (.var y) = true)
    (ev : evalPureRhs (n+1) D pe (.projField y i) = some pv) :
    ∃ v, ValRel h v pv ∧ ∀ k, evalRcRhs (k+1) E h e (.projField y i) = .ok (v,h,e) := by
  simp only [Ctx.peek,decide_eq_true_eq] at ha
  have hy : Readable c y := ha.imp_right Or.inl
  obtain ⟨p,hp,hr⟩ := m.den _ hy
  have he := m.peekVar hy
  simp only [evalPureRhs,hp] at ev
  cases p <;> try contradiction
  generalize s y = w at hr he
  cases hr with
  | ctor hn hc hf =>
    obtain ⟨v,hi,hv⟩ := projectRel hf ev
    exact ⟨v,hv,fun k => by simp [evalRcRhs, he,hc,hi,Nat.ne_of_gt hn]⟩

private theorem decomposeLet {go : Next} {rhs : AnfRhs}
    (ck : checkLet D go js c x rhs p r = true) :
    (x ∉ c.owned ∧ x ∉ c.borrowed ∧ x ∉ reserved js) ∧
    ((∃ y i, rhs = .projField y i ∧ c.peek (.var y) = true ∧
      go js { c with loans := [x] } p r = true) ∨
     ∃ d, checkRhs D c.clear rhs = some d ∧ go js (d.push x) p r = true) := by
  simp only [checkLet,Bool.and_eq_true,Ctx.fresh,decide_eq_true_eq] at ck
  refine ⟨ck.1.2 x (by simp), ?_⟩
  cases rhs <;> first
    | exact .inr (anyTrue.mp ck.2)
    | exact .inl ⟨_,_,rfl,Bool.and_eq_true_iff.mp ck.2⟩

private theorem evalLet {rhs : AnfRhs} {k : Nat}
    (hc : checkRhs D c rhs = some d)
    (he : evalRcRhs k E h e rhs = .ok (v,g,z)) :
    evalRcExp (k+1) E h e rj (.letVal x rhs r) = evalRcExp k E g (z.bindOwned x v) rj r := by
  cases rhs <;> first
    | contradiction
    | simp [evalRcExp,he,Bind.bind,Except.bind]

private theorem letSound {k l : Nat} {rhs : AnfRhs} {w : PureVal}
    (calls : Calls D E n) (ih : Sim D E l k) (m : Match h R pe s c e)
    (bank : Bank h R T e) (ok : JOk D c.borrowed pe pj rj js)
    (ck : checkLet D (checkAt D k) js c x rhs p r = true)
    (hr : evalPureRhs (n+1) D pe (eraseRhs rhs) = some w)
    (ev : evalPureExp l D (pe.bind x w) pj p = some pv) :
    Result E rj (.letVal x rhs r) h e R T pv := by
  obtain ⟨⟨ho,hb,hs⟩,casesLet⟩ := decomposeLet ck
  have oj := ok.bind hb hs w
  rcases casesLet with ⟨y,i,rfl,ha,ck⟩ | ⟨d,hd,ck⟩
  · obtain ⟨v,hv,eq⟩ := projection (E := E) (i := i) (n := n) (D := D) m ha hr
    have mz := m.clear.lend (x := x) (by simp [Readable,Ctx.clear,ho,hb]) hv
    obtain ⟨v',g',hg,hv',bg,fg⟩ := ih ck mz bank oj ev
    refine ⟨v',g',hg.step ?_,hv',bg,fg⟩
    rintro (_|j) hj
    · simp [evalRcExp] at hj
    rw [evalRcExp,eq]
    exact hj
  · obtain ⟨v,j,z,hz,hv,bj,fj,mz,lz⟩ := rhsSound calls m.clear bank rfl hd hr
    have hx : ¬ Readable d x := by
      unfold Readable
      rw [lz.bor,lz.loans]
      exact fun hx => hx.elim (fun hy => ho (lz.sub hy)) (fun hy => hy.elim hb (fun ne => nomatch ne))
    have bn : Bank j R T (z.bindOwned x v) := by
      unfold Bank; rw [ownsBind,assocC]; exact bj
    have oj' : JOk D (d.push x).borrowed (pe.bind x w) pj rj js := by
      rw [Ctx.push]; dsimp only; rw [lz.bor]; exact oj
    obtain ⟨v',g',hg,hv',bg,fg⟩ := ih ck (mz.bind hx hv) bn oj' ev
    refine ⟨v',g',(hz.both hg).step ?_,hv',bg,fj.trans fg⟩
    intro l' he; exact (evalLet hd he.1).trans he.2

private theorem tailSound {i : Nat} (calls : Calls D E n)
    (m : Match h R pe s c e) (bank : Bank h R T e)
    (hc : (c.clear.callTo D i as).any Ctx.empty = true)
    (ev : evalPureExp (n+1) D pe pj (.tailCall i as) = some pv) :
    Result E rj (.tailCall i as) h e R T pv := by
  obtain ⟨d,ck,hf⟩ := anyTrue.mp hc
  rw [evalPureExp] at ev
  split at ev <;> try contradiction
  rename_i pd ps hd ha
  split at ev <;> try contradiction
  obtain ⟨rd,ce,z,hr,tc,_,v,g,hg,hv,bg,fg,mz⟩ :=
    callSound calls m.clear bank rfl ck hd ha ev
  obtain ⟨w,q⟩ := mz.empty hf
  rw [w,q,zCount,zHoles] at bg
  refine ⟨_,_,hg.step ?_,hv,bg,fg⟩
  intro k hk
  simp [evalRcExp,hr,tc,Bind.bind,Except.bind,hk]

/-! ## Match selection and payload transfer

For a PAP or an array the reference evaluator skips boxed alternatives, but the
heap evaluator faults on the first boxed tag test. We therefore allow default
arms with scalar tests only. Without a default, source success already implies
that a matching scalar or constructor was found.
-/
private theorem noMatch {w : PureVal} (hn : ∀ n, w ≠ .scalar n)
    (hc : ∀ t xs, w ≠ .ctor t xs) (alts : List AnfAlt) :
    findMatchingPureAlt w alts = none := by
  induction alts with
  | nil => rfl
  | cons b bs ih =>
    rcases b with ⟨_,sc,_,_⟩
    cases w with
    | ctor t xs => exact (hc t xs rfl).elim
    | scalar n => exact (hn n rfl).elim
    | _ => cases sc <;> exact ih

private theorem selection {go : Next} {has : Bool} {alts bs : List AnfAlt} {w : PureVal}
    (ck : checkAlts go js c x has alts bs = true) (hr : ValRel h v w) :
    match findMatchingPureAlt w alts with
    | none => has = true → findMatchingRcAlt h v bs = .ok none
    | some (xs,ps,p) =>
      ∃ sc r vs, findMatchingRcAlt h v bs = .ok (some (xs,r)) ∧
        checkArm go js c x sc xs p r = true ∧ xs.length = ps.length ∧
        ValRelList h vs ps ∧
        (xs = [] ∨ ∃ a n tag, v = .ptr a ∧ h.getCell a = .live n (.ctor tag vs)) ∧
        (sc = false → ∃ tag, w = .ctor tag ps) := by
  induction alts generalizing bs with
  | nil => cases bs <;> simp_all [checkAlts,findMatchingPureAlt,findMatchingRcAlt]
  | cons alt alts ih =>
    cases bs with
    | nil => cases alt; contradiction
    | cons b bs =>
      rcases b with ⟨u,s,ys,d⟩
      rcases alt with ⟨t,sc,xs,p⟩
      simp only [checkAlts, Bool.and_eq_true,decide_eq_true_eq] at ck
      obtain ⟨⟨⟨rfl,rfl,rfl,cond⟩,arm⟩,tail⟩ := ck
      specialize ih tail
      cases hr with
      | scalar j =>
        cases sc with
        | false => exact ih
        | true =>
          by_cases eq : (j == t.toUInt64 && xs.isEmpty) = true
          · simp at eq
            rcases eq with ⟨he,rfl⟩
            simp only [findMatchingPureAlt,he,beq_self_eq_true, List.isEmpty_nil, Bool.and_self,
              ↓reduceIte]
            exact ⟨true,d,[],by simp [findMatchingRcAlt],arm,rfl,.nil,.inl trivial,by simp⟩
          · simp only [findMatchingPureAlt,findMatchingRcAlt,eq]; exact ih
      | @ctor a n tag vs ps hn he hf =>
        cases sc with
        | true => exact ih
        | false =>
          simp only [findMatchingPureAlt,findMatchingRcAlt,he,
            beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hn),Bool.false_eq_true,↓reduceIte,hf.length_eq]
          by_cases hit : (tag == t && xs.length == ps.length) = true
          · simp only [hit,↓reduceIte]
            exact ⟨false,d,vs,rfl,arm,beq_iff_eq.mp (Bool.and_eq_true_iff.mp hit).2,hf,
              .inr ⟨a,n,tag,rfl,he⟩,fun _ => ⟨_,rfl⟩⟩
          · simp only [hit]; exact ih
      | pap | array =>
        cases sc with
        | true => exact ih
        | false =>
          rw [noMatch (by simp) (by simp)]
          intro hh; have := cond hh; contradiction

private theorem Match.underLoans {xs : Vars} (m : Match h R pe s c e)
    (hn : ∀ x ∈ xs, x ∉ c.borrowed) (vs : List RcVal) :
    Match h R pe s c.clear (lendMany e xs vs) := by
  refine ⟨m.own,m.tok,?_,m.pin,m.clear.den⟩
  intro i hi
  have hb : i ∈ c.borrowed := hi.resolve_right (by simp [Ctx.clear])
  have ne : i ∉ xs := fun hm => hn i hm hb
  suffices ∀ ls : List (Nat × RcVal),
      ((xs.zip vs).foldl (fun acc z => z :: acc) ls).find? (fun z => z.1 == i) =
        ls.find? (fun z => z.1 == i) by
    exact (this _).trans (m.loan i (.inl hb))
  clear hn
  induction xs generalizing vs with
  | nil => intro ls; rfl
  | cons y ys ih =>
    cases vs with
    | nil => intro ls; rfl
    | cons v vs =>
      intro ls
      simp at ne
      rw [List.zip_cons_cons,List.foldl_cons,ih vs ne.2]
      simp [List.find?,beq_eq_false_iff_ne.mpr (Ne.symm ne.1)]

private theorem projected_sound {xs : Vars} {i : Nat} {tag : UInt16} {fs : List PureVal}
    (he : pe.lookup? x = some (.ctor tag fs))
    (idx : ∀ j : Nat, fs[i+j]? = ps[j]?)
    (hc : projected x i ps.length p = some (xs,r))
    (ev : evalPureExp n D pe pj p = some pv) :
    ∃ l ≤ n, evalPureExp l D (pe.bindMany xs ps) pj r = some pv := by
  induction ps generalizing xs i pe p n with
  | nil =>
    simp [projected] at hc
    obtain ⟨rfl,rfl⟩ := hc
    exact ⟨_,Nat.le_refl _, ev⟩
  | cons w ws ih =>
    cases p <;> try contradiction
    rename_i y rhs body
    cases rhs <;> try contradiction
    rename_i z j
    simp only [List.length_cons,projected] at hc
    split at hc <;> try contradiction
    rename_i eq
    obtain ⟨heq,jq,hne⟩ := eq
    subst z; subst j
    obtain ⟨⟨ys,b⟩,cp,eq⟩ := Option.map_eq_some_iff.mp hc
    cases eq
    cases n with
    | zero => contradiction
    | succ n =>
      cases n with
      | zero => simp [evalPureExp,evalPureRhs] at ev
      | succ n =>
        have hi : fs[i]? = some w := idx 0
        rw [evalPureExp,evalPureRhs,he] at ev
        simp only [hi] at ev
        have ht : ∀ j : Nat, fs[i+1+j]? = ws[j]? := by
          intro k
          rw [show i+1+k = i+(k+1) by omega,idx]; rfl
        have he' : (pe.bind y w).lookup? x = some (.ctor tag fs) := by
          rw [lookupBind,ite_eq_right (Ne.symm hne),he]
        obtain ⟨l,hl,hr⟩ := ih (n := n+1) he' ht cp ev
        exact ⟨l,by omega,hr⟩

private theorem resetArm {k t : Nat} {xs : Vars} {tag : UInt16}
    (ih : Sim D E n k) (m : Match h R pe s c e) (bank : Bank h R T e)
    (ok : JOk D c.borrowed pe pj rj js)
    (fresh : ∀ i ∈ xs, i ∉ c.owned ∧ i ∉ c.borrowed ∧ i ∉ reserved js)
    (nd : xs.Nodup) (hx : x ∈ c.owned) (hr : ValRel h (s x) (.ctor tag ps))
    (len : xs.length = ps.length)
    (ck : checkAt D k js { c with owned := xs.reverse ++ c.owned.erase x, reuse := (t,xs.length) :: c.reuse, loans := [] } p r = true)
    (ev : evalPureExp n D (pe.bindMany xs ps) pj p = some pv) (vs : List RcVal)
    {pat : Vars} (hn : ∀ i ∈ pat, i ∉ c.borrowed) :
    Result E rj (.reset t x xs.length xs r) h (lendMany e pat vs) R T pv := by
  have me := m.underLoans hn vs
  obtain ⟨z,tc,mz,ow,q⟩ := me.consume (x := x) hx
  have be : Bank h R T (lendMany e pat vs) := bank
  unfold Bank at be; rw [ow,assocC,← q] at be
  obtain ⟨tok,fs,j,rs,bj,hf,fj,fit⟩ := reset be hr
  let d := { c.clear.sub x with reuse := (t,xs.length) :: c.reuse }
  have m' := mz.move fj rfl
  have mt : Match j R pe s d (z.bindReuse t tok) :=
    ⟨m'.own,⟨rfl, by rw [len]; exact fit,m'.tok⟩,m'.loan,m'.pin,m'.den⟩
  obtain ⟨s',mf⟩ := (mt.many nd (by
    intro i hi
    have f := fresh i hi
    exact fun hh => hh.elim (fun ho => f.1 (List.mem_of_mem_erase ho))
      (fun hb => hb.elim f.2.1 (fun ne => nomatch ne))) len hf).1
  have bn : Bank j R T ((z.bindReuse t tok).bindOwnedMany xs fs) := by
    unfold Bank
    rw [manyCounts _ (len.trans hf.length_eq.symm),assocC,bindOwnedMany_reuses]
    change Balanced _ _ (ticket tok + tickets z.reuses + T)
    rw [assocH]; exact bj
  have oj := ok.bindMany (fun i hi => (fresh i hi).2) ps
  apply resultPre fj.right (ih ck mf bn oj ev)
  intro l v g hg
  rw [← len] at rs
  simp [evalRcExp,tc,rs,Bind.bind,Except.bind,hg]

private theorem armSound {k : Nat} {xs : Vars} {sc : Bool} {w : PureVal}
    (ih : ∀ l ≤ n, Sim D E l k) (m : Match h R pe s c e) (bank : Bank h R T e)
    (ok : JOk D c.borrowed pe pj rj js)
    (ck : checkArm (checkAt D k) js c x sc xs p r = true)
    (hp : pe.lookup? x = some w) (hr : ValRel h (s x) w) (len : xs.length = ps.length) (hf : ValRelList h vs ps)
    (box : sc = false → ∃ tag, w = .ctor tag ps)
    (ev : evalPureExp n D (pe.bindMany xs ps) pj p = some pv) :
    Result E rj r h (lendMany e xs vs) R T pv := by
  simp only [checkArm, Ctx.fresh, Bool.and_eq_true, decide_eq_true_eq] at ck
  obtain ⟨⟨nd,fresh⟩,ck⟩ := ck
  have normal (ck : checkAt D k js { c with loans := xs.reverse } p r = true) :
      Result E rj r h (lendMany e xs vs) R T pv := by
    obtain ⟨s',ml⟩ := (m.clear.many nd (by
      intro i hi; have f := fresh i hi; simp [Readable,Ctx.clear,f.1,f.2.1]) len hf).2
    simp only [Ctx.clear,List.append_nil] at ml
    exact ih n (by omega) ck ml bank (ok.bindMany (fun i hi => (fresh i hi).2) ps) ev
  cases r <;> try exact normal ck
  rename_i t y size ys body
  simp only [Bool.and_eq_true,decide_eq_true_eq,anyTrue] at ck
  obtain ⟨⟨⟨rfl,hxy,rfl,ly,hx⟩,ny,fy⟩,d,hd,ck⟩ := ck
  subst y
  obtain ⟨tag,rfl⟩ := box rfl
  have hn : ∀ i ∈ xs, i ∉ c.borrowed := fun i hi => (fresh i hi).2.1
  unfold resetSource at hd
  split at hd
  · rename_i eq; subst ys
    cases hd
    exact resetArm (ih n (by omega)) m bank ok fresh nd hx hr len ck ev vs hn
  · obtain ⟨⟨zs,q⟩,hpr,eq⟩ := Option.bind_eq_some_iff.mp hd
    dsimp only at eq
    split at eq <;> try contradiction
    rename_i hz; subst zs; cases eq
    have nx : x ∉ xs := fun hm => (fresh x hm).1 hx
    rw [len] at hpr
    obtain ⟨l,hl,hev⟩ := projected_sound (i := 0) (ps := ps) ((lookupMany ps pe nx).trans hp)
      (fun j => by simp) hpr ev
    have mm := m.clear.relabel (qe := pe.bindMany xs ps) (by
      intro i hi
      apply lookupMany
      intro hm
      exact hi.elim (fresh i hm).1 (fun hb => hb.elim (hn i hm) (fun ne => nomatch ne)))
    have oj := ok.bindMany (fun i hi => (fresh i hi).2) ps
    exact resetArm (ih l hl) mm bank oj fy ny hx hr (ly.trans len) ck hev vs hn

private theorem casesSound {k : Nat} {alts bs : List AnfAlt} {f d : Option AnfExp}
    (ih : ∀ l ≤ n, Sim D E l k) (m : Match h R pe s c e) (bank : Bank h R T e)
    (ok : JOk D c.borrowed pe pj rj js)
    (hx : c.peek (.var x) = true)
    (ck : checkAlts (checkAt D k) js c x f.isSome alts bs = true)
    (cd : checkDefault (checkAt D k) js c f d = true)
    (ev : evalPureExp (n+1) D pe pj (.cases x alts f) = some pv) :
    Result E rj (.cases x bs d) h e R T pv := by
  simp only [Ctx.peek,decide_eq_true_eq] at hx
  have live : Readable c x := hx.imp_right Or.inl
  obtain ⟨w,hp,hw⟩ := m.den x live
  have read := m.peekVar live
  have select := selection ck hw
  simp only [evalPureExp,hp] at ev
  cases eq : findMatchingPureAlt w alts with
  | none =>
    rw [eq] at ev select
    cases f with
    | none => contradiction
    | some p =>
      cases d with
      | none => contradiction
      | some r =>
        apply resultPre Frame.refl (ih n (by omega) (p := p) (r := r) (js := js) cd m.clear bank ok ev)
        intro l v g hg
        simp [evalRcExp,read,select rfl,Bind.bind,Except.bind,hg]
  | some arm =>
    rcases arm with ⟨xs,ps,p⟩
    rw [eq] at ev select
    obtain ⟨sc,r,vs,find,ca,len,hf,live,box⟩ := select
    apply resultPre Frame.refl (armSound ih m bank ok ca hp hw len hf box ev)
    intro l v g hg
    by_cases hxs : xs = []
    · subst xs; simp [evalRcExp,read,find,Bind.bind,Except.bind]; exact hg
    obtain ⟨a,j,tag,hs,he⟩ := live.resolve_left hxs
    rw [hs] at read find
    simp [evalRcExp,read,find,Bind.bind,Except.bind,hxs,he]
    simpa [lendMany] using hg

private theorem jpSound {k i : Nat} {xs : Vars} {f d : AnfExp}
    (ih : Sim D E n k) (m : Match h R pe s c e) (bank : Bank h R T e)
    (ok : JOk D c.borrowed pe pj rj js) (hn : i ∉ js.map Join.id)
    (fresh : c.fresh js xs = true)
    (ck : let l : Join := ⟨i,xs,capture c.owned js xs f⟩
          checkAt D k (l :: js) (joinCtx c.borrowed l) f d = true ∧
          checkAt D k (l :: js) c.clear p r = true)
    (ev : evalPureExp (n+1) D pe pj (.jp i xs f p) = some pv) :
    Result E rj (.jp i xs d r) h e R T pv := by
  let j : Join := ⟨i,xs,capture c.owned js xs f⟩
  let pp : PureJp := ⟨i,xs,pe,f⟩
  let rr : RcJp := ⟨i,xs,d⟩
  simp only [Ctx.fresh,decide_eq_true_eq] at fresh
  have valid : JOk D c.borrowed pe (pp::pj) (rr::rj) (j::js) := by
    rw [JOk]
    refine ⟨⟨pp,rr,k,by simp [List.find?,pp,j],by simp [List.find?,rr,j],
      rfl,rfl,fun _ _ => rfl,fresh.1,?_,ck.1⟩,ok.weaken hn f d⟩
    intro y hy
    have hfr := fresh.2 y hy
    refine ⟨hfr.2.1, fun hm => ?_⟩
    exact ((protect _).mp hm).elim (fun hc => hfr.1 (List.mem_filter.mp hc).1) hfr.2.2
  rw [evalPureExp] at ev
  obtain ⟨v,g,hg,hv,bg,fg⟩ := ih ck.2 m.clear bank valid ev
  refine ⟨_,_,hg.step ?_,hv,bg,fg⟩
  intro l hl; rw [evalRcExp]; exact hl

private theorem ifSound {k : Nat} {l r a b : AnfExp} (ih : Sim D E n k)
    (m : Match h R pe s c e) (bank : Bank h R T e) (ok : JOk D c.borrowed pe pj rj js)
    (hx : c.peek u = true) (hl : checkAt D k js c.clear a l = true)
    (hr : checkAt D k js c.clear b r = true)
    (ev : evalPureExp (n+1) D pe pj (.ifScalar u a b) = some pv) :
    Result E rj (.ifScalar u l r) h e R T pv := by
  obtain ⟨he,_,w,hw,hv⟩ := m.read hx
  simp only [evalPureExp,hw] at ev
  cases w <;> try contradiction
  generalize val s u = v at he hv
  cases hv
  dsimp only at ev
  split at ev
  · rename_i ha
    apply resultPre Frame.refl (ih hl m.clear bank ok ev)
    intro k v g hg; simp only [evalRcExp,he,Bind.bind,Except.bind,ha,↓reduceIte]; exact hg
  · rename_i ha
    apply resultPre Frame.refl (ih hr m.clear bank ok ev)
    intro k v g hg; simp only [evalRcExp,he,Bind.bind,Except.bind,ha]; exact hg

private theorem retSound (m : Match h R pe s c e) (bank : Bank h R T e)
    (ck : c.doneWith u = true)
    (ev : evalPureExp (n+1) D pe pj (.ret u) = some pv) :
    Result E rj (.ret u) h e R T pv := by
  obtain ⟨d,hd,hf⟩ := anyTrue.mp ck
  obtain ⟨z,w,t,mz,ow,q,_,hp,hv⟩ := m.take hd
  rw [evalPureExp,hp] at ev; cases ev
  obtain ⟨wo,wt⟩ := mz.empty hf
  unfold Bank at bank; rw [ow,wo,cZero,← q,wt,zHoles] at bank
  refine ⟨_,_,⟨1,?_⟩,hv,bank,.refl⟩
  rintro (_|k) hk
  · omega
  simp [evalRcExp,t,Bind.bind,Except.bind]

private theorem simStep (n k : Nat) (prior : ∀ m ≤ n, ∀ l, Sim D E m l) (admin : Sim D E (n+1) k)
    (calls : ∀ m ≤ n, Calls D E m) : Sim D E (n+1) (k+1) := by
  intro js c p r h R T pe s e pj rj pv ck m bank ok ev
  have prev := prior n (Nat.le_refl _)
  rw [checkAt] at ck
  cases r with
  | dup x r =>
    simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq] at ck
    exact dupSound admin m bank ok ck.1 ck.2 ev
  | drop x r =>
    simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq] at ck
    exact dropStep admin m bank ok ck.1 ck.2 ev
  | dropReuse t r =>
    rw [checkStep] at ck
    obtain ⟨⟨l,d⟩,hc,hd⟩ := anyTrue.mp ck
    exact freeStep admin m bank ok hc hd ev
  | reset => contradiction
  | ret a =>
    cases p <;> simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq] at ck <;> try contradiction
    obtain ⟨rfl,hd⟩ := ck
    exact retSound m bank hd ev
  | ifScalar u l r =>
    cases p <;> simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq] at ck <;> try contradiction
    obtain ⟨⟨⟨rfl,hx⟩,hl⟩,hr⟩ := ck
    exact ifSound (prev k) m bank ok hx hl hr ev
  | jp i xs d r =>
    cases p <;> simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq] at ck <;> try contradiction
    obtain ⟨⟨⟨⟨rfl,rfl,hn⟩,fr⟩,hd⟩,hb⟩ := ck
    exact jpSound (prev k) m bank ok hn fr ⟨hd,hb⟩ ev
  | jmp i as =>
    cases p <;> simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq] at ck <;> try contradiction
    obtain ⟨⟨rfl,rfl⟩,hc⟩ := ck
    exact jumpSound prev m bank ok hc ev
  | tailCall i as =>
    cases p <;> simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq] at ck <;> try contradiction
    obtain ⟨⟨rfl,rfl⟩,hc⟩ := ck
    exact tailSound (calls n (by omega)) m bank hc ev
  | cases x as d =>
    cases p <;> simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq] at ck <;> try contradiction
    obtain ⟨⟨⟨rfl,hx⟩,ha⟩,hd⟩ := ck
    exact casesSound (fun m hm => prior m hm k) m bank ok hx ha hd ev
  | letVal x rhs r =>
    cases p <;> simp only [checkStep,Bool.and_eq_true,decide_eq_true_eq] at ck <;> try contradiction
    case letVal =>
      obtain ⟨⟨rfl,rfl⟩,hd⟩ := ck
      rw [evalPureExp] at ev
      split at ev <;> try contradiction
      rename_i v hv
      cases n with
      | zero => simp [evalPureRhs] at hv
      | succ n => exact letSound (calls n (by omega)) (prev k) m bank ok hd hv ev
    case tailCall i as =>
      obtain ⟨rfl,hd⟩ := ck
      apply letSound (calls n (by omega)) admin m bank ok hd (w := pv)
      · rw [evalPureExp] at ev; simp only [eraseRhs,evalPureRhs]; exact ev
      · simp [evalPureExp,evalPureAtom,lookupBind]

theorem declAt {xs ys : Decls} {i : Nat} {pd : AnfFunDecl}
    (ck : checkDecls D xs ys = true) (hd : xs[i]? = some pd) :
    ∃ rd, ys[i]? = some rd ∧ pd.params = rd.params ∧ (pd.params.map Prod.fst).Nodup ∧
      checkPerceusExp D (formal pd.params) pd.body rd.body = true := by
  induction xs generalizing ys i with
  | nil => simp at hd
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      simp only [checkDecls,checkDecl,Bool.and_eq_true,decide_eq_true_eq] at ck
      cases i with
      | zero =>
        simp at hd; subst pd
        exact ⟨_,rfl,ck.1.1.2.1,ck.1.1.2.2,ck.1.2⟩
      | succ i => exact ih (ys := ys) (i := i) ck.2 hd

theorem simCalls (ck : checkDecls D D E = true) (ih : ∀ k, Sim D E n k) :
    Calls D E n := by
  intro i pd hd
  obtain ⟨rd,hr,params,nd,he⟩ := declAt ck hd
  refine ⟨rd,hr,params,nd,?_⟩
  intro ps pv h R T s e m bn ev
  exact ih (height rd.body) he m bn (by exact trivial) ev

theorem simulation (ck : checkDecls D D E = true) (n k : Nat) : Sim D E n k := by
  induction n using Nat.strongRecOn generalizing k with
  | ind n ih =>
    cases n with
    | zero =>
      intro js c p r h R T pe s e pj rj pv _ _ _ _ ev
      simp [evalPureExp] at ev
    | succ n =>
      induction k with
      | zero => intro js c p r h R T pe s e pj rj pv hc; contradiction
      | succ k admin =>
        exact simStep _ _ (fun m hm => ih m (by omega)) admin
          (fun m hm => simCalls ck (ih m (by omega)))

/-! ## Closed execution and exactness -/
mutual
def encodeVal (h : RcHeap) : PureVal → RcVal × RcHeap
  | .scalar n => (.scalar n,h)
  | .ctor t ps =>
    let (vs,j) := encodeArgs h ps
    let (a,g) := j.allocFresh (.ctor t vs)
    (.ptr a,g)
  | .pap i n ps =>
    let (vs,j) := encodeArgs h ps
    let (a,g) := j.allocFresh (.pap i n vs)
    (.ptr a,g)
  | .array ps =>
    let (vs,j) := encodeArgs h ps
    let (a,g) := j.allocFresh (.array vs)
    (.ptr a,g)
def encodeArgs (h : RcHeap) : List PureVal → List RcVal × RcHeap
  | [] => ([],h)
  | p :: ps =>
    let (vs,j) := encodeArgs h ps
    let (v,g) := encodeVal j p
    (v::vs,g)
end

def Encoded (h : RcHeap) (R : Counts) (T : Holes) (p : PureVal) :=
  let (v,g) := encodeVal h p
  ValRel g v p ∧ Balanced g (ref v + R) T ∧ Keeps h g

def EncodedList (h : RcHeap) (R : Counts) (T : Holes) (ps : List PureVal) :=
  let (vs,g) := encodeArgs h ps
  ValRelList g vs ps ∧ Balanced g (refs vs + R) T ∧ Keeps h g

mutual
theorem encodeVal_sound {h : RcHeap} {R : Counts} {T : Holes} (p : PureVal) (b : Balanced h R T) : Encoded h R T p := by
  unfold Encoded
  cases p with
  | scalar n =>
    exact ⟨.scalar n, by change Balanced _ (0 + R) _; rwa [zCount],fun _ _ hr => hr⟩
  | ctor t ps =>
    have hh := encodeArgs_sound ps b
    unfold EncodedList at hh
    rw [encodeVal]
    cases eq : encodeArgs h ps with
    | mk vs j =>
      rw [eq] at hh
      obtain ⟨hr,bj,kj⟩ := hh
      obtain ⟨bg,kg⟩ := allocate (pl := .ctor t vs) (R := R) bj
      exact ⟨.ctor (by decide) (getCell_allocFresh_self _ _)
        (hr.map_rel (fun hw => kg _ _ hw)),bg,fun _ _ hw => kg _ _ (kj _ _ hw)⟩
  | pap i n ps =>
    have hh := encodeArgs_sound ps b
    unfold EncodedList at hh
    rw [encodeVal]
    cases eq : encodeArgs h ps with
    | mk vs j =>
      rw [eq] at hh
      obtain ⟨hr,bj,kj⟩ := hh
      obtain ⟨bg,kg⟩ := allocate (pl := .pap i n vs) (R := R) bj
      exact ⟨.pap (by decide) (getCell_allocFresh_self _ _)
        (hr.map_rel (fun hw => kg _ _ hw)),bg,fun _ _ hw => kg _ _ (kj _ _ hw)⟩
  | array ps =>
    have hh := encodeArgs_sound ps b
    unfold EncodedList at hh
    rw [encodeVal]
    cases eq : encodeArgs h ps with
    | mk vs j =>
      rw [eq] at hh
      obtain ⟨hr,bj,kj⟩ := hh
      obtain ⟨bg,kg⟩ := allocate (pl := .array vs) (R := R) bj
      exact ⟨.array (by decide) (getCell_allocFresh_self _ _)
        (hr.map_rel (fun hw => kg _ _ hw)),bg,fun _ _ hw => kg _ _ (kj _ _ hw)⟩

theorem encodeArgs_sound {h : RcHeap} {R : Counts} {T : Holes} (ps : List PureVal) (b : Balanced h R T) : EncodedList h R T ps := by
  unfold EncodedList
  cases ps with
  | nil => exact ⟨.nil,by change Balanced _ (0 + R) _; rwa [zCount],fun _ _ hw => hw⟩
  | cons p ps =>
    have hh := encodeArgs_sound ps b
    unfold EncodedList at hh
    rw [encodeArgs]
    cases eq : encodeArgs h ps with
    | mk vs j =>
      rw [eq] at hh
      obtain ⟨hr,bj,kj⟩ := hh
      have hp := encodeVal_sound p bj
      unfold Encoded at hp
      dsimp only
      cases eq' : encodeVal j p with
      | mk v g =>
        rw [eq'] at hp
        obtain ⟨hv,bg,kg⟩ := hp
        refine ⟨.cons hv (hr.map_rel (fun hw => kg _ _ hw)),?_,fun _ _ hw => kg _ _ (kj _ _ hw)⟩
        change Balanced g (refs (v::vs) + R) T
        rwa [refsCons,assocC]
end

theorem balancedNil : Balanced {} 0 0 := by
  have eq : ∀ a, ({} : RcHeap).getCell a = .free := fun i =>
    getCell_out_of_bounds _ (by simp)
  constructor
  · intro i; simp [eq,count,heapRefs,sumUpTo]
  · intro i n q hi; rw [eq] at hi; contradiction
  · intro i k; simp [eq,holeAt]
  · intro S _ i n q hi; rw [eq] at hi; contradiction

def entryEnv (xs : Params) (vs : List RcVal) : RcEnv :=
  { owned := (xs.map Prod.fst).zip vs }

private theorem initMatch (hr : ValRelList h vs ps) (len : params.length = ps.length)
    (nd : (params.map Prod.fst).Nodup) (hb : (formal params).borrowed = []) :
    (∃ s, Match h 0 (initial params ps) s (formal params) (entryEnv params vs)) ∧
    owns (entryEnv params vs) = refs vs := by
  induction params generalizing vs ps with
  | nil =>
    cases hr with
    | nil => exact ⟨⟨_, matchNil _ _⟩,rfl⟩
    | cons => contradiction
  | cons p params ih =>
    rcases p with ⟨x,b⟩
    cases b with
    | borrowed => contradiction
    | owned =>
      cases hr with
      | nil => contradiction
      | cons hv ht =>
        simp only [List.map_cons,List.nodup_cons] at nd
        obtain ⟨⟨s,mm⟩,ow⟩ := ih ht (Nat.succ.inj len) nd.2 hb
        exact ⟨⟨_,extendOwned mm nd.1 hv⟩,congrArg (ref _ + ·) ow⟩

/-- Reachability by zero or more field edges, starting at the returned pointer.
The intersection of all closed supersets is the least such set. -/
def Reachable (h : RcHeap) (v : RcVal) (i : Nat) :=
  ∀ S, Covers S (ref v) → Closed h S → S i

structure Exact (h : RcHeap) (v : RcVal) : Prop where
  counts : ∀ i, count (h.getCell i) = heapRefs h i + valPtrRefs i v
  live : ∀ i n pl, h.getCell i = .live n pl → 0 < n ∧ Reachable h v i
  noHoles : ∀ i k, h.getCell i ≠ .reuseHole k

theorem Balanced.exact (b : Balanced h (ref v) 0) : Exact h v := by
  refine ⟨b.exactRC,fun i n pl hi => ⟨b.positive i n pl hi,
    fun S hs cl => b.rooted S hs cl i n pl hi⟩,?_⟩
  intro i k hi
  have hh := b.holes i k
  simp [hi,holeAt] at hh

@[simp] theorem formalTransferred (xs : Params) : (formal (transferred xs)).borrowed = [] := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

@[simp] theorem transferredNames (xs : Params) :
    (transferred xs).map Prod.fst = xs.map Prod.fst := by
  simp [transferred, Function.comp_def]

private theorem evalActuals (xs : Params) (ps : List PureVal) (pe : PureEnv)
    (nd : (xs.map Prod.fst).Nodup) (len : xs.length = ps.length) :
    evalPureAtoms (pe.bindMany (xs.map Prod.fst) ps) (actuals xs) = some ps := by
  induction xs generalizing pe ps with
  | nil => cases ps <;> first | rfl | contradiction
  | cons y ys ih =>
    cases ps with
    | nil => contradiction
    | cons p ps =>
      simp only [List.map_cons,List.nodup_cons] at nd
      change evalPureAtoms ((pe.bind y.1 p).bindMany (ys.map Prod.fst) ps)
        (.var y.1 :: actuals ys) = _
      rw [evalPureAtoms,evalPureAtom,lookupMany _ _ nd.1,lookupBind,
        ih ps (pe.bind y.1 p) nd.2 (Nat.succ.inj len)]
      simp

def entryBody (i : Nat) (d : AnfFunDecl) : AnfExp :=
  if (formal d.params).borrowed = [] then d.body else entryCaller i d.params

private theorem entrySound {p r : AnfModule} {pd rd : AnfFunDecl} {args : List PureVal}
    (cd : checkDecls p.funcs p.funcs r.funcs = true)
    (hd : p.funcs[p.entryFunc]? = some pd) (hb : checkEntry p pd = true)
    (pa : pd.params = rd.params) (nd : (pd.params.map Prod.fst).Nodup)
    (body : checkPerceusExp p.funcs (formal pd.params) pd.body rd.body = true)
    (len : pd.params.length = args.length)
    (ev : evalPureExp n p.funcs (initial pd.params args) [] pd.body = some pv)
    (hr : ValRelList h vs args) (b : Balanced h (refs vs + 0) 0) :
    Result r.funcs [] (entryBody p.entryFunc rd) h (entryEnv pd.params vs) 0 0 pv := by
  unfold checkEntry at hb
  unfold entryBody
  rw [← pa]
  split <;> rename_i cond
  · obtain ⟨⟨s,m⟩,ow⟩ := initMatch hr len nd cond
    have bn : Bank h 0 0 (entryEnv pd.params vs) := by
      unfold Bank; rw [ow,hZero]; exact b
    exact simulation cd n (height rd.body) body m bn (pj := []) (by exact trivial) ev
  rw [ite_eq_right cond] at hb
  have dn : (transferred pd.params).length = args.length := by simpa [transferred] using len
  obtain ⟨⟨s,m⟩,ow⟩ := initMatch hr dn (by rwa [transferredNames]) (formalTransferred _)
  simp only [initial,transferredNames,entryEnv] at m ow
  have bn : Bank h 0 0 (entryEnv pd.params vs) := by
    unfold Bank entryEnv; rw [ow,hZero]; exact b
  have et : evalPureExp (n+1) p.funcs (initial pd.params args) []
      (.tailCall p.entryFunc (actuals pd.params)) = some pv := by
    simp only [evalPureExp,hd,initial,evalActuals _ _ _ nd len,len,beq_self_eq_true,↓reduceIte]
    exact ev
  exact simulation cd (n+1) (height (entryCaller p.entryFunc pd.params))
    hb m bn (by exact trivial) et

/-- Run the real declaration directly for owned entry points. With borrowed
parameters the checked outer caller owns the initial pins. -/
def evalRcModule (fuel : Nat) (m : AnfModule) (args : List PureVal) :
    Except RcFault (RcVal × RcHeap) :=
  match m.funcs[m.entryFunc]? with
  | none => .error .typeMismatch
  | some d =>
    if d.params.length == args.length then
      let (vs,h) := encodeArgs {} args
      evalRcExp fuel m.funcs h (entryEnv d.params vs) [] (entryBody m.entryFunc d)
    else .error .typeMismatch

/-- Bridge the closed postcondition back to the ownership API. -/
theorem Exact.ownership (out : Exact h v) : ClosedRcInv h { owned := [(0,v)] } := by
  refine ⟨?_,by simp,by simp⟩
  intro i
  have hc := out.counts i
  unfold CellRcOk
  cases hi : h.getCell i with
  | live n pl =>
    rw [hi,count] at hc
    exact ⟨(out.live i n pl hi).1, by simpa [envRefs] using hc, rfl⟩
  | reuseHole k => exact (out.noHoles i k hi).elim
  | free =>
    simp only [hi,count] at hc
    obtain ⟨hh,hr⟩ := Nat.add_eq_zero_iff.mp hc.symm
    exact ⟨hh,by simp [envRefs,hr],rfl,rfl⟩

/-- The existing recursive map insertion uses two borrowed parameters.
Exercise the external caller and its pinned arguments on a boxed update. -/
theorem rbInsert_ok :
    accepted pureRbModule = true ∧
    evalPureModule 32 pureRbModule
      [.ctor 1 [.scalar 1,.scalar 0,.scalar 10,.scalar 100,.scalar 0],.scalar 10,.scalar 999] =
      some (.ctor 1 [.scalar 1,.scalar 0,.scalar 10,.scalar 999,.scalar 0]) ∧
    evalRcModule 48 (elabPerceusSafe pureRbModule)
      [.ctor 1 [.scalar 1,.scalar 0,.scalar 10,.scalar 100,.scalar 0],.scalar 10,.scalar 999] =
      .ok (.ptr 0, { cells := #[.live 1 (.ctor 1
        [.scalar 1,.scalar 0,.scalar 10,.scalar 999,.scalar 0])], freshAllocs := 1, reuseHits := 1 }) :=
  ⟨rfl,rfl,rfl⟩

def borrowedProject : AnfModule :=
  { funcs := [
    { name := "field", params := [(0,.borrowed)], body :=
      .letVal 1 (.projField 0 0) (.letVal 2 (.atom (.var 1)) (.ret (.var 2))) }] }

theorem borrowedProject_ok :
    accepted borrowedProject = true ∧
    evalPureModule 16 borrowedProject [.ctor 1 [.ctor 2 []]] = some (.ctor 2 []) ∧
    evalRcModule 24 (elabPerceusSafe borrowedProject) [.ctor 1 [.ctor 2 []]] =
      .ok (.ptr 0, { cells := #[.live 1 (.ctor 2 []),.free], freshAllocs := 2, freeCount := 1 }) :=
  ⟨rfl,rfl,rfl⟩

/-- A sequence of explicit projections may be folded only when the arity and
order have been established. The second input cell stays at the same address. -/
def swapFields : AnfModule :=
  { funcs := [
    { name := "swap", params := [(0,.owned)], body := .cases 0 [
      .mk 4 false [1,2] (
        .letVal 3 (.projField 0 0) (
        .letVal 4 (.projField 0 1) (
        .letVal 5 (.ctorBox 5 [.var 4,.var 3]) (.ret (.var 5)))))] none }] }

theorem swapFields_ok :
    accepted swapFields = true ∧
    (elabPerceusSafe swapFields).funcs[0]!.body =
      .cases 0 [.mk 4 false [1,2] (.reset 1000 0 2 [3,4]
        (.letVal 5 (.reuseCtor 1000 5 [.var 4,.var 3]) (.ret (.var 5))))] none ∧
    evalPureModule 12 swapFields [.ctor 4 [.ctor 0 [],.scalar 9]] =
      some (.ctor 5 [.scalar 9,.ctor 0 []]) ∧
    evalRcModule 12 (elabPerceusSafe swapFields) [.ctor 4 [.ctor 0 [],.scalar 9]] =
      .ok (.ptr 1, { cells := #[.live 1 (.ctor 0 []),.live 1 (.ctor 5 [.scalar 9,.ptr 0])],
                     freshAllocs := 2, reuseHits := 1 }) := ⟨rfl,rfl,rfl,rfl⟩

/-- Pass one object to an owned and a borrowed parameter. The borrowed
parameter pins the old object across a shared reset. Both versions survive. -/
def snapshots : AnfModule :=
  { funcs := [
    { name := "change", params := [(0,.owned),(1,.borrowed)], body := .cases 0 [
      .mk 0 false [2] (
        .letVal 3 (.ctorBox 1 [.var 2]) (
        .letVal 4 (.ctorBox 2 [.var 1,.var 3]) (.ret (.var 4))))] none },
    { name := "caller", params := [(0,.owned)], body := .tailCall 0 [.var 0,.var 0] }],
    entryFunc := 1 }

theorem snapshots_ok :
    accepted snapshots = true ∧
    evalPureModule 16 snapshots [.ctor 0 [.ctor 3 []]] =
      some (.ctor 2 [.ctor 0 [.ctor 3 []],.ctor 1 [.ctor 3 []]]) ∧
    evalRcModule 24 (elabPerceusSafe snapshots) [.ctor 0 [.ctor 3 []]] =
      .ok (.ptr 3,
        { cells := #[.live 2 (.ctor 3 []),.live 1 (.ctor 0 [.ptr 0]),
                     .live 1 (.ctor 1 [.ptr 0]),.live 1 (.ctor 2 [.ptr 1,.ptr 2])],
          freshAllocs := 4 }) := ⟨rfl,rfl,rfl⟩

def twoEdges : AnfModule :=
  { funcs := [
    { name := "choose", params := [(0,.owned),(1,.owned),(2,.owned)],
      body := .jp 0 [3] (.letVal 4 (.ctorBox 1 [.var 0,.var 3]) (.ret (.var 4)))
        (.ifScalar (.var 1) (.jmp 0 [.var 0]) (.jmp 0 [.var 2])) }] }

theorem twoEdges_ok :
    accepted twoEdges = true ∧
    evalRcModule 16 (elabPerceusSafe twoEdges) [.ctor 9 [],.scalar 1,.scalar 8] =
      .ok (.ptr 1, { cells := #[.live 2 (.ctor 9 []),.live 1 (.ctor 1 [.ptr 0,.ptr 0])],
                     freshAllocs := 2 }) ∧
    evalRcModule 16 (elabPerceusSafe twoEdges) [.ctor 9 [],.scalar 0,.scalar 8] =
      .ok (.ptr 1, { cells := #[.live 1 (.ctor 9 []),.live 1 (.ctor 1 [.ptr 0,.scalar 8])],
                     freshAllocs := 2 }) := ⟨rfl,rfl,rfl⟩

def tailLoop : AnfModule :=
  { funcs := [
    { name := "count", params := [(0,.owned)], body := .cases 0 [
      .mk 0 true [] (.ret (.scalar 42))]
        (some (.letVal 1 (.prim .sub (.var 0) (.scalar 1)) (.tailCall 0 [.var 1]))) }] }

theorem tailLoop_ok :
    accepted tailLoop = true ∧ evalPureModule 16 tailLoop [.scalar 3] = some (.scalar 42) ∧
    evalRcModule 24 (elabPerceusSafe tailLoop) [.scalar 3] = .ok (.scalar 42,{}) :=
  ⟨rfl,rfl,rfl⟩

theorem tooth_wrong_order :
    checkPerceusModule swapFields { funcs := [
      { name := "swap", params := [(0,.owned)], body := .cases 0 [
        .mk 4 false [1,2] (.reset 7 0 2 [4,3]
          (.letVal 5 (.reuseCtor 7 5 [.var 4,.var 3]) (.ret (.var 5))))] none }] } =
        false := rfl

theorem tooth_open_hole :
    checkPerceusModule
      { funcs := [
        { name := "leaf", params := [(0,.owned)], body :=
          .cases 0 [.mk 0 false [] (.ret (.scalar 0))] none }] }
      { funcs := [
        { name := "leaf", params := [(0,.owned)], body :=
          .cases 0 [.mk 0 false [] (.reset 7 0 0 [] (.ret (.scalar 0)))] none }] } =
      false := rfl

theorem checked_example :
    compile mapPairs = some (elabPerceusSafe mapPairs) ∧
    checkPerceusModule mapPairs (elabPerceusSafe mapPairs) = true ∧
    evalPureModule 16 mapPairs [.ctor 1 [.scalar 5,.ctor 0 []]] =
      some (.ctor 1 [.scalar 6,.scalar 0]) ∧
    evalRcModule 24 (elabPerceusSafe mapPairs) [.ctor 1 [.scalar 5,.ctor 0 []]] =
      .ok (.ptr 1,
        { cells := #[.free,.live 1 (.ctor 1 [.scalar 6,.scalar 0])], freshAllocs := 2, reuseHits := 1, freeCount := 1 }) := ⟨rfl,rfl,rfl,rfl⟩

/-- Every successful source execution of a checked pair has a stable, fault-free
target execution at all sufficiently large fuel bounds. The heap represents
exactly the source value, with neither forgotten shells nor unreachable cycles. -/
theorem checkPerceusModule_sound {pureMod rcMod : AnfModule} {fuel : Nat}
    {args : List PureVal} {v : PureVal}
    (ck : checkPerceusModule pureMod rcMod = true)
    (ev : evalPureModule fuel pureMod args = some v) :
    ∃ rv g bound, (∀ k ≥ bound, evalRcModule k rcMod args = .ok (rv,g)) ∧
      ValRel g rv v ∧ Exact g rv := by
  simp only [checkPerceusModule, Bool.and_eq_true, decide_eq_true_eq, anyTrue] at ck
  obtain ⟨⟨entry,pd,hd,hb⟩,cd⟩ := ck
  unfold evalPureModule at ev
  rw [hd] at ev
  dsimp only at ev
  split at ev <;> try contradiction
  rename_i he
  obtain ⟨rd,hr,pa,nd,body⟩ := declAt cd hd
  have init := encodeArgs_sound args balancedNil
  unfold EncodedList at init
  cases eq : encodeArgs {} args with
  | mk vs h =>
    rw [eq] at init
    obtain ⟨rel,b,_⟩ := init
    obtain ⟨rv,g,⟨bound,hg⟩,hv,bg,_⟩ := entrySound (r := rcMod) cd hd hb pa nd body
      (beq_iff_eq.mp he) ev rel b
    rw [cZero] at bg
    refine ⟨rv,g,bound,?_,hv,bg.exact⟩
    intro k hk
    simp only [evalRcModule,← entry,hr,← pa,he,↓reduceIte,eq]
    exact hg k hk

theorem compile_sound {p r : AnfModule} {fuel : Nat} {args : List PureVal} {v : PureVal}
    (hc : compile p = some r) (ev : evalPureModule fuel p args = some v) :
    ∃ rv g bound, (∀ k ≥ bound, evalRcModule k r args = .ok (rv,g)) ∧
      ValRel g rv v ∧ Exact g rv := by
  simp only [compile] at hc
  split at hc <;> try contradiction
  rename_i ck
  cases hc
  exact checkPerceusModule_sound ck ev

/-! ## Axiom checks -/
#trjitt_verify_axioms addAt
#trjitt_verify_axioms zeroAt
#trjitt_verify_axioms cZero
#trjitt_verify_axioms hZero
#trjitt_verify_axioms zCount
#trjitt_verify_axioms zHoles
#trjitt_verify_axioms assocC
#trjitt_verify_axioms assocH
#trjitt_verify_axioms flipC
#trjitt_verify_axioms flipH
#trjitt_verify_axioms Frame.refl
#trjitt_verify_axioms Frame.left
#trjitt_verify_axioms Frame.right
#trjitt_verify_axioms Frame.trans
#trjitt_verify_axioms pinRef
#trjitt_verify_axioms refsCons
#trjitt_verify_axioms ownsBind
#trjitt_verify_axioms Frame.list
#trjitt_verify_axioms Edit.counters
#trjitt_verify_axioms editSet
#trjitt_verify_axioms editPush
#trjitt_verify_axioms Edit.balance
#trjitt_verify_axioms Edit.keep
#trjitt_verify_axioms Edit.changeCount
#trjitt_verify_axioms childBound
#trjitt_verify_axioms Edit.replace
#trjitt_verify_axioms Balanced.rooted
#trjitt_verify_axioms validPtr
#trjitt_verify_axioms duplicate
#trjitt_verify_axioms duplicateMany
#trjitt_verify_axioms decrement
#trjitt_verify_axioms detach
#trjitt_verify_axioms makeLive
#trjitt_verify_axioms allocate
#trjitt_verify_axioms freeHole
#trjitt_verify_axioms reset
#trjitt_verify_axioms construct
#trjitt_verify_axioms Eventually.step
#trjitt_verify_axioms Eventually.both
#trjitt_verify_axioms Balanced.copy
#trjitt_verify_axioms sameCells
#trjitt_verify_axioms dropList
#trjitt_verify_axioms dropPtr
#trjitt_verify_axioms dropSound
#trjitt_verify_axioms tailCallBorrow_ok
#trjitt_verify_axioms jpFreeOwned_ok
#trjitt_verify_axioms casesBorrowedField_ok
#trjitt_verify_axioms sharePair_ok
#trjitt_verify_axioms mapPairs_ok
#trjitt_verify_axioms tooth_leak
#trjitt_verify_axioms tooth_double_drop
#trjitt_verify_axioms tooth_missing_dup
#trjitt_verify_axioms tooth_late_dup
#trjitt_verify_axioms bindings_mem
#trjitt_verify_axioms removeBinding
#trjitt_verify_axioms Match.peekVar
#trjitt_verify_axioms Match.root
#trjitt_verify_axioms Match.clear
#trjitt_verify_axioms Match.move
#trjitt_verify_axioms Match.keep
#trjitt_verify_axioms Match.dup
#trjitt_verify_axioms Match.read
#trjitt_verify_axioms Shrinks.refl
#trjitt_verify_axioms Shrinks.trans
#trjitt_verify_axioms Match.consume
#trjitt_verify_axioms Match.take
#trjitt_verify_axioms Match.takeAll
#trjitt_verify_axioms removeTok
#trjitt_verify_axioms Match.release
#trjitt_verify_axioms lookupBind
#trjitt_verify_axioms lookupMany
#trjitt_verify_axioms Match.relabel
#trjitt_verify_axioms Match.changeStore
#trjitt_verify_axioms Match.bind
#trjitt_verify_axioms Match.lend
#trjitt_verify_axioms Match.many
#trjitt_verify_axioms manyCounts
#trjitt_verify_axioms Match.empty
#trjitt_verify_axioms formal_mem
#trjitt_verify_axioms formalLoans
#trjitt_verify_axioms formalReuse
#trjitt_verify_axioms swapHead
#trjitt_verify_axioms extendOwned
#trjitt_verify_axioms extendBorrow
#trjitt_verify_axioms matchNil
#trjitt_verify_axioms Match.prepare
#trjitt_verify_axioms callSound
#trjitt_verify_axioms rhsSound
#trjitt_verify_axioms protect
#trjitt_verify_axioms JOk.agree
#trjitt_verify_axioms JOk.bind
#trjitt_verify_axioms JOk.bindMany
#trjitt_verify_axioms JOk.weaken
#trjitt_verify_axioms JOk.find
#trjitt_verify_axioms anyTrue
#trjitt_verify_axioms jumpSound
#trjitt_verify_axioms resultPre
#trjitt_verify_axioms dupSound
#trjitt_verify_axioms dropStep
#trjitt_verify_axioms freeStep
#trjitt_verify_axioms projectRel
#trjitt_verify_axioms projection
#trjitt_verify_axioms decomposeLet
#trjitt_verify_axioms evalLet
#trjitt_verify_axioms letSound
#trjitt_verify_axioms tailSound
#trjitt_verify_axioms noMatch
#trjitt_verify_axioms selection
#trjitt_verify_axioms Match.underLoans
#trjitt_verify_axioms projected_sound
#trjitt_verify_axioms resetArm
#trjitt_verify_axioms armSound
#trjitt_verify_axioms casesSound
#trjitt_verify_axioms jpSound
#trjitt_verify_axioms ifSound
#trjitt_verify_axioms retSound
#trjitt_verify_axioms simStep
#trjitt_verify_axioms declAt
#trjitt_verify_axioms simCalls
#trjitt_verify_axioms simulation
#trjitt_verify_axioms encodeVal_sound
#trjitt_verify_axioms encodeArgs_sound
#trjitt_verify_axioms balancedNil
#trjitt_verify_axioms initMatch
#trjitt_verify_axioms Balanced.exact
#trjitt_verify_axioms formalTransferred
#trjitt_verify_axioms transferredNames
#trjitt_verify_axioms evalActuals
#trjitt_verify_axioms entrySound
#trjitt_verify_axioms Exact.ownership
#trjitt_verify_axioms rbInsert_ok
#trjitt_verify_axioms borrowedProject_ok
#trjitt_verify_axioms swapFields_ok
#trjitt_verify_axioms snapshots_ok
#trjitt_verify_axioms twoEdges_ok
#trjitt_verify_axioms tailLoop_ok
#trjitt_verify_axioms tooth_wrong_order
#trjitt_verify_axioms tooth_open_hole
#trjitt_verify_axioms checked_example
#trjitt_verify_axioms checkPerceusModule_sound
#trjitt_verify_axioms compile_sound

end Sinter.Perceus.CheckPerceusSim
