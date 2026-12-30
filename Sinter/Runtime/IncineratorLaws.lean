/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.IncineratorOps

set_option autoImplicit false
namespace Sinter.Runtime.IncineratorGc

def payload (shift : Nat) := max 1024 (2^shift)
def slots (shift : Nat) := (32768 - payload shift) / 2^shift

theorem geometry :
    3 * (32 * 8) + 256 = 1024 ∧
    [4,5,6,7,8,9,10,11,12].map slots = [1984,992,496,248,124,62,31,15,7] ∧
    1024 * 32 = 32768 := by decide +kernel

theorem physical_slot {shift i : Nat} (lo : 4 ≤ shift) (hi : i < slots shift) :
    i < 1984 ∧ payload shift + ((i+1) <<< shift) ≤ 32768 := by
  have stride : 16 ≤ 2^shift := Nat.pow_le_pow_right (by decide : 0 < 2) lo
  have size := (Nat.le_div_iff_mul_le (Nat.two_pow_pos shift)).mp
    (show i + 1 ≤ (32768 - payload shift) / 2^shift from hi)
  have small := Nat.mul_le_mul_left (i+1) stride
  have start : 1024 ≤ payload shift := Nat.le_max_left _ _
  rw [Nat.shiftLeft_eq]
  omega

theorem slotAddr_injective {b : UInt64} {shift i j : Nat}
    (aligned : b.toNat % 32768 = 0) (lo : 4 ≤ shift)
    (hi : i < slots shift) (hj : j < slots shift)
    (eq : slotAddr b (payload shift) shift i = slotAddr b (payload shift) shift j) : i = j := by
  obtain ⟨li,fi⟩ := physical_slot lo hi
  obtain ⟨lj,fj⟩ := physical_slot lo hj
  have h := payloadIndex_slotAddr b _ _ _ aligned (by omega : i < 2048) fi
  rw [eq, payloadIndex_slotAddr b _ _ _ aligned (by omega : j < 2048) fj] at h
  exact Option.some.inj h.symm

theorem slots_nonoverlap {shift i j : Nat} (lt : i < j) :
    payload shift + (i <<< shift) + 2^shift ≤ payload shift + (j <<< shift) := by
  have h := Nat.mul_le_mul_right (2^shift) lt
  rw [Nat.succ_mul] at h
  simp only [Nat.shiftLeft_eq]
  omega

#trjitt_verify_axioms geometry
#trjitt_verify_axioms physical_slot
#trjitt_verify_axioms slotAddr_injective
#trjitt_verify_axioms slots_nonoverlap

/-- The roots supplied to the snapshot include every allocated Perceus
    owner. A queued shell can retain a zero header and still be an owner. -/
def withOwners (h : Heap) (roots : List Nat) :=
  roots ++ (List.range 2048).filter fun i => h.seg.isAllocated i && h.seg.isOwned i

theorem owner_root {h : Heap} {i : Nat} (roots : List Nat)
    (a : h.seg.isAllocated i = true) (o : h.seg.isOwned i = true) :
    Reachable h (withOwners h roots) i := by
  exact .root (by simp [withOwners, a, o, Segment.allocated_lt a])

theorem shared_survives {g snap last swept : GC} {roots : List Nat}
    {events : List Event} {i : Nat}
    (start : enterSync2 g (withOwners g.heap roots) = some snap)
    (valid : ∀ x, Reachable snap.heap (withOwners g.heap roots) x →
        snap.heap.seg.isAllocated x = true)
    (trace : run snap events = some last) (cut : enterSweep last = some swept)
    (live : Reachable snap.heap (withOwners g.heap roots) i)
    (shared : snap.heap.seg.isOwned i = false) :
    swept.heap.seg.isAllocated i = true :=
  incinerator_satb_never_reclaims_live start valid trace cut (.inl ⟨live,.inl shared⟩)

#trjitt_verify_axioms owner_root
#trjitt_verify_axioms shared_survives

/-- An isolated region may have arbitrary internal edges, including
    back edges and shared tails. SATB entries count as roots for this cut.
    A former referent may be floating garbage for one more cycle. -/
structure Isolated (dead : Nat → Prop) (g : GC) : Prop where
  white : ∀ i, dead i → g.heap.seg.isMarked i = false
  unowned : ∀ i, dead i → g.heap.seg.isOwned i = false
  pending : ∀ i ∈ g.todo, ¬dead i
  logged : ∀ i ∈ g.buffered, ¬dead i
  incoming : ∀ x, ¬dead x → ∀ y ∈ g.heap.refs x, ¬dead y

variable {dead : Nat → Prop} {g out : GC}

theorem Isolated.publish (h : Isolated dead g) : Isolated dead (IncineratorGc.publish g) := by
  refine ⟨h.white,h.unowned,?_,?_,h.incoming⟩
  · intro i mem
    exact (List.mem_append.mp mem).elim (h.logged i) (h.pending i)
  · simp [GC.buffered,GC.satb,IncineratorGc.publish]

theorem Isolated.scan (h : Isolated dead g) (ok : IncineratorGc.scan g = some out) :
    Isolated dead out := by
  unfold IncineratorGc.scan at ok
  split at ok
  · split at ok
    · contradiction
    · next i tail todo =>
      have outside := h.pending i (by rw [todo]; simp)
      have rest : ∀ j ∈ tail, ¬dead j :=
        fun j mem => h.pending j (by rw [todo]; exact List.mem_cons_of_mem _ mem)
      split at ok
      · cases ok
        exact ⟨h.white,h.unowned,rest,h.logged,h.incoming⟩
      · next fresh =>
        cases ok
        refine ⟨?_,h.unowned,?_,h.logged,h.incoming⟩
        · intro j dj
          have a : g.heap.seg.isAllocated i = true := by
            cases he : g.heap.seg.isAllocated i
            · exact False.elim (fresh (.inr he))
            · rfl
          have neq : j ≠ i := fun e => outside (e ▸ dj)
          change testSlot (putSlot g.heap.seg.markWords i true) j = false
          rw [test_putSlot g.heap.seg.markSize (Segment.allocated_lt a), ite_eq_right neq]
          exact h.white j dj
        · intro j mem
          exact (List.mem_append.mp mem).elim (h.incoming i outside j) (rest j)
  · contradiction

/-- Arbitrarily many worklist operations, including duplicate entries. -/
inductive Drain : GC → GC → Prop where
  | stop (a) : Drain a a
  | pop {a b c} : scan a = some b → Drain b c → Drain a c
  | merge {a c} : Drain (publish a) c → Drain a c

theorem isolated_reclaimed (h : Isolated dead g) {last : GC}
    (steps : Drain g last) (cut : enterSweep last = some out) :
    ∀ i, dead i → out.heap.seg.isAllocated i = false := by
  have finalState : Isolated dead last := by
    clear cut
    induction steps with
    | stop => exact h
    | pop step _ ih => exact ih (h.scan step)
    | merge _ ih => exact ih h.publish
  unfold enterSweep at cut
  split at cut
  · cases cut
    intro i di
    change (sweepSegmentBitwise last.heap.seg).isAllocated i = false
    by_cases hi : i < 2048
    · rw [sweepSegmentBitwise_preserves_perceus_and_marked _ _ hi,
        finalState.white i di, finalState.unowned i di]
      simp
    · cases e : (sweepSegmentBitwise last.heap.seg).isAllocated i
      · rfl
      · exact False.elim (hi (Segment.allocated_lt e))
  · contradiction

#trjitt_verify_axioms Isolated.publish
#trjitt_verify_axioms Isolated.scan
#trjitt_verify_axioms isolated_reclaimed

/-- Instantiate isolation with the complement of actual inductive
    reachability. No acyclicity, bound on path length or incoming-edge
    hypothesis is required. Roots at the cut include pending SATB entries.
    Unallocated reservation bits are outside the candidate graph. -/
theorem unreachable_reclaimed {last : GC} (roots : List Nat)
    (white : ∀ i, g.heap.seg.isMarked i = false)
    (owners : ∀ i, g.heap.seg.isOwned i = true → i ∈ roots)
    (seed : ∀ i ∈ g.todo, i ∈ roots)
    (logs : ∀ i ∈ g.buffered, i ∈ roots)
    (steps : Drain g last) (cut : enterSweep last = some out) :
    ∀ i, ¬Reachable g.heap roots i → out.heap.seg.isAllocated i = false := by
  apply isolated_reclaimed (dead := fun i => ¬Reachable g.heap roots i) _ steps cut
  refine ⟨fun i _ => white i,?_,?_,?_,?_⟩
  · intro i dead
    cases owned : g.heap.seg.isOwned i with
    | false => rfl
    | true => exact False.elim (dead (.root (owners i owned)))
  · exact fun i mem dead => dead (.root (seed i mem))
  · exact fun i mem dead => dead (.root (logs i mem))
  · intro i live j edge dead
    exact live (fun path => dead (.edge path edge))

#trjitt_verify_axioms unreachable_reclaimed

/-- A partial word with one live bit disproves summary-based recycling.
    A word of sentinels can also make an empty segment's summary nonzero. -/
theorem tooth_summary_is_not_occupancy :
    let a := Segment.empty.setAllocated 0 (by decide) true
    let reserved := emptyWords.set! 31 allOnes
    let b := Segment.ofWords reserved reserved emptyWords rfl rfl rfl
    a.fullSummary = 0 ∧ a.isAllocated 0 = true ∧
    b.fullSummary = 0x80000000 ∧ b.isAllocated 1983 = false := by decide +kernel

#trjitt_verify_axioms tooth_summary_is_not_occupancy

/-- Model a coalesced extent by its base and byte length. Splitting
    consumes the prefix, irrespective of its previous size class. -/
def takeExtent (base bytes request : Nat) : Option (Nat × Nat × Nat) :=
  if 0 < request ∧ request ≤ bytes ∧ request % 32768 = 0 then
    some (base,base + request,bytes - request)
  else none

theorem reuse_conserves {base bytes request p next rest : Nat}
    (aligned : base % 32768 = 0)
    (take : takeExtent base bytes request = some (p,next,rest)) :
    p = base ∧ p + request = next ∧ next + rest = base + bytes ∧
    next % 32768 = 0 ∧ request + rest = bytes := by
  unfold takeExtent at take
  split at take
  · cases take; omega
  · contradiction

theorem cross_class_reuse (b n : Nat) :
    takeExtent b ((n+1)*32768) 32768 = some (b,b+32768,n*32768) ∧
    slots 4 * 16 = slots 7 * 128 ∧ slots 4 * 16 = 31744 := by
  refine ⟨?_,by decide,by decide⟩
  simp [takeExtent, Nat.succ_mul]

#trjitt_verify_axioms reuse_conserves
#trjitt_verify_axioms cross_class_reuse
/-- The exact xor used on refill, including bit 31. A nonzero
    candidate mask has a first set bit below 32, and that word has
    an actual hole. Every earlier word is full. -/
theorem summary_tzcnt (s : Segment) (nz : s.fullSummary ^^^ 0xffffffff ≠ 0) :
    let w := tzcnt (s.fullSummary ^^^ 0xffffffff)
    w < 32 ∧ word s.allocWords w ≠ allOnes ∧
    ∀ j < w, word s.allocWords j = allOnes := by
  let mask := s.fullSummary ^^^ 0xffffffff
  have test (i : Nat) (hi : i < 64) :
      bit mask i = (decide (i < 32) && !(word s.allocWords i == allOnes)) := by
    have low : bit 0xffffffff i = decide (i < 32) := by
      change Nat.testBit (2^32 - 1) i = _
      rw [Nat.testBit_two_pow_sub_one]
    have xorBit : bit mask i = (bit s.fullSummary i ^^ bit 0xffffffff i) :=
      BitVec.getLsbD_xor
    rw [xorBit, low, s.summary i hi]
    cases decide (i < 32) <;> cases word s.allocWords i == allOnes <;> rfl
  have bound : tzcnt mask < 64 := IncineratorFastInline.ctz_bound nz
  obtain ⟨hit,earlier⟩ := tzcnt_first mask bound
  rw [test _ bound] at hit
  simp at hit
  refine ⟨hit.1, hit.2, ?_⟩
  intro j hj
  have eq := earlier j hj
  have lt : j < 32 := Nat.lt_trans hj hit.1
  rw [test _ (by omega)] at eq
  simpa [lt] using eq

#trjitt_verify_axioms summary_tzcnt

/-- A physical extent is a contiguous sequence of segment addresses.
    The list abstraction tracks individual segments through coalescing,
    including their order and multiplicity. -/
def bases (b n : Nat) := (List.range n).map fun i => b + i*32768

theorem coalesce_exact (b left right : Nat) :
    bases b (left + right) =
      bases b left ++ bases (b + left*32768) right := by
  induction right with
  | zero => simp [bases]
  | succ n ih =>
    change bases b (left + n + 1) = _
    have next (s k : Nat) : bases s (k+1) = bases s k ++ [s + k*32768] := by
      simp [bases, List.range_succ]
    rw [next, next (b + left*32768), ih, List.append_assoc, Nat.add_mul, Nat.add_assoc]

theorem reformat_conserves_pool (b left n right : Nat) :
    let middle := b + left*32768
    bases b (left + n + right) =
      bases b left ++ bases middle n ++ bases (middle+n*32768) right ∧
    (bases middle n).length = n ∧
    (bases middle n).length * slots 4 * 16 = (bases middle n).length * slots 7 * 128 := by
  dsimp only
  rw [coalesce_exact b (left+n), coalesce_exact b left n, Nat.add_mul, Nat.add_assoc]
  simp [bases, Nat.mul_assoc, show slots 4 * 16 = slots 7 * 128 by decide]

#trjitt_verify_axioms coalesce_exact
#trjitt_verify_axioms reformat_conserves_pool


open Sinter.Ir

theorem Votes.order {rf : EventRelation} {v vs} (h : Votes rf v vs) :
    v.order = .acqRel := by cases h <;> assumption

/-- All stores sequenced before a vote reach the final voter. -/
theorem Votes.visible {rf po : EventRelation} {last vs w v}
    (h : Votes rf last vs) (member : v ∈ vs) (write : po w v) :
    HappensBefore po rf w last := by
  induction h with
  | first e _ =>
    obtain rfl := List.mem_singleton.mp member
    exact .program write
  | next prior rfEdge ord ih =>
    rcases List.mem_cons.mp member with rfl | earlier
    · exact .program write
    · exact .trans (ih earlier) (.synchronize (.inr (.inl prior.order))
        (.inr (.inl ord)) rfEdge)

/-- The acquire must observe this epoch's publication, after the last
    vote. This covers writes to private roots and logs by *any* voter. -/
theorem epoch_happens_before {rf po : EventRelation} {last vs w v pub load use}
    (h : Votes rf last vs) (member : v ∈ vs) (write : po w v)
    (publish : po last pub) (rel : pub.order = .release)
    (observed : rf pub load) (acq : load.order = .acquire) (read : po load use) :
    HappensBefore po rf w use :=
  .trans (h.visible member write) (.trans (.program publish)
    (.trans (.synchronize (.inl rel) (.inl acq) observed) (.program read)))

theorem channel_happens_before {rf po : EventRelation} {write send recv read}
    (init : po write send) (publish : send.order = .acqRel)
    (delivered : rf send recv) (consume : recv.order = .acqRel) (use : po recv read) :
    HappensBefore po rf write read :=
  .trans (.program init) (.trans (.synchronize (.inr (.inl publish))
      (.inr (.inl consume)) delivered) (.program use))

/-- Every permutation of racing fetch-or operations preserves all
    previously marked bits and includes every contributed bit. -/
theorem fetch_or_union (i : Nat) (ms : List UInt64) (x : UInt64) :
    bit (ms.foldl (AtomicRmwOp.apply .or64) x) i = true ↔
      bit x i = true ∨ ∃ m ∈ ms, bit m i = true := by
  induction ms generalizing x with
  | nil => simp
  | cons m ms ih =>
    have step : bit (AtomicRmwOp.apply .or64 x m) i = (bit x i || bit m i) :=
      BitVec.getLsbD_or
    simp only [List.foldl_cons, ih, step, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((hx | hm) | ⟨k,hk,hit⟩)
      · exact .inl hx
      · exact .inr ⟨m,.inl rfl,hm⟩
      · exact .inr ⟨k,.inr hk,hit⟩
    · rintro (hx | ⟨k,rfl | hk,hit⟩)
      · exact .inl (.inl hx)
      · exact .inl (.inr hit)
      · exact .inr ⟨k,hk,hit⟩

theorem mark_nonclobber (s : Segment) {i j : Nat} (hi : i < 2048) (hj : j < 2048) :
    let t := (s.setMark i true).setMark j true
    t.allocWords = s.allocWords ∧ t.perceusOwnedWords = s.perceusOwnedWords ∧
    t.nonFullSummary = s.nonFullSummary ∧ t.isMarked i = true ∧ t.isMarked j = true := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · apply (test_putSlot (s.setMark i true).markSize hj true i).trans
    split
    · rfl
    · exact (test_putSlot s.markSize hi true i).trans (ite_eq_left rfl)
  · exact (test_putSlot (s.setMark i true).markSize hj true j).trans (ite_eq_left rfl)

#trjitt_verify_axioms epoch_happens_before
#trjitt_verify_axioms channel_happens_before
#trjitt_verify_axioms fetch_or_union
#trjitt_verify_axioms mark_nonclobber

end Sinter.Runtime.IncineratorGc
