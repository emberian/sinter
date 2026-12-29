/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Runtime.IncineratorGc
import Sinter.Cert.CheckNative
import Sinter.Object.Elf64Host
import Sinter.Object.MachO64Host

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 16000000

namespace Sinter.Runtime.IncineratorFastInline
open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Runtime.IncineratorGc Sinter.Isa.FloatSimd

/-! ## One lease per active class

A lease starts at a word boundary. Its local remainder is the only state
modified by a pop. Only the owner may inspect the maps until the flush.
-/

abbrev ctz64 := tzcnt
abbrev testBit := bit

private theorem ctz_bound {m : UInt64} (hm : m ≠ 0) : ctz64 m < 64 := by
  have h : m.toBitVec ≠ 0#64 := fun e => hm (UInt64.toBitVec_inj.mp e)
  exact BitVec.ctz_lt_iff_ne_zero.mpr h

theorem blsr_clears_ctz_and_preserves_others (m : UInt64) (hm : m ≠ 0) :
    let b := ctz64 m
    testBit m b = true ∧ testBit (m &&& (m - 1)) b = false ∧
    ∀ j, j ≠ b → j < 64 → testBit (m &&& (m - 1)) j = testBit m j := by
  have hb := ctz_bound hm
  obtain ⟨hit, lower⟩ := tzcnt_first m hb
  have dec (i : Nat) (hi : i < 64) :
      bit (m - 1) i = !(bit m i ^^ decide (∃ j < i, bit m j = true)) := by
    change (m.toBitVec - 1#64).getLsbD i = _
    rw [← BitVec.not_neg, BitVec.getLsbD_not, BitVec.getLsbD_neg]
    simp only [hi, decide_true, Bool.true_and, bit]
    rfl
  have andBit (j : Nat) : bit (m &&& (m - 1)) j = (bit m j && bit (m - 1) j) :=
    BitVec.getLsbD_and
  refine ⟨hit, ?_, fun j ne hj => ?_⟩
  · have no : ¬∃ j < tzcnt m, bit m j = true := by
      rintro ⟨j, hj, bad⟩
      rw [lower j hj] at bad
      contradiction
    simp only [testBit, ctz64, andBit, dec _ hb, no, hit, decide_false]
    rfl
  · unfold testBit
    rcases Nat.lt_or_gt_of_ne ne with lt | gt
    · rw [andBit, lower j lt, Bool.false_and]
    · have yes : ∃ i < j, bit m i = true := ⟨_, gt, hit⟩
      rw [andBit, dec j hj, decide_eq_true yes]
      cases bit m j <;> rfl

def popFreeBitBlsr (m : UInt64) : Nat × UInt64 := (ctz64 m, m &&& (m - 1))

def popcount (m : UInt64) : Nat := m.toBitVec.cpop.toNat

private theorem pop_count {m : UInt64} (hm : m ≠ 0) :
    popcount (popFreeBitBlsr m).2 + 1 = popcount m := by
  obtain ⟨hit, gone, same⟩ := blsr_clears_ctz_and_preserves_others m hm
  have step (n : Nat) (hn : n ≤ 64) :
      (m &&& (m-1)).toBitVec.cpopNatRec n 0 + (if ctz64 m < n then 1 else 0) =
      m.toBitVec.cpopNatRec n 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      specialize ih (by omega)
      rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_succ,
          BitVec.cpopNatRec_add, BitVec.cpopNatRec_add]
      by_cases h : n = ctz64 m
      · subst n
        simp only [testBit, bit] at hit gone
        rw [hit, gone]
        simp at ih ⊢
        omega
      · unfold testBit bit at same
        simp only [same n h hn, show (ctz64 m < n + 1) = (ctz64 m < n) by apply propext; omega]
        omega
  unfold popcount
  rw [BitVec.toNat_cpop, BitVec.toNat_cpop]
  simpa only [popFreeBitBlsr, ite_eq_left (ctz_bound hm)] using step 64 (by decide)

#trjitt_verify_axioms ctz_bound
#trjitt_verify_axioms blsr_clears_ctz_and_preserves_others
#trjitt_verify_axioms pop_count

/-- Reduce the actual cursor-first branch of the collector. No property
    of the fallback scan is needed while this word still has free bits. -/
private theorem atCursor (s : Segment) (w b : Nat) (hw : w < 8)
    (hc : s.cursor / 64 % 8 = w)
    (hb : tzcnt (freeMask (word s.allocWords w) (s.cursor % 64)) = b)
    (bound : b < 64) :
    allocSlotBitmap s = some (w * 64 + b,
      { s.setAllocated (w * 64 + b) (by omega) true with cursor := (w * 64 + b + 1) % 512 }) := by
  have lt : tzcnt (freeMask (word s.allocWords (s.cursor / 64 % 8)) (s.cursor % 64)) < 64 := by
    rw [hc, hb]; exact bound
  let x := s.cursor / 64 % 8
  let y := tzcnt (freeMask (word s.allocWords x) (s.cursor % 64))
  have mk (h : y < 64) : x * 64 + y < 512 ∧ s.isAllocated (x * 64 + y) = false := by
    have hx : x < 8 := by unfold x; omega
    refine ⟨by omega, ?_⟩
    unfold Segment.isAllocated testSlot
    rw [show (x * 64 + y) / 64 = x by omega, show (x * 64 + y) % 64 = y by omega]
    exact (tzcnt_freeMask _ _ (by omega) h).2.1
  unfold allocSlotBitmap
  split <;> rename_i hslot <;> (conv at hslot => lhs; whnf)
  all_goals
    split at hslot <;> rename_i hscan
    all_goals
      change (if h : y < 64 then some ⟨x * 64 + y, mk h⟩ else none :
        Option {i : Nat // i < 512 ∧ s.isAllocated i = false}) = _ at hscan
      rw [dite_eq_left lt] at hscan
      cases hscan <;> cases hslot <;> simp only [y, x, hc, hb]

#trjitt_verify_axioms atCursor

structure WordMaps where
  alloc : UInt64
  owned : UInt64
  mark : UInt64
  deriving DecidableEq

def maps (s : Segment) (w : Nat) : WordMaps :=
  ⟨word s.allocWords w, word s.perceusOwnedWords w, word s.markWords w⟩

def WordMaps.bits (a : WordMaps) (i : Nat) :=
  (bit a.alloc i, bit a.owned i, bit a.mark i)

/-- Unallocated slots are neither owned nor marked. The collector's segment
    type enforces sizes and summary consistency but does not require this. -/
def WordMaps.clean (a : WordMaps) : Prop :=
  ∀ i, i < 64 → bit a.alloc i = false → bit a.owned i = false ∧ bit a.mark i = false

structure WordLease where
  committed : WordMaps
  remaining : UInt64

def claimFreeWord (a : WordMaps) (black : Bool) : WordLease :=
  let f := ~~~a.alloc
  ⟨⟨allOnes, a.owned ||| f, if black then a.mark ||| f else a.mark⟩, f⟩

def flushUnusedLease (l : WordLease) : WordMaps :=
  let keep := ~~~l.remaining
  ⟨l.committed.alloc &&& keep, l.committed.owned &&& keep, l.committed.mark &&& keep⟩

def afterPop (l : WordLease) : WordLease :=
  { l with remaining := (popFreeBitBlsr l.remaining).2 }

/-- The unconsumed bits stand for reservations, never published roots. -/
private def Matches (l : WordLease) (a : WordMaps) (black : Bool) : Prop :=
  ∀ i, i < 64 →
    if bit l.remaining i then
      a.bits i = (false,false,false) ∧ l.committed.bits i = (true,true,black)
    else
      bit a.alloc i = true ∧ l.committed.bits i = a.bits i

private theorem claim_matches {a : WordMaps} (clean : a.clean) (black : Bool) :
    Matches (claimFreeWord a black) a black := by
  intro i hi
  have full : bit allOnes i = true := by
    unfold bit
    rw [show allOnes.toBitVec = ~~~(0#64) from rfl, BitVec.getLsbD_not, BitVec.getLsbD_zero]
    simp [hi]
  have inv : bit (~~~a.alloc) i = !(bit a.alloc i) := by simp [bit, hi]
  have bor (x y : UInt64) : bit (x ||| y) i = (bit x i || bit y i) := BitVec.getLsbD_or
  cases h : bit a.alloc i with
  | false =>
    obtain ⟨p,m⟩ := clean i hi h
    cases black <;> simp [claimFreeWord, WordMaps.bits, full, bor, inv, h, p, m]
  | true => cases black <;> simp [claimFreeWord, WordMaps.bits, full, bor, inv, h]

private theorem matches_remaining {l : WordLease} {a : WordMaps} {black : Bool}
    (h : Matches l a black) : l.remaining = ~~~a.alloc := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have spec := h i hi
  change bit l.remaining i = bit (~~~a.alloc) i
  rw [show bit (~~~a.alloc) i = !(bit a.alloc i) by simp [bit, hi]]
  cases b : bit l.remaining i <;> simp [b, WordMaps.bits] at spec <;> simp [spec.1]

private theorem flush_matches {l : WordLease} {a : WordMaps} {black : Bool}
    (h : Matches l a black) : flushUnusedLease l = a := by
  have each (i : Nat) (hi : i < 64) : (flushUnusedLease l).bits i = a.bits i := by
    have spec := h i hi
    have inv : bit (~~~l.remaining) i = !(bit l.remaining i) := by simp [bit, hi]
    have band (x y : UInt64) : bit (x &&& y) i = (bit x i && bit y i) := BitVec.getLsbD_and
    cases b : bit l.remaining i <;> simp [b] at spec
    · simpa only [flushUnusedLease, WordMaps.bits, band, inv, b, Bool.not_false, Bool.and_true]
        using spec.2
    · rw [spec.1]
      simp [flushUnusedLease, WordMaps.bits, band, inv, b]
  suffices ∀ x y : WordMaps, (∀ i, i < 64 → x.bits i = y.bits i) → x = y from
    this _ _ each
  rintro ⟨a,p,m⟩ ⟨b,q,n⟩ eq
  simp only [WordMaps.bits, Prod.mk.injEq] at eq
  simp only [WordMaps.mk.injEq]
  exact ⟨UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => (eq i hi).1),
    UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => (eq i hi).2.1),
    UInt64.eq_of_toBitVec_eq (BitVec.eq_of_getLsbD_eq fun i hi => (eq i hi).2.2)⟩

/-- The scalar cursor is allowed to skip any already consumed prefix. -/
private theorem suffix_eq {a m : UInt64} (hm : m = ~~~a) {c : Nat}
    (hc : c < 64) (le : c ≤ ctz64 m) : freeMask a c = m := by
  have hs : (c.toUInt64.toBitVec % 64).toNat = c := by
    change c.toUInt64.toNat % 64 = c
    rw [show c.toUInt64.toNat = c from UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega),
        Nat.mod_eq_of_lt hc]
  unfold freeMask
  rw [ite_eq_left hc, ← hm]
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [UInt64.toBitVec_and, UInt64.toBitVec_shiftLeft, BitVec.getLsbD_and,
    BitVec.shiftLeft_eq', hs, BitVec.getLsbD_shiftLeft,
    show allOnes.toBitVec = ~~~(0#64) from rfl, BitVec.getLsbD_not, BitVec.getLsbD_zero]
  by_cases before : i < c
  · rw [BitVec.getLsbD_false_of_lt_ctz (Nat.lt_of_lt_of_le before le), Bool.false_and]
  · simp [show c ≤ i by omega, hi, show i - c < 64 by omega]

private theorem update_bit {a : Array UInt64} (ha : a.size = 8)
    {w b j : Nat} (hw : w < 8) (hb : b < 64) (hj : j < 64) (v : Bool) :
    bit (word (putSlot a (w * 64 + b) v) w) j = if j = b then v else bit (word a w) j := by
  unfold word putSlot
  rw [show (w * 64 + b) / 64 = w by omega, show (w * 64 + b) % 64 = b by omega,
      Array.getElem?_setIfInBounds, ite_eq_left (show w < a.size by omega)]
  simp only [word]
  by_cases h : j = b
  · subst j; cases v <;> simp [bit, putBit, hb]
  · cases v <;> simp [bit, putBit, hj, h]

private theorem pop_matches {l : WordLease} {a a' : WordMaps} {black : Bool}
    (h : Matches l a black) (nz : l.remaining ≠ 0)
    (set : ∀ i, i < 64 → a'.bits i =
      if i = ctz64 l.remaining then (true,true,black) else a.bits i) :
    Matches (afterPop l) a' black := by
  obtain ⟨yes,no,rest⟩ := blsr_clears_ctz_and_preserves_others _ nz
  intro i hi
  have prior := h i hi
  have next := set i hi
  have alloc : bit a'.alloc i = (a'.bits i).1 := rfl
  by_cases eq : i = ctz64 l.remaining
  · subst i
    simp only [testBit] at yes no
    simp [yes] at prior
    simp [afterPop, popFreeBitBlsr, no, alloc, next, prior.2]
  · have keep : bit (afterPop l).remaining i = bit l.remaining i := rest i eq hi
    rw [ite_eq_right eq] at next
    rw [keep, alloc, next]
    exact prior

private theorem next_ctz {l : WordLease} (nz : l.remaining ≠ 0)
    (more : (afterPop l).remaining ≠ 0) :
    ctz64 l.remaining < ctz64 (afterPop l).remaining := by
  have pos := ctz_bound more
  have hit := (tzcnt_first _ pos).1
  obtain ⟨_,gone,rest⟩ := blsr_clears_ctz_and_preserves_others _ nz
  let j := ctz64 (afterPop l).remaining
  have ne : j ≠ ctz64 l.remaining := by
    intro eq
    have bad : testBit (popFreeBitBlsr l.remaining).2 j = true := hit
    rw [eq] at bad
    exact Bool.noConfusion (bad.symm.trans gone)
  apply Nat.lt_of_not_ge
  intro le
  have before : j < ctz64 l.remaining := by omega
  have bad := (rest j ne pos).symm.trans hit
  exact Bool.noConfusion (bad.symm.trans ((tzcnt_first _ (ctz_bound nz)).2 j before))

#trjitt_verify_axioms claim_matches
#trjitt_verify_axioms matches_remaining
#trjitt_verify_axioms flush_matches
#trjitt_verify_axioms suffix_eq
#trjitt_verify_axioms update_bit
#trjitt_verify_axioms pop_matches
#trjitt_verify_axioms next_ctz

/-- The precondition on the number of pops ensures the mask never runs out. -/
def popMany (w : Nat) (l : WordLease) : Nat → List Nat × WordLease
  | 0 => ([], l)
  | k+1 =>
    let tail := popMany w (afterPop l) k
    ((w * 64 + (popFreeBitBlsr l.remaining).1) :: tail.1, tail.2)

/-- Run the existing allocator, with one local reference per constructor. -/
def scalarMany (h : Heap) (black : Bool) : Nat → Option (List Nat × Heap)
  | 0 => some ([], h)
  | k+1 => do
    let (i, h') ← h.alloc 1 black 0 []
    let (is, out) ← scalarMany h' black k
    return (i :: is, out)

private def CursorOK (w : Nat) (s : Segment) (l : WordLease) : Prop :=
  l.remaining ≠ 0 → s.cursor / 64 % 8 = w ∧ s.cursor % 64 ≤ ctz64 l.remaining

private theorem pop_one {w : Nat} (hw : w < 8) {h : Heap} {black : Bool} {l : WordLease}
    (inv : Matches l (maps h.seg w) black) (ok : CursorOK w h.seg l) (nz : l.remaining ≠ 0) :
    ∃ h', h.alloc 1 black 0 [] = some (w * 64 + ctz64 l.remaining, h') ∧
      Matches (afterPop l) (maps h'.seg w) black ∧ CursorOK w h'.seg (afterPop l) := by
  let b := ctz64 l.remaining
  have hb : b < 64 := ctz_bound nz
  obtain ⟨cur, le⟩ := ok nz
  have mask : freeMask (word h.seg.allocWords w) (h.seg.cursor % 64) = l.remaining :=
    suffix_eq (matches_remaining inv) (by omega) le
  have hit := atCursor h.seg w b hw cur (by rw [mask]) hb
  unfold Heap.alloc
  rw [hit]
  refine ⟨_, rfl, pop_matches inv nz ?_, ?_⟩
  · intro i hi
    change (bit (word (putSlot h.seg.allocWords (w*64+b) true) w) i,
            bit (word (putSlot h.seg.perceusOwnedWords (w*64+b) true) w) i,
            bit (word (putSlot h.seg.markWords (w*64+b) black) w) i) = _
    rw [update_bit h.seg.allocSize hw hb hi, update_bit h.seg.ownedSize hw hb hi,
        update_bit h.seg.markSize hw hb hi]
    by_cases e : i = b <;> simp only [b, maps, WordMaps.bits] at * <;> simp [e]
  · intro more
    have past : b < ctz64 (afterPop l).remaining := next_ctz nz more
    have := ctz_bound more
    change (w * 64 + b + 1) % 512 / 64 % 8 = w ∧
      (w * 64 + b + 1) % 512 % 64 ≤ ctz64 (afterPop l).remaining
    omega

private theorem pop_many {w : Nat} (hw : w < 8) {h : Heap} {black : Bool} {l : WordLease}
    (inv : Matches l (maps h.seg w) black) (ok : CursorOK w h.seg l) (k : Nat)
    (enough : k ≤ popcount l.remaining) :
    let run := popMany w l k
    run.1.length = k ∧ run.1.Pairwise (· < ·) ∧
    (∀ i ∈ run.1, w * 64 + ctz64 l.remaining ≤ i) ∧
    ∃ out, scalarMany h black k = some (run.1, out) ∧
      flushUnusedLease run.2 = maps out.seg w := by
  induction k generalizing h l with
  | zero => exact ⟨rfl, .nil, by simp [popMany], h, rfl, flush_matches inv⟩
  | succ k ih =>
    have nz : l.remaining ≠ 0 := by
      intro empty
      rw [empty, show popcount 0 = 0 from rfl] at enough
      omega
    obtain ⟨h', hit, inv', ok'⟩ := pop_one hw inv ok nz
    have count : popcount (afterPop l).remaining + 1 = popcount l.remaining := pop_count nz
    obtain ⟨len, sorted, lo, out, eq, exactMaps⟩ := ih inv' ok' (by omega)
    simp only [popMany, List.length_cons, popFreeBitBlsr, List.pairwise_cons]
    have earlier (i : Nat) (mem : i ∈ (popMany w (afterPop l) k).1) :
        w * 64 + ctz64 l.remaining < i := by
      have more : (afterPop l).remaining ≠ 0 := by
        intro empty
        rw [empty, show popcount 0 = 0 from rfl] at count
        have lenpos := List.length_pos_of_mem mem
        omega
      have := next_ctz nz more
      have := lo i mem
      omega
    refine ⟨congrArg Nat.succ len, ⟨earlier, sorted⟩, ?_, out, ?_, exactMaps⟩
    · intro i mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (earlier i tail)
    · simp [scalarMany, hit, eq]

/-- At a word boundary the same slots are returned, in strictly increasing
    order, by the lease and by repeated scalar allocations. This concerns
    all three bitmaps, for scalar constructors with empty fields.
    The fast cursor itself points to the next word after the claim. -/
theorem wordLease_commit_and_flush_exact (h : Heap) (w : Nat) (hw : w < 8)
    (start : h.seg.cursor = w * 64) (clean : (maps h.seg w).clean)
    (black : Bool) (k : Nat) (enough : k ≤ popcount (~~~(maps h.seg w).alloc)) :
    let run := popMany w (claimFreeWord (maps h.seg w) black) k
    run.1.length = k ∧ run.1.Pairwise (· < ·) ∧
    ∃ out, scalarMany h black k = some (run.1, out) ∧
      flushUnusedLease run.2 = maps out.seg w := by
  have ok : CursorOK w h.seg (claimFreeWord (maps h.seg w) black) := by
    intro _
    omega
  obtain ⟨len, sorted, _, res⟩ := pop_many hw (claim_matches clean black) ok k enough
  exact ⟨len, sorted, res⟩

#trjitt_verify_axioms pop_one
#trjitt_verify_axioms pop_many
#trjitt_verify_axioms wordLease_commit_and_flush_exact

/-- #tooth A stale black reservation must not survive the handoff. -/
theorem tooth_unflushed_black :
    let l := afterPop (claimFreeWord ⟨0,0,0⟩ true)
    l.committed ≠ flushUnusedLease l ∧
    flushUnusedLease l = ⟨1,1,1⟩ ∧ flushUnusedLease { l with remaining := 0 } ≠ ⟨1,1,1⟩ :=
  by decide +kernel

#trjitt_verify_axioms tooth_unflushed_black

/-! ## Sweep on pairs of 64-bit words -/

private theorem pack_eq (lo hi : UInt64) :
    packV128 lo hi = hi.toBitVec ++ lo.toBitVec := by
  unfold packV128
  rw [BitVec.or_comm, ← BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  rfl

/-- The opcodes used below, including the intermediate unpack and repack. -/
theorem simd128_sweep_eq_bitwise_sweep (al ah pl ph ml mh : UInt64) :
    (do
      let (l, h) ← evalFpSimdCode FpSimdOp.v128Or.code pl ph ml mh 0 0 0
      evalFpSimdCode FpSimdOp.v128And.code al ah l h 0 0 0) =
    some (sweepWord64 al pl ml, sweepWord64 ah ph mh) := by
  change some (unpackV128 (packV128 al ah &&&
    packV128 (unpackV128 (packV128 pl ph ||| packV128 ml mh)).1
             (unpackV128 (packV128 pl ph ||| packV128 ml mh)).2)) = _
  have unpack (lo hi : UInt64) : unpackV128 (packV128 lo hi) = (lo, hi) := by
    rw [pack_eq]
    exact Prod.ext (congrArg UInt64.ofBitVec BitVec.extractLsb'_append_eq_right)
      (congrArg UInt64.ofBitVec BitVec.extractLsb'_append_eq_left)
  have hOr : packV128 pl ph ||| packV128 ml mh = packV128 (pl ||| ml) (ph ||| mh) := by
    rw [pack_eq, pack_eq, pack_eq]
    exact BitVec.or_append
  have hAnd (l h : UInt64) : packV128 al ah &&& packV128 l h = packV128 (al &&& l) (ah &&& h) := by
    rw [pack_eq, pack_eq, pack_eq]
    exact BitVec.and_append
  rw [hOr, unpack, hAnd, unpack]
  rfl

#trjitt_verify_axioms pack_eq
#trjitt_verify_axioms simd128_sweep_eq_bitwise_sweep

/-- Each group consumes its predecessor's last store token. Register 2 is
    a single zero vector shared by all four mark clears. The caller folds
    the resulting eight words into the summary before relinking segments. -/
private def sweepPair (j : Nat) : List SinterSlot :=
  let r := (3 + 7*j).toUInt16
  let d := (16*j).toUInt32
  let t := if j == 0 then 0 else r-1
  [.sliceLoad .w128 true r 0 1 t d,
   .sliceLoad .w128 true (r+1) 0 1 t (64+d),
   .sliceLoad .w128 true (r+2) 0 1 t (128+d),
   .fpSimd FpSimdOp.v128Or.code (r+3) (r+1) (r+2) noReg 0,
   .fpSimd FpSimdOp.v128And.code (r+4) r (r+3) noReg 0,
   .sliceStore .w128 (r+5) 0 1 (r+4) t d,
   .sliceStore .w128 (r+6) 0 1 2 (r+5) (128+d)]

private def kernel (last : VReg) : SinterFunc :=
  let ops : Array SinterSlot :=
    #[.const64 .i64 1 0, .fpSimd FpSimdOp.i64x2Splat.code 2 1 noReg noReg 0] ++
    ((List.range 4).flatMap sweepPair).toArray ++ #[.ret .i64 1 last]
  let tys : Array ValTy := #[.tok, .i64, .v128] ++
    (List.replicate 4 [ValTy.v128,.v128,.v128,.v128,.v128,.tok,.tok]).flatten.toArray
  SinterFunc.ofSlots "sinter_incin_sweep_v128" 0 .i64 tys
    #[{ startOp := 0, endOp := ops.size.toUInt32, paramsOff := 0, paramsCnt := 0, tokParam := 0 }]
    ops #[]

def sinter_incin_sweep_v128 : SinterFunc := kernel 30
def runtime : SinterModule := { funcs := #[sinter_incin_sweep_v128], entryFunc := 0 }

theorem module_wf : checkModuleWf runtime = true := by decide +kernel

/-- #tooth Returning the token preceding the final mark clear is invalid. -/
theorem tooth_stale_mark_store :
    checkModuleWf { funcs := #[kernel 29], entryFunc := 0 } = false := by decide +kernel

private def flip (code : ByteArray) : ByteArray :=
  ByteArray.mk { toList := code.data.toList.set 0 (code.get! 0 ^^^ 1) }

/-- #tooth Both checkers must reject a changed instruction with its old witness. -/
theorem x64_certified :
    (match X64.emitModuleX64 runtime with
     | some (code, w) => checkNativeModuleX64 runtime code w &&
        !checkNativeModuleX64 runtime (flip code) w
     | none => false) = true := by decide +kernel

theorem arm64_certified :
    (match Arm64.emitModuleArm64 runtime with
     | some (code, w) => checkNativeModuleArm64 runtime code w &&
        !checkNativeModuleArm64 runtime (flip code) w
     | none => false) = true := by decide +kernel

#trjitt_verify_axioms module_wf
#trjitt_verify_axioms tooth_stale_mark_store
#trjitt_verify_axioms x64_certified
#trjitt_verify_axioms arm64_certified


open Trjitt.FastByteSlab

/-- Exercise all four address triples in the packed interpreter. The final
    high half has both a live top bit and a dead bit, and the word after
    the maps is a canary for the last store. -/
private def sweepExample : Option (List UInt64) :=
  let input : List UInt64 :=
    [15,15,15,15,15,15,15,allOnes, 1,2,4,8,0,0,0,1, 2,4,8,1,1,2,4,0x8000000000000000, 77]
  let bytes := ByteArray.mk { toList := List.replicate 272 0 }
  let bytes := input.zipIdx.foldl (fun a (x,i) => baWriteU64LE a (8*i) x) bytes
  let v : ArenaView := { basePtr := 0x18000, maskPow2Minus1 := 255, byteLen := 256, bytes }
  match evalModule 40 runtime [] #[v] with
  | some (.returned r vs _) =>
    some (r :: (List.range 25).map fun i => baReadU64LE vs[0]!.bytes (8*i))
  | _ => none

theorem packed_sweep :
    sweepExample = some [0, 3,6,12,9,1,2,4,0x8000000000000001,
      1,2,4,8,0,0,0,1, 0,0,0,0,0,0,0,0, 77] := by decide +kernel

#trjitt_verify_axioms packed_sweep

end Sinter.Runtime.IncineratorFastInline

open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Runtime.IncineratorFastInline
open Sinter.Object.Elf64Host Sinter.Object.MachO64Host

def main (args : List String) : IO UInt32 := do
  let dir := args.headD "."
  IO.FS.createDirAll dir
  unless checkModuleWf runtime do throw (IO.userError "invalid SSA")
  let some (x, xw) := X64.emitModuleX64 runtime | throw (IO.userError "x86 emission")
  let some (a, aw) := Arm64.emitModuleArm64 runtime | throw (IO.userError "ARM emission")
  unless checkNativeModuleX64 runtime x xw && checkNativeModuleArm64 runtime a aw do
    throw (IO.userError "native certificate")
  let name := sinter_incin_sweep_v128.name
  let off := xw.funcs[0]!.entryOff
  let elf := writeHostElf64So [{ name, codeOff := off, size := x.size - off }] x
  let dylib := writeHostMachO64Dylib "@rpath/libsinter_incinerator_fast.dylib"
    [{ name, codeOff := aw.funcs[0]!.entryOff }] a
  unless checkStandaloneHostElf64 elf && checkStandaloneMachO64 dylib do
    throw (IO.userError "invalid standalone image")
  IO.FS.writeBinFile s!"{dir}/libsinter_incinerator_fast.so" elf
  IO.FS.writeBinFile s!"{dir}/libsinter_incinerator_fast.dylib" dylib
  IO.println s!"{name} certified x86={x.size} arm={a.size} bytes"
  return 0
