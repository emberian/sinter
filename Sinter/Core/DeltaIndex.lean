/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Refine.BitSet

/-! The packed locator and sparse write calculus shared by the DeltaLens
model and the native server. The CLI needs no tower or decompiler. -/
set_option autoImplicit false
namespace Sinter.Core.Delta
open Sinter.Refine

abbrev SymId := UInt32
abbrev CamSummary64 := UInt64
@[inline] def hit (lhs summary : UInt64) := (lhs &&& summary) == lhs

/-! ## The cone. Index the existing packed words directly. The register
interface of BitSet uses UInt16, which would alias large symbol IDs. -/

def wordsFor (n : Nat) := (n + 63) / 64
private def lane (i : Nat) : Fin 64 := ⟨i % 64, Nat.mod_lt _ (by decide)⟩
variable {n : Nat}

@[inline] def marked (b : BitSet n) (i : Nat) :=
  if hi : i / 64 < n then BitSet.test (b.word _ hi) (lane i) else false

@[inline] private def mark (b : BitSet n) (i : Nat) (hi : i / 64 < n) :=
  b.put _ hi (b.word _ hi ||| Word.mask (lane i))

private theorem marked_mark (b : BitSet n) (i j : Nat) (hi : i / 64 < n) :
    marked (mark b i hi) j = true ↔ i = j ∨ marked b j = true := by
  unfold marked mark
  split
  · rw [BitSet.word_put]
    split
    · rename_i eq
      rw [BitSet.test_eq, BitSet.test_eq, ← Word.bor_eq, Word.Portable.bit_bor _ _ (lane j).isLt,
        Word.bit_mask, Bool.or_eq_true, decide_eq_true_eq]
      simp only [lane]
      rw [or_comm]
      exact or_congr ⟨by omega, by intro e; rw [e]⟩ (by simp only [BitSet.word, eq])
    · rename_i ne
      simp [show i ≠ j by omega]
  · simp [show i ≠ j by omega]

/-- Build the public bitset and its sparse iterator in one descending pass. -/
structure Cone (n : Nat) where
  bits : BitSet n
  work : List Nat
  exactBits : ∀ i, marked bits i = true ↔ i ∈ work

private def blank (n : Nat) : Cone n :=
  ⟨.empty n, [], by
    intro i
    simp only [marked, List.not_mem_nil, iff_false]
    split
    · rw [BitSet.test_eq, BitSet.word, BitSet.empty]
      simp only [Array.getElem_replicate, show (0 : UInt64).toNat = 0 by rfl, Word.zero_bit]
      exact Bool.false_ne_true
    · exact Bool.false_ne_true⟩

@[inline] private def Cone.push (c : Cone n) (i : Nat) (hi : i / 64 < n) : Cone n :=
  ⟨mark c.bits i hi, i :: c.work, by
    intro j; rw [marked_mark, c.exactBits, List.mem_cons, eq_comm (a := i)]⟩

private def scan (lhs : UInt64) (s : Array UInt64) :
    (k : Nat) → k ≤ s.size → Cone (wordsFor s.size) → Cone (wordsFor s.size)
  | 0, _, c => c
  | k+1, hk, c =>
    let next := if hit lhs s[k] then c.push k (by unfold wordsFor; omega) else c
    scan lhs s k (Nat.le_of_lt hk) next

def localize (lhsMask : UInt64) (summaries : Array UInt64) :=
  scan lhsMask summaries summaries.size (Nat.le_refl _) (blank _)

def dirtyDecls (lhsMask : UInt64) (summaries : Array UInt64) : BitSet (wordsFor summaries.size) :=
  (localize lhsMask summaries).bits

private theorem scan_eq (m : UInt64) (s : Array UInt64) (k : Nat) (hk : k ≤ s.size)
    (c : Cone (wordsFor s.size)) :
    (scan m s k hk c).work =
      ((List.range k).filter (fun i => s[i]?.any (hit m))) ++ c.work := by
  induction k generalizing c with
  | zero => simp [scan]
  | succ k ih =>
    rw [scan, ih, List.range_succ, List.filter_append, List.append_assoc]
    have h : k < s.size := hk
    by_cases yes : hit m s[k] = true <;> simp [h, yes, Cone.push]

theorem work_eq (m : UInt64) (s : Array UInt64) :
    (localize m s).work = (List.range s.size).filter (fun i => s[i]?.any (hit m)) := by
  simp [localize, scan_eq, blank]

theorem work_iff (m : UInt64) (s : Array UInt64) (i : Nat) :
    i ∈ (localize m s).work ↔ ∃ hi : i < s.size, hit m s[i] = true := by
  rw [work_eq, List.mem_filter, List.mem_range]
  by_cases hi : i < s.size <;> simp [hi]

theorem dirtyDecls_iff (m : UInt64) (s : Array UInt64) (i : Nat) :
    marked (dirtyDecls m s) i = true ↔ ∃ hi : i < s.size, hit m s[i] = true :=
  ((localize m s).exactBits i).trans (work_iff m s i)

def write {α : Type} (slab : Array α) (w : Nat × α) := slab.setIfInBounds w.1 w.2

@[simp] theorem replay_size {α : Type} (ws : List (Nat × α)) (a : Array α) : (ws.foldl write a).size = a.size := by
  induction ws generalizing a <;> simp [*, write]

theorem replay_idle {α : Type} (ws : List (Nat × α)) (a : Array α) (i : Nat) (skip : ∀ b, (i, b) ∉ ws) :
    (ws.foldl write a)[i]? = a[i]? := by
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    obtain ⟨j, b⟩ := w
    have ne : j ≠ i := by rintro rfl; exact skip b (by simp)
    rw [List.foldl_cons, ih _ (fun c h => skip c (List.mem_cons_of_mem _ h))]
    simp [write, ne]

theorem replay_row {α : Type} (ws : List (Nat × α)) (a : Array α) (i : Nat) (hi : i < a.size)
    (target : α) (ok : ∀ b, (i, b) ∈ ws → b = target)
    (present : a[i]? = some target ∨ (i, target) ∈ ws) :
    (ws.foldl write a)[i]? = some target := by
  induction ws generalizing a with
  | nil => simpa using present
  | cons w ws ih =>
    obtain ⟨j, b⟩ := w
    rw [List.foldl_cons]
    apply ih _ (by simpa [write]) (fun c hc => ok c (List.mem_cons_of_mem _ hc))
    by_cases e : j = i
    · subst j
      have hb := ok b (by simp)
      simp [write, hi, hb]
    · simpa [write, Array.getElem?_setIfInBounds, e, Ne.symm e] using present

end Sinter.Core.Delta
