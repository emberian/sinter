-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Gpu.SpirvAtomics

/-!
# Stable variable-size bins

An invocation owns each tile for both traversals. Only the bump pointer
is shared. Its modification order may permute whole bins, never the
commands inside a bin. The capacity check is mathematical, before any
conversion to a 32-bit word.
-/
set_option autoImplicit false
set_option warningAsError true

namespace Sinter.Gpu.AtomicBins
open VulkanHostApi VulkanHostApi.Worklist

variable {n : Nat} {α : Type}

abbrev Hits (n : Nat) (α : Type) := List (Fin n × α)

def bin (xs : Hits n α) (t : Fin n) := xs.filter (fun h => decide (h.1 = t))
def count (xs : Hits n α) (t : Fin n) := (bin xs t).length.toUInt32
def payload (xs : Hits n α) (co : List (Fin n)) := co.flatMap (bin xs)
def allocation (xs : Hits n α) (co : List (Fin n)) := execute (count xs) 0 co

/-- Read exactly the span at the returned old value, as in the fine dispatch. -/
def readBin (xs : Hits n α) (co : List (Fin n)) (t : Fin n) :=
  ((payload xs co).drop ((allocation xs co).1 t).toNat).take (count xs t).toNat

private theorem insert_hit (h : Fin n × α) (xs : Hits n α) (co : List (Fin n))
    (nd : co.Nodup) :
    (payload (h :: xs) co).Perm
      (if h.1 ∈ co then h :: payload xs co else payload xs co) := by
  induction co with
  | nil => simp [payload]
  | cons t ts ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have step := ih tail
    simp only [payload, List.flatMap_cons] at step ⊢
    by_cases eq : h.1 = t
    · simp only [eq, fresh, ↓reduceIte] at step
      simp only [bin, List.filter_cons, eq, decide_true, List.mem_cons, true_or, ↓reduceIte,
        List.cons_append]
      exact (step.append_left _).cons _
    · simp only [bin, List.filter_cons, eq, decide_false, Bool.false_eq_true, ↓reduceIte,
        List.mem_cons, false_or]
      by_cases mem : h.1 ∈ ts
      · rw [ite_eq_left mem] at step ⊢
        exact (step.append_left _).trans List.perm_middle
      · rw [ite_eq_right mem] at step ⊢
        exact step.append_left _

/-- Tile identity is retained in this ghost trace so even duplicate hits
or equal-valued draws on different tiles are accounted for. -/
theorem conserved (xs : Hits n α) {co : List (Fin n)} (p : co.Perm (List.finRange n)) :
    (payload xs co).Perm xs := by
  induction xs with
  | nil => simp [payload, bin]
  | cons h xs ih =>
    have step := insert_hit h xs co (p.symm.nodup (List.nodup_finRange _))
    rw [ite_eq_left (p.mem_iff.mpr (List.mem_finRange h.1))] at step
    exact step.trans (ih.cons _)

theorem count_exact {xs : Hits n α} (fits : xs.length < 2^32) (t : Fin n) :
    (count xs t).toNat = (bin xs t).length := by
  have le : (bin xs t).length ≤ xs.length := List.length_filter_le _ _
  rw [count, Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]

theorem sum_counts {xs : Hits n α} (fits : xs.length < 2^32)
    {co : List (Fin n)} (p : co.Perm (List.finRange n)) :
    total (count xs) co = xs.length := by
  have len := (conserved xs p).length_eq
  rw [payload, List.length_flatMap] at len
  simpa only [total, count_exact fits, Function.comp_def] using
    (show (co.map (fun t => (bin xs t).length)).sum = xs.length from len)

private theorem slice {xs : Hits n α} {co : List (Fin n)} {base last : UInt32}
    {old : Fin n → UInt32} (fits : xs.length < 2^32)
    (chain : RmwChain (count xs) old base co last)
    (limit : base.toNat + total (count xs) co < 2^32)
    (t : Fin n) (mem : t ∈ co) :
    ((payload xs co).drop ((old t).toNat - base.toNat)).take (count xs t).toNat = bin xs t := by
  induction co generalizing base with
  | nil => contradiction
  | cons i rest ih =>
    obtain ⟨r, tail⟩ := chain
    change base.toNat + ((count xs i).toNat + total (count xs) rest) < 2^32 at limit
    change (((bin xs i) ++ payload xs rest).drop _).take _ = _
    rcases List.mem_cons.mp mem with rfl | ht
    · rw [r, Nat.sub_self, List.drop_zero, count_exact fits, List.take_append_length]
    · have add : (base + count xs i).toNat = base.toNat + (count xs i).toNat := by
        rw [UInt32.toNat_add, Nat.mod_eq_of_lt (by omega)]
      have lim : (base + count xs i).toNat + total (count xs) rest < 2^32 := by omega
      have lo := ((atomicIAdd_chain_pairwise_disjoint tail lim).2.1 t ht).1
      have size := count_exact fits i
      rw [show (old t).toNat - base.toNat =
        (bin xs i).length + ((old t).toNat - (base + count xs i).toNat) by omega,
        ← List.drop_drop, List.drop_append_length]
      exact ih tail lim ht

/-- The device returns this exclusive prefix in any modification order.
The raw rank bound below does not assume a clamped write predicate. -/
theorem compact {xs : Hits n α} (fits : xs.length < 2^32)
    {co : List (Fin n)} (p : co.Perm (List.finRange n)) :
    let a := allocation xs co
    a.2.toNat = xs.length ∧
    (∀ t, readBin xs co t = bin xs t) ∧
    (∀ t j, j < (bin xs t).length → (a.1 t).toNat + j < xs.length) ∧
    (∀ t u j k, j < (bin xs t).length → k < (bin xs u).length →
      (a.1 t).toNat + j = (a.1 u).toNat + k → t = u ∧ j = k) ∧
    (∀ slot, slot < xs.length → ∃ t j, j < (bin xs t).length ∧ (a.1 t).toNat + j = slot) := by
  let a := allocation xs co
  have chain : RmwChain (count xs) a.1 0 co a.2 := every_order_realized _ _ p
  have lim : (0 : UInt32).toNat + total (count xs) co < 2^32 := by
    simpa only [sum_counts fits p, UInt32.toNat_zero, Nat.zero_add] using fits
  obtain ⟨sum, bounds, apart, cover⟩ := atomicIAdd_chain_pairwise_disjoint chain lim
  have mem (t : Fin n) := p.mem_iff.mpr (List.mem_finRange t)
  simp only [stop, count_exact fits, sum_counts fits p, UInt32.toNat_zero, Nat.zero_add] at sum bounds apart cover
  refine ⟨sum, fun t => ?_, ?_, ?_, ?_⟩
  · simpa only [readBin, a, UInt32.toNat_zero, Nat.sub_zero] using slice fits chain lim t (mem t)
  · intro t j hj
    have := (bounds t (mem t)).2
    change (a.1 t).toNat + j < _
    omega
  · intro t u j k hj hk eq
    change (a.1 t).toNat + j = (a.1 u).toNat + k at eq
    by_cases same : t = u
    · subst u; exact ⟨rfl, by omega⟩
    have := apart t (mem t) u (mem u) same
    omega
  · intro slot hs
    obtain ⟨t, _, lo, hi⟩ := cover slot (Nat.zero_le _) (by omega)
    exact ⟨t, slot - (a.1 t).toNat, by omega, Nat.add_sub_of_le lo⟩

open SpirvAtomics in
/-- Fetch-add on the storage-buffer counter. Device scope, relaxed
semantics: the API barrier publishes payloads, not this increment. -/
def atomicRmw (old amount : UInt32) : UInt32 × UInt32 :=
  let w : Workgroup := { members := [(0,0)], threads := fun _ => { reg := fun _ => amount },
                         words := fun _ => old }
  let out := issueAtomic w (0,0) 0 .storageBuffer .device ⟨.relaxed,false,false,false⟩
    (some 1) (.binary .iAdd 2)
  ((out.threads (0,0)).reg 1, out.words (.storageBuffer,0))

theorem atomicRmw_add (old amount : UInt32) :
    atomicRmw old amount = (old, old + amount) := by
  simp [atomicRmw, SpirvAtomics.issueAtomic, SpirvAtomics.Atomic.modify,
    SpirvAtomics.Workgroup.put, SpirvAtomics.Thread.write, SpirvAtomics.Binary.eval]

/-- Execute the actual atomic transition for each tile including zero requests. -/
def issue (xs : Hits n α) : UInt32 → List (Fin n) → List UInt32 × UInt32
  | start, [] => ([],start)
  | start, t :: rest =>
    let r := atomicRmw start (count xs t)
    let tail := issue xs r.2 rest
    (r.1 :: tail.1, tail.2)

theorem issued {xs : Hits n α} {co : List (Fin n)} (p : co.Perm (List.finRange n)) :
    issue xs 0 co = (co.map (allocation xs co).1, (allocation xs co).2) := by
  suffices ∀ (base last : UInt32) (old : Fin n → UInt32) (ts : List (Fin n)),
      RmwChain (count xs) old base ts last → issue xs base ts = (ts.map old, last) from
    this _ _ _ co (every_order_realized _ _ p)
  intro base last old ts chain
  induction ts generalizing base with
  | nil => rw [show last = base from chain]; rfl
  | cons t ts ih =>
    obtain ⟨read, tail⟩ := chain
    simp only [issue, atomicRmw_add, ih _ tail, List.map_cons, read]

/-- #tooth Both non-atomic clients load zero before either stores.
The second write replaces the first primitive in the same slot. -/
theorem tooth_nonatomic_loses_entry :
    let xs : Hits 2 Nat := [(0,17),(1,29)]
    let co : List (Fin 2) := [0,1]
    let stale : UInt32 := 0
    let lost := (#[0,0] : Array Nat).setIfInBounds stale.toNat 17 |>.setIfInBounds stale.toNat 29
    stale + count xs 1 = 1 ∧ lost = #[29,0] ∧ 17 ∉ lost.toList ∧
    issue xs 0 co = ([0,1],2) ∧ payload xs co = xs ∧
    readBin xs co 0 = [(0,17)] ∧ readBin xs co 1 = [(1,29)] := by decide +kernel

end Sinter.Gpu.AtomicBins
