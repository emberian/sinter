-- SPDX-License-Identifier: AGPL-3.0-only
import LeanSpv.Memory.DrfTheorems
import Sinter.Ui.ComputeRaster

/-!
# Variable-size tile reservations in LeanSpv's Vulkan model

The event correspondence supplies one fetch-add per tile with the tile's
actual count, and the zero initial value. Modification order and
read-from between fetch-adds are derived from Vulkan consistency.
-/
set_option autoImplicit false
namespace Sinter.Ui.AtomicAllocation

open LeanSpv.Memory LeanSpv.Memory.Exec
open Sinter.Gpu.AtomicBins Sinter.Gpu.VulkanHostApi.Worklist

variable {n : Nat} {α : Type}

private theorem offsets {cnt old : Fin n → UInt32} {base : UInt32} {co : List (Fin n)}
    (first : ∀ h : 0 < co.length, old co[0] = base)
    (next : ∀ i, ∀ h : i+1 < co.length,
      old co[i+1] = old co[i] + cnt co[i]) :
    ∀ t ∈ co, old t = (execute cnt base co).1 t := by
  induction co generalizing base with
  | nil => simp
  | cons t rest ih =>
    have eq : old t = base := first (by simp)
    have start : ∀ h : 0 < rest.length, old rest[0] = base + cnt t := by
      intro h
      rw [← eq]
      exact next 0 (by simpa)
    have tail : ∀ i, ∀ h : i+1 < rest.length, old rest[i+1] = old rest[i] + cnt rest[i] := by
      intro i h
      exact next (i+1) (by simpa)
    intro u hu
    by_cases same : u = t
    · simp [execute,same,eq]
    · simp only [execute, ite_eq_right same]
      exact ih start tail u ((List.mem_cons.mp hu).resolve_left same)

/-- Any permitted atomic execution yields the compact array addresses,
including the case where arbitrarily many requests have size zero. -/
theorem vulkan_compact {ex : Exec} {S : Nat → Prop} (hc : VulkanConsistent ex)
    (counter : AtomicCounter ex S) (xs : Hits n α) (fit : xs.length < 2^32)
    (tile : Nat → Fin n) (old : Fin n → UInt32)
    (once : ∀ i j, S i → S j → tile i = tile j → i = j)
    (allTiles : ∀ t, ∃ i, S i ∧ tile i = t)
    (zero : ∀ i, S i → (∀ c, ex.touch c i →
      ex.initAt c i ∨ ∃ w, ¬S w ∧ ex.rfAt c w i) → (ex.ev i).readVal = 0)
    (ticket : ∀ i, S i → old (tile i) = (ex.ev i).readVal.toUInt32)
    (add : ∀ i, S i → (ex.ev i).writtenVal.toUInt32 = old (tile i) + count xs (tile i)) :
    ∃ co : List (Fin n), co.Perm (List.finRange n) ∧ old = (allocation xs co).1 ∧
      (allocation xs co).2.toNat = xs.length ∧ (payload xs co).Perm xs ∧
      (∀ t, readBin xs co t = bin xs t) ∧
      (∀ t j, j < (bin xs t).length → (old t).toNat + j < xs.length) := by
  obtain ⟨l, nd, cover, links⟩ := atomic_rmw_chain_total_unique hc counter
  have mem (i) (hi : i < l.length) := (cover _).mp (List.getElem_mem hi)
  have mapped : (l.map tile).Nodup := by
    rw [List.Nodup, List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun ha hb ne eq =>
      ne (once _ _ ((cover _).mp ha) ((cover _).mp hb) eq)) nd
  have p : (l.map tile).Perm (List.finRange n) := by
    apply (List.perm_ext_iff_of_nodup mapped (List.nodup_finRange n)).mpr
    intro t
    obtain ⟨i,hi,rfl⟩ := allTiles t
    exact ⟨fun _ => List.mem_finRange _, fun _ => List.mem_map.mpr ⟨i,(cover _).mpr hi,rfl⟩⟩
  have eq : old = (allocation xs (l.map tile)).1 := by
    funext t
    apply offsets (co := l.map tile) _ _ t (p.mem_iff.mpr (List.mem_finRange t))
    · intro h
      have hl : 0 < l.length := by simpa using h
      rw [List.getElem_map, ticket _ (mem 0 hl), zero _ (mem 0 hl)]
      · rfl
      intro c ht
      have link := links 0 hl c ht
      simp only [dite_true] at link
      rcases link with init | ⟨w,hn,_,rf⟩
      · exact .inl init
      · exact .inr ⟨w,hn,rf⟩
    · intro i h
      have hl : i+1 < l.length := by simpa using h
      have prev := mem i (by omega)
      have curr := mem (i+1) hl
      have ne : l[i] ≠ l[i+1] := fun e => by
        have := (List.Nodup.getElem_inj nd).mp e
        omega
      have same := mutordatom_sameFootprint (counter.mutord _ _ prev curr ne)
      have rf := readVal_eq hc.wf (counter.read _ curr) (counter.write _ prev) same
        (fun c ht => by simpa using links (i+1) hl c ht)
      simp only [List.getElem_map, ticket _ curr, rf, add _ prev]
  obtain ⟨sum,slices,bounds,_⟩ := compact fit p
  exact ⟨_,p,eq,sum,conserved xs p,slices,by rw [eq]; exact bounds⟩

#leanspv_verify_axioms vulkan_compact

open Sinter.Ui.Compositor

/-- Instantiate the Vulkan result at the actual command tape. Every old
word observed by the shader is a valid base in its bound bin view. -/
theorem vulkan_frame {ex : Exec} {S : Nat → Prop} (hc : VulkanConsistent ex)
    (counter : AtomicCounter ex S) {f : Frame} (v : Valid f)
    (tile : Nat → Fin f.tiles) (old : Fin f.tiles → UInt32)
    (once : ∀ i j, S i → S j → tile i = tile j → i = j)
    (allTiles : ∀ t, ∃ i, S i ∧ tile i = t)
    (zero : ∀ i, S i → (∀ c, ex.touch c i →
      ex.initAt c i ∨ ∃ w, ¬S w ∧ ex.rfAt c w i) → (ex.ev i).readVal = 0)
    (ticket : ∀ i, S i → old (tile i) = (ex.ev i).readVal.toUInt32)
    (add : ∀ i, S i → (ex.ev i).writtenVal.toUInt32 = old (tile i) + f.tileCounts (tile i)) :
    ((List.finRange f.tiles).map fun t => (f.tileCounts t).toNat).sum = f.totalClippedTileHits ∧
    (∀ t j, j < (bin f.hits t).length → ∀ b, b < 8 →
      f.bins.inBounds (8*(f.tiles + (old t).toNat + j)+b)) ∧
    ∃ co : List (Fin f.tiles), co.Perm (List.finRange f.tiles) ∧
      (payload f.hits co).Perm f.hits ∧ ∀ t, readBin f.hits co t = bin f.hits t := by
  obtain ⟨co,p,eq,_,perm,slices,_⟩ :=
    vulkan_compact hc counter f.hits (hits_fit v) tile old once allTiles zero ticket add
  refine ⟨(atomic_tile_conservation v p).1, ?_, co, p, perm, slices⟩
  rw [eq]
  exact fun t j hj => ((no_oob_bin_writes v p).2.1 t j hj).2

#leanspv_verify_axioms vulkan_frame
end Sinter.Ui.AtomicAllocation
