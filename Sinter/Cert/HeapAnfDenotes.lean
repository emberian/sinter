/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Cert.HeapInjection

set_option autoImplicit false
namespace Sinter.Cert.UpfrontGeneralAnfSim
open Sinter.Perceus Sinter.Perceus.CheckPerceusSim Sinter.Ir Trjitt.FastByteSlab

/-! Recover the logical component of the injection from the checked
elaborator. Reachability is essential here. A premise only about the
return register cannot account for unreachable live cells. -/

variable {h : RcHeap} {v : RcVal} {p : PureVal} {i : Nat}

theorem root_value (rel : ValRel h v p) (pos : 0 < valPtrRefs i v) :
    ∃ pv, ValRel h (.ptr i) pv := by
  cases v with
  | scalar => contradiction
  | ptr j =>
    by_cases e : j = i
    · subst j; exact ⟨p,rel⟩
    simp [valPtrRefs,e] at pos

#trjitt_verify_axioms root_value

theorem child_value {vs : List RcVal} {ps : List PureVal}
    (rel : ValRelList h vs ps) (pos : 0 < listPtrRefs i vs) :
    ∃ pv, ValRel h (.ptr i) pv := by
  induction vs generalizing ps with
  | nil => contradiction
  | cons x xs ih =>
    cases rel with
    | cons r rs =>
      rw [listPtrRefs] at pos
      by_cases first : 0 < valPtrRefs i x
      · exact root_value r first
      exact ih rs (by omega)

#trjitt_verify_axioms child_value

theorem exact_denotes (rel : ValRel h v p) (ex : Exact h v) : Denotes h := by
  intro a n t fs live
  let S := fun j => ∃ pv, ValRel h (.ptr j) pv
  have cov : Covers S (ref v) := fun _ pos => root_value rel pos
  have closed : Closed h S := by
    rintro j ⟨pv,r⟩ l pos
    cases r with
    | ctor _ cell fields | array _ cell fields | pap _ cell fields =>
      rw [cell] at pos
      exact child_value fields pos
  obtain ⟨pv,r⟩ := (ex.live _ _ _ live).2 S cov closed
  cases r with
  | ctor _ cell fields =>
    rw [live] at cell
    cases cell
    exact ⟨_,fields⟩
  | pap _ cell _ | array _ cell _ => rw [live] at cell; cases cell

#trjitt_verify_axioms exact_denotes

/-- General composition at the heap interface. The eventual heap is
fixed before the choice of the concrete injection or backing bytes. -/
theorem compile_denotes {m r : AnfModule} {args : List PureVal} {fuel : Nat}
    (hc : compile m = some r) (ev : evalPureModule fuel m args = some p) :
    ∃ rv g bound, (∀ k ≥ bound, evalRcModule k r args = .ok (rv,g)) ∧
      ValRel g rv p ∧ Exact g rv ∧ Denotes g ∧
      ∀ b u ρ, Image g b u ρ → HeapRel g b u (Related g ρ) := by
  obtain ⟨rv,g,bound,stable,rel,ex⟩ := compile_sound hc ev
  have den := exact_denotes rel ex
  exact ⟨rv,g,bound,stable,rel,ex,den,fun _ _ ρ im => ⟨ρ,im,den,rfl⟩⟩

#trjitt_verify_axioms compile_denotes

variable {ρ : Injection} {b : ByteArray} {u a n : Nat} {t : UInt16} {fs : List RcVal}

theorem Image.detach (im : Image h b u ρ) (den : Denotes h)
    (live : h.getCell a = .live 1 (.ctor t fs)) (unique : heapRefs h a = 0) :
    ∃ g, h.resetCtor (.ptr a) fs.length = .ok (.hole a fs.length,fs,g) ∧
      HeapRel g (baWriteU64LE b (ρ a).toNat (header 0 0 fs.length)) u (Related g ρ) := by
  obtain ⟨run,im'⟩ := im.reset_unique live
  refine ⟨_,run,ρ,im',?_,rfl⟩
  intro j m tag ys eq
  by_cases ne : a = j
  · subst j
    rw [getCell_setCell_self h (live_implies_lt_size h live)] at eq
    contradiction
  rw [getCell_setCell_ne h ne] at eq
  obtain ⟨ps,rs⟩ := den _ _ _ _ eq
  have root := ValRel.ctor (im.ctor eq).1 eq rs
  have kept := ValRel.detach_unique (.reuseHole fs.length) unique root
    (fun e => ne (RcVal.ptr.inj e).symm)
  cases kept with
  | ctor _ cell fields =>
    rw [getCell_setCell_ne h ne,eq] at cell
    cases cell
    exact ⟨_,fields⟩

#trjitt_verify_axioms Image.detach

/-- Total shared path. The denotation invariant supplies the liveness of
all children, including aliases. The old parent's snapshot survives. -/
theorem Image.share (im : Image h b u ρ) (den : Denotes h)
    (live : h.getCell a = .live (n+2) (.ctor t fs)) (room : Room h fs.length) :
    ∃ g, h.resetCtor (.ptr a) fs.length = .ok (.none,fs,g) ∧ Keeps h g ∧
      HeapRel g ((fs.map (word ρ)).foldl incWord
        (baWriteU64LE b (ρ a).toNat (baReadU64LE b (ρ a).toNat - 1))) u (Related g ρ) := by
  let d := HeapCell.live (n+1) (.ctor t fs)
  let j := h.setCell a d
  have atA : j.getCell a = d := getCell_setCell_self h (live_implies_lt_size h live) _
  have keep : Keeps h j := by
    intro x px r
    apply r.congr_live
    intro i m pl pos old
    by_cases e : a = i
    · subst i
      rw [live] at old
      cases old
      exact ⟨_,Nat.succ_pos _,atA⟩
    exact ⟨_,pos,(getCell_setCell_ne h e _).trans old⟩
  obtain ⟨ps,rs⟩ := den _ _ _ _ live
  have children : ∀ i, .ptr i ∈ fs → ∃ rc pl, rc ≥ 1 ∧ j.getCell i = .live rc pl := by
    intro i mem
    obtain ⟨l,hl⟩ := List.mem_iff_getElem?.mp mem
    obtain ⟨pv,r⟩ := field_denotes rs hl
    cases keep _ _ r <;> exact ⟨_,_,by assumption,by assumption⟩
  obtain ⟨g,dups,_,_,lifted,cells⟩ := dupVals_sound fs children
  obtain ⟨run,im'⟩ := im.reset_shared live room dups
  have frame : Keeps h g := fun x px r => lifted _ _ (keep x px r)
  refine ⟨g,run,frame,ρ,im',?_,rfl⟩
  intro i m tag ys eq
  have row := cells i
  rw [eq] at row
  have before : ∃ k, j.getCell i = .live k (.ctor tag ys) := by
    cases e : j.getCell i with
    | free | reuseHole => rw [e] at row; contradiction
    | live k pl =>
      rw [e] at row
      cases row
      exact ⟨_,rfl⟩
  obtain ⟨k,e⟩ := before
  have old : ∃ k, h.getCell i = .live k (.ctor tag ys) := by
    by_cases ne : a = i
    · subst i
      rw [atA] at e
      unfold d at e
      cases e
      exact ⟨_,live⟩
    exact ⟨k,(getCell_setCell_ne h ne d).symm.trans e⟩
  obtain ⟨_,oldCell⟩ := old
  obtain ⟨qs,oldFields⟩ := den _ _ _ _ oldCell
  exact ⟨qs,oldFields.map_rel (fun r => frame _ _ r)⟩

#trjitt_verify_axioms Image.share

theorem Image.rebuild {ps : List PureVal} (im : Image h b u ρ) (den : Denotes h)
    (hole : h.getCell a = .reuseHole fs.length) (rs : ValRelList h fs ps)
    (small : ∀ v ∈ fs, Small v) (tag : UInt16) :
    ∃ g, h.reuseOrAllocCtor (.hole a fs.length) tag fs = .ok (a,g) ∧
      g.freshAllocs = h.freshAllocs ∧ g.reuseHits = h.reuseHits + 1 ∧
      HeapRel g (copyObj b (ρ a).toNat ρ tag fs) u (Related g ρ) ∧
      Related g ρ (.ctor tag ps) (.ptr a) (ρ a) := by
  obtain ⟨g,run,fresh,hits,im'⟩ := im.reuse hole small tag
  have eq := run
  simp only [RcHeap.reuseOrAllocCtor,hole,beq_self_eq_true,Bool.and_self,↓reduceIte,
    Except.ok.injEq,Prod.mk.injEq,true_and] at eq
  subst g
  let cell := HeapCell.live 1 (.ctor tag fs)
  let j := { (h.setCell a cell) with reuseHits := h.reuseHits + 1 }
  have new : j.getCell a = cell := getCell_setCell_self h (reuseHole_implies_lt_size h hole) _
  have keep : Keeps h j := by
    intro x px r
    apply r.congr_live
    intro i m pl pos old
    have ne : a ≠ i := by
      intro e
      subst i
      rw [hole] at old
      contradiction
    exact ⟨m,pos,(getCell_setCell_ne h ne cell).trans old⟩
  have fields : ValRelList j fs ps := rs.map_rel (fun r => keep _ _ r)
  refine ⟨j,run,fresh,hits,⟨ρ,im',?_,rfl⟩,⟨.ctor (by decide) new fields,trivial,rfl⟩⟩
  intro i m t ys e
  by_cases ne : a = i
  · subst i
    rw [new] at e
    unfold cell at e
    cases e
    exact ⟨_,fields⟩
  obtain ⟨qs,old⟩ := den i m t ys ((getCell_setCell_ne h ne cell).symm.trans e)
  exact ⟨qs,old.map_rel (fun r => keep _ _ r)⟩

#trjitt_verify_axioms Image.rebuild

end Sinter.Cert.UpfrontGeneralAnfSim
