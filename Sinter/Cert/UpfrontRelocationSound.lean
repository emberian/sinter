/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Backend.RuntimeTemplate

/-! The only effects of resolution are in-bounds four-byte writes. The
    same statement covers local template fixups and the relocated calls. -/
set_option autoImplicit false
namespace Sinter.Backend
open Sinter.Ir

namespace CodeBuf

/-- A patch denotes the target address in the relocation's signed range.
    The two ARM branch forms store instruction offsets. -/
def Field (targets : Array Nat) (blocks : Array (Array Nat)) (f : Fixup) (v : UInt32) : Prop :=
  ∃ dest : Nat,
    (match f.target with
     | .func i => targets[i]? = some dest
     | .block i j => ∃ offsets, blocks[i]? = some offsets ∧ offsets[j]? = some dest) ∧
    let d := (dest : Int) - f.offset
    match f.kind with
    | .table32 base =>
      base ≤ f.offset ∧ (f.offset - base) % 4 = 0 ∧
      ∃ delta : Int, -2147483648 ≤ delta ∧ delta < 2147483648 ∧
        (base : Int) + delta = dest ∧ v = (Int32.ofInt delta).toUInt32
    | .rel32 =>
      (-2147483648 ≤ d - 4 ∧ d - 4 < 2147483648) ∧ v = (Int32.ofInt (d - 4)).toUInt32
    | .imm26 op =>
      (d % 4 = 0 ∧ -134217728 ≤ d ∧ d < 134217728) ∧
      v = op ||| ((Int32.ofInt (d / 4)).toUInt32 &&& 0x3ffffff)
    | .imm19 op =>
      (d % 4 = 0 ∧ -1048576 ≤ d ∧ d < 1048576) ∧
      v = op ||| (((Int32.ofInt (d / 4)).toUInt32 &&& 0x7ffff) <<< 5)

/-- Exact order of the patches, including any overlapping fields. -/
inductive Patches (targets : Array Nat) (blocks : Array (Array Nat)) : CodeBuf → List Fixup → CodeBuf → Prop
  | nil (b) : Patches targets blocks b [] b
  | cons {b : CodeBuf} {f : Fixup} {fs out} (v : UInt32)
      (fits : f.offset + 4 ≤ b.size)
      (field : Field targets blocks f v)
      (rest : Patches targets blocks (b.patchU32LE f.offset v) fs out) : Patches targets blocks b (f :: fs) out

variable {targets : Array Nat} {blocks : Array (Array Nat)}

private theorem patch_loop {step : Fixup → CodeBuf → Option (ForInStep CodeBuf)}
    {fs : List Fixup} {b out : CodeBuf} (run : forIn fs b step = some out)
    (ok : ∀ f a next, step f a = some next →
      f.offset + 4 ≤ a.size ∧ ∃ w, Field targets blocks f w ∧ next = .yield (a.patchU32LE f.offset w)) :
    Patches targets blocks b fs out := by
  induction fs generalizing b with
  | nil =>
    simp at run
    exact run ▸ .nil _
  | cons f fs ih =>
    rw [List.forIn_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨next,h,run⟩ := run
    obtain ⟨fits,w,field,rfl⟩ := ok f b next h
    exact .cons w fits field (ih run)

theorem resolve_patches {b out : CodeBuf} {targets : Array Nat} {blocks : Array (Array Nat)}
    (h : b.resolve targets blocks = some out) :
    Patches targets blocks { b with fixups := #[] } b.fixups.toList out := by
  cases b with
  | mk bytes fs obs =>
    simp only [resolve, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨_,run,rfl⟩ := h
    refine patch_loop run ?_
    intro f a next
    cases ht : f.target <;> cases hk : f.kind <;>
      simp only [Option.bind_eq_some_iff, Option.some.injEq] <;>
      rintro ⟨_,size,rest⟩ <;>
      refine ⟨by simpa [guard] using size, ?_⟩ <;>
      (first
       | obtain ⟨(xs : Array Nat),hxs,off,hoff,_,rfl,_,hg,rest⟩ := rest
         have addr := And.intro hxs hoff
       | obtain ⟨dest,addr,_,hg,rest⟩ := rest)
    all_goals
      simp [guard] at hg
      first
      | obtain ⟨delta,hd,_,rfl,rfl⟩ := rest
        obtain ⟨lo,hi,eq⟩ := relative32_sound hd
        refine ⟨_,?_,rfl⟩
        simp only [Field, ht, hk]
        exact ⟨_,by first | exact addr | exact ⟨_,addr⟩,hg.1,hg.2,delta,lo,hi,eq,rfl⟩
      | obtain ⟨_,rfl,rfl⟩ := rest
        refine ⟨_,?_,rfl⟩
        simp only [Field, ht, hk]
        exact ⟨_,by first | exact addr | exact ⟨_,addr⟩,hg,rfl⟩

theorem Patches.preserves {b out : CodeBuf} {fs : List Fixup} (p : Patches targets blocks b fs out) :
    out.size = b.size ∧ out.obs = b.obs ∧ out.fixups = b.fixups := by
  induction p with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons v fits field rest ih => exact ⟨ih.1.trans (patchU32LE_size ..),ih.2⟩

theorem Patches.outside {b out : CodeBuf} {fs : List Fixup} (p : Patches targets blocks b fs out) (i : Nat)
    (away : ∀ f ∈ fs, i < f.offset ∨ f.offset + 4 ≤ i) :
    out.bytes[i]! = b.bytes[i]! := by
  induction p with
  | nil => rfl
  | cons v fits field rest ih =>
    rw [List.forall_mem_cons] at away
    exact (ih away.2).trans (patchU32LE_outside _ _ _ v away.1)

theorem resolve_preserves {b out : CodeBuf} {targets : Array Nat} {blocks : Array (Array Nat)}
    (h : b.resolve targets blocks = some out) :
    out.size = b.size ∧ out.obs = b.obs ∧ out.fixups = #[] :=
  (resolve_patches h).preserves

theorem appendChunk_partition (e : Encoding) (cursor : Nat)
    (chunks : List (List UInt8)) (fs : Array Fixup)
    (h : chunks.reverse.flatten.length = cursor) :
    let (stop,cs,_) := appendChunk e cursor chunks fs
    cs.reverse.flatten = chunks.reverse.flatten ++ e.view ∧
    cs.reverse.flatten.length = stop := by
  simp [appendChunk, h]
  exact ⟨rfl,e.sized⟩

end CodeBuf

variable {W : Type}

theorem NativeImage.template_preserves {img : NativeImage W} {t : RuntimeTemplate W}
    (h : img.template = some t) :
    t.buf.size = img.buf.size ∧ t.buf.obs = img.buf.obs ∧
    img.funcs[0]? = some t.witness ∧ img.targets[0]? = some t.target ∧
    img.blocks[0]? = some t.blocks := by
  simp only [template, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
    Option.some.injEq] at h
  obtain ⟨_,_,b,hb,_,hw,_,ht,_,hk,rfl⟩ := h
  have eq := CodeBuf.resolve_preserves hb
  exact ⟨eq.1,eq.2.1,hw,ht,hk⟩

/-- The concatenated text and the rebased public metadata, before patching calls. -/
structure TemplatePrefix (W : Type) where
  bytes : ByteArray := .empty
  targets : Array Nat := #[]
  funcs : Array W := #[]
  blocks : Array (Array Nat) := #[]
  calls : List Fixup := []
  obs : List ObserveEntry := []

namespace TemplatePrefix

def push (a : TemplatePrefix W) (t : RuntimeTemplate W)
    (rebase : W → Nat → Array Nat → W) (calls : List Fixup) (obs : List ObserveEntry) :
    TemplatePrefix W :=
  let off := a.bytes.size
  let offsets := t.blocks.map (· + off)
  ⟨a.bytes ++ t.buf.bytes, a.targets.push (off + t.target),
    a.funcs.push (rebase t.witness off offsets), a.blocks.push offsets,
    a.calls ++ calls, a.obs ++ obs⟩

variable {p : Opt.RuntimeSlice} {fetch : Nat → Option (RuntimeTemplate W)}
  {rebase : W → Nat → Array Nat → W}

def relocate (p : Opt.RuntimeSlice) (off : Nat) (fix : Fixup) : Option Fixup := do
  let .func old := fix.target | none
  let dest ← p.relocate? old
  guard (dest < p.rtCount)
  return {fix with offset := off + fix.offset, target := .func dest}

def shift (off : Nat) (row : ObserveEntry) : Option ObserveEntry := do
  guard (off + row.nativeOff.toNat < 4294967296)
  return {row with nativeOff := (off + row.nativeOff.toNat).toUInt32}

private theorem map_rows {α β : Type} {xs : Array α} {a b : Array β}
    {step : α → Array β → Option (ForInStep (Array β))}
    (run : forIn xs a step = some b) (f : α → Option β)
    (ok : ∀ x s next, step x s = some next →
      ∃ y, f x = some y ∧ next = .yield (s.push y)) :
    ∃ ys, xs.toList.mapM f = some ys ∧ b.toList = a.toList ++ ys := by
  rw [← Array.forIn_toList] at run
  generalize xs.toList = items at *
  induction items generalizing a with
  | nil =>
    simp at run
    simp [run]
  | cons x xs ih =>
    rw [List.forIn_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨next,h,run⟩ := run
    obtain ⟨y,hy,rfl⟩ := ok x a next h
    obtain ⟨ys,hys,eq⟩ := ih run
    exact ⟨y :: ys,by simp [List.mapM_cons,hy,hys],by simp [eq]⟩

def add (p : Opt.RuntimeSlice) (fetch : Nat → Option (RuntimeTemplate W))
    (rebase : W → Nat → Array Nat → W) (a : TemplatePrefix W) (i : Nat) :
    Option (TemplatePrefix W) := do
  let orig ← p.oldIds[i]?
  let t ← fetch orig.toNat
  let calls ← t.buf.fixups.toList.mapM (relocate p a.bytes.size)
  let obs ← t.buf.obs.toList.mapM (shift a.bytes.size)
  return a.push t rebase calls obs

private theorem project {α : Type} {step : Nat → α → Option (ForInStep α)}
    {xs : List Nat} {a b : α} (run : forIn xs a step = some b) (view : α → TemplatePrefix W)
    (ok : ∀ i s next, step i s = some next → ∃ r, next = .yield r ∧
      add p fetch rebase (view s) i = some (view r)) :
    xs.foldlM (add p fetch rebase) (view a) = some (view b) := by
  induction xs generalizing a with
  | nil =>
    simp at run
    subst b
    rfl
  | cons i xs ih =>
    rw [List.forIn_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
    obtain ⟨next,h,run⟩ := run
    obtain ⟨r,rfl,eq⟩ := ok i a next h
    rw [List.foldlM_cons,eq]
    exact ih run

theorem sizes {xs : List Nat} {a b : TemplatePrefix W}
    (run : xs.foldlM (add p fetch rebase) a = some b) :
    b.funcs.size = a.funcs.size + xs.length ∧
    b.targets.size = a.targets.size + xs.length ∧
    b.blocks.size = a.blocks.size + xs.length := by
  induction xs generalizing a with
  | nil =>
    simp at run
    simp [run]
  | cons i xs ih =>
    simp only [List.foldlM_cons, add, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff, Option.some.injEq] at run
    obtain ⟨_,⟨_,_,_,_,_,_,_,_,rfl⟩,run⟩ := run
    simpa [push, Nat.add_assoc, Nat.add_comm 1] using ih run

theorem splice_partition {img : NativeImage W} (h : spliceRuntime p fetch rebase = some img) :
    ∃ bytes fixes, (List.range' 0 p.rtCount).foldlM (add p fetch rebase) {} =
      some ⟨bytes,img.targets,img.funcs,img.blocks,fixes,img.buf.obs.toList⟩ ∧
      CodeBuf.Patches img.targets img.blocks ⟨bytes,#[],img.buf.obs⟩ fixes img.buf := by
  simp only [spliceRuntime, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at h
  obtain ⟨s,hr,b,hb,rfl⟩ := h
  simp at hr
  have eq := CodeBuf.resolve_preserves hb
  refine ⟨s.1,s.2.1.toList,?_,?_⟩
  · simp only [eq.2.1]
    refine project (p := p) (fetch := fetch) (rebase := rebase) hr
      (fun v => ⟨v.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2,v.2.1.toList,v.2.2.1.toList⟩) ?_
    intro i a next step
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at step
    obtain ⟨orig,ho,t,ht,fs,hf,os,hs,rfl⟩ := step
    have fixes := map_rows hf (relocate p a.1.size) (by
      intro x s next
      cases hx : x.target <;> simp only [Option.bind_eq_some_iff,Option.some.injEq]
      · rintro ⟨j,hj,_,hg,rfl⟩
        refine ⟨_,?_,rfl⟩
        simp [relocate,hx,hj,hg]
      · simp)
    have observations := map_rows hs (shift a.1.size) (by
      intro x s next
      simp only [Option.bind_eq_some_iff, Option.some.injEq]
      rintro ⟨_,hg,rfl⟩
      exact ⟨_,by simp [shift,hg],rfl⟩)
    obtain ⟨_,fc,fe⟩ := fixes
    obtain ⟨_,oc,oe⟩ := observations
    exact ⟨_,rfl,by simp [add,ho,ht,push,fc,oc,fe,oe]⟩
  · change CodeBuf.Patches s.2.2.2.1 s.2.2.2.2.2 ⟨s.1,#[],b.obs⟩ s.2.1.toList b
    rw [eq.2.1]
    exact CodeBuf.resolve_patches hb

theorem splice_sizes {img : NativeImage W} (h : spliceRuntime p fetch rebase = some img) :
    img.funcs.size = p.rtCount ∧ img.targets.size = p.rtCount ∧
    img.blocks.size = p.rtCount ∧ img.buf.fixups = #[] := by
  obtain ⟨_,_,run,patches⟩ := splice_partition h
  have counts := sizes run
  simp only [Array.size_empty, List.length_range', Nat.zero_add] at counts
  exact ⟨counts.1,counts.2.1,counts.2.2,patches.preserves.2.2⟩

end TemplatePrefix
end Sinter.Backend
