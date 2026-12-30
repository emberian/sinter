-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Vat.Teleport
import Sinter.Gpu.AtomicBins

/-!
# Dirty-Cone SoA Flexbox Layout, 2D `GLCompute` Command Tape, Atomic Tile Binning & Non-Occludable Trusted System Chrome (`Sinter.Ui.ComputeRaster`)

Step 4.3 of the `Mach` 1 kHz Multi-Vat Engine:
1. **Dirty-Cone SoA Flexbox Layout (`layoutDirtyConeSoa`)**:
   - Operates in-place over flat SIMD-aligned `SoaSceneArena` columns (`parent_u32`, `first_child_u32`,
     `next_sib_u32`, `style_u32`, `flags_dirty_u32`, `box_f32x4`) with zero pointer-chasing DOM heap trees.
   - Updates live rows dirtied locally or by a relaid-out parent and clears
     `dirtyLayoutBit` while setting `dirtyPaintBit`, leaving clean cached subtrees completely untouched
     (`layoutDirtyCone_clean_preserved`, `layoutDirtyCone_preserves_wf`, plus `#tooth`
     `tooth_naive_full_relayout_clobbers_clean_cached_boxes`).
2. **Flat 32-Byte (8 × `u32`) 2D UI Command Tape & `vello`-Style `GLCompute` Tile Pipeline**:
   - Emits flat 32-byte `DrawCmd32` records (`solidRect`, `roundedRect` with Manhattan bevel radius,
     `clipRect`, Porter-Duff `>> 8` `alphaBlend`, and 8×4 `glyphRun`) matching the SPIR-V 1.6 compute
     shaders `sinter_tile_bin_count_alloc` and `sinter_tile_fine_raster`. The full-tape reference
     remains available as a pixel oracle (`spv-proofs/SinterUiRasterProof.lean`).
3. **Non-Occludable Trusted System Chrome / Origin / Consent Band**:
   - Proves `trusted_chrome_non_occludable_spec` and `trusted_chrome_tape_invariant_spec`: for ANY
     untrusted vat command tape (even containing full-screen `y0 = 0` draws, clips, blends, or glyphs)
     and ANY pixel in `y < chromeHeight`, the composited pixel is identically
     `chromeBannerRgba ||| 0xFF000000`, paired with `#tooth` `tooth_unclipped_raster_occludes_chrome`
     and inhabited end-to-end multi-node frame witness `sampleUiFrame_dirtyCone_and_raster_ok`.
-/

set_option autoImplicit false

namespace Sinter.Ui

open Sinter.Ir
open Sinter.Vat

/-! ## 1. Compact Packed SoA Flexbox Style & Dirty-Cone Layout Pass -/

/-- Packed 32-bit Flexbox style word stored in `SoaSceneArena.style_u32[r]`:
    - bit `0`: `isColumn` (`0` = horizontal row flex, `1` = vertical column flex)
    - bits `[7:1]`: `pad` (`0..127` px)
    - bits `[15:8]`: `gap` (`0..255` px)
    - bits `[23:16]`: `intrinsicW` (`0..255` px)
    - bits `[31:24]`: `intrinsicH` (`0..255` px). -/
structure FlexStyle where
  isColumn   : Bool
  pad        : UInt32
  gap        : UInt32
  intrinsicW : UInt32
  intrinsicH : UInt32
  deriving DecidableEq, Repr, Inhabited

namespace FlexStyle

@[inline] def pack (s : FlexStyle) : UInt32 :=
  (if s.isColumn then (1 : UInt32) else 0) |||
  ((s.pad &&& 0x7F) <<< 1) |||
  ((s.gap &&& 0xFF) <<< 8) |||
  ((s.intrinsicW &&& 0xFF) <<< 16) |||
  ((s.intrinsicH &&& 0xFF) <<< 24)

@[inline] def unpack (w : UInt32) : FlexStyle :=
  { isColumn   := (w &&& 1) != 0
    pad        := (w >>> 1) &&& 0x7F
    gap        := (w >>> 8) &&& 0xFF
    intrinsicW := (w >>> 16) &&& 0xFF
    intrinsicH := (w >>> 24) &&& 0xFF }

end FlexStyle

/-- Count live direct children along `next_sib_u32` (bounded by `fuel` so malformed arenas still terminate). -/
def flexSiblingIndex : Nat → Array UInt32 → UInt32 → UInt32 → UInt32
  | 0, _, _, _ => 0
  | fuel + 1, nextSibs, cur, target =>
    if cur == noNodeU32 || cur == target then 0
    else
      let nxt := if h : cur.toNat < nextSibs.size then nextSibs[cur.toNat]'h else noNodeU32
      1 + flexSiblingIndex fuel nextSibs nxt target

/-- Compute the Flexbox `(x, y, w, h)` box for dirty row `r` from `boxes` (holding already-resolved
    ancestor boxes in topological parent-before-child SoA order), parent's flex direction/padding/gap,
    and `r`'s sibling ordinal + intrinsic size. -/
def computeFlexBoxForRow (a : SoaSceneArena) (boxes : Array BoxF32x4) (chromeHeight : UInt32) (r : Nat) : BoxF32x4 :=
  let st := FlexStyle.unpack (a.style_u32[r]?.getD 0)
  let par := a.parent_u32[r]?.getD noNodeU32
  if par == noNodeU32 || par.toNat ≥ a.size then
    -- Root vat container starts immediately below the non-occludable trusted system-chrome band!
    ⟨st.pad, chromeHeight + st.pad, st.intrinsicW, st.intrinsicH⟩
  else
    let pBox := boxes[par.toNat]?.getD ⟨0, chromeHeight, 0, 0⟩
    let pSt  := FlexStyle.unpack (a.style_u32[par.toNat]?.getD 0)
    let fCh  := a.first_child_u32[par.toNat]?.getD noNodeU32
    let ord  := flexSiblingIndex a.size a.next_sib_u32 fCh r.toUInt32
    if pSt.isColumn then
      let stepY := st.intrinsicH + pSt.gap
      ⟨pBox.xBits + pSt.pad, pBox.yBits + pSt.pad + ord * stepY, st.intrinsicW, st.intrinsicH⟩
    else
      let stepX := st.intrinsicW + pSt.gap
      ⟨pBox.xBits + pSt.pad + ord * stepX, pBox.yBits + pSt.pad, st.intrinsicW, st.intrinsicH⟩

/-- In topological order only an earlier parent can invalidate a cached box. -/
def layoutParent (a : SoaSceneArena) (r : Nat) : Nat :=
  (a.parent_u32[r]?.getD noNodeU32).toNat

/-- A clean row with a clean chain of earlier ancestors. This predicate reads
    only the input scene, independently of the propagation algorithm. -/
inductive cleanAncestorChain (a : SoaSceneArena) : Nat → Prop where
  | clean (r : Nat) (own : ((a.flags_dirty_u32[r]?.getD 0) &&& dirtyLayoutBit) == 0)
      (parent : layoutParent a r < r → cleanAncestorChain a (layoutParent a r)) :
      cleanAncestorChain a r

private structure LayoutPass where
  boxes : Array BoxF32x4
  flags : Array UInt32
  changed : Array Bool

/-- Keep the propagation bit separate from paint invalidation. A cached
    paint-only parent does not force its children through layout. -/
private def layoutRow (a : SoaSceneArena) (chrome : UInt32) (s : LayoutPass) (r : Nat) : LayoutPass :=
  let fl := a.flags_dirty_u32[r]?.getD 0
  let p := layoutParent a r
  let inherited := decide (p < r) && s.changed[p]?.getD false
  if (fl &&& liveRowBit) != 0 && ((fl &&& dirtyLayoutBit) != 0 || inherited) then
    { boxes := s.boxes.setIfInBounds r (computeFlexBoxForRow a s.boxes chrome r)
      flags := s.flags.setIfInBounds r ((fl &&& (0xFFFFFFFF ^^^ dirtyLayoutBit)) ||| dirtyPaintBit)
      changed := s.changed.setIfInBounds r true }
  else s

private def layoutPrefix (a : SoaSceneArena) (chrome : UInt32) (k : Nat) : LayoutPass :=
  (List.range k).foldl (layoutRow a chrome)
    ⟨a.box_f32x4, a.flags_dirty_u32, Array.replicate a.size false⟩

private theorem layoutPrefix_succ (a : SoaSceneArena) (chrome : UInt32) (k : Nat) :
    layoutPrefix a chrome (k + 1) = layoutRow a chrome (layoutPrefix a chrome k) k := by
  simp [layoutPrefix, List.range_succ]

/-- Top-down dirty-cone box fold over the first `k` rows of `a`. -/
def layoutBoxesPrefix (a : SoaSceneArena) (chromeHeight : UInt32) (k : Nat) : Array BoxF32x4 :=
  (layoutPrefix a chromeHeight k).boxes

private theorem layoutPrefix_sizes (a : SoaSceneArena) (chrome : UInt32) (k : Nat) :
    (layoutPrefix a chrome k).boxes.size = a.box_f32x4.size ∧
    (layoutPrefix a chrome k).flags.size = a.flags_dirty_u32.size := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [layoutPrefix_succ]
    unfold layoutRow
    dsimp only
    split <;> simp [ih]

theorem layoutBoxesPrefix_size (a : SoaSceneArena) (chromeHeight : UInt32) (k : Nat) :
    (layoutBoxesPrefix a chromeHeight k).size = a.box_f32x4.size :=
  (layoutPrefix_sizes a chromeHeight k).1

private theorem layoutPrefix_clean (a : SoaSceneArena) (chrome : UInt32) (k r : Nat)
    (hc : cleanAncestorChain a r) :
    ((layoutPrefix a chrome k).changed[r]?.getD false) = false ∧
    (layoutPrefix a chrome k).boxes[r]? = a.box_f32x4[r]? ∧
    (layoutPrefix a chrome k).flags[r]? = a.flags_dirty_u32[r]? := by
  induction k generalizing r with
  | zero =>
    refine ⟨?_, rfl, rfl⟩
    change (Array.replicate a.size false)[r]?.getD false = false
    rw [Array.getElem?_replicate]
    split <;> rfl
  | succ k ih =>
    rw [layoutPrefix_succ]
    have prev := ih r hc
    by_cases eq : k = r
    · subst k
      cases hc with
      | clean _ own parent =>
        have inherited : (decide (layoutParent a r < r) &&
            (layoutPrefix a chrome r).changed[layoutParent a r]?.getD false) = false := by
          by_cases hp : layoutParent a r < r
          · simp [(ih _ (parent hp)).1]
          · simp [hp]
        simp only [layoutRow, bne, own, Bool.not_true, Bool.false_or, inherited,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        exact prev
    · unfold layoutRow
      dsimp only
      split
      · simp only [Array.getElem?_setIfInBounds_ne eq]
        exact prev
      · exact prev

theorem layoutBoxesPrefix_clean_getElem? (a : SoaSceneArena) (chromeHeight : UInt32)
    (r : Nat) (hClean : cleanAncestorChain a r) (k : Nat) :
    (layoutBoxesPrefix a chromeHeight k)[r]? = a.box_f32x4[r]? :=
  (layoutPrefix_clean a chromeHeight k r hClean).2.1

/-- Topological pass. Each live row is laid out if it is locally dirty or
    its parent was laid out. Only those rows transition from layout to paint. -/
def layoutDirtyConeSoa (a : SoaSceneArena) (chromeHeight : UInt32) : SoaSceneArena :=
  let s := layoutPrefix a chromeHeight a.size
  { a with box_f32x4 := s.boxes, flags_dirty_u32 := s.flags }

/-- `#tooth` Naive full-tree relayout pass that ignores `dirtyLayoutBit` and unconditionally overwrites
    every live row's cached `box_f32x4`. -/
def naiveFullRelayoutSoa (a : SoaSceneArena) (chromeHeight : UInt32) : SoaSceneArena :=
  let n := a.size
  let newBoxes := Array.ofFn (n := n) fun (i : Fin n) =>
    let fl := a.flags_dirty_u32[i.val]?.getD 0
    if (fl &&& liveRowBit) != 0 then
      computeFlexBoxForRow a a.box_f32x4 chromeHeight i.val
    else
      a.box_f32x4[i.val]?.getD ⟨0, 0, 0, 0⟩
  { a with box_f32x4 := newBoxes }

/-- `layoutDirtyConeSoa` preserves `SoaSceneArena.wf = true` and exact column geometry. -/
theorem layoutDirtyCone_preserves_wf (a : SoaSceneArena) (chromeHeight : UInt32)
    (hwf : a.wf = true) :
    (layoutDirtyConeSoa a chromeHeight).wf = true ∧
    (layoutDirtyConeSoa a chromeHeight).size = a.size := by
  have sizes := layoutPrefix_sizes a chromeHeight a.size
  refine ⟨?_, rfl⟩
  simp only [layoutDirtyConeSoa, SoaSceneArena.wf, sizes.1, sizes.2]
  exact hwf

/-- A clean chain preserves both the exact cached box and all flag bits,
    including pre-existing paint invalidations. -/
theorem layoutDirtyCone_clean_preserved (a : SoaSceneArena) (chromeHeight : UInt32)
    (_hwf : a.wf = true) (r : Nat) (_hr : r < a.size)
    (hClean : cleanAncestorChain a r) :
    (layoutDirtyConeSoa a chromeHeight).box_f32x4[r]? = a.box_f32x4[r]? ∧
    (layoutDirtyConeSoa a chromeHeight).flags_dirty_u32[r]? = a.flags_dirty_u32[r]? :=
  (layoutPrefix_clean a chromeHeight a.size r hClean).2

/-- **`#tooth` Refusal Witness — Naive Full Relayout Clobbers Clean Cached Subtree Boxes**:
    On a live clean row (`dirtyLayoutBit = 0`) holding a pinned animation/scroll-offset box
    `⟨42, 64, 120, 32⟩`, `layoutDirtyConeSoa` preserves `⟨42, 64, 120, 32⟩` whereas `naiveFullRelayoutSoa`
    overwrites it! -/
theorem tooth_naive_full_relayout_clobbers_clean_cached_boxes :
    let a : SoaSceneArena :=
      { arenaId         := 0
        parent_u32      := #[noNodeU32]
        first_child_u32 := #[noNodeU32]
        next_sib_u32    := #[noNodeU32]
        style_u32       := #[FlexStyle.pack ⟨false, 4, 4, 100, 24⟩]
        flags_dirty_u32 := #[liveRowBit]
        box_f32x4       := #[⟨42, 64, 120, 32⟩]
        gen_u16         := #[1]
        membrane_u8     := #[0] }
    a.wf = true ∧
    (layoutDirtyConeSoa a 32).box_f32x4[0]? = some ⟨42, 64, 120, 32⟩ ∧
    (naiveFullRelayoutSoa a 32).box_f32x4[0]? ≠ some ⟨42, 64, 120, 32⟩ := by
  refine ⟨by decide, by decide, by decide⟩

/-! ## 2. Flat 32-Byte 2D `GLCompute` Command Tape, Atomic Tile Binning & Fine Rasterizer Spec -/

/-- 2D UI `GLCompute` command opcodes matching `shaders/sinter_tile_reference.comp` &
    `spv-proofs/SinterUiRasterProof.lean`. -/
inductive DrawCmdKind where
  | solidRect   -- 1
  | roundedRect -- 2
  | clipRect    -- 3
  | alphaBlend  -- 4
  | glyphRun    -- 5
  deriving DecidableEq, Repr, Inhabited

namespace DrawCmdKind

@[inline] def toCode : DrawCmdKind → UInt32
  | .solidRect   => 1
  | .roundedRect => 2
  | .clipRect    => 3
  | .alphaBlend  => 4
  | .glyphRun    => 5

end DrawCmdKind

/-- 32-byte (8 × `UInt32`) 2D command record streamed to `CmdTapeIn` (binding 0) of
    `sinter_tile_reference.spv`. -/
structure DrawCmd32 where
  kind      : DrawCmdKind
  x0        : UInt32
  y0        : UInt32
  x1        : UInt32
  y1        : UInt32
  rgba      : UInt32
  radius    : UInt32 := 0
  glyphBits : UInt32 := 0
  deriving DecidableEq, Repr, Inhabited

/-- Encode an array of `DrawCmd32` records into the flat `8 * N`-word `BitVec 32` buffer consumed by
    `sinter_tile_reference.spv`. -/
def encodeDrawTapeWords (cmds : Array DrawCmd32) : List (BitVec 32) :=
  cmds.toList.flatMap fun c =>
    [ c.kind.toCode.toBitVec, c.x0.toBitVec, c.y0.toBitVec, c.x1.toBitVec,
      c.y1.toBitVec, c.rgba.toBitVec, c.radius.toBitVec, c.glyphBits.toBitVec ]

/-- Emit a flat 2D command tape directly from live rows of `SoaSceneArena`. -/
def emitSoaDrawTape (a : SoaSceneArena) (paletteRgba : UInt32 → UInt32) : Array DrawCmd32 :=
  (List.range a.size).foldl (init := Array.empty) fun acc r =>
    let fl := a.flags_dirty_u32[r]?.getD 0
    if (fl &&& liveRowBit) != 0 then
      let bx := a.box_f32x4[r]?.getD ⟨0, 0, 0, 0⟩
      let rgba := paletteRgba r.toUInt32
      let kind : DrawCmdKind := if (rgba >>> 24) < 0xFF then .alphaBlend else .roundedRect
      acc.push
        { kind   := kind
          x0     := bx.xBits
          y0     := bx.yBits
          x1     := bx.xBits + bx.wBits
          y1     := bx.yBits + bx.hBits
          rgba   := rgba
          radius := 2 }
    else
      acc

/-! ### Full-tape reference semantics -/

def boxInsideBv (px py x0 y0 x1 y1 : BitVec 32) : BitVec 32 :=
  let inX := (if x0.ule px then 1#32 else 0#32) &&& (if px.ult x1 then 1#32 else 0#32)
  let inY := (if y0.ule py then 1#32 else 0#32) &&& (if py.ult y1 then 1#32 else 0#32)
  inX &&& inY

def cornerAxisDistBv (p p0 p1 rad : BitVec 32) : BitVec 32 :=
  let rp0 := p - p0
  let rp1 := (p1 - 1#32) - p
  let d1  := if rp1.ult rad then rad - rp1 else 0#32
  if rp0.ult rad then rad - rp0 else d1

def evalRoundRectBv (px py x0 y0 x1 y1 rgba rad acc : BitVec 32) : BitVec 32 :=
  let dx := cornerAxisDistBv px x0 x1 rad
  let dy := cornerAxisDistBv py y0 y1 rad
  if (dx + dy).ule rad then rgba else acc

def evalAlphaBlendBv (rgba acc : BitVec 32) : BitVec 32 :=
  let a  := (rgba >>> 24) &&& 255#32
  let ia := 256#32 - a
  let rb := ((((rgba &&& 16711935#32) * a) + ((acc &&& 16711935#32) * ia)) >>> 8) &&& 16711935#32
  let g  := ((((rgba &&& 65280#32) * a) + ((acc &&& 65280#32) * ia)) >>> 8) &&& 65280#32
  (rb ||| g) ||| 4278190080#32

def evalGlyphRunBv (px py x0 y0 rgba glyph acc : BitVec 32) : BitVec 32 :=
  let rx0 := px - x0
  let ry0 := py - y0
  let bitIdx := ((((ry0 &&& 7#32) * 4#32) + (rx0 &&& 3#32)) &&& 31#32)
  if ((glyph >>> bitIdx.toNat) &&& 1#32) != 0#32 then rgba else acc

def evalDrawCmdStepBv (px py acc clipOk : BitVec 32)
    (kind x0 y0 x1 y1 rgba rad glyph : BitVec 32) : BitVec 32 × BitVec 32 :=
  let inside := boxInsideBv px py x0 y0 x1 y1
  let cRound := evalRoundRectBv px py x0 y0 x1 y1 rgba rad acc
  let cBlend := evalAlphaBlendBv rgba acc
  let cGlyph := evalGlyphRunBv px py x0 y0 rgba glyph acc
  let d5     := if kind == 5#32 then cGlyph else acc
  let d4     := if kind == 4#32 then cBlend else d5
  let d2     := if kind == 2#32 then cRound else d4
  let drawn  := if kind == 1#32 then rgba   else d2
  let hitAcc := if (clipOk &&& inside) != 0#32 then drawn else acc
  let nextAcc  := if kind == 3#32 then acc else hitAcc
  let nextClip := if kind == 3#32 then inside else clipOk
  (nextAcc, nextClip)

def evalCmdTapeLoopBv (cmds : List (BitVec 32)) (px py bgRgba : BitVec 32) : Nat → BitVec 32 × BitVec 32
  | 0 => (bgRgba, 1#32)
  | c + 1 =>
    let (acc, clipOk) := evalCmdTapeLoopBv cmds px py bgRgba c
    let base := 8 * c
    evalDrawCmdStepBv px py acc clipOk
      (cmds[base]?.getD 0) (cmds[base + 1]?.getD 0) (cmds[base + 2]?.getD 0) (cmds[base + 3]?.getD 0)
      (cmds[base + 4]?.getD 0) (cmds[base + 5]?.getD 0) (cmds[base + 6]?.getD 0) (cmds[base + 7]?.getD 0)

/-- Exact per-pixel `GLCompute` rasterizer specification (`sinter_tile_reference.spv`, identical to
    `SinterTileFineRaster.evalTileRasterPixel` in `spv-proofs/SinterUiRasterProof.lean`). -/
def evalTileRasterPixelSpec (cmds : List (BitVec 32))
    (numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds : UInt32)
    (i : Nat) : Option UInt32 :=
  if i < numPixels.toNat then
    let I := BitVec.ofNat 32 i
    let py := I / fbWidth.toBitVec
    if py.ult chromeHeight.toBitVec then
      some (chromeBannerRgba ||| 0xFF000000)
    else
      let px := I - py * fbWidth.toBitVec
      some (UInt32.ofBitVec (evalCmdTapeLoopBv cmds px py bgRgba.toBitVec numCmds.toNat).1)
  else none

/-- `#tooth` Mutated unclipped rasterizer omitting the `py < chromeHeight` early-return guard. -/
def evalUnclippedRasterPixelTooth (cmds : List (BitVec 32))
    (numPixels fbWidth bgRgba numCmds : UInt32) (i : Nat) : Option UInt32 :=
  if i < numPixels.toNat then
    let I := BitVec.ofNat 32 i
    let py := I / fbWidth.toBitVec
    let px := I - py * fbWidth.toBitVec
    some (UInt32.ofBitVec (evalCmdTapeLoopBv cmds px py bgRgba.toBitVec numCmds.toNat).1)
  else none

/-- Render a complete `numPixels` RGBA8 framebuffer via `evalTileRasterPixelSpec`. -/
def evalTileRasterFrameSpec (cmds : Array DrawCmd32)
    (fbWidth fbHeight chromeHeight chromeBannerRgba bgRgba : UInt32) : Array UInt32 :=
  let numPixels := fbWidth * fbHeight
  let words := encodeDrawTapeWords cmds
  Array.ofFn (n := numPixels.toNat) fun (i : Fin numPixels.toNat) =>
    (evalTileRasterPixelSpec words numPixels fbWidth chromeHeight chromeBannerRgba bgRgba
      cmds.size.toUInt32 i.val).getD 0

/-! ## 3. Non-Occludable Trusted System Chrome Theorem, `#tooth` & Inhabited Multi-Vat Frame Witness -/

/-- **Non-Occludable Trusted System Chrome Specification Theorem**:
    For ANY untrusted vat command tape `cmds` (including full-screen `y0 = 0` draws, rounded rects,
    clips, alpha blends, or glyph runs) and ANY pixel `i < numPixels` inside the top trusted
    system-chrome / origin / consent band (`i / fbWidth < chromeHeight`), `evalTileRasterPixelSpec`
    unconditionally returns `some (chromeBannerRgba ||| 0xFF000000)`. -/
theorem trusted_chrome_non_occludable_spec
    (cmds : List (BitVec 32))
    (numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds : UInt32)
    (i : Nat) (hiPx : i < numPixels.toNat)
    (hBand : i / fbWidth.toNat < chromeHeight.toNat) :
    evalTileRasterPixelSpec cmds numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds i =
      some (chromeBannerRgba ||| 0xFF000000) := by
  unfold evalTileRasterPixelSpec
  rw [ite_eq_left hiPx]
  dsimp only
  have hi32 : i < 2 ^ 32 := Nat.lt_trans hiPx numPixels.toNat_lt
  have hUlt : ((BitVec.ofNat 32 i) / fbWidth.toBitVec).ult chromeHeight.toBitVec = true := by
    rw [BitVec.ult, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi32]
    exact decide_eq_true hBand
  rw [ite_eq_left hUlt]

/-- **Untrusted Tape Invariance on Trusted System Chrome**:
    Any two arbitrary untrusted vat command tapes `(cmds₁, numCmds₁)` and `(cmds₂, numCmds₂)` evaluate
    to bit-identical pixels across the entire system-chrome band `y < chromeHeight`. -/
theorem trusted_chrome_tape_invariant_spec
    (cmds₁ cmds₂ : List (BitVec 32))
    (numPixels fbWidth chromeHeight chromeBannerRgba bgRgba₁ bgRgba₂ numCmds₁ numCmds₂ : UInt32)
    (i : Nat) (hiPx : i < numPixels.toNat)
    (hBand : i / fbWidth.toNat < chromeHeight.toNat) :
    evalTileRasterPixelSpec cmds₁ numPixels fbWidth chromeHeight chromeBannerRgba bgRgba₁ numCmds₁ i =
      evalTileRasterPixelSpec cmds₂ numPixels fbWidth chromeHeight chromeBannerRgba bgRgba₂ numCmds₂ i := by
  rw [trusted_chrome_non_occludable_spec cmds₁ _ _ _ _ _ _ i hiPx hBand,
      trusted_chrome_non_occludable_spec cmds₂ _ _ _ _ _ _ i hiPx hBand]

/-- **`#tooth` Refusal Witness — Unclipped Rasterizer Allows Untrusted Draw to Spoof System Chrome**:
    Without the `py < chromeHeight` guard, an untrusted full-screen `solidRect (0, 0, 8, 8, 0xFF0000FF)`
    overwrites pixel `0` (`py = 0 < 2`) inside the trusted origin/consent band! -/
theorem tooth_unclipped_raster_occludes_chrome :
    let spoofTape := encodeDrawTapeWords #[
      { kind := .solidRect, x0 := 0, y0 := 0, x1 := 8, y1 := 8, rgba := 0xFF0000FF }
    ]
    evalTileRasterPixelSpec spoofTape 64 8 2 0xFF112233 0xFF000000 1 0 = some 0xFF112233 ∧
    evalUnclippedRasterPixelTooth spoofTape 64 8 0xFF000000 1 0 = some 0xFF0000FF ∧
    evalUnclippedRasterPixelTooth spoofTape 64 8 0xFF000000 1 0 ≠ some 0xFF112233 := by
  refine ⟨by decide, by decide, by decide⟩

/-- Concrete inhabited multi-node SoA scene + 5-kind command tape +
    `GLCompute` fine rasterizer end-to-end witness (`16 × 6` mini-framebuffer, `chromeHeight = 2`):
    - Row 0 (root flex row container, dirty) → laid out at `(1, 3, 14, 3)` below trusted chrome `y < 2`!
    - Row 1 (child 0, dirty) → laid out at `(2, 4, 4, 2)`
    - Row 2 (child 1, dirty) → laid out at `(7, 4, 4, 2)` (with `gap = 1`!)
    - Row 3 (pinned clean overlay, `dirtyLayoutBit = 0`) → cached box `⟨12, 3, 3, 2⟩` preserved!
    - Adversarial command 0 attempts to paint `0xFF0000FF` across `(0, 0) .. (16, 6)`, yet trusted
      chrome pixel `(0, 0)` (`idx 0`) stays `0xFF112233`, while vat canvas pixels composite roundedRect,
      clipRect, alphaBlend, and glyphRun! -/
def sampleUiScene : SoaSceneArena :=
  { arenaId         := 0
    parent_u32      := #[noNodeU32, 0, 0, noNodeU32]
    first_child_u32 := #[1, noNodeU32, noNodeU32, noNodeU32]
    next_sib_u32    := #[noNodeU32, 2, noNodeU32, noNodeU32]
    style_u32       := #[ FlexStyle.pack ⟨false, 1, 1, 14, 3⟩,
                          FlexStyle.pack ⟨false, 0, 0, 4, 2⟩,
                          FlexStyle.pack ⟨false, 0, 0, 4, 2⟩,
                          FlexStyle.pack ⟨false, 0, 0, 2, 2⟩ ]
    flags_dirty_u32 := #[ liveRowBit ||| dirtyLayoutBit,
                          liveRowBit ||| dirtyLayoutBit,
                          liveRowBit ||| dirtyLayoutBit,
                          liveRowBit ]
    box_f32x4       := #[ ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨0, 0, 0, 0⟩, ⟨12, 3, 3, 2⟩ ]
    gen_u16         := #[1, 1, 1, 1]
    membrane_u8     := #[0, 0, 0, 0] }

/-- `#tooth` Only the root starts dirty. Its child and grandchild have
    stale boxes, while a separate paint-only root must retain its cached box. -/
theorem dirty_parent_relayouts_child_witness :
    let a := { sampleUiScene with
      parent_u32 := #[noNodeU32, 0, 1, noNodeU32]
      first_child_u32 := #[1, 2, noNodeU32, noNodeU32]
      next_sib_u32 := Array.replicate 4 noNodeU32
      flags_dirty_u32 := #[liveRowBit ||| dirtyLayoutBit, liveRowBit, liveRowBit,
                           liveRowBit ||| dirtyPaintBit] }
    let b := layoutDirtyConeSoa a 2
    a.wf = true ∧
    a.box_f32x4[1]? ≠ b.box_f32x4[1]? ∧
    b.box_f32x4 = #[⟨1, 3, 14, 3⟩, ⟨2, 4, 4, 2⟩, ⟨2, 4, 4, 2⟩, ⟨12, 3, 3, 2⟩] ∧
    b.flags_dirty_u32 = Array.replicate 4 (liveRowBit ||| dirtyPaintBit) ∧
    layoutDirtyConeSoa b 2 = b := by
  decide

theorem sampleUiFrame_dirtyCone_and_raster_ok :
    let laidOut := layoutDirtyConeSoa sampleUiScene 2
    let autoTape := emitSoaDrawTape laidOut (fun r => if r == 1 then 0x80FF0000 else 0xFF00AA44)
    let fullTape := #[
      -- Adversarial untrusted full-screen red rect trying to overwrite trusted chrome `y < 2`
      ({ kind := .solidRect, x0 := 0, y0 := 0, x1 := 16, y1 := 6, rgba := 0xFF0000FF } : DrawCmd32)
    ] ++ autoTape ++ #[
      { kind := .clipRect, x0 := 2, y0 := 4, x1 := 12, y1 := 6, rgba := 0 },
      { kind := .glyphRun, x0 := 2, y0 := 4, x1 := 6, y1 := 6, rgba := 0xFFFFFFFF, glyphBits := 0xFFFFFFFF }
    ]
    let fb := evalTileRasterFrameSpec fullTape 16 6 2 0xFF112233 0xFF000000
    laidOut.wf = true ∧
    -- Flexbox dirty-cone positions:
    laidOut.box_f32x4[0]? = some ⟨1, 3, 14, 3⟩ ∧
    laidOut.box_f32x4[1]? = some ⟨2, 4, 4, 2⟩ ∧
    laidOut.box_f32x4[2]? = some ⟨7, 4, 4, 2⟩ ∧
    -- Clean cached row 3 untouched:
    laidOut.box_f32x4[3]? = some ⟨12, 3, 3, 2⟩ ∧
    -- Trusted chrome row y=0 (pixel 0) & y=1 (pixel 20) non-occluded:
    fb[0]? = some 0xFF112233 ∧
    fb[20]? = some 0xFF112233 ∧
    -- Vat canvas glyph pixel at (2, 4) -> index 4*16 + 2 = 66 is crisp white 0xFFFFFFFF:
    fb[66]? = some 0xFFFFFFFF := by
  decide

/-! ## 16×16 count, reserve and stable scatter

The host sizes the payload from clipped rectangle areas in tile space.
It uploads only the zero counter and the tape. The command-major hit
list below is a specification and is never uploaded or used for sizing.
-/
namespace Compositor
open Sinter.Gpu.AtomicBins
open Sinter.Gpu.VulkanHostApi
open Sinter.Gpu.VulkanHostApi.Sinter

structure Frame where
  width : UInt32
  height : UInt32
  chromeHeight : UInt32
  banner : UInt32
  background : UInt32
  tape : Array DrawCmd32

def Frame.pixels (f : Frame) := f.width.toNat * f.height.toNat
def Frame.groups (f : Frame) := (f.pixels + 63) / 64
def Frame.cols (f : Frame) := (f.width.toNat + 15) / 16
def Frame.rows (f : Frame) := (f.height.toNat + 15) / 16
def Frame.tiles (f : Frame) := f.rows * f.cols

structure Rect where
  left : Nat
  top : Nat
  right : Nat
  bottom : Nat
  deriving Repr

def Rect.clip (r : Rect) (c : DrawCmd32) : Rect :=
  ⟨max r.left c.x0.toNat, max r.top c.y0.toNat,
   min r.right c.x1.toNat, min r.bottom c.y1.toNat⟩

structure Entry where
  draw : Nat
  clip : Nat
  deriving DecidableEq, Repr

/-- A clip command replaces the previous clip. The sentinel for no clip
is numCmds. Store the clip ID to resolve partial tiles in the fine pass. -/
def jobs (viewport : Rect) : Rect → Nat → Nat → List DrawCmd32 → List (Entry × Rect)
  | _, _, _, [] => []
  | active, clip, i, c :: cs =>
    if c.kind = .clipRect then jobs viewport (viewport.clip c) i (i+1) cs
    else (⟨i,clip⟩, active.clip c) :: jobs viewport active clip (i+1) cs

def Frame.draws (f : Frame) :=
  let view : Rect := ⟨0, f.chromeHeight.toNat, f.width.toNat, f.height.toNat⟩
  jobs view view f.tape.size 0 f.tape.toList

/-- Half-open pixel interval. Test emptiness before rounding outward. -/
def extent (n lo hi : Nat) :=
  if lo < hi then min n ((hi + 15) / 16) - lo / 16 else 0

def axis (n lo hi : Nat) : List (Fin n) :=
  (List.finRange (extent n lo hi)).map fun i =>
    ⟨lo / 16 + i.val, by
      have := i.isLt
      unfold extent at this
      split at this <;> omega⟩

theorem axis_exact (n lo hi : Nat) (t : Fin n) :
    t ∈ axis n lo hi ↔ lo < hi ∧ lo / 16 ≤ t.val ∧ t.val ≤ (hi - 1) / 16 := by
  simp only [axis, List.mem_map, List.mem_finRange, true_and, Fin.ext_iff]
  constructor
  · rintro ⟨i, eq⟩
    have := i.isLt
    unfold extent at this
    split at this <;> omega
  · rintro ⟨h,_,_⟩
    exact ⟨⟨t.val - lo/16, by rw [extent, ite_eq_left h]; omega⟩, by simp; omega⟩

/-- The stride-64 traversal of a clipped row starts at its first tile
owned by this lane. The modular delta matches (lane-first) & 63. -/
theorem lane_progression (first lane t : Nat) (small : lane < 64) :
    (first ≤ t ∧ t % 64 = lane) ↔
    ∃ j, t = first + ((lane + 64 - first % 64) % 64) + 64*j := by
  constructor
  · intro h
    exact ⟨(t-first)/64, by omega⟩
  · rintro ⟨j,rfl⟩; omega

def Frame.area (f : Frame) (r : Rect) :=
  extent f.rows r.top r.bottom * extent f.cols r.left r.right

def Frame.totalClippedTileHits (f : Frame) := (f.draws.map fun j => f.area j.2).sum

def Frame.hitsFor (f : Frame) (job : Entry × Rect) : Hits f.tiles Entry :=
  (axis f.rows job.2.top job.2.bottom).flatMap fun y =>
    (axis f.cols job.2.left job.2.right).map fun x =>
      (⟨y.val * f.cols + x.val, by
        have h := Nat.mul_le_mul_right f.cols y.isLt
        rw [Nat.succ_mul] at h
        unfold Frame.tiles
        omega⟩, job.1)

def Frame.hits (f : Frame) := f.draws.flatMap f.hitsFor
def Frame.tileCounts (f : Frame) := count f.hits

theorem hits_length (f : Frame) : f.hits.length = f.totalClippedTileHits := by
  have size (j : Entry × Rect) : (f.hitsFor j).length = f.area j.2 := by
    simp [Frame.hitsFor, Frame.area, List.length_flatMap, axis, Function.comp_def, List.map_const',
      List.sum_replicate_nat]
  simp only [Frame.hits, List.length_flatMap, size, Frame.totalClippedTileHits]

/-- Check the full word-index extent before submission. No capacity
parameter can silently reduce the number of hits. -/
structure Valid (f : Frame) : Prop where
  width : 0 < f.width.toNat
  pixels : 0 < f.pixels
  grid : f.groups ≤ 65535
  commands : f.tape.size < 2^29
  words : f.tiles + f.totalClippedTileHits < 2^31

variable {f : Frame}

theorem tiles_positive (v : Valid f) : 0 < f.tiles := by
  have w := v.width
  have h := (Nat.mul_pos_iff_of_pos_left w).mp v.pixels
  exact Nat.mul_pos (by unfold Frame.rows; omega) (by unfold Frame.cols; omega)

theorem hits_fit (v : Valid f) : f.hits.length < 2^32 := by
  have := v.words
  rw [hits_length]
  omega

/-- Conservation counts actual (tile, primitive, clip) occurrences,
including duplicates. No serialization can change a tile's painter order. -/
theorem atomic_tile_conservation (v : Valid f) {co : List (Fin f.tiles)}
    (p : co.Perm (List.finRange f.tiles)) :
    ((List.finRange f.tiles).map fun t => (f.tileCounts t).toNat).sum =
      f.totalClippedTileHits ∧
    (allocation f.hits co).2.toNat = f.totalClippedTileHits ∧
    (payload f.hits co).Perm f.hits ∧
    (∀ t, readBin f.hits co t = bin f.hits t) ∧
    issue f.hits 0 co = (co.map (allocation f.hits co).1, (allocation f.hits co).2) := by
  have fit := hits_fit v
  have h := compact fit p
  exact ⟨(sum_counts fit (List.Perm.refl _)).trans (hits_length f),
    h.1.trans (hits_length f), conserved _ p, h.2.1, issued p⟩

/-! ### Consuming the compact spans -/

private theorem job_indices (viewport active : Rect) (i clip n : Nat) (cs : List DrawCmd32)
    (size : i + cs.length = n) (prev : clip < i ∨ clip = n) :
    ∀ j ∈ jobs viewport active clip i cs,
      j.1.draw < n ∧ (j.1.clip < j.1.draw ∨ j.1.clip = n) := by
  induction cs generalizing active i clip with
  | nil => simp [jobs]
  | cons c cs ih =>
    rw [List.length_cons] at size
    rw [jobs]
    split
    · exact ih (viewport.clip c) (i+1) i (by omega) (.inl (by omega))
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | mem
      · exact ⟨by simp; omega, prev⟩
      · exact ih active (i+1) clip (by omega) (by omega) j mem

/-- A payload never causes an out-of-tape draw or clip fetch. The only
non-index is the numCmds sentinel, which skips the clip fetch. -/
theorem fine_indices (v : Valid f) {co : List (Fin f.tiles)}
    (p : co.Perm (List.finRange f.tiles)) (t : Fin f.tiles)
    (hit : Fin f.tiles × Entry) (mem : hit ∈ readBin f.hits co t) :
    hit.2.draw < f.tape.size ∧ (hit.2.clip < hit.2.draw ∨ hit.2.clip = f.tape.size) ∧
    8 * hit.2.draw + 7 < 2^32 := by
  rw [(compact (hits_fit v) p).2.1] at mem
  obtain ⟨job,hj,entry⟩ := List.mem_flatMap.mp (List.mem_filter.mp mem).1
  obtain ⟨_,_,row⟩ := List.mem_flatMap.mp entry
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp row
  have h := job_indices _ _ 0 f.tape.size f.tape.size f.tape.toList
    (by simp) (.inr rfl) job hj
  exact ⟨h.1,h.2,by dsimp; have := v.commands; have := h.1; omega⟩

/-- A fine invocation uses the same eight-word draw semantics as the
reference, with the last clip restored from the payload. -/
def Frame.shade (f : Frame) (px py : BitVec 32) (acc : BitVec 32)
    (h : Fin f.tiles × Entry) : BitVec 32 :=
  let clip := match f.tape[h.2.clip]? with
    | none => 1#32
    | some c => boxInsideBv px py c.x0.toBitVec c.y0.toBitVec c.x1.toBitVec c.y1.toBitVec
  match f.tape[h.2.draw]? with
  | none => acc
  | some c => (evalDrawCmdStepBv px py acc clip c.kind.toCode.toBitVec
      c.x0.toBitVec c.y0.toBitVec c.x1.toBitVec c.y1.toBitVec
      c.rgba.toBitVec c.radius.toBitVec c.glyphBits.toBitVec).1

def Frame.finePixel (f : Frame) (co : List (Fin f.tiles)) (x y : Nat) : Option UInt32 :=
  if x < f.width.toNat ∧ y < f.height.toNat then
    if y < f.chromeHeight.toNat then some (f.banner ||| 0xFF000000)
    else
      let t := y/16 * f.cols + x/16
      if ht : t < f.tiles then
        let entries := readBin f.hits co ⟨t,ht⟩
        some (UInt32.ofBitVec (entries.foldl
          (f.shade (BitVec.ofNat 32 x) (BitVec.ofNat 32 y)) f.background.toBitVec))
      else none
  else none

theorem fine_pixel_stable (v : Valid f) {co : List (Fin f.tiles)}
    (p : co.Perm (List.finRange f.tiles)) (x y : Nat)
    (hx : x < f.width.toNat) (hy : y < f.height.toNat) :
    let t := y/16 * f.cols + x/16
    ∃ ht : t < f.tiles, f.finePixel co x y =
      some (if y < f.chromeHeight.toNat then f.banner ||| 0xFF000000 else
        UInt32.ofBitVec ((bin f.hits ⟨t,ht⟩).foldl
          (f.shade (BitVec.ofNat 32 x) (BitVec.ofNat 32 y)) f.background.toBitVec)) := by
  have row : y/16 + 1 ≤ f.rows := by unfold Frame.rows; omega
  have col : x/16 < f.cols := by unfold Frame.cols; omega
  have h := Nat.mul_le_mul_right f.cols row
  rw [Nat.succ_mul] at h
  have ht : y/16 * f.cols + x/16 < f.tiles := by unfold Frame.tiles; omega
  refine ⟨ht, ?_⟩
  simp only [Frame.finePixel, hx, hy, and_self, ↓reduceIte, ↓reduceDIte, ht, (compact (hits_fit v) p).2.1]
  split <;> rfl

/-- The sum of the lengths consumed once per tile equals the allocated
payload. Each fine invocation in a 16×16 tile reads that same span. -/
theorem fine_entry_budget (v : Valid f) {co : List (Fin f.tiles)}
    (p : co.Perm (List.finRange f.tiles)) :
    ((List.finRange f.tiles).map fun t => (readBin f.hits co t).length).sum =
      f.totalClippedTileHits := by
  have h := (atomic_tile_conservation v p).1
  simp only [Frame.tileCounts, count_exact (hits_fit v)] at h
  simpa only [(compact (hits_fit v) p).2.1] using h

/-! ## Vulkan recording, signal and coherent readback -/

def Frame.layout (f : Frame) : RasterLayout :=
  ⟨f.pixels, f.width, f.chromeHeight, f.tape.size, f.tiles, f.totalClippedTileHits⟩

/-- A 256-byte prefix keeps the two bindings aligned and disjoint. An
empty tape has one padding word to satisfy Vulkan's nonempty view rule. -/
def Frame.tapeBytes (f : Frame) := max 4 (32 * f.tape.size)
def Frame.scene (f : Frame) : VkBuffer :=
  ⟨0, 0, 256 + f.tapeBytes, [.storage, .mappedCoherent]⟩
def Frame.nodes (f : Frame) : View := ⟨f.scene, 0, 256 + f.tapeBytes⟩
def Frame.counter (f : Frame) : View := ⟨f.scene, 0, 4⟩
def Frame.input (f : Frame) : View := ⟨f.scene, 256, f.tapeBytes⟩
def Frame.binBytes (f : Frame) := compactBinBytes f.tiles f.totalClippedTileHits
def Frame.bins (f : Frame) : View := ⟨⟨1,0,f.binBytes,[.storage]⟩, 0, f.binBytes⟩
def Frame.output (f : Frame) : View :=
  ⟨⟨2,0,f.groups * 256,[.storage,.mappedCoherent]⟩, 0, f.groups * 256⟩

/-- Both the last addressable word and all eight bytes of every
unclamped scatter are in bounds. Different writes cannot share a slot. -/
theorem no_oob_bin_writes (v : Valid f) {co : List (Fin f.tiles)}
    (p : co.Perm (List.finRange f.tiles)) :
    let base := fun t => ((allocation f.hits co).1 t).toNat
    (∀ t : Fin f.tiles, ∀ b, b < 8 → f.bins.inBounds (8*t.val+b)) ∧
    (∀ t j, j < (bin f.hits t).length →
      2*(f.tiles + base t + j)+1 < 2^32 ∧
      ∀ b, b < 8 → f.bins.inBounds (8*(f.tiles + base t + j)+b)) ∧
    (∀ t u j k, j < (bin f.hits t).length → k < (bin f.hits u).length →
      base t + j = base u + k → t = u ∧ j = k) := by
  obtain ⟨_,_,bound,unique,_⟩ := compact (hits_fit v) p
  have := v.words
  rw [hits_length] at bound
  refine ⟨?_, ?_, unique⟩
  · intro t b hb
    simp [View.inBounds, Frame.bins, Frame.binBytes, compactBinBytes, View.span, Span.contains, Span.hi]
    <;> omega
  · intro t j hj
    have h := bound t j hj
    dsimp only
    constructor
    · omega
    intro b hb
    simp [View.inBounds, Frame.bins, Frame.binBytes, compactBinBytes, View.span, Span.contains, Span.hi]
    <;> omega

def Frame.push (f : Frame) : PushWrite :=
  ⟨0, [f.pixels.toUInt32, f.width, f.chromeHeight, f.banner, f.background, f.tape.size.toUInt32]⟩

def Frame.publish (f : Frame) : VkBufferMemoryBarrier2 :=
  ⟨f.bins.span, [.computeShader], [.shaderStorageWrite], [.computeShader], [.shaderStorageRead]⟩

def Frame.readback (f : Frame) : VkBufferMemoryBarrier2 :=
  ⟨f.output.span, [.computeShader], [.shaderStorageWrite], [.host], [.hostRead]⟩

def Frame.alloc (f : Frame) := sinter_tile_bin_count_alloc f.layout
def Frame.fine (f : Frame) := sinter_tile_fine_raster f.layout
def Frame.grid (f : Frame) : Grid := ⟨f.groups,1,1⟩

def Frame.recording (f : Frame) (dest : View) (barriers : List Command) : List Command :=
  [.vkBeginCommandBuffer false, .vkCmdBindPipeline f.alloc,
   .vkCmdBindDescriptorSet 0 (rasterSet f.input dest f.counter),
   .vkCmdPushConstants f.push, .vkCmdDispatch ⟨1,1,1⟩] ++ barriers ++
  [.vkCmdBindPipeline f.fine, .vkCmdBindDescriptorSet 0 (rasterSet f.input f.bins f.output),
   .vkCmdPushConstants f.push, .vkCmdDispatch f.grid, .vkCmdPipelineBarrier2 f.readback,
   .vkEndCommandBuffer]

def Frame.cmds (f : Frame) := f.recording f.bins [.vkCmdPipelineBarrier2 f.publish]

def Frame.upload (f : Frame) : List UInt32 :=
  List.replicate 64 0 ++ (encodeDrawTapeWords f.tape).map UInt32.ofBitVec ++
    List.replicate (f.tapeBytes / 4 - 8 * f.tape.size) 0

/-- Queue signal 1, then observe its completion before CPU readback. -/
def Frame.submit (f : Frame) : List Action :=
  .hostWriteMappedBuffer f.nodes f.upload :: (commands f.cmds ++ [.vkQueueSubmit2 0 0 1, .retire 1])

/-- Reject invalid geometry, out-of-range dispatches and word-index
overflow before materializing the upload. Never fall back to a capped bin. -/
def Frame.checkedSubmit (f : Frame) : Option (List Action) :=
  if 0 < f.width.toNat ∧ 0 < f.pixels ∧ f.groups ≤ 65535 ∧
      f.tape.size < 2^29 ∧ f.tiles + f.totalClippedTileHits < 2^31 then
    some f.submit
  else none

theorem checked_iff (f : Frame) : f.checkedSubmit = some f.submit ↔ Valid f := by
  unfold Frame.checkedSubmit
  split
  · rename_i h
    exact ⟨fun _ => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩,fun _ => rfl⟩
  · rename_i h
    exact ⟨by simp,fun v => False.elim (h ⟨v.width,v.pixels,v.grid,v.commands,v.words⟩)⟩

def Frame.ops (f : Frame) : List Op :=
  [.use (dispatchTouches f.alloc (rasterSet f.input f.bins f.counter)),
   .barrier f.publish, .use (dispatchTouches f.fine (rasterSet f.input f.bins f.output)),
   .barrier f.readback]

theorem output_mapped (v : Valid f) : f.output.valid .mappedCoherent = true := by
  have := v.pixels
  have grid := v.grid
  unfold Frame.groups at grid
  simp [Frame.output, View.valid, Frame.groups]
  <;> omega

set_option maxHeartbeats 2000000 in
theorem dispatch_valid (v : Valid f) :
    checkDispatchContract f.alloc (rasterSet f.input f.bins f.counter) [f.push] ⟨1,1,1⟩ = true ∧
    checkDispatchContract f.fine (rasterSet f.input f.bins f.output) [f.push] f.grid = true := by
  have width := v.width
  have cmd := v.commands
  have pos := v.pixels
  have grid := v.grid
  have tiles := tiles_positive v
  have words := v.words
  have groups : f.groups = (f.pixels + 63) / 64 := rfl
  have np : f.pixels.toUInt32.toNat = f.pixels := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have nc : f.tape.size.toUInt32.toNat = f.tape.size := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  simp [checkDispatchContract, Frame.alloc, Frame.fine, sinter_tile_bin_count_alloc,
    sinter_tile_fine_raster, Frame.layout, RasterLayout.limits, storage, rasterSet,
    BindingRequirement.check, BindingRequirement.key, BindingRequirement.lookup,
    BindingRequirement.compatible, BindingRequirement.usage, BindingRequirement.footprint,
    View.valid, View.span, Frame.input, Frame.counter, Frame.bins, Frame.binBytes, compactBinBytes,
    Frame.output, Frame.scene, Frame.tapeBytes, Span.overlaps, Span.hi,
    List.find?, Frame.push, Frame.grid, PushWrite.covers, PushWrite.valid, WordLimit.check,
    PushExtent.fits, readWord, List.findSome?, np, nc]
  <;> omega

theorem barrier_valid (v : Valid f) :
    f.publish.valid = true ∧ f.readback.valid = true := by
  have := tiles_positive v
  have words := v.words
  have pos := v.pixels
  have grid := v.grid
  unfold Frame.groups at grid
  simp [Frame.publish, Frame.readback, Frame.bins, Frame.output, Frame.groups, Frame.binBytes,
    compactBinBytes, View.span, Span.hi, VkBufferMemoryBarrier2.valid,
    stageSupportsAccess, stageCovers]
  <;> omega

set_option maxHeartbeats 1600000 in
theorem synchronized (v : Valid f) : checkSync2 f.ops = true := by
  obtain ⟨a,b⟩ := barrier_valid v
  simp only [Frame.ops,checkSync2,a,b]
  simp [checkAfter, release, VkBufferMemoryBarrier2.releases,
    VkBufferMemoryBarrier2.acquires, stageCovers, accessCovers, Touch.conflicts,
    VkAccessFlags2.writes, dispatchTouches, BindingRequirement.lookup, BindingRequirement.accesses,
    Frame.alloc, Frame.fine, sinter_tile_bin_count_alloc, sinter_tile_fine_raster,
    storage, rasterSet, List.find?, Frame.publish, Frame.readback, Frame.input, Frame.bins,
    Frame.counter, Frame.output, Frame.scene, View.span, Span.overlaps, Span.hi]
  <;> omega

theorem upload_size (f : Frame) : f.nodes.range = f.upload.length * 4 := by
  have len : (encodeDrawTapeWords f.tape).length = 8 * f.tape.size := by
    unfold encodeDrawTapeWords
    generalize f.tape = xs
    cases xs with
    | mk xs =>
      simp only [Array.size]
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
        omega
  simp only [Frame.nodes,Frame.upload,List.length_append,List.length_replicate,List.length_map,
    len,Frame.tapeBytes]
  omega

theorem uploaded (v : Valid f) :
    hostWriteMappedBuffer {} f.nodes f.upload = some { uploads := [(f.nodes.span,f.upload)] } := by
  have hv : f.nodes.valid .mappedCoherent = true := by
    have := v.commands
    simp [View.valid,Frame.nodes,Frame.scene,Frame.tapeBytes]
    <;> omega
  simp [hostWriteMappedBuffer,hv,upload_size,Host.free]

set_option maxHeartbeats 2400000 in
/-- The recorded op list is the very list consumed by queue submission.
Completion is for the matching signal, on the same timeline. -/
theorem recorded (v : Valid f) :
    ∃ ready pending final,
      run { uploads := [(f.nodes.span,f.upload)] } (commands f.cmds) = some ready ∧
      (ready.buffers 0).ops = f.ops ∧
      vkQueueSubmit2 ready 0 0 1 = some pending ∧ retire pending 1 = some final := by
  obtain ⟨a,b⟩ := dispatch_valid v
  obtain ⟨c,d⟩ := barrier_valid v
  have sync := synchronized v
  simp [Frame.ops, rasterSet, Frame.push, Frame.alloc, Frame.fine,
    sinter_tile_bin_count_alloc, sinter_tile_fine_raster] at a b sync
  simp [Frame.cmds, Frame.recording, commands, Gpu.VulkanHostApi.run, Gpu.VulkanHostApi.step,
    Host.idle, Host.put, record, dispatch, CmdBufState.isPending, guard, a,b,c,d,sync,
    vkQueueSubmit2, Host.canSubmit, Host.free, TimelineSemaphore.wait, retire,
    rasterSet, PushWrite.valid, Frame.push, Frame.alloc, Frame.fine, Frame.ops,
    sinter_tile_bin_count_alloc, sinter_tile_fine_raster]

private theorem run_append {s t : Host} {xs : List Action} (h : run s xs = some t)
    (ys : List Action) : run s (xs ++ ys) = run t ys := by
  induction xs generalizing s with
  | nil => cases h; rfl
  | cons x xs ih =>
    obtain ⟨u,stepOk,rest⟩ := Option.bind_eq_some_iff.mp h
    rw [List.cons_append,run,stepOk,Option.bind_some,ih rest]

theorem submit_valid (v : Valid f) : (run {} f.submit).isSome = true := by
  obtain ⟨ready,pending,final,recOk,_,sent,done⟩ := recorded v
  rw [Frame.submit,run,step,uploaded v,Option.bind_some,run_append recOk,
      run,step,sent,Option.bind_some,run,step,done]
  rfl

theorem compositor_sound (v : Valid f) :
    HazardFree f.ops ∧ ∃ final, run {} f.submit = some final ∧ SafeFrames {} f.submit final := by
  obtain ⟨final, h⟩ := Option.isSome_iff_exists.mp (submit_valid v)
  exact ⟨checkSync2_sound (synchronized v), final, h, timeline_cpu_gpu_frame_aliasing_free h⟩

private theorem missing_barrier (v : Valid f) :
    checkSync2 [.use (dispatchTouches f.alloc (rasterSet f.input f.bins f.counter)),
      .use (dispatchTouches f.fine (rasterSet f.input f.bins f.output)), .barrier f.readback] = false := by
  have := tiles_positive v
  simp [checkSync2, checkAfter, Touch.conflicts, VkAccessFlags2.writes, dispatchTouches,
    BindingRequirement.lookup, BindingRequirement.accesses, Frame.alloc, Frame.fine,
    sinter_tile_bin_count_alloc, sinter_tile_fine_raster, storage, rasterSet, List.find?,
    Frame.input, Frame.bins, Frame.binBytes, compactBinBytes, Frame.counter, Frame.output,
    Frame.scene, View.span, Span.overlaps, Span.hi]
  <;> omega

private theorem aliased_bins (f : Frame) :
    checkDispatchContract f.alloc (rasterSet f.input f.input f.counter) [f.push] ⟨1,1,1⟩ = false := by
  simp [checkDispatchContract, Frame.alloc, sinter_tile_bin_count_alloc, storage, rasterSet,
    BindingRequirement.key, BindingRequirement.compatible, BindingRequirement.lookup, View.span,
    Frame.input, Frame.scene, Frame.tapeBytes, Span.overlaps, Span.hi, List.find?]
  <;> omega

set_option maxHeartbeats 2400000 in
/-- #tooth Keep the HOST_READ barrier and both launches. Dropping just the
inter-pass dependency is refused at vkEndCommandBuffer. Aliasing the writable
bin with its input fails even with both barriers. -/
theorem tooth_ui_interpass_hazards (v : Valid f) :
    run {} (.hostWriteMappedBuffer f.nodes f.upload ::
      (commands (f.recording f.bins []) ++ [.vkQueueSubmit2 0 0 1, .retire 1])) = none ∧
    run {} (.hostWriteMappedBuffer f.nodes f.upload ::
      (commands (f.recording f.input [.vkCmdPipelineBarrier2 f.publish]) ++
        [.vkQueueSubmit2 0 0 1, .retire 1])) = none := by
  obtain ⟨a,b⟩ := dispatch_valid v
  have d := (barrier_valid v).2
  have h := missing_barrier v
  have aliasing := aliased_bins f
  have failed : (failure : Option Unit) = none := rfl
  simp [rasterSet, Frame.push, Frame.alloc, Frame.fine, sinter_tile_bin_count_alloc,
    sinter_tile_fine_raster] at a b h aliasing
  simp [Frame.recording, commands, Gpu.VulkanHostApi.run, Gpu.VulkanHostApi.step, uploaded v,
    Host.idle, Host.put, record, dispatch, CmdBufState.isPending, guard, failed, a,b,d,h,aliasing,
    rasterSet, PushWrite.valid, Frame.push, Frame.alloc, Frame.fine,
    sinter_tile_bin_count_alloc, sinter_tile_fine_raster]

def sample : Frame :=
  ⟨16,6,2,0xFF112233,0xFF000000,emitSoaDrawTape (layoutDirtyConeSoa sampleUiScene 2)
    (fun _ => 0xFF00AA44)⟩

theorem sample_valid : Valid sample :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem sample_submitted : (run {} sample.submit).isSome = true := submit_valid sample_valid

/-- #tooth An execution barrier with an empty destination access mask
still fails. A single byte missing from the bin view also fails. -/
theorem tooth_visibility_and_capacity :
    let f := sample
    let short := { f.bins with range := f.bins.range - 1 }
    checkSync2 [.use (dispatchTouches f.alloc (rasterSet f.input f.bins f.counter)),
      .barrier { f.publish with dstAccessMask := [] },
      .use (dispatchTouches f.fine (rasterSet f.input f.bins f.output)),
      .barrier f.readback] = false ∧
    checkDispatchContract f.alloc (rasterSet f.input short f.counter) [f.push] ⟨1,1,1⟩ = false ∧
    checkDispatchContract f.fine (rasterSet f.input short f.output) [f.push] f.grid = false := by
  decide +kernel

/-- Nontrivial order with an empty tile, a partial clip and a replacement
clip outside the frame. The latter must suppress the final solid. -/
def clippedSample : Frame := ⟨33, 12, 1, 0x00112233, 0xFF000000, #[
  ⟨.solidRect,0,0,32,12,0xFF0000FF,0,0⟩,
  ⟨.clipRect,14,1,18,6,0,0,0⟩,
  ⟨.solidRect,0,0,33,12,0xFF00FF00,0,0⟩,
  ⟨.clipRect,42,1,48,6,0,0,0⟩,
  ⟨.solidRect,0,0,33,12,0xFFFFFFFF,0,0⟩]⟩

set_option maxRecDepth 12000 in
theorem sample_compacted :
    let f := clippedSample
    let ids := List.finRange f.tiles
    let co := ids.drop 1 ++ ids.take 1
    let pixel := f.finePixel co
    (f.checkedSubmit.isSome = true) ∧ f.totalClippedTileHits = 4 ∧
    (co.map f.tileCounts = [2,0,2]) ∧ (co.map (allocation f.hits co).1 = [0,2,2]) ∧
    pixel 16 0 = some 0xFF112233 ∧ pixel 13 2 = some 0xFF0000FF ∧
    pixel 16 2 = some 0xFF00FF00 ∧ pixel 32 2 = some 0xFF000000 := by
  decide +kernel

end Compositor
end Sinter.Ui
