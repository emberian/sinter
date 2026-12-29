-- SPDX-License-Identifier: AGPL-3.0-only
import Sinter.Vat.Teleport
import Sinter.Gpu.VulkanHostApi

/-!
# Dirty-Cone SoA Flexbox Layout, 2D `GLCompute` Command Tape, Tile-Bin Prefix Scan & Non-Occludable Trusted System Chrome (`Sinter.Ui.ComputeRaster`)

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
     shaders `shaders/sinter_tile_bin_scan.spv` and `shaders/sinter_tile_fine_raster.spv` (machine-checked
     against `LeanSpv` in `spv-proofs/SinterUiRasterProof.lean`).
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

#trjitt_verify_axioms layoutDirtyCone_preserves_wf

/-- A clean chain preserves both the exact cached box and all flag bits,
    including pre-existing paint invalidations. -/
theorem layoutDirtyCone_clean_preserved (a : SoaSceneArena) (chromeHeight : UInt32)
    (_hwf : a.wf = true) (r : Nat) (_hr : r < a.size)
    (hClean : cleanAncestorChain a r) :
    (layoutDirtyConeSoa a chromeHeight).box_f32x4[r]? = a.box_f32x4[r]? ∧
    (layoutDirtyConeSoa a chromeHeight).flags_dirty_u32[r]? = a.flags_dirty_u32[r]? :=
  (layoutPrefix_clean a chromeHeight a.size r hClean).2

#trjitt_verify_axioms layoutDirtyCone_clean_preserved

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

#trjitt_verify_axioms tooth_naive_full_relayout_clobbers_clean_cached_boxes

/-! ## 2. Flat 32-Byte 2D `GLCompute` Command Tape, Tile-Bin Prefix Scan & Fine Rasterizer Spec -/

/-- 2D UI `GLCompute` command opcodes matching `shaders/sinter_tile_fine_raster.comp` &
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
    `sinter_tile_fine_raster.spv`. -/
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
    `sinter_tile_fine_raster.spv`. -/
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

/-! ### Exact Specifications Matching `SinterTileBinScan` and `SinterTileFineRaster` (`.spv` Binaries) -/

/-- Exact saturating 4-Wave32 tile-binning prefix-scan specification (`sinter_tile_bin_scan.spv`). -/
def evalTileBinScanSpec (startOffset maxWriteCap : UInt32) (tileHits : Array UInt32) (tileIdx : Nat) : UInt32 :=
  let prefixSum : BitVec 32 :=
    ((List.range tileIdx).map fun k => (tileHits[k]?.getD 0).toBitVec).sum
  let raw := startOffset.toBitVec + prefixSum
  let cap := maxWriteCap.toBitVec
  UInt32.ofBitVec (if raw.ule cap then raw else cap)

/-- Every tile bin write offset emitted by `evalTileBinScanSpec` respects the saturating `maxWriteCap`. -/
theorem tileBinScan_capped (startOffset maxWriteCap : UInt32) (tileHits : Array UInt32) (tileIdx : Nat) :
    (evalTileBinScanSpec startOffset maxWriteCap tileHits tileIdx).toNat ≤ maxWriteCap.toNat := by
  unfold evalTileBinScanSpec
  dsimp only
  split
  · rename_i hle
    rw [BitVec.ule, decide_eq_true_eq] at hle
    exact hle
  · exact Nat.le_refl _

#trjitt_verify_axioms tileBinScan_capped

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

/-- Exact per-pixel `GLCompute` rasterizer specification (`sinter_tile_fine_raster.spv`, identical to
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

#trjitt_verify_axioms trusted_chrome_non_occludable_spec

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

#trjitt_verify_axioms trusted_chrome_tape_invariant_spec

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

#trjitt_verify_axioms tooth_unclipped_raster_occludes_chrome

/-- Concrete inhabited multi-node SoA scene + 5-kind command tape + tile-bin prefix scan +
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

#trjitt_verify_axioms dirty_parent_relayouts_child_witness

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
    let binOff0 := evalTileBinScanSpec 0 1024 #[3, 5, 2, 4] 0
    let binOff2 := evalTileBinScanSpec 0 1024 #[3, 5, 2, 4] 2
    let fb := evalTileRasterFrameSpec fullTape 16 6 2 0xFF112233 0xFF000000
    laidOut.wf = true ∧
    -- Flexbox dirty-cone positions:
    laidOut.box_f32x4[0]? = some ⟨1, 3, 14, 3⟩ ∧
    laidOut.box_f32x4[1]? = some ⟨2, 4, 4, 2⟩ ∧
    laidOut.box_f32x4[2]? = some ⟨7, 4, 4, 2⟩ ∧
    -- Clean cached row 3 untouched:
    laidOut.box_f32x4[3]? = some ⟨12, 3, 3, 2⟩ ∧
    -- Tile-bin prefix scan offsets:
    binOff0 = 0 ∧ binOff2 = 8 ∧
    -- Trusted chrome row y=0 (pixel 0) & y=1 (pixel 20) non-occluded:
    fb[0]? = some 0xFF112233 ∧
    fb[20]? = some 0xFF112233 ∧
    -- Vat canvas glyph pixel at (2, 4) -> index 4*16 + 2 = 66 is crisp white 0xFFFFFFFF:
    fb[66]? = some 0xFFFFFFFF := by
  decide

#trjitt_verify_axioms sampleUiFrame_dirtyCone_and_raster_ok


/-! ## Vulkan recording and submission for a draw tape

The scan reads its 130-word header and writes 128 offsets. The current
fine kernel reads DrawCmd32 records, so offsets must never replace those
records. Pack header, draw tape and offsets in that order. The scan input
descriptor protects the whole read-only prefix. The fine input descriptor
leases the tape and its offset suffix. VulkanHostApi orders the overlapping
descriptor bytes conservatively, even if the shader skips the suffix.
-/
namespace Compositor
open Sinter.Gpu.VulkanHostApi
open Sinter.Gpu.VulkanHostApi.Sinter

structure Frame where
  width : UInt32
  height : UInt32
  chromeHeight : UInt32
  banner : UInt32
  background : UInt32
  tape : Array DrawCmd32
  hits : Fin 128 → UInt32

def Frame.pixels (f : Frame) := f.width.toNat * f.height.toNat
def Frame.groups (f : Frame) := (f.pixels + 63) / 64

/-- Exactly one launch of each shader. An empty command tape is allowed. -/
structure Valid (f : Frame) : Prop where
  width : 0 < f.width.toNat
  pixels : 0 < f.pixels
  grid : f.groups ≤ 65535
  commands : f.tape.size < 2^29

/-- Pad the 520-byte header and the tape to 256-byte boundaries. -/
def Frame.tapeBytes (f : Frame) := ((f.tape.size + 7) / 8) * 256

def Frame.scene (f : Frame) : VkBuffer :=
  ⟨0, 0, 768 + f.tapeBytes + 512, [.storage, .mappedCoherent]⟩

def Frame.nodes (f : Frame) : View := ⟨f.scene, 0, 768 + f.tapeBytes⟩
def Frame.bins (f : Frame) : View := ⟨f.scene, 768 + f.tapeBytes, 512⟩
def Frame.input (f : Frame) : View := ⟨f.scene, 768, f.tapeBytes + 512⟩

def Frame.output (f : Frame) : View :=
  ⟨⟨1,0,f.groups * 256,[.storage]⟩, 0, f.groups * 256⟩

def Frame.push (f : Frame) : PushWrite :=
  ⟨0, [f.pixels.toUInt32, f.width, f.chromeHeight, f.banner, f.background, f.tape.size.toUInt32]⟩

def Frame.publish (f : Frame) : VkBufferMemoryBarrier2 :=
  ⟨f.bins.span, [.computeShader], [.shaderStorageWrite], [.computeShader], [.shaderStorageRead]⟩

/-- The sinter_tile_fine_raster contract at the uploaded command count. -/
def Frame.fine (f : Frame) := fineRasterFor f.tape.size
def Frame.grid (f : Frame) : Grid := ⟨f.groups,1,1⟩

def Frame.stream (f : Frame) (dest : View) (barriers : List Command) : List Action :=
  commands ([.vkBeginCommandBuffer false, .vkCmdBindPipeline sinter_tile_bin_scan,
    .vkCmdBindDescriptorSet 0 (pair f.nodes dest), .vkCmdDispatch ⟨1,1,1⟩] ++ barriers ++
    [.vkCmdBindPipeline f.fine, .vkCmdBindDescriptorSet 0 (pair f.input f.output),
     .vkCmdPushConstants f.push, .vkCmdDispatch f.grid, .vkEndCommandBuffer]) ++
    [.vkQueueSubmit2 0 0 1]

/-- Two scan words, 128 counts, alignment padding and the exact tape
    consumed by evalTileRasterFrameSpec. Never upload into the bin suffix. -/
def Frame.upload (f : Frame) : List UInt32 :=
  [0, f.tape.size.toUInt32] ++ List.ofFn f.hits ++ List.replicate 62 0 ++
  (encodeDrawTapeWords f.tape).map UInt32.ofBitVec ++
  List.replicate (f.tapeBytes / 4 - 8 * f.tape.size) 0

def Frame.submit (f : Frame) : List Action :=
  .hostWriteMappedBuffer f.nodes f.upload ::
    f.stream f.bins [.vkCmdPipelineBarrier2 f.publish]

def Frame.ops (f : Frame) : List Op :=
  [.use (dispatchTouches sinter_tile_bin_scan (pair f.nodes f.bins)),
   .barrier f.publish, .use (dispatchTouches f.fine (pair f.input f.output))]

variable {f : Frame}

private theorem capacity (v : Valid f) :
    768 + f.tapeBytes + 512 < 2^64 ∧ f.tape.size * 32 ≤ f.tapeBytes := by
  have := v.commands
  unfold Frame.tapeBytes
  omega

set_option maxHeartbeats 800000 in
theorem scan_valid (v : Valid f) :
    checkDispatchContract sinter_tile_bin_scan (pair f.nodes f.bins) [] ⟨1,1,1⟩ = true := by
  have := (capacity v).1
  simp [checkDispatchContract, sinter_tile_bin_scan, storage, pair, BindingRequirement.check,
    BindingRequirement.key, BindingRequirement.lookup, BindingRequirement.compatible,
    BindingRequirement.usage, BindingRequirement.footprint, View.valid, View.span,
    Frame.nodes, Frame.bins, Frame.scene, Span.overlaps, Span.hi, List.find?]
  <;> omega

set_option maxHeartbeats 1200000 in
theorem fine_valid (v : Valid f) :
    checkDispatchContract f.fine (pair f.input f.output) [f.push] f.grid = true := by
  have width := v.width
  have upper := f.width.toNat_lt
  have cmd := v.commands
  have pos := v.pixels
  have grid := v.grid
  have groups : f.groups = (f.pixels + 63) / 64 := rfl
  have np : f.pixels.toUInt32.toNat = f.pixels := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  have nc : f.tape.size.toUInt32.toNat = f.tape.size := by
    rw [Nat.toUInt32, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  obtain ⟨bytes, tape⟩ := capacity v
  simp [checkDispatchContract, Frame.fine, fineRasterFor, rasterOutput, storage, pair,
    BindingRequirement.check, BindingRequirement.key, BindingRequirement.lookup,
    BindingRequirement.compatible, BindingRequirement.usage, BindingRequirement.footprint,
    View.valid, View.span, Frame.input, Frame.output, Frame.scene, Span.overlaps, Span.hi,
    List.find?, Frame.push, Frame.grid, PushWrite.covers, PushWrite.valid, WordLimit.check,
    PushExtent.fits, readWord, List.findSome?, np, nc]
  <;> omega

theorem barrier_valid (v : Valid f) : f.publish.valid = true := by
  have := (capacity v).1
  simp [Frame.publish, Frame.bins, Frame.scene, View.span, Span.hi, VkBufferMemoryBarrier2.valid,
    stageSupportsAccess, stageCovers]
  <;> omega

set_option maxHeartbeats 1200000 in
theorem synchronized (v : Valid f) : checkSync2 f.ops = true := by
  change (_ && (f.publish.valid && _)) = true
  rw [barrier_valid v]
  simp [checkSync2, checkAfter, release, VkBufferMemoryBarrier2.releases,
    VkBufferMemoryBarrier2.acquires, stageCovers, accessCovers, Touch.conflicts,
    VkAccessFlags2.writes, dispatchTouches, BindingRequirement.lookup, BindingRequirement.accesses,
    sinter_tile_bin_scan, Frame.fine, fineRasterFor, rasterOutput, storage, pair, List.find?,
    Frame.publish, Frame.input, Frame.bins, Frame.nodes, Frame.output, Frame.scene,
    View.span, Span.overlaps, Span.hi]
  <;> omega

theorem upload_size (v : Valid f) : f.nodes.range = f.upload.length * 4 := by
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
  have cap := (capacity v).2
  simp only [Frame.nodes,Frame.upload,List.length_append,List.length_cons,List.length_nil,
    List.length_ofFn,List.length_replicate,List.length_map,len]
  unfold Frame.tapeBytes at *
  omega

set_option maxHeartbeats 1800000 in
private theorem recorded (v : Valid f) (uploads : List (Span × List UInt32)) :
    (run { uploads } (f.stream f.bins [.vkCmdPipelineBarrier2 f.publish])).isSome = true := by
  have a := scan_valid v
  have b := fine_valid v
  have c := barrier_valid v
  have d := synchronized v
  simp [Frame.ops, pair, Frame.push, Frame.fine, fineRasterFor] at a b d
  simp [Frame.stream, commands, Gpu.VulkanHostApi.run, Gpu.VulkanHostApi.step, Host.idle, Host.put,
    record, dispatch, CmdBufState.isPending, guard, a, b, c, d, vkQueueSubmit2,
    Host.canSubmit, Host.free, TimelineSemaphore.wait, pair, PushWrite.valid, Frame.push,
    Frame.fine, fineRasterFor]

private theorem uploaded (v : Valid f) :
    hostWriteMappedBuffer {} f.nodes f.upload = some { uploads := [(f.nodes.span,f.upload)] } := by
  have hv : f.nodes.valid .mappedCoherent = true := by
    have := (capacity v).1
    simp [View.valid,Frame.nodes,Frame.scene]
    <;> omega
  simp [hostWriteMappedBuffer,hv,upload_size v,Host.free]

theorem submit_valid (v : Valid f) :
    (run {} f.submit).isSome = true := by
  rw [Frame.submit,Gpu.VulkanHostApi.run,Gpu.VulkanHostApi.step,uploaded v,Option.bind_some]
  exact recorded v _

theorem compositor_sound (v : Valid f) :
    HazardFree f.ops ∧ ∃ final, run {} f.submit = some final ∧ SafeFrames {} f.submit final := by
  obtain ⟨final, h⟩ := Option.isSome_iff_exists.mp (submit_valid v)
  exact ⟨checkSync2_sound (synchronized v), final, h, timeline_cpu_gpu_frame_aliasing_free h⟩

def sample : Frame :=
  ⟨16,6,2,0xFF112233,0xFF000000,emitSoaDrawTape (layoutDirtyConeSoa sampleUiScene 2)
    (fun _ => 0xFF00AA44),fun _ => 1⟩

theorem sample_submitted : (run {} sample.submit).isSome = true :=
  submit_valid ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel⟩

private theorem missing_barrier (f : Frame) :
    checkSync2 [.use (dispatchTouches sinter_tile_bin_scan (pair f.nodes f.bins)),
      .use (dispatchTouches f.fine (pair f.input f.output))] = false := by
  simp [checkSync2, checkAfter, Touch.conflicts, VkAccessFlags2.writes, dispatchTouches,
    BindingRequirement.lookup, BindingRequirement.accesses, sinter_tile_bin_scan, Frame.fine,
    fineRasterFor, rasterOutput, storage, pair, List.find?, Frame.input, Frame.bins,
    Frame.nodes, Frame.output, Frame.scene, View.span, Span.overlaps, Span.hi]
  <;> omega

private theorem aliased_bins (f : Frame) :
    checkDispatchContract sinter_tile_bin_scan (pair f.nodes f.nodes) [] ⟨1,1,1⟩ = false := by
  simp [checkDispatchContract, sinter_tile_bin_scan, storage, pair, BindingRequirement.key,
    BindingRequirement.compatible, BindingRequirement.lookup, View.span,
    Frame.nodes, Frame.scene, Span.overlaps, Span.hi, List.find?]
  <;> omega

set_option maxHeartbeats 1800000 in
/-- #tooth. Keep the upload and both launches. Removing only the barrier
    fails at vkEndCommandBuffer. Binding the writable bins to the read-only nodes
    instead fails at the scan dispatch, even with the barrier present. -/
theorem tooth_ui_interpass_hazards (v : Valid f) :
    run {} (.hostWriteMappedBuffer f.nodes f.upload :: f.stream f.bins []) = none ∧
    run {} (.hostWriteMappedBuffer f.nodes f.upload ::
      f.stream f.nodes [.vkCmdPipelineBarrier2 f.publish]) = none := by
  have a := scan_valid v
  have b := fine_valid v
  have h := missing_barrier f
  have aliasing := aliased_bins f
  have failed : (failure : Option Unit) = none := rfl
  simp [pair, Frame.push, Frame.fine, fineRasterFor] at a b h aliasing
  simp [Frame.stream, commands, Gpu.VulkanHostApi.run, Gpu.VulkanHostApi.step, uploaded v,
    Host.idle, Host.put, record, dispatch, CmdBufState.isPending, guard, failed, a, b, h, aliasing,
    vkQueueSubmit2, Host.canSubmit, Host.free, TimelineSemaphore.wait, pair, PushWrite.valid,
    Frame.push, Frame.fine, fineRasterFor]

#trjitt_verify_axioms missing_barrier
#trjitt_verify_axioms aliased_bins
#trjitt_verify_axioms uploaded
#trjitt_verify_axioms scan_valid
#trjitt_verify_axioms fine_valid
#trjitt_verify_axioms barrier_valid
#trjitt_verify_axioms synchronized
#trjitt_verify_axioms upload_size
#trjitt_verify_axioms recorded
#trjitt_verify_axioms submit_valid
#trjitt_verify_axioms compositor_sound
#trjitt_verify_axioms sample_submitted
#trjitt_verify_axioms tooth_ui_interpass_hazards

end Compositor
end Sinter.Ui
