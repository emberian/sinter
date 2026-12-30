/- SPDX-License-Identifier: AGPL-3.0-only -/
import LeanSpv.Verify.ViewLiteral
import LeanSpv.Verify.FissionScan
import LeanSpv.Verify.WordMap

/-!
# Sinter `GLCompute` UI Tile-Binning, Fine Rasterizer & Non-Occludable Trusted System Chrome (`SinterUiRasterProof`)

End-to-end machine-checked SPIR-V 1.6 (`vulkan1.3`) proofs in `LeanSpv` (`0 sorry`, `0` custom axioms,
`0 bv_decide`, `0 native_decide`) for the compiled `glslc -O` Vulkan compute shaders of the Sinter UI
compositor:

1. **`SinterTileBinScan` (`shaders/sinter_tile_bin_scan.spv`)**:
   four-subgroup (`local_size_x = 128`) hierarchical tile-binning prefix scan using `subgroupExclusiveAdd`,
   workgroup shared `spine[4]`, `controlBarrier`, `subgroupAdd`, and saturating command-buffer write cap.
   Proved: `CompilesTo` (`validateVulkanComplete = .ok`), UB-free under all `SIMT-Step` policies,
   `VulkanRaceFree ex ∧ ¬ HasDataRace ex` in the Vulkan memory model, `inhabited`, and functionally equal
   to `umin (startOffset + tileHitsBefore tileHits i) maxWriteCap`.

2. **`SinterTileFineRaster` (`shaders/sinter_tile_fine_raster.spv`)**:
   64-lane `GLCompute` 2D UI fine tile rasterizer evaluating flat 32-byte (8 × `u32`) command tapes
   (`solidRect`, `roundedRect` with 4-corner Manhattan bevel, `clipRect`, Porter-Duff `>> 8` `alphaBlend`,
   and 8×4 `glyphRun`) with a reserved top trusted system-chrome / origin / consent band (`py < chromeHeight`).
   Proved:
   - `CompilesTo`, UB-free under all `SIMT-Step` policies and arbitrary subgroup size `n`,
     `VulkanRaceFree ex ∧ ¬ HasDataRace ex`, `inhabited`, and exact pixel equivalence with `evalTileRasterPixel`;
   - **`trusted_chrome_non_occludable`** & **`trusted_chrome_tape_invariant`**: for ANY untrusted vat
     command tape `cmds` (including full-screen `(0, 0, W, H)` rects, clips, blends, or glyphs) and ANY pixel
     `i < numPixels` with `i / fbWidth < chromeHeight`, every consistent Vulkan execution writes
     `word (chromeBannerRgba ||| 0xFF000000#32)` — untrusted vat commands can NEVER occlude or blend over
     trusted system chrome;
   - Concrete inhabited 5-command execution witness (`sampleFineRaster_exec_witness`).

3. **`#tooth` `SinterTileFineRasterTooth` (`shaders/sinter_tile_fine_raster_unclipped_tooth.spv`)**:
   Real compiled SPIR-V 1.6 mutated shader omitting the `py < chromeHeight` guard.
   Proved: `CompilesTo` + **`tooth_unclipped_shader_violates_chrome_integrity`**, demonstrating on an
   inhabited 1-workgroup Vulkan dispatch (`chromeHeight = 2`, `chromeBannerRgba = 0xFF112233`) that an
   untrusted vat `solidRect (0, 0, 8, 8, 0xFF0000FF)` overwrites pixel `0` (`py = 0 < 2`) in the system-chrome
   band (`0xFF0000FF ≠ 0xFF112233`).
-/

namespace Sinter.Ui.SpvProofs

open LeanSpv LeanSpv.Core LeanSpv.Cfg LeanSpv.Simt LeanSpv.Memory LeanSpv.Vulkan LeanSpv.Lift LeanSpv.Verify

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

/-! ## Helper `LaneWp` Lemmas for `glslc -O` `OpSwitch` & Branchless `OpSelect` -/

section WpHelpers
variable {prog : Prog} {M : Mem} {dec : Results} {K : Nat} {P : List LaneEvent → Prop}
  {th : Thread} {b : Block Instr} {k : Nat}

theorem wp_switch0 (hr : th.running = true) (hb : prog.block? th.dyn.label = some b)
    (hpc : th.pc = b.body.length + 1) {s d : Core.Id} {v : BitVec 32}
    (ht : b.term = .switch s d []) (hs : th.getS s = .ok (.u32 v))
    (h : ∀ dyn st, dyn.label = d → Wp prog M dec K P { th with dyn := dyn, stack := st, pc := 0, prev := b.label }) :
    Wp prog M dec (K + 1) P th :=
  .term hr hb hpc (by unfold execTerm; rw [ht]; simp only [hs, Res.ok_bind, Scalar.takes, List.find?_nil]; rfl)
    (h (th.goto b d).dyn (th.goto b d).stack (goto_label th b d))

theorem wp_select_u32 (hr : th.running = true) (hb : prog.block? th.dyn.label = some b)
    (hpc : th.pc = k + 1) {r c a q : Core.Id} (hi : b.body[k]? = some (.select r c a q))
    {cond : Bool} {va vq w : BitVec 32}
    (hc : th.getS c = .ok (.bool cond))
    (ha : th.get a = .ok (.scalar (.u32 va)))
    (hq : th.get q = .ok (.scalar (.u32 vq)))
    (hw : (if cond then va else vq) = w)
    (h : Wp prog M dec K P (th.def_ r (.scalar (.u32 w)))) :
    Wp prog M dec (K + 1) P th := by
  refine wp_pure hr hb hpc hi (by simp [Instr.cls]) (fun _ => ?_) h
  rw [← hw]
  simp only [execInstr, hc, Res.ok_bind, Scalar.asBool]
  cases cond with
  | true  => simp only [ite_true, ha, Res.ok_bind]
  | false => simp only [Bool.false_eq_true, ite_false, hq, Res.ok_bind]

theorem wp_push_does {p x : List (BitVec 32)} {y : List (Option (BitVec 32))}
    {l : MemLoc} {F : Option (BitVec 32)} {G : Prop}
    (hr : th.running = true) (hb : prog.block? th.dyn.label = some b) (hpc : th.pc = k + 1) {r q : Core.Id}
    (hi : b.body[k]? = some (.load r q bare)) (i : Nat)
    (hp : th.getS q = .ok (.ptr ⟨.pushConstant, 0, 4 * i, .u32⟩)) {v : BitVec 32} (hv : p[i]? = some v)
    (h : Wp prog (mapMem p x y) dec K (Does x l F G) { th.def_ r (.scalar (.u32 v)) with po := th.po + 1 }) :
    Wp prog (mapMem p x y) dec (K + 1) (Does x l F G) th :=
  wp_push hr hb hpc hi i hp hv (h.mono fun _ he => .push he)

end WpHelpers

set_option hygiene false in
macro "wp_sel" v:term:max : tactic =>
  `(tactic| refine wp_select_u32 (w := $v) rfl hb rfl rfl rfl rfl rfl rfl ?_)

/-! ============================================================================
    ## Part 1: four-subgroup Prefix-Scan Tile Binning (`shaders/sinter_tile_bin_scan.spv`)
    ============================================================================ -/

namespace SinterTileBinScan

/-- `glslc -O --target-env=vulkan1.3 -fshader-stage=compute sinter_tile_bin_scan.comp`. -/
def words : Array UInt32 := #[
  119734787, 67072, 851979, 87, 0, 131089, 1, 131089, 61, 131089, 63, 393227, 1, 1280527431, 1685353262, 808793134,
  0, 196622, 0, 1, 720911, 5, 4, 1852399981, 0, 10, 13, 16, 22, 42, 68, 393232, 4, 17, 128, 1, 1, 262215, 10, 11,
  29, 196679, 13, 0, 262215, 13, 11, 41, 196679, 14, 0, 262215, 16, 11, 40, 262215, 19, 6, 4, 196679, 20, 2, 262216,
  20, 0, 24, 327752, 20, 0, 35, 0, 262216, 20, 1, 24, 327752, 20, 1, 35, 4, 262216, 20, 2, 24, 327752, 20, 2, 35, 8,
  196679, 22, 24, 262215, 22, 33, 0, 262215, 22, 34, 0, 262215, 65, 6, 4, 196679, 66, 2, 262216, 66, 0, 25, 327752,
  66, 0, 35, 0, 196679, 68, 25, 262215, 68, 33, 1, 262215, 68, 34, 0, 131091, 2, 196641, 3, 2, 262165, 6, 32, 0,
  262176, 9, 1, 6, 262203, 9, 10, 1, 262203, 9, 13, 1, 262203, 9, 16, 1, 196637, 19, 6, 327710, 20, 6, 6, 19,
  262176, 21, 12, 20, 262203, 21, 22, 12, 262165, 23, 32, 1, 262187, 23, 24, 2, 262176, 26, 12, 6, 262187, 6, 31, 3,
  262187, 6, 34, 31, 131092, 35, 262187, 6, 39, 4, 262172, 40, 6, 39, 262176, 41, 4, 40, 262203, 41, 42, 4, 262176,
  47, 4, 6, 262187, 6, 49, 2, 262187, 6, 50, 264, 262187, 6, 62, 0, 196637, 65, 6, 196638, 66, 65, 262176, 67, 12,
  66, 262203, 67, 68, 12, 262187, 23, 69, 0, 262187, 23, 77, 1, 327734, 2, 4, 0, 3, 131320, 5, 262205, 6, 11, 10,
  262205, 6, 14, 13, 262205, 6, 17, 16, 393281, 26, 27, 22, 24, 11, 262205, 6, 28, 27, 393565, 6, 32, 31, 2, 28,
  327850, 35, 36, 14, 34, 196855, 38, 0, 262394, 36, 37, 38, 131320, 37, 327808, 6, 46, 32, 28, 327745, 47, 48, 42,
  17, 196670, 48, 46, 131321, 38, 131320, 38, 262368, 49, 49, 50, 327856, 35, 54, 14, 17, 196855, 57, 0, 262394, 54,
  56, 61, 131320, 56, 327745, 47, 59, 42, 14, 262205, 6, 60, 59, 131321, 57, 131320, 61, 131321, 57, 131320, 57,
  458997, 6, 86, 60, 56, 62, 61, 393565, 6, 64, 31, 0, 86, 327745, 26, 71, 22, 69, 262205, 6, 72, 71, 327808, 6, 74,
  72, 64, 327808, 6, 76, 74, 32, 327745, 26, 78, 22, 77, 262205, 6, 79, 78, 458764, 6, 80, 1, 38, 76, 79, 393281,
  26, 81, 68, 69, 11, 196670, 81, 80, 65789, 65592
]

abbrev entry : Entry := FissionScan.entry
abbrev dispatch := FissionScan.dispatch
abbrev tileHitsBefore := FissionScan.feesBefore
abbrev umin := FissionScan.umin

embed_view view words

theorem checked : Checked view where
  ids := by decide +kernel
  blocks := by decide +kernel
  caps := by decide +kernel
  entries := by decide +kernel
  structured := by decide +kernel
  typed := by decide +kernel
  interface := by decide +kernel

/-- `sinter_tile_bin_scan.spv` decodes, passes `validateVulkanComplete`, and lifts to `entry`. -/
theorem binary : CompilesTo words entry := compilesTo_view view_eq checked (by decide +kernel)

/-- Inhabited execution witness for all inputs and all `SIMT-Step` policies. -/
theorem inhabited (startOffset maxWriteCap : UInt32) (tileHits : Fin 128 → UInt32) (pol : SimtStepPolicy) :
    ∃ R ex, VulkanDispatchExec pol (dispatch startOffset maxWriteCap tileHits) R ex :=
  FissionScan.inhabited startOffset maxWriteCap tileHits pol

/-- UB-free under every `SIMT-Step` policy and data-race-free in the Vulkan memory model. -/
theorem sound (startOffset maxWriteCap : UInt32) (tileHits : Fin 128 → UInt32) :
    (∀ pol (w : Fin 1) (g : Fin 4),
      Safe pol ((dispatch startOffset maxWriteCap tileHits).env w g)
        entry.prog ((dispatch startOffset maxWriteCap tileHits).start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : (dispatch startOffset maxWriteCap tileHits).Runs} {ex : Memory.Exec},
      VulkanDispatchExec pol (dispatch startOffset maxWriteCap tileHits) R ex →
      VulkanRaceFree ex ∧ ¬ HasDataRace ex := by
  have h := kernel_sound binary rfl (FissionScan.certified startOffset maxWriteCap tileHits)
  exact ⟨h.2.1, fun he => ⟨(h.2.2 he).1, (h.2.2 he).2.1⟩⟩

/-- Functional correctness: tile `i` receives `min(startOffset + sum_{k < i} tileHits[k], maxWriteCap)`. -/
theorem correct {startOffset maxWriteCap : UInt32} {tileHits : Fin 128 → UInt32}
    {pol : SimtStepPolicy} {R : (dispatch startOffset maxWriteCap tileHits).Runs} {ex : Memory.Exec}
    (he : VulkanDispatchExec pol (dispatch startOffset maxWriteCap tileHits) R ex) (i : Fin 128) :
    R.out (FissionScan.outAt i) =
      word (umin (startOffset.toBitVec + tileHitsBefore tileHits i) maxWriteCap.toBitVec) :=
  FissionScan.correct he i

#leanspv_verify_axioms binary
#leanspv_verify_axioms inhabited
#leanspv_verify_axioms sound
#leanspv_verify_axioms correct

end SinterTileBinScan

/-! ============================================================================
    ## Part 2: `GLCompute` 2D UI Fine Tile Rasterizer & Trusted Chrome Theorem
       (`shaders/sinter_tile_fine_raster.spv`)
    ============================================================================ -/

namespace SinterTileFineRaster

/-- `glslc -O --target-env=vulkan1.3 -fshader-stage=compute sinter_tile_fine_raster.comp`. -/
def words : Array UInt32 := ofLines 1007 [
  0x0723020300010600000d000b0000015b0000000000020011000000010006000b000000014c534c476474732e3035342e000000000003000e,
  0x00000000000000010009000f00000005000000046e69616d000000000000000b000000130000002e00000058000600100000000400000011,
  0x000000400000000100000001000400470000000b0000000b0000001c00030047000000110000000200050048000000110000000000000023,
  0x0000000000050048000000110000000100000023000000040005004800000011000000020000002300000008000500480000001100000003,
  0x000000230000000c00050048000000110000000400000023000000100005004800000011000000050000002300000014000400470000002b,
  0x0000000600000004000300470000002c00000002000400480000002c0000000000000019000500480000002c000000000000002300000000,
  0x000300470000002e00000019000400470000002e0000002100000001000400470000002e0000002200000000000400470000005500000006,
  0x0000000400030047000000560000000200040048000000560000000000000018000500480000005600000000000000230000000000030047,
  0x0000005800000018000400470000005800000021000000000004004700000058000000220000000000020013000000020003002100000003,
  0x000000020004001500000006000000200000000000040017000000090000000600000003000400200000000a00000001000000090004003b,
  0x0000000a0000000b000000010004002b000000060000000c00000000000400200000000d00000001000000060008001e0000001100000006,
  0x0000000600000006000000060000000600000006000400200000001200000009000000110004003b00000012000000130000000900040015,
  0x0000001400000020000000010004002b0000001400000015000000000004002000000016000000090000000600020014000000190004002b,
  0x0000001400000020000000010004002b0000001400000025000000020003001d0000002b000000060003001e0000002c0000002b00040020,
  0x0000002d0000000c0000002c0004003b0000002d0000002e0000000c0004002b0000001400000030000000030004002b0000000600000033,
  0xff00000000040020000000350000000c000000060004002b0000001400000040000000040004002b0000000600000044000000010004002b,
  0x000000140000004c000000050004002b0000000600000052000000080003001d00000055000000060003001e000000560000005500040020,
  0x000000570000000c000000560004003b00000057000000580000000c0004002b0000000600000063000000020004002b0000000600000069,
  0x000000030004002b000000060000006f000000040004002b0000000600000075000000050004002b000000060000007b000000060004002b,
  0x0000000600000081000000070004002b00000006000000e6000000180004002b00000006000000e8000000ff0004002b00000006000000eb,
  0x000001000004002b00000006000000f000ff00ff0004002b00000006000000fd0000ff000004002b00000006000001140000001f00050036,
  0x00000002000000040000000000000003000200f800000005000300f70000015200000000000300fb0000000c00000153000200f800000153,
  0x000500410000000d0000000e0000000b0000000c0004003d000000060000000f0000000e0005004100000016000000170000001300000015,
  0x0004003d000000060000001800000017000500ae000000190000001a0000000f00000018000300f70000001c00000000000400fa0000001a,
  0x0000001b0000001c000200f80000001b000200f900000152000200f80000001c00050041000000160000002100000013000000200004003d,
  0x0000000600000022000000210005008600000006000000230000000f0000002200050041000000160000002600000013000000250004003d,
  0x000000060000002700000026000500b000000019000000280000002300000027000300f70000002a00000000000400fa0000002800000029,
  0x0000002a000200f80000002900050041000000160000003100000013000000300004003d000000060000003200000031000500c500000006,
  0x0000003400000032000000330006004100000035000000360000002e000000150000000f0003003e0000003600000034000200f900000152,
  0x000200f80000002a00050084000000060000003d000000230000002200050082000000060000003e0000000f0000003d0005004100000016,
  0x0000004100000013000000400004003d000000060000004200000041000200f900000046000200f800000046000700f5000000060000015a,
  0x000000440000002a0000014a00000047000700f50000000600000159000000420000002a0000014500000047000700f50000000600000158,
  0x0000000c0000002a0000014c0000004700050041000000160000004d000000130000004c0004003d000000060000004e0000004d000500b0,
  0x000000190000004f000001580000004e000400f6000000480000004700000000000400fa0000004f0000004700000048000200f800000047,
  0x000500840000000600000053000001580000005200060041000000350000005a0000005800000015000000530004003d000000060000005b,
  0x0000005a00050080000000060000005e000000530000004400060041000000350000005f00000058000000150000005e0004003d00000006,
  0x000000600000005f00050080000000060000006400000053000000630006004100000035000000650000005800000015000000640004003d,
  0x00000006000000660000006500050080000000060000006a000000530000006900060041000000350000006b00000058000000150000006a,
  0x0004003d000000060000006c0000006b000500800000000600000070000000530000006f0006004100000035000000710000005800000015,
  0x000000700004003d000000060000007200000071000500800000000600000076000000530000007500060041000000350000007700000058,
  0x00000015000000760004003d00000006000000780000007700050080000000060000007c000000530000007b00060041000000350000007d,
  0x00000058000000150000007c0004003d000000060000007e0000007d00050080000000060000008200000053000000810006004100000035,
  0x000000830000005800000015000000820004003d000000060000008400000083000500ae00000019000000880000003e00000060000600a9,
  0x000000060000008900000088000000440000000c000500b0000000190000008c0000003e0000006c000600a9000000060000008d0000008c,
  0x000000440000000c000500c7000000060000008e000000890000008d000500ae00000019000000920000002300000066000600a900000006,
  0x0000009300000092000000440000000c000500b000000019000000960000002300000072000600a900000006000000970000009600000044,
  0x0000000c000500c700000006000000980000009300000097000500c7000000060000009c0000008e000000980005008200000006000000a2,
  0x0000003e000000600005008200000006000000a50000006c000000440005008200000006000000a7000000a50000003e0005008200000006,
  0x000000ab0000007e000000a70005008200000006000000af0000007e000000a2000500b000000019000000b3000000a70000007e000600a9,
  0x00000006000000b5000000b3000000ab0000000c000500b000000019000000b9000000a20000007e000600a900000006000000bc000000b9,
  0x000000af000000b50005008200000006000000c000000023000000660005008200000006000000c300000072000000440005008200000006,
  0x000000c5000000c3000000230005008200000006000000c90000007e000000c50005008200000006000000cd0000007e000000c0000500b0,
  0x00000019000000d1000000c50000007e000600a900000006000000d3000000d1000000c90000000c000500b000000019000000d7000000c0,
  0x0000007e000600a900000006000000da000000d7000000cd000000d30005008000000006000000de000000bc000000da000500b200000019,
  0x000000e0000000de0000007e000600a900000006000000e3000000e00000007800000159000500c200000006000000e700000078000000e6,
  0x000500c700000006000000e9000000e7000000e80005008200000006000000ed000000eb000000e9000500c700000006000000f100000078,
  0x000000f00005008400000006000000f3000000f1000000e9000500c700000006000000f500000159000000f00005008400000006000000f7,
  0x000000f5000000ed0005008000000006000000f8000000f3000000f7000500c200000006000000f9000000f800000052000500c700000006,
  0x000000fa000000f9000000f0000500c700000006000000fe00000078000000fd000500840000000600000100000000fe000000e9000500c7,
  0x000000060000010200000159000000fd00050084000000060000010400000102000000ed0005008000000006000001050000010000000104,
  0x000500c200000006000001060000010500000052000500c7000000060000010700000106000000fd000500c5000000060000010b000000fa,
  0x00000107000500c5000000060000010c0000010b00000033000500c7000000060000010f000000c000000081000500840000000600000110,
  0x0000010f0000006f000500c70000000600000112000000a2000000690005008000000006000001130000011000000112000500c700000006,
  0x000001150000011300000114000500c200000006000001190000008400000115000500c7000000060000011a0000011900000044000500ab,
  0x000000190000011b0000011a0000000c000600a9000000060000011e0000011b0000007800000159000500aa00000019000001210000005b,
  0x00000075000600a90000000600000124000001210000011e00000159000500aa00000019000001270000005b0000006f000600a900000006,
  0x0000012a000001270000010c00000124000500aa000000190000012d0000005b00000063000600a900000006000001300000012d000000e3,
  0x0000012a000500aa00000019000001330000005b00000044000600a90000000600000136000001330000007800000130000500c700000006,
  0x0000013a0000015a0000009c000500ab000000190000013d0000013a0000000c000600a900000006000001400000013d0000013600000159,
  0x000500aa00000019000001420000005b00000069000600a90000000600000145000001420000015900000140000600a9000000060000014a,
  0x000001420000009c0000015a00050080000000060000014c0000015800000044000200f900000046000200f8000000480006004100000035,
  0x0000014f0000002e000000150000000f0003003e0000014f00000159000200f900000152000200f800000152000100fd0001003800000000]

def plain : Access := {}

def prog : Prog := ⟨[
  { label := 347, body := [.variable 11 .private_ .u32 3, .store 11 348 plain, .ptrChain 350 11 4 [], .store 350 349
    plain, .ptrChain 352 11 8 [], .store 352 351 plain], term := .branch 353 },
  { label := 353, merge := .selectionMerge 487, term := .switch 12 354 [] },
  { label := 354, merge := .selectionMerge 361, body := [.ptrChain 355 11 0 [], .load 356 355 plain, .ptrChain 357
    19 0 [], .load 358 357 plain, .bin 359 .uGreaterThanEqual 356 358], term := .branchCond 359 360 361 },
  { label := 360, term := .branch 487 },
  { label := 361, merge := .selectionMerge 373, body := [.ptrChain 362 19 4 [], .load 363 362 plain, .bin 364 .uDiv
    356 363, .ptrChain 365 19 8 [], .load 366 365 plain, .bin 367 .uLessThan 364 366],
    term := .branchCond 367 368 373 },
  { label := 368, body := [.ptrChain 369 19 12 [], .load 370 369 plain, .bin 371 .bitwiseOr 370 51, .ptrChain 372 46
    0 [⟨356, 4, none, false⟩], .store 372 371 plain], term := .branch 487 },
  { label := 373, body := [.bin 374 .iMul 364 363, .bin 375 .iSub 356 374, .ptrChain 376 19 16 [], .load 377 376
    plain], term := .branch 378 },
  { label := 378, merge := .loopMerge 485 385, phis := [⟨379, [(68, 373), (483, 385)]⟩, ⟨380, [(377, 373), (482,
    385)]⟩, ⟨381, [(12, 373), (484, 385)]⟩], body := [.ptrChain 382 19 20 [], .load 383 382 plain, .bin 384
    .uLessThan 381 383], term := .branchCond 384 385 485 },
  { label := 385, body := [.bin 386 .iMul 381 82, .ptrChain 387 88 0 [⟨386, 4, none, false⟩], .load 388 387 plain,
    .bin 389 .iAdd 386 68, .ptrChain 390 88 0 [⟨389, 4, none, false⟩], .load 391 390 plain, .bin 392 .iAdd 386 99,
    .ptrChain 393 88 0 [⟨392, 4, none, false⟩], .load 394 393 plain, .bin 395 .iAdd 386 105, .ptrChain 396 88 0
    [⟨395, 4, none, false⟩], .load 397 396 plain, .bin 398 .iAdd 386 111, .ptrChain 399 88 0 [⟨398, 4, none,
    false⟩], .load 400 399 plain, .bin 401 .iAdd 386 117, .ptrChain 402 88 0 [⟨401, 4, none, false⟩], .load 403 402
    plain, .bin 404 .iAdd 386 123, .ptrChain 405 88 0 [⟨404, 4, none, false⟩], .load 406 405 plain, .bin 407 .iAdd
    386 129, .ptrChain 408 88 0 [⟨407, 4, none, false⟩], .load 409 408 plain, .bin 410 .uGreaterThanEqual 375 391,
    .select 411 410 68 12, .bin 412 .uLessThan 375 397, .select 413 412 68 12, .bin 414 .bitwiseAnd 411 413, .bin
    415 .uGreaterThanEqual 364 394, .select 416 415 68 12, .bin 417 .uLessThan 364 400, .select 418 417 68 12, .bin
    419 .bitwiseAnd 416 418, .bin 420 .bitwiseAnd 414 419, .bin 421 .iSub 375 391, .bin 422 .iSub 397 68, .bin 423
    .iSub 422 375, .bin 424 .iSub 406 423, .bin 425 .iSub 406 421, .bin 426 .uLessThan 423 406, .select 427 426 424
    12, .bin 428 .uLessThan 421 406, .select 429 428 425 427, .bin 430 .iSub 364 394, .bin 431 .iSub 400 68, .bin
    432 .iSub 431 364, .bin 433 .iSub 406 432, .bin 434 .iSub 406 430, .bin 435 .uLessThan 432 406, .select 436 435
    433 12, .bin 437 .uLessThan 430 406, .select 438 437 434 436, .bin 439 .iAdd 429 438, .bin 440 .uLessThanEqual
    439 406, .select 441 440 403 380, .bin 442 .shiftRightLogical 403 230, .bin 443 .bitwiseAnd 442 232, .bin 444
    .iSub 235 443, .bin 445 .bitwiseAnd 403 240, .bin 446 .iMul 445 443, .bin 447 .bitwiseAnd 380 240, .bin 448
    .iMul 447 444, .bin 449 .iAdd 446 448, .bin 450 .shiftRightLogical 449 82, .bin 451 .bitwiseAnd 450 240, .bin
    452 .bitwiseAnd 403 253, .bin 453 .iMul 452 443, .bin 454 .bitwiseAnd 380 253, .bin 455 .iMul 454 444, .bin 456
    .iAdd 453 455, .bin 457 .shiftRightLogical 456 82, .bin 458 .bitwiseAnd 457 253, .bin 459 .bitwiseOr 451 458,
    .bin 460 .bitwiseOr 459 51, .bin 461 .bitwiseAnd 430 129, .bin 462 .iMul 461 111, .bin 463 .bitwiseAnd 421 105,
    .bin 464 .iAdd 462 463, .bin 465 .bitwiseAnd 464 276, .bin 466 .shiftRightLogical 409 465, .bin 467 .bitwiseAnd
    466 68, .bin 468 .iNotEqual 467 12, .select 469 468 403 380, .bin 470 .iEqual 388 117, .select 471 470 469 380,
    .bin 472 .iEqual 388 111, .select 473 472 460 471, .bin 474 .iEqual 388 99, .select 475 474 441 473, .bin 476
    .iEqual 388 68, .select 477 476 403 475, .bin 478 .bitwiseAnd 379 420, .bin 479 .iNotEqual 478 12, .select 480
    479 477 380, .bin 481 .iEqual 388 105, .select 482 481 380 480, .select 483 481 420 379, .bin 484 .iAdd 381 68],
    term := .branch 378 },
  { label := 485, body := [.ptrChain 486 46 0 [⟨356, 4, none, false⟩], .store 486 380 plain], term := .branch 487 },
  { label := 487, term := .return_ }]⟩

def entry : Entry where
  prog := prog
  consts :=
    [(12, .scalar (.u32 0)), (21, .scalar (.u32 0)), (32, .scalar (.u32 1)), (37, .scalar (.u32 2)), (48, .scalar
      (.u32 3)), (51, .scalar (.u32 4278190080)), (64, .scalar (.u32 4)), (68, .scalar (.u32 1)), (76, .scalar (.u32
      5)), (82, .scalar (.u32 8)), (99, .scalar (.u32 2)), (105, .scalar (.u32 3)), (111, .scalar (.u32 4)), (117,
      .scalar (.u32 5)), (123, .scalar (.u32 6)), (129, .scalar (.u32 7)), (230, .scalar (.u32 24)), (232, .scalar
      (.u32 255)), (235, .scalar (.u32 256)), (240, .scalar (.u32 16711935)), (253, .scalar (.u32 65280)), (276,
      .scalar (.u32 31)), (19, .scalar (.ptr ⟨.pushConstant, 0, 0, .u32⟩)), (46, .scalar (.ptr ⟨.storageBuffer, 1,
      0, .u32⟩)), (88, .scalar (.ptr ⟨.storageBuffer, 0, 0, .u32⟩))]
  builtIns := [(348, .globalInvocationId, 0), (349, .globalInvocationId, 1), (351, .globalInvocationId, 2)]
  localSize := (64, 1, 1)
  buffers := [(.pushConstant, 0, 0, 0), (.storageBuffer, 1, 0, 1), (.storageBuffer, 0, 0, 0)]

embed_view view words

theorem checked : Checked view where
  ids := by decide +kernel
  blocks := by decide +kernel
  caps := by decide +kernel
  entries := by decide +kernel
  structured := by decide +kernel
  typed := by decide +kernel
  interface := by decide +kernel

/-- `sinter_tile_fine_raster.spv` decodes, passes `validateVulkanComplete`, and lifts to `entry`. -/
theorem binary : CompilesTo words entry := compilesTo_view view_eq checked (by decide +kernel)

/-! ### Functional Specification of the 2D Command Tape & Trusted System Chrome -/

def boxInside (px py x0 y0 x1 y1 : BitVec 32) : BitVec 32 :=
  let inX := (if x0.ule px then 1#32 else 0#32) &&& (if px.ult x1 then 1#32 else 0#32)
  let inY := (if y0.ule py then 1#32 else 0#32) &&& (if py.ult y1 then 1#32 else 0#32)
  inX &&& inY

def cornerAxisDist (p p0 p1 rad : BitVec 32) : BitVec 32 :=
  let rp0 := p - p0
  let rp1 := (p1 - 1#32) - p
  let d1  := if rp1.ult rad then rad - rp1 else 0#32
  if rp0.ult rad then rad - rp0 else d1

def evalRoundRect (px py x0 y0 x1 y1 rgba rad acc : BitVec 32) : BitVec 32 :=
  let dx := cornerAxisDist px x0 x1 rad
  let dy := cornerAxisDist py y0 y1 rad
  if (dx + dy).ule rad then rgba else acc

def evalAlphaBlend (rgba acc : BitVec 32) : BitVec 32 :=
  let a  := (rgba >>> 24) &&& 255#32
  let ia := 256#32 - a
  let rb := ((((rgba &&& 16711935#32) * a) + ((acc &&& 16711935#32) * ia)) >>> 8) &&& 16711935#32
  let g  := ((((rgba &&& 65280#32) * a) + ((acc &&& 65280#32) * ia)) >>> 8) &&& 65280#32
  (rb ||| g) ||| 4278190080#32

def evalGlyphRun (px py x0 y0 rgba glyph acc : BitVec 32) : BitVec 32 :=
  let rx0 := px - x0
  let ry0 := py - y0
  let bitIdx := ((((ry0 &&& 7#32) * 4#32) + (rx0 &&& 3#32)) &&& 31#32)
  if ((glyph >>> bitIdx.toNat) &&& 1#32) != 0#32 then rgba else acc

/-- One 8-word (32-byte) 2D UI command step returning `(nextAcc, nextClipOk)`. -/
def evalDrawCmdStep (px py acc clipOk : BitVec 32)
    (kind x0 y0 x1 y1 rgba rad glyph : BitVec 32) : BitVec 32 × BitVec 32 :=
  let inside := boxInside px py x0 y0 x1 y1
  let cRound := evalRoundRect px py x0 y0 x1 y1 rgba rad acc
  let cBlend := evalAlphaBlend rgba acc
  let cGlyph := evalGlyphRun px py x0 y0 rgba glyph acc
  let d5     := if kind == 5#32 then cGlyph else acc
  let d4     := if kind == 4#32 then cBlend else d5
  let d2     := if kind == 2#32 then cRound else d4
  let drawn  := if kind == 1#32 then rgba   else d2
  let hitAcc := if (clipOk &&& inside) != 0#32 then drawn else acc
  let nextAcc  := if kind == 3#32 then acc else hitAcc
  let nextClip := if kind == 3#32 then inside else clipOk
  (nextAcc, nextClip)

/-- Fold the first `n` 8-word commands of `cmds` over `(bgRgba, 1#32)` at pixel `(px, py)`. -/
def evalCmdTapeLoop (cmds : List (BitVec 32)) (px py bgRgba : BitVec 32) : Nat → BitVec 32 × BitVec 32
  | 0 => (bgRgba, 1#32)
  | c + 1 =>
    let (acc, clipOk) := evalCmdTapeLoop cmds px py bgRgba c
    let base := 8 * c
    evalDrawCmdStep px py acc clipOk
      (cmds[base]?.getD 0) (cmds[base + 1]?.getD 0) (cmds[base + 2]?.getD 0) (cmds[base + 3]?.getD 0)
      (cmds[base + 4]?.getD 0) (cmds[base + 5]?.getD 0) (cmds[base + 6]?.getD 0) (cmds[base + 7]?.getD 0)

def evalCmdTape (cmds : List (BitVec 32)) (px py bgRgba : BitVec 32) (numCmds : Nat) : BitVec 32 :=
  (evalCmdTapeLoop cmds px py bgRgba numCmds).1

/-- Exact per-pixel specification of `sinter_tile_fine_raster.spv`. -/
def evalTileRasterPixel (cmds : List (BitVec 32))
    (numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds : BitVec 32)
    (i : Nat) : Option (BitVec 32) :=
  if i < numPixels.toNat then
    let I := BitVec.ofNat 32 i
    let py := I / fbWidth
    if py.ult chromeHeight then
      some (chromeBannerRgba ||| 0xFF000000#32)
    else
      let px := I - py * fbWidth
      some (evalCmdTape cmds px py bgRgba numCmds.toNat)
  else none

/-! ### Preconditions & `WordMap` Lane Proof -/

structure Ready (numWg : Nat)
    (numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds : BitVec 32)
    (p cmds : List (BitVec 32)) (y : List (Option (BitVec 32))) : Prop where
  push      : ∃ q, p = numPixels :: fbWidth :: chromeHeight :: chromeBannerRgba :: bgRgba :: numCmds :: q
  fbPos     : fbWidth ≠ 0
  cmdWords  : 8 * numCmds.toNat ≤ cmds.length
  cmdIndex  : 8 * numCmds.toNat < 2 ^ 32
  output    : numPixels.toNat ≤ y.length
  numbers   : numWg * 64 ≤ 2 ^ 32

def loopRegs (clipOk acc c px py I : BitVec 32) : List (Core.Id × Value) :=
  (379, .scalar (.u32 clipOk)) :: (380, .scalar (.u32 acc)) :: (381, .scalar (.u32 c)) ::
  (375, .scalar (.u32 px)) :: (364, .scalar (.u32 py)) :: (356, .scalar (.u32 I)) :: entry.consts

def atLoop (d : Dyn) (prev : Core.Id) (st : List Simt.Frame) (g : List (Option (BitVec 32)))
    (clipOk acc c px py I : BitVec 32) (po : Nat) : Thread :=
  { dyn := d, pc := 1, prev, stack := st, regs := loopRegs clipOk acc c px py I,
    priv := varMem 0 [(.private_, g)], po }

theorem and31_lt (x : BitVec 32) : (x &&& 31#32).toNat < 32 := by
  rw [BitVec.toNat_and, show (31#32).toNat = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_lt _ (by decide)

section LaneProof
variable {numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds : BitVec 32}
  {q cmds : List (BitVec 32)} {y : List (Option (BitVec 32))}

abbrev pushList (numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds : BitVec 32) (q : List (BitVec 32)) :=
  numPixels :: fbWidth :: chromeHeight :: chromeBannerRgba :: bgRgba :: numCmds :: q

theorem wp_cmd_loop {I px py : BitVec 32}
    (hOut : I.toNat < y.length)
    (hWords : 8 * numCmds.toNat ≤ cmds.length)
    (hIdx : 8 * numCmds.toNat < 2 ^ 32) :
    ∀ (m : Nat) (c : BitVec 32), c.toNat + m = numCmds.toNat →
      ∀ (G : Prop) g clipOk acc d prev st po,
      d.label = 378 →
      (G → (acc, clipOk) = evalCmdTapeLoop cmds px py bgRgba c.toNat) →
      Wp prog (mapMem (pushList numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds q) cmds y)
        noResults (106 * m + 10)
        (Does cmds (outAt I.toNat) (some (evalCmdTape cmds px py bgRgba numCmds.toNat)) G)
        (atLoop d prev st g clipOk acc c px py I po)
  | 0, c, hc, G, g, clipOk, acc, d, prev, st, po, hd, hInv => by
    show Wp _ _ _ 10 _ _
    have hb : prog.block? d.label = some prog.blocks[7] := by rw [hd]; rfl
    refine wp_offset rfl hb rfl rfl rfl ?_
    refine wp_push_does rfl hb rfl rfl 5 rfl rfl ?_
    wp_bin (.bool (c.ult numCmds))
    refine wp_cond rfl hb rfl rfl rfl fun d st hd => ?_
    have hFalse : c.ult numCmds = false := by
      rw [BitVec.ult, decide_eq_false_iff_not]; omega
    rw [hFalse] at hd
    have hb : prog.block? d.label = some prog.blocks[9] := by rw [hd]; rfl
    wp_label
    refine wp_index rfl hb rfl rfl rfl rfl ?_
    refine wp_out rfl hb rfl rfl I.toNat rfl rfl hOut ?_
    refine wp_goto rfl hb rfl rfl fun d st hd => ?_
    have hb : prog.block? d.label = some prog.blocks[10] := by rw [hd]; rfl
    wp_label
    refine .term rfl hb rfl rfl (.halt rfl (.store fun hG => ?_))
    have hcEq : c.toNat = numCmds.toNat := by omega
    unfold evalCmdTape
    rw [← hcEq, ← hInv hG]
  | m + 1, c, hc, G, g, clipOk, acc, d, prev, st, po, hd, hInv => by
    have hc1 : (c + 1#32).toNat = c.toNat + 1 := by
      have := numCmds.isLt
      rw [BitVec.toNat_add]; exact Nat.mod_eq_of_lt (by simp; omega)
    have hBase8 : (c * 8#32).toNat = 8 * c.toNat := by
      rw [BitVec.toNat_mul, show (8#32).toNat = 8 from rfl, Nat.mul_comm]
      exact Nat.mod_eq_of_lt (by omega)
    have hOff : ∀ (k : BitVec 32), k.toNat < 8 → (c * 8#32 + k).toNat = 8 * c.toNat + k.toNat := by
      intro k hk
      rw [BitVec.toNat_add, hBase8]
      exact Nat.mod_eq_of_lt (by omega)
    have hOff1 : (c * 8#32 + 1#32).toNat = 8 * c.toNat + 1 := hOff 1#32 (by decide)
    have hOff2 : (c * 8#32 + 2#32).toNat = 8 * c.toNat + 2 := hOff 2#32 (by decide)
    have hOff3 : (c * 8#32 + 3#32).toNat = 8 * c.toNat + 3 := hOff 3#32 (by decide)
    have hOff4 : (c * 8#32 + 4#32).toNat = 8 * c.toNat + 4 := hOff 4#32 (by decide)
    have hOff5 : (c * 8#32 + 5#32).toNat = 8 * c.toNat + 5 := hOff 5#32 (by decide)
    have hOff6 : (c * 8#32 + 6#32).toNat = 8 * c.toNat + 6 := hOff 6#32 (by decide)
    have hOff7 : (c * 8#32 + 7#32).toNat = 8 * c.toNat + 7 := hOff 7#32 (by decide)
    have ih := wp_cmd_loop (px := px) (py := py) hOut hWords hIdx m (c + 1#32) (by omega)
    rw [show 106 * (m + 1) + 10 = (106 * m + 10) + 106 by omega]
    have hb : prog.block? d.label = some prog.blocks[7] := by rw [hd]; rfl
    refine wp_offset rfl hb rfl rfl rfl ?_
    refine wp_push_does rfl hb rfl rfl 5 rfl rfl ?_
    wp_bin (.bool (c.ult numCmds))
    refine wp_cond rfl hb rfl rfl rfl fun d st hd => ?_
    have hTrue : c.ult numCmds = true := by
      rw [BitVec.ult, decide_eq_true_eq]; omega
    rw [hTrue] at hd
    have hb : prog.block? d.label = some prog.blocks[8] := by rw [hd]; rfl
    wp_label
    -- 8 command-word loads: kind, x0, y0, x1, y1, rgba, rad, glyph
    wp_bin (.u32 (c * 8#32))
    refine wp_index rfl hb rfl rfl rfl rfl ?_
    refine wp_in rfl hb rfl rfl (c * 8#32).toNat rfl (by omega) fun kind => ?_
    wp_bin (.u32 (c * 8#32 + 1#32))
    refine wp_index rfl hb rfl rfl rfl rfl ?_
    refine wp_in rfl hb rfl rfl (c * 8#32 + 1#32).toNat rfl (by omega) fun x0 => ?_
    wp_bin (.u32 (c * 8#32 + 2#32))
    refine wp_index rfl hb rfl rfl rfl rfl ?_
    refine wp_in rfl hb rfl rfl (c * 8#32 + 2#32).toNat rfl (by omega) fun y0 => ?_
    wp_bin (.u32 (c * 8#32 + 3#32))
    refine wp_index rfl hb rfl rfl rfl rfl ?_
    refine wp_in rfl hb rfl rfl (c * 8#32 + 3#32).toNat rfl (by omega) fun x1 => ?_
    wp_bin (.u32 (c * 8#32 + 4#32))
    refine wp_index rfl hb rfl rfl rfl rfl ?_
    refine wp_in rfl hb rfl rfl (c * 8#32 + 4#32).toNat rfl (by omega) fun y1 => ?_
    wp_bin (.u32 (c * 8#32 + 5#32))
    refine wp_index rfl hb rfl rfl rfl rfl ?_
    refine wp_in rfl hb rfl rfl (c * 8#32 + 5#32).toNat rfl (by omega) fun rgba => ?_
    wp_bin (.u32 (c * 8#32 + 6#32))
    refine wp_index rfl hb rfl rfl rfl rfl ?_
    refine wp_in rfl hb rfl rfl (c * 8#32 + 6#32).toNat rfl (by omega) fun rad => ?_
    wp_bin (.u32 (c * 8#32 + 7#32))
    refine wp_index rfl hb rfl rfl rfl rfl ?_
    refine wp_in rfl hb rfl rfl (c * 8#32 + 7#32).toNat rfl (by omega) fun glyph => ?_
    -- Named DAG-shared intermediates (preventing term-tree blowup!)
    let inside := boxInside px py x0 y0 x1 y1
    let dx := cornerAxisDist px x0 x1 rad
    let dy := cornerAxisDist py y0 y1 rad
    let cRound := evalRoundRect px py x0 y0 x1 y1 rgba rad acc
    let cBlend := evalAlphaBlend rgba acc
    let cGlyph := evalGlyphRun px py x0 y0 rgba glyph acc
    let stepOut := evalDrawCmdStep px py acc clipOk kind x0 y0 x1 y1 rgba rad glyph
    -- Box hit test (410..420)
    wp_bin (.bool (x0.ule px))
    wp_sel (if x0.ule px then 1#32 else 0#32)
    wp_bin (.bool (px.ult x1))
    wp_sel (if px.ult x1 then 1#32 else 0#32)
    wp_bin (.u32 ((if x0.ule px then 1#32 else 0#32) &&& (if px.ult x1 then 1#32 else 0#32)))
    wp_bin (.bool (y0.ule py))
    wp_sel (if y0.ule py then 1#32 else 0#32)
    wp_bin (.bool (py.ult y1))
    wp_sel (if py.ult y1 then 1#32 else 0#32)
    wp_bin (.u32 ((if y0.ule py then 1#32 else 0#32) &&& (if py.ult y1 then 1#32 else 0#32)))
    wp_bin (.u32 inside)
    -- Rounded-rect X & Y bevels (421..441)
    wp_bin (.u32 (px - x0))
    wp_bin (.u32 (x1 - 1#32))
    wp_bin (.u32 ((x1 - 1#32) - px))
    wp_bin (.u32 (rad - ((x1 - 1#32) - px)))
    wp_bin (.u32 (rad - (px - x0)))
    wp_bin (.bool (((x1 - 1#32) - px).ult rad))
    wp_sel (if ((x1 - 1#32) - px).ult rad then rad - ((x1 - 1#32) - px) else 0#32)
    wp_bin (.bool ((px - x0).ult rad))
    wp_sel dx
    wp_bin (.u32 (py - y0))
    wp_bin (.u32 (y1 - 1#32))
    wp_bin (.u32 ((y1 - 1#32) - py))
    wp_bin (.u32 (rad - ((y1 - 1#32) - py)))
    wp_bin (.u32 (rad - (py - y0)))
    wp_bin (.bool (((y1 - 1#32) - py).ult rad))
    wp_sel (if ((y1 - 1#32) - py).ult rad then rad - ((y1 - 1#32) - py) else 0#32)
    wp_bin (.bool ((py - y0).ult rad))
    wp_sel dy
    wp_bin (.u32 (dx + dy))
    wp_bin (.bool ((dx + dy).ule rad))
    wp_sel cRound
    -- Porter-Duff >>8 alpha blend (442..460)
    wp_bin (.u32 (rgba >>> 24))
    wp_bin (.u32 ((rgba >>> 24) &&& 255#32))
    wp_bin (.u32 (256#32 - ((rgba >>> 24) &&& 255#32)))
    wp_bin (.u32 (rgba &&& 16711935#32))
    wp_bin (.u32 ((rgba &&& 16711935#32) * ((rgba >>> 24) &&& 255#32)))
    wp_bin (.u32 (acc &&& 16711935#32))
    wp_bin (.u32 ((acc &&& 16711935#32) * (256#32 - ((rgba >>> 24) &&& 255#32))))
    wp_bin (.u32 (((rgba &&& 16711935#32) * ((rgba >>> 24) &&& 255#32)) + ((acc &&& 16711935#32) * (256#32 - ((rgba >>> 24) &&& 255#32)))))
    wp_bin (.u32 ((((rgba &&& 16711935#32) * ((rgba >>> 24) &&& 255#32)) + ((acc &&& 16711935#32) * (256#32 - ((rgba >>> 24) &&& 255#32)))) >>> 8))
    wp_bin (.u32 (((((rgba &&& 16711935#32) * ((rgba >>> 24) &&& 255#32)) + ((acc &&& 16711935#32) * (256#32 - ((rgba >>> 24) &&& 255#32)))) >>> 8) &&& 16711935#32))
    wp_bin (.u32 (rgba &&& 65280#32))
    wp_bin (.u32 ((rgba &&& 65280#32) * ((rgba >>> 24) &&& 255#32)))
    wp_bin (.u32 (acc &&& 65280#32))
    wp_bin (.u32 ((acc &&& 65280#32) * (256#32 - ((rgba >>> 24) &&& 255#32))))
    wp_bin (.u32 (((rgba &&& 65280#32) * ((rgba >>> 24) &&& 255#32)) + ((acc &&& 65280#32) * (256#32 - ((rgba >>> 24) &&& 255#32)))))
    wp_bin (.u32 ((((rgba &&& 65280#32) * ((rgba >>> 24) &&& 255#32)) + ((acc &&& 65280#32) * (256#32 - ((rgba >>> 24) &&& 255#32)))) >>> 8))
    wp_bin (.u32 (((((rgba &&& 65280#32) * ((rgba >>> 24) &&& 255#32)) + ((acc &&& 65280#32) * (256#32 - ((rgba >>> 24) &&& 255#32)))) >>> 8) &&& 65280#32))
    wp_bin (.u32 ((((((rgba &&& 16711935#32) * ((rgba >>> 24) &&& 255#32)) + ((acc &&& 16711935#32) * (256#32 - ((rgba >>> 24) &&& 255#32)))) >>> 8) &&& 16711935#32) ||| (((((rgba &&& 65280#32) * ((rgba >>> 24) &&& 255#32)) + ((acc &&& 65280#32) * (256#32 - ((rgba >>> 24) &&& 255#32)))) >>> 8) &&& 65280#32)))
    wp_bin (.u32 cBlend)
    -- 8x4 glyphRun (461..469)
    wp_bin (.u32 ((py - y0) &&& 7#32))
    wp_bin (.u32 (((py - y0) &&& 7#32) * 4#32))
    wp_bin (.u32 ((px - x0) &&& 3#32))
    wp_bin (.u32 ((((py - y0) &&& 7#32) * 4#32) + ((px - x0) &&& 3#32)))
    let bitIdx := ((((py - y0) &&& 7#32) * 4#32) + ((px - x0) &&& 3#32)) &&& 31#32
    wp_bin (.u32 bitIdx)
    wp_bin (.u32 (glyph >>> bitIdx.toNat)) by (by
      show (do .ok (Value.scalar (← shift .u32 .shiftRightLogical glyph bitIdx.toNat)) : Res Value) = _
      have hlt32 : bitIdx.toNat < 32 := and31_lt _
      rw [shift, ite_eq_right (by omega)]; rfl)
    wp_bin (.u32 ((glyph >>> bitIdx.toNat) &&& 1#32))
    wp_bin (.bool (((glyph >>> bitIdx.toNat) &&& 1#32) != 0#32))
    wp_sel cGlyph
    -- Kind dispatch & clip state update (470..484)
    let d5 := if kind == 5#32 then cGlyph else acc
    let d4 := if kind == 4#32 then cBlend else d5
    let d2 := if kind == 2#32 then cRound else d4
    let drawn := if kind == 1#32 then rgba else d2
    let hitAcc := if (clipOk &&& inside) != 0#32 then drawn else acc
    wp_bin (.bool (kind == 5#32))
    wp_sel d5
    wp_bin (.bool (kind == 4#32))
    wp_sel d4
    wp_bin (.bool (kind == 2#32))
    wp_sel d2
    wp_bin (.bool (kind == 1#32))
    wp_sel drawn
    wp_bin (.u32 (clipOk &&& inside))
    wp_bin (.bool ((clipOk &&& inside) != 0#32))
    wp_sel hitAcc
    wp_bin (.bool (kind == 3#32))
    wp_sel stepOut.1
    wp_sel stepOut.2
    wp_bin (.u32 (c + 1#32))
    refine wp_goto rfl hb rfl rfl fun d st hd => ?_
    have hb : prog.block? d.label = some prog.blocks[7] := by rw [hd]; rfl
    refine .label rfl hb rfl rfl ?_
    refine .forget (r := loopRegs stepOut.2 stepOut.1 (c + 1#32) px py I) (regs_ext (by kernel_rfl)) ?_
    refine ih _ g stepOut.2 stepOut.1 d _ st _ hd fun hG => ?_
    rcases hG with ⟨⟨⟨⟨⟨⟨⟨⟨hG0, hk⟩, hx0⟩, hy0⟩, hx1⟩, hy1⟩, hrgba⟩, hrad⟩, hgl⟩
    rw [hc1, evalCmdTapeLoop, ← hInv hG0]
    dsimp only [stepOut]
    rw [hk, hx0, hy0, hx1, hy1, hrgba, hrad, hgl]
    rw [← hOff1, ← hOff2, ← hOff3, ← hOff4, ← hOff5, ← hOff6, ← hOff7, ← hBase8]
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    rfl

def laneSteps (numPixels fbWidth chromeHeight numCmds : BitVec 32) (i : Nat) : Nat :=
  if i < numPixels.toNat then
    if ((BitVec.ofNat 32 i) / fbWidth).ult chromeHeight then 34
    else 106 * numCmds.toNat + 42
  else 21

theorem lane_wp {i : Nat} (hi32 : i < 2 ^ 32)
    (hFb : fbWidth ≠ 0)
    (hWords : 8 * numCmds.toNat ≤ cmds.length)
    (hIdx : 8 * numCmds.toNat < 2 ^ 32)
    (hOut : numPixels.toNat ≤ y.length)
    (β : BuiltInVar → Nat → Nat) (hβ : β .globalInvocationId 0 = i) :
    Wp prog (mapMem (pushList numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds q) cmds y)
      noResults (laneSteps numPixels fbWidth chromeHeight numCmds i)
      (Does cmds (outAt i) (evalTileRasterPixel cmds numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds i) True)
      (entry.lane β) := by
  have hI : (BitVec.ofNat 32 (β .globalInvocationId 0)).toNat = i := by
    rw [hβ]; exact Nat.mod_eq_of_lt hi32
  have hIeq : BitVec.ofNat 32 (β .globalInvocationId 0) = BitVec.ofNat 32 i := by rw [hβ]
  generalize hK : laneSteps numPixels fbWidth chromeHeight numCmds i = K
  obtain ⟨L, rfl⟩ : ∃ L, K = L + 17 := by
    unfold laneSteps at hK
    split at hK
    · split at hK
      · exact ⟨17, by omega⟩
      · exact ⟨106 * numCmds.toNat + 25, by omega⟩
    · exact ⟨4, by omega⟩
  show Wp _ _ _ _ _ { entry.lane β with priv := varMem 0 [] }
  have hb : prog.block? (entry.lane β).dyn.label = some prog.blocks[0] := rfl
  wp_label
  wp_new
  wp_set
  refine wp_offset rfl hb rfl rfl rfl ?_
  wp_set 1
  refine wp_offset rfl hb rfl rfl rfl ?_
  wp_set 2
  refine wp_goto rfl hb rfl rfl fun d st hd => ?_
  have hb : prog.block? d.label = some prog.blocks[1] := by rw [hd]; rfl
  wp_label
  refine wp_switch0 rfl hb rfl rfl rfl fun d st hd => ?_
  have hb : prog.block? d.label = some prog.blocks[2] := by rw [hd]; rfl
  wp_label
  refine wp_offset rfl hb rfl rfl rfl ?_
  wp_get
  refine wp_offset rfl hb rfl rfl rfl ?_
  refine wp_push_does rfl hb rfl rfl 0 rfl rfl ?_
  wp_bin (.bool (numPixels.ule (BitVec.ofNat 32 (β .globalInvocationId 0))))
  refine wp_cond rfl hb rfl rfl rfl fun d st hd => ?_
  by_cases hi : i < numPixels.toNat
  · have hGeFalse : numPixels.ule (BitVec.ofNat 32 (β .globalInvocationId 0)) = false := by
      rw [BitVec.ule, hI, decide_eq_false_iff_not]; omega
    rw [hGeFalse] at hd
    unfold laneSteps at hK
    rw [ite_eq_left hi] at hK
    obtain ⟨L2, rfl⟩ : ∃ L2, L = L2 + 8 := by
      split at hK
      · exact ⟨9, by omega⟩
      · exact ⟨106 * numCmds.toNat + 17, by omega⟩
    have hb : prog.block? d.label = some prog.blocks[4] := by rw [hd]; rfl
    wp_label
    refine wp_offset rfl hb rfl rfl rfl ?_
    refine wp_push_does rfl hb rfl rfl 1 rfl rfl ?_
    wp_bin (.u32 (BitVec.ofNat 32 (β .globalInvocationId 0) / fbWidth)) by (by
      show (do .ok (Value.scalar (← intBin .u32 .uDiv _ fbWidth)) : Res Value) = _
      rw [intBin, ite_eq_right hFb]; rfl)
    refine wp_offset rfl hb rfl rfl rfl ?_
    refine wp_push_does rfl hb rfl rfl 2 rfl rfl ?_
    wp_bin (.bool ((BitVec.ofNat 32 (β .globalInvocationId 0) / fbWidth).ult chromeHeight))
    refine wp_cond rfl hb rfl rfl rfl fun d st hd => ?_
    by_cases hCh : ((BitVec.ofNat 32 i) / fbWidth).ult chromeHeight = true
    · have hCh' : (BitVec.ofNat 32 (β .globalInvocationId 0) / fbWidth).ult chromeHeight = true := by
        rwa [hIeq]
      rw [hCh'] at hd
      rw [ite_eq_left hCh] at hK
      obtain rfl : L2 = 9 := by omega
      have hb : prog.block? d.label = some prog.blocks[5] := by rw [hd]; rfl
      wp_label
      refine wp_offset rfl hb rfl rfl rfl ?_
      refine wp_push_does rfl hb rfl rfl 3 rfl rfl ?_
      wp_bin (.u32 (chromeBannerRgba ||| 4278190080#32))
      refine wp_index rfl hb rfl rfl rfl rfl ?_
      rw [hI]
      refine wp_out rfl hb rfl rfl i rfl rfl (by omega) ?_
      refine wp_goto rfl hb rfl rfl fun d st hd => ?_
      have hb : prog.block? d.label = some prog.blocks[10] := by rw [hd]; rfl
      wp_label
      refine .term rfl hb rfl rfl (.halt rfl (.store fun _ => ?_))
      unfold evalTileRasterPixel
      rw [ite_eq_left hi]
      dsimp only
      rw [ite_eq_left hCh]
    · have hChFalse : ((BitVec.ofNat 32 i) / fbWidth).ult chromeHeight = false :=
        Bool.eq_false_iff.mpr hCh
      have hChFalse' : (BitVec.ofNat 32 (β .globalInvocationId 0) / fbWidth).ult chromeHeight = false := by
        rwa [hIeq]
      rw [hChFalse'] at hd
      rw [ite_eq_right hCh] at hK
      obtain rfl : L2 = (106 * numCmds.toNat + 10) + 7 := by omega
      have hb : prog.block? d.label = some prog.blocks[6] := by rw [hd]; rfl
      let I0 := BitVec.ofNat 32 (β .globalInvocationId 0)
      let py := I0 / fbWidth
      let px := I0 - py * fbWidth
      wp_label
      wp_bin (.u32 (py * fbWidth))
      wp_bin (.u32 px)
      refine wp_offset rfl hb rfl rfl rfl ?_
      refine wp_push_does rfl hb rfl rfl 4 rfl rfl ?_
      refine wp_goto rfl hb rfl rfl fun d st hd => ?_
      have hb : prog.block? d.label = some prog.blocks[7] := by rw [hd]; rfl
      refine .label rfl hb rfl rfl ?_
      refine .forget (r := loopRegs 1#32 bgRgba 0#32 px py I0) (regs_ext (by kernel_rfl)) ?_
      have hGoalEq : evalTileRasterPixel cmds numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds i =
          some (evalCmdTape cmds px py bgRgba numCmds.toNat) := by
        unfold evalTileRasterPixel
        rw [ite_eq_left hi]
        dsimp only
        rw [ite_eq_right hCh]
        simp only [I0, py, px, hIeq]
      rw [hGoalEq, ← hI]
      exact wp_cmd_loop (by omega) hWords hIdx numCmds.toNat 0#32 (by simp) True _ 1#32 bgRgba d _ st _ hd (fun _ => rfl)
  · have hGeTrue : numPixels.ule (BitVec.ofNat 32 (β .globalInvocationId 0)) = true := by
      rw [BitVec.ule, hI, decide_eq_true_eq]; omega
    rw [hGeTrue] at hd
    unfold laneSteps at hK
    rw [ite_eq_right hi] at hK
    obtain rfl : L = 4 := by omega
    have hb : prog.block? d.label = some prog.blocks[3] := by rw [hd]; rfl
    wp_label
    refine wp_goto rfl hb rfl rfl fun d st hd => ?_
    have hb : prog.block? d.label = some prog.blocks[10] := by rw [hd]; rfl
    wp_label
    refine .term rfl hb rfl rfl (.halt rfl (.stop fun _ => ?_))
    unfold evalTileRasterPixel
    exact ite_eq_right hi

end LaneProof

/-- `WordMap` certificate for `sinter_tile_fine_raster.spv`. -/
theorem wordMap {numWg : Nat}
    {numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds : BitVec 32}
    {p cmds : List (BitVec 32)} {y : List (Option (BitVec 32))}
    (h : Ready numWg numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds p cmds y) :
    WordMap entry numWg p cmds y
      (evalTileRasterPixel cmds numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds) where
  row := ⟨64, rfl⟩
  numbers := h.numbers
  steady := show Verify.steady prog = true by decide +kernel
  barriers := show fullBarriers prog = true by decide +kernel
  alone := show noCollectives prog = true by decide +kernel
  room i v _ hv := by
    unfold evalTileRasterPixel at hv
    split at hv
    · have := h.output; omega
    · cases hv
  lane i hi := by
    obtain ⟨q, rfl⟩ := h.push
    have hwg : entry.wgSize = 64 := rfl
    rw [hwg] at hi
    have hi32 : i < 2 ^ 32 := by have := h.numbers; omega
    exact ⟨_, lane_wp hi32 h.fbPos h.cmdWords h.cmdIndex h.output⟩

/-- **Inhabitedness**: every ready dispatch of `sinter_tile_fine_raster.spv` has a consistent Vulkan execution. -/
theorem inhabited {numWg : Nat}
    {numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds : BitVec 32}
    {p cmds : List (BitVec 32)} {y : List (Option (BitVec 32))}
    (h : Ready numWg numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds p cmds y)
    (n : Nat) (pol : SimtStepPolicy) :
    ∃ R ex, VulkanDispatchExec pol (entry.dispatch numWg n (mapMem p cmds y)) R ex :=
  (wordMap h).inhabited n pol

/-- **Full Verification**: `sinter_tile_fine_raster.spv` compiles to `entry`, is UB-free under all `SIMT-Step`
    policies, data-race-free in the Vulkan memory model, and computes `evalTileRasterPixel`. -/
theorem verified {numWg : Nat}
    {numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds : BitVec 32}
    {p cmds : List (BitVec 32)} {y : List (Option (BitVec 32))}
    (h : Ready numWg numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds p cmds y) (n : Nat) :
    let D := entry.dispatch numWg n (mapMem p cmds y)
    CompilesTo words entry ∧
    (∀ pol (w : Fin D.numWg) (g : Fin D.sgPerWg), Safe pol (D.env w g) D.prog (D.start w g)) ∧
    ∀ {pol : SimtStepPolicy} {R : D.Runs} {ex : Memory.Exec}, VulkanDispatchExec pol D R ex →
      VulkanRaceFree ex ∧ ¬ HasDataRace ex ∧
      (0 < n → ∀ i v, i < numWg * 64 →
        evalTileRasterPixel cmds numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds i = some v →
        R.out (outAt i) = word v) :=
  ⟨binary, (wordMap h).verified n⟩

/-! ### Non-Occludable Trusted System Chrome / Origin / Consent Band Theorems -/

/-- **Non-Occludable Trusted System Chrome Theorem**:
    For ANY untrusted vat command tape `cmds` (even containing full-screen `y0 = 0` `solidRect`,
    `roundedRect`, `clipRect`, `alphaBlend`, or `glyphRun` commands!) and ANY pixel `i < numPixels`
    in the top trusted system-chrome band (`i / fbWidth < chromeHeight`), every consistent Vulkan
    execution under every `SIMT-Step` policy writes `word (chromeBannerRgba ||| 0xFF000000#32)`. -/
theorem trusted_chrome_non_occludable {numWg n : Nat} (hn : 0 < n)
    {numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds : BitVec 32}
    {p cmds : List (BitVec 32)} {y : List (Option (BitVec 32))}
    (h : Ready numWg numPixels fbWidth chromeHeight chromeBannerRgba bgRgba numCmds p cmds y)
    {pol : SimtStepPolicy} {R : (entry.dispatch numWg n (mapMem p cmds y)).Runs} {ex : Memory.Exec}
    (he : VulkanDispatchExec pol (entry.dispatch numWg n (mapMem p cmds y)) R ex)
    {i : Nat} (hiWg : i < numWg * 64) (hiPx : i < numPixels.toNat)
    (hBand : i / fbWidth.toNat < chromeHeight.toNat) :
    R.out (outAt i) = word (chromeBannerRgba ||| 0xFF000000#32) := by
  have hv := ((verified h n).2.2 he).2.2 hn i (chromeBannerRgba ||| 0xFF000000#32) hiWg
  apply hv
  unfold evalTileRasterPixel
  rw [ite_eq_left hiPx]
  dsimp only
  have hi32 : i < 2 ^ 32 := by have := numPixels.isLt; omega
  have hDiv : ((BitVec.ofNat 32 i) / fbWidth).ult chromeHeight = true := by
    rw [BitVec.ult, BitVec.toNat_udiv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi32, decide_eq_true_eq]
    exact hBand
  rw [ite_eq_left hDiv]

/-- **Untrusted Tape Invariance on Trusted System Chrome**:
    Any two arbitrary untrusted vat command tapes `(cmds₁, numCmds₁)` and `(cmds₂, numCmds₂)` produce
    bit-identical trusted-chrome pixels across the entire origin/consent band `y < chromeHeight`. -/
theorem trusted_chrome_tape_invariant {numWg n : Nat} (hn : 0 < n)
    {numPixels fbWidth chromeHeight chromeBannerRgba bgRgba₁ bgRgba₂ numCmds₁ numCmds₂ : BitVec 32}
    {p₁ p₂ cmds₁ cmds₂ : List (BitVec 32)} {y₁ y₂ : List (Option (BitVec 32))}
    (h₁ : Ready numWg numPixels fbWidth chromeHeight chromeBannerRgba bgRgba₁ numCmds₁ p₁ cmds₁ y₁)
    (h₂ : Ready numWg numPixels fbWidth chromeHeight chromeBannerRgba bgRgba₂ numCmds₂ p₂ cmds₂ y₂)
    {pol₁ pol₂ : SimtStepPolicy}
    {R₁ : (entry.dispatch numWg n (mapMem p₁ cmds₁ y₁)).Runs} {ex₁ : Memory.Exec}
    {R₂ : (entry.dispatch numWg n (mapMem p₂ cmds₂ y₂)).Runs} {ex₂ : Memory.Exec}
    (he₁ : VulkanDispatchExec pol₁ (entry.dispatch numWg n (mapMem p₁ cmds₁ y₁)) R₁ ex₁)
    (he₂ : VulkanDispatchExec pol₂ (entry.dispatch numWg n (mapMem p₂ cmds₂ y₂)) R₂ ex₂)
    {i : Nat} (hiWg : i < numWg * 64) (hiPx : i < numPixels.toNat)
    (hBand : i / fbWidth.toNat < chromeHeight.toNat) :
    R₁.out (outAt i) = R₂.out (outAt i) ∧
    R₁.out (outAt i) = word (chromeBannerRgba ||| 0xFF000000#32) := by
  have r1 := trusted_chrome_non_occludable hn h₁ he₁ hiWg hiPx hBand
  have r2 := trusted_chrome_non_occludable hn h₂ he₂ hiWg hiPx hBand
  exact ⟨r1.trans r2.symm, r1⟩

/-! ### Concrete Multi-Command Inhabited Witness -/

/-- Sample 5-command tape exercising all 5 UI command kinds (`solidRect`, `roundedRect`, `clipRect`,
    `alphaBlend`, `glyphRun`), including an adversarial full-screen `solidRect (0, 0, 16, 4)` attempting
    to paint `0xFF0000FF` over the top `chromeHeight = 2` trusted system-chrome band! -/
def sampleCmdTape5 : List (BitVec 32) := [
  -- cmd 0: adversarial full-screen solidRect (0, 0) .. (16, 4), red 0xFF0000FF
  1#32, 0#32, 0#32, 16#32, 4#32, 0xFF0000FF#32, 0#32, 0#32,
  -- cmd 1: roundedRect (0, 2) .. (16, 4), radius 1, green 0xFF00FF00
  2#32, 0#32, 2#32, 16#32, 4#32, 0xFF00FF00#32, 1#32, 0#32,
  -- cmd 2: clipRect (0, 2) .. (8, 4)
  3#32, 0#32, 2#32, 8#32,  4#32, 0#32,          0#32, 0#32,
  -- cmd 3: alphaBlend (0, 2) .. (8, 4), 50% blue 0x80FF0000
  4#32, 0#32, 2#32, 8#32,  4#32, 0x80FF0000#32, 0#32, 0#32,
  -- cmd 4: glyphRun (1, 2) .. (5, 4), solid glyph mask 0xFFFFFFFF, white 0xFFFFFFFF
  5#32, 1#32, 2#32, 5#32,  4#32, 0xFFFFFFFF#32, 0#32, 0xFFFFFFFF#32
]

def samplePush : List (BitVec 32) :=
  [64#32, 16#32, 2#32, 0xFF112233#32, 0xFF000000#32, 5#32]

def sampleOutInit : List (Option (BitVec 32)) := List.replicate 64 (some 0#32)

theorem sampleReady :
    Ready 1 64#32 16#32 2#32 0xFF112233#32 0xFF000000#32 5#32 samplePush sampleCmdTape5 sampleOutInit where
  push := ⟨[], rfl⟩
  fbPos := by decide
  cmdWords := by simp [sampleCmdTape5]
  cmdIndex := by decide
  output := by simp [sampleOutInit]
  numbers := by decide

/-- Inhabited 1-workgroup 32-lane subgroup witness proving both existence of a consistent Vulkan execution AND
    exact readback of:
    - pixel `0` (`(0, 0)` in trusted chrome `y = 0 < 2`): `0xFF112233` (adversarial red rect rejected!),
    - pixel `33` (`(1, 2)` in vat canvas `y = 2 ≥ 2`): `0xFFFFFFFF` (composited glyph pixel!). -/
theorem sampleFineRaster_exec_witness (pol : SimtStepPolicy) :
    let D := entry.dispatch 1 32 (mapMem samplePush sampleCmdTape5 sampleOutInit)
    (∃ R ex, VulkanDispatchExec pol D R ex) ∧
    ∀ (R : D.Runs) (ex : Memory.Exec), VulkanDispatchExec pol D R ex →
      R.out (outAt 0) = word 0xFF112233#32 ∧
      R.out (outAt 33) = word 0xFFFFFFFF#32 := by
  refine ⟨inhabited sampleReady 32 pol, fun R ex he => ⟨?_, ?_⟩⟩
  · exact trusted_chrome_non_occludable (by decide) sampleReady he (by decide) (by decide) (by decide)
  · exact ((verified sampleReady 32).2.2 he).2.2 (by decide) 33 0xFFFFFFFF#32 (by decide) (by decide +kernel)

#leanspv_verify_axioms binary
#leanspv_verify_axioms wordMap
#leanspv_verify_axioms inhabited
#leanspv_verify_axioms verified
#leanspv_verify_axioms trusted_chrome_non_occludable
#leanspv_verify_axioms trusted_chrome_tape_invariant
#leanspv_verify_axioms sampleFineRaster_exec_witness

end SinterTileFineRaster

/-! ============================================================================
    ## Part 3: `#tooth` Mutated Unclipped Shader Violates System Chrome Integrity
       (`shaders/sinter_tile_fine_raster_unclipped_tooth.spv`)
    ============================================================================ -/

namespace SinterTileFineRasterTooth

/-- `glslc -O --target-env=vulkan1.3 -fshader-stage=compute sinter_tile_fine_raster_unclipped_tooth.comp`. -/
def words : Array UInt32 := #[
  119734787, 67072, 851979, 153, 0, 131089, 1, 393227, 1, 1280527431, 1685353262, 808793134, 0, 196622, 0, 1,
  589839, 5, 4, 1852399981, 0, 11, 19, 66, 139, 393232, 4, 17, 64, 1, 1, 262215, 11, 11, 28, 196679, 17, 2, 327752,
  17, 0, 35, 0, 327752, 17, 1, 35, 4, 327752, 17, 2, 35, 8, 327752, 17, 3, 35, 12, 327752, 17, 4, 35, 16, 327752,
  17, 5, 35, 20, 262215, 63, 6, 4, 196679, 64, 2, 262216, 64, 0, 24, 327752, 64, 0, 35, 0, 196679, 66, 24, 262215,
  66, 33, 0, 262215, 66, 34, 0, 262215, 136, 6, 4, 196679, 137, 2, 262216, 137, 0, 25, 327752, 137, 0, 35, 0,
  196679, 139, 25, 262215, 139, 33, 1, 262215, 139, 34, 0, 131091, 2, 196641, 3, 2, 262165, 6, 32, 0, 262167, 9, 6,
  3, 262176, 10, 1, 9, 262203, 10, 11, 1, 262187, 6, 12, 0, 262176, 13, 1, 6, 524318, 17, 6, 6, 6, 6, 6, 6, 262176,
  18, 9, 17, 262203, 18, 19, 9, 262165, 20, 32, 1, 262187, 20, 21, 0, 262176, 22, 9, 6, 131092, 25, 262187, 20, 32,
  1, 262187, 20, 44, 4, 262187, 20, 54, 5, 262187, 6, 60, 8, 196637, 63, 6, 196638, 64, 63, 262176, 65, 12, 64,
  262203, 65, 66, 12, 262176, 68, 12, 6, 262187, 6, 73, 1, 262187, 6, 79, 2, 262187, 6, 85, 3, 262187, 6, 91, 4,
  262187, 6, 97, 5, 196637, 136, 6, 196638, 137, 136, 262176, 138, 12, 137, 262203, 138, 139, 12, 327734, 2, 4, 0,
  3, 131320, 5, 196855, 145, 0, 196859, 12, 146, 131320, 146, 327745, 13, 14, 11, 12, 262205, 6, 15, 14, 327745, 22,
  23, 19, 21, 262205, 6, 24, 23, 327854, 25, 26, 15, 24, 196855, 28, 0, 262394, 26, 27, 28, 131320, 27, 131321, 145,
  131320, 28, 327745, 22, 33, 19, 32, 262205, 6, 34, 33, 327814, 6, 35, 15, 34, 327812, 6, 41, 35, 34, 327810, 6,
  42, 15, 41, 327745, 22, 45, 19, 44, 262205, 6, 46, 45, 131321, 48, 131320, 48, 458997, 6, 152, 46, 28, 133, 49,
  458997, 6, 151, 12, 28, 135, 49, 327745, 22, 55, 19, 54, 262205, 6, 56, 55, 327856, 25, 57, 151, 56, 262390, 50,
  49, 0, 262394, 57, 49, 50, 131320, 49, 327812, 6, 61, 151, 60, 393281, 68, 69, 66, 21, 61, 262205, 6, 70, 69,
  327808, 6, 74, 61, 73, 393281, 68, 75, 66, 21, 74, 262205, 6, 76, 75, 327808, 6, 80, 61, 79, 393281, 68, 81, 66,
  21, 80, 262205, 6, 82, 81, 327808, 6, 86, 61, 85, 393281, 68, 87, 66, 21, 86, 262205, 6, 88, 87, 327808, 6, 92,
  61, 91, 393281, 68, 93, 66, 21, 92, 262205, 6, 94, 93, 327808, 6, 98, 61, 97, 393281, 68, 99, 66, 21, 98, 262205,
  6, 100, 99, 327854, 25, 104, 42, 76, 393385, 6, 105, 104, 73, 12, 327856, 25, 108, 42, 88, 393385, 6, 109, 108,
  73, 12, 327879, 6, 110, 105, 109, 327854, 25, 114, 35, 82, 393385, 6, 115, 114, 73, 12, 327856, 25, 118, 35, 94,
  393385, 6, 119, 118, 73, 12, 327879, 6, 120, 115, 119, 327850, 25, 123, 70, 73, 393385, 6, 124, 123, 73, 12,
  327879, 6, 126, 124, 110, 327879, 6, 128, 126, 120, 327851, 25, 130, 128, 12, 393385, 6, 133, 130, 100, 152,
  327808, 6, 135, 151, 73, 131321, 48, 131320, 50, 393281, 68, 142, 139, 21, 15, 196670, 142, 152, 131321, 145,
  131320, 145, 65789, 65592
]

def plain : Access := {}

def prog : Prog := ⟨[
  { label := 153, body := [.variable 11 .private_ .u32 3, .store 11 154 plain, .ptrChain 156 11 4 [], .store 156 155
    plain, .ptrChain 158 11 8 [], .store 158 157 plain], term := .branch 159 },
  { label := 159, merge := .selectionMerge 219, term := .switch 12 160 [] },
  { label := 160, merge := .selectionMerge 167, body := [.ptrChain 161 11 0 [], .load 162 161 plain, .ptrChain 163
    19 0 [], .load 164 163 plain, .bin 165 .uGreaterThanEqual 162 164], term := .branchCond 165 166 167 },
  { label := 166, term := .branch 219 },
  { label := 167, body := [.ptrChain 168 19 4 [], .load 169 168 plain, .bin 170 .uDiv 162 169, .bin 171 .iMul 170
    169, .bin 172 .iSub 162 171, .ptrChain 173 19 16 [], .load 174 173 plain], term := .branch 175 },
  { label := 175, merge := .loopMerge 217 181, phis := [⟨176, [(174, 167), (215, 181)]⟩, ⟨177, [(12, 167), (216,
    181)]⟩], body := [.ptrChain 178 19 20 [], .load 179 178 plain, .bin 180 .uLessThan 177 179],
    term := .branchCond 180 181 217 },
  { label := 181, body := [.bin 182 .iMul 177 60, .ptrChain 183 66 0 [⟨182, 4, none, false⟩], .load 184 183 plain,
    .bin 185 .iAdd 182 73, .ptrChain 186 66 0 [⟨185, 4, none, false⟩], .load 187 186 plain, .bin 188 .iAdd 182 79,
    .ptrChain 189 66 0 [⟨188, 4, none, false⟩], .load 190 189 plain, .bin 191 .iAdd 182 85, .ptrChain 192 66 0
    [⟨191, 4, none, false⟩], .load 193 192 plain, .bin 194 .iAdd 182 91, .ptrChain 195 66 0 [⟨194, 4, none, false⟩],
    .load 196 195 plain, .bin 197 .iAdd 182 97, .ptrChain 198 66 0 [⟨197, 4, none, false⟩], .load 199 198 plain,
    .bin 200 .uGreaterThanEqual 172 187, .select 201 200 73 12, .bin 202 .uLessThan 172 193, .select 203 202 73 12,
    .bin 204 .bitwiseAnd 201 203, .bin 205 .uGreaterThanEqual 170 190, .select 206 205 73 12, .bin 207 .uLessThan
    170 196, .select 208 207 73 12, .bin 209 .bitwiseAnd 206 208, .bin 210 .iEqual 184 73, .select 211 210 73 12,
    .bin 212 .bitwiseAnd 211 204, .bin 213 .bitwiseAnd 212 209, .bin 214 .iNotEqual 213 12, .select 215 214 199 176,
    .bin 216 .iAdd 177 73], term := .branch 175 },
  { label := 217, body := [.ptrChain 218 139 0 [⟨162, 4, none, false⟩], .store 218 176 plain], term := .branch 219 },
  { label := 219, term := .return_ }]⟩

def entry : Entry where
  prog := prog
  consts :=
    [(12, .scalar (.u32 0)), (21, .scalar (.u32 0)), (32, .scalar (.u32 1)), (44, .scalar (.u32 4)), (54, .scalar
      (.u32 5)), (60, .scalar (.u32 8)), (73, .scalar (.u32 1)), (79, .scalar (.u32 2)), (85, .scalar (.u32 3)),
      (91, .scalar (.u32 4)), (97, .scalar (.u32 5)), (19, .scalar (.ptr ⟨.pushConstant, 0, 0, .u32⟩)), (66, .scalar
      (.ptr ⟨.storageBuffer, 0, 0, .u32⟩)), (139, .scalar (.ptr ⟨.storageBuffer, 1, 0, .u32⟩))]
  builtIns := [(154, .globalInvocationId, 0), (155, .globalInvocationId, 1), (157, .globalInvocationId, 2)]
  localSize := (64, 1, 1)
  buffers := [(.pushConstant, 0, 0, 0), (.storageBuffer, 0, 0, 0), (.storageBuffer, 1, 0, 1)]

embed_view view words

theorem checked : Checked view where
  ids := by decide +kernel
  blocks := by decide +kernel
  caps := by decide +kernel
  entries := by decide +kernel
  structured := by decide +kernel
  typed := by decide +kernel
  interface := by decide +kernel

/-- The mutated unclipped shader binary also passes `validateVulkanComplete` and lifts to `entry`. -/
theorem binary : CompilesTo words entry := compilesTo_view view_eq checked (by decide +kernel)

def toothPush : List (BitVec 32) :=
  [64#32, 8#32, 2#32, 0xFF112233#32, 0xFF000000#32, 1#32]

def toothCmd1 : List (BitVec 32) :=
  [1#32, 0#32, 0#32, 8#32, 8#32, 0xFF0000FF#32, 0#32, 0#32]

def toothOutInit : List (Option (BitVec 32)) := List.replicate 64 (some 0#32)

def toothPixel (i : Nat) : BitVec 32 :=
  let I := BitVec.ofNat 32 i
  let py := I / 8#32
  let px := I - py * 8#32
  let inX := (if (0#32).ule px then 1#32 else 0#32) &&& (if px.ult 8#32 then 1#32 else 0#32)
  let inY := (if (0#32).ule py then 1#32 else 0#32) &&& (if py.ult 8#32 then 1#32 else 0#32)
  let hit := 1#32 &&& inX &&& inY
  if hit != 0#32 then 0xFF0000FF#32 else 0xFF000000#32

def toothLoopRegs (acc c px py I : BitVec 32) : List (Core.Id × Value) :=
  (176, .scalar (.u32 acc)) :: (177, .scalar (.u32 c)) ::
  (172, .scalar (.u32 px)) :: (170, .scalar (.u32 py)) :: (162, .scalar (.u32 I)) :: entry.consts

theorem tooth_lane_wp {i : Nat} (hi : i < 64)
    (β : BuiltInVar → Nat → Nat) (hβ : β .globalInvocationId 0 = i) :
    Wp prog (mapMem toothPush toothCmd1 toothOutInit) noResults 79
      (Does toothCmd1 (outAt i) (some (toothPixel i)) True) (entry.lane β) := by
  have hI : (BitVec.ofNat 32 (β .globalInvocationId 0)).toNat = i := by
    rw [hβ]; exact Nat.mod_eq_of_lt (by omega)
  have hIeq : BitVec.ofNat 32 (β .globalInvocationId 0) = BitVec.ofNat 32 i := by rw [hβ]
  show Wp _ _ _ 79 _ { entry.lane β with priv := varMem 0 [] }
  have hb : prog.block? (entry.lane β).dyn.label = some prog.blocks[0] := rfl
  wp_label
  wp_new
  wp_set
  refine wp_offset rfl hb rfl rfl rfl ?_
  wp_set 1
  refine wp_offset rfl hb rfl rfl rfl ?_
  wp_set 2
  refine wp_goto rfl hb rfl rfl fun d st hd => ?_
  have hb : prog.block? d.label = some prog.blocks[1] := by rw [hd]; rfl
  wp_label
  refine wp_switch0 rfl hb rfl rfl rfl fun d st hd => ?_
  have hb : prog.block? d.label = some prog.blocks[2] := by rw [hd]; rfl
  wp_label
  refine wp_offset rfl hb rfl rfl rfl ?_
  wp_get
  refine wp_offset rfl hb rfl rfl rfl ?_
  refine wp_push_does rfl hb rfl rfl 0 rfl rfl ?_
  wp_bin (.bool ((64#32).ule (BitVec.ofNat 32 (β .globalInvocationId 0))))
  refine wp_cond rfl hb rfl rfl rfl fun d st hd => ?_
  have hGeFalse : (64#32).ule (BitVec.ofNat 32 (β .globalInvocationId 0)) = false := by
    rw [BitVec.ule, hI, show (64#32).toNat = 64 from rfl, decide_eq_false_iff_not]; omega
  rw [hGeFalse] at hd
  have hb : prog.block? d.label = some prog.blocks[4] := by rw [hd]; rfl
  let I0 := BitVec.ofNat 32 (β .globalInvocationId 0)
  let py := I0 / 8#32
  let px := I0 - py * 8#32
  wp_label
  refine wp_offset rfl hb rfl rfl rfl ?_
  refine wp_push rfl hb rfl rfl 1 rfl rfl (.mono ?_ fun _ he => .push he)
  wp_bin (.u32 py)
  wp_bin (.u32 (py * 8#32))
  wp_bin (.u32 px)
  refine wp_offset rfl hb rfl rfl rfl ?_
  refine wp_push rfl hb rfl rfl 4 rfl rfl (.mono ?_ fun _ he => .push he)
  refine wp_goto rfl hb rfl rfl fun d st hd => ?_
  -- Iteration c = 0 at block 175
  have hb : prog.block? d.label = some prog.blocks[5] := by rw [hd]; rfl
  refine .label rfl hb rfl rfl ?_
  refine wp_offset rfl hb rfl rfl rfl ?_
  refine wp_push rfl hb rfl rfl 5 rfl rfl (.mono ?_ fun _ he => .push he)
  wp_bin (.bool ((0#32).ult 1#32))
  refine wp_cond rfl hb rfl rfl rfl fun d st hd => ?_
  have hb : prog.block? d.label = some prog.blocks[6] := by rw [hd]; rfl
  wp_label
  wp_bin (.u32 0#32)
  refine wp_index rfl hb rfl rfl rfl rfl ?_
  refine wp_in rfl hb rfl rfl 0 rfl (by decide) fun kind => ?_
  wp_bin (.u32 1#32)
  refine wp_index rfl hb rfl rfl rfl rfl ?_
  refine wp_in rfl hb rfl rfl 1 rfl (by decide) fun x0 => ?_
  wp_bin (.u32 2#32)
  refine wp_index rfl hb rfl rfl rfl rfl ?_
  refine wp_in rfl hb rfl rfl 2 rfl (by decide) fun y0 => ?_
  wp_bin (.u32 3#32)
  refine wp_index rfl hb rfl rfl rfl rfl ?_
  refine wp_in rfl hb rfl rfl 3 rfl (by decide) fun x1 => ?_
  wp_bin (.u32 4#32)
  refine wp_index rfl hb rfl rfl rfl rfl ?_
  refine wp_in rfl hb rfl rfl 4 rfl (by decide) fun y1 => ?_
  wp_bin (.u32 5#32)
  refine wp_index rfl hb rfl rfl rfl rfl ?_
  refine wp_in rfl hb rfl rfl 5 rfl (by decide) fun rgba => ?_
  let inX := (if x0.ule px then 1#32 else 0#32) &&& (if px.ult x1 then 1#32 else 0#32)
  let inY := (if y0.ule py then 1#32 else 0#32) &&& (if py.ult y1 then 1#32 else 0#32)
  let kEq := if kind == 1#32 then 1#32 else 0#32
  let hit := (kEq &&& inX) &&& inY
  let nextAcc := if hit != 0#32 then rgba else 0xFF000000#32
  wp_bin (.bool (x0.ule px))
  wp_sel (if x0.ule px then 1#32 else 0#32)
  wp_bin (.bool (px.ult x1))
  wp_sel (if px.ult x1 then 1#32 else 0#32)
  wp_bin (.u32 inX)
  wp_bin (.bool (y0.ule py))
  wp_sel (if y0.ule py then 1#32 else 0#32)
  wp_bin (.bool (py.ult y1))
  wp_sel (if py.ult y1 then 1#32 else 0#32)
  wp_bin (.u32 inY)
  wp_bin (.bool (kind == 1#32))
  wp_sel kEq
  wp_bin (.u32 (kEq &&& inX))
  wp_bin (.u32 hit)
  wp_bin (.bool (hit != 0#32))
  wp_sel nextAcc
  wp_bin (.u32 1#32)
  refine wp_goto rfl hb rfl rfl fun d st hd => ?_
  -- Exit test c = 1 at block 175
  have hb : prog.block? d.label = some prog.blocks[5] := by rw [hd]; rfl
  refine .label rfl hb rfl rfl ?_
  refine wp_offset rfl hb rfl rfl rfl ?_
  refine wp_push rfl hb rfl rfl 5 rfl rfl (.mono ?_ fun _ he => .push he)
  wp_bin (.bool ((1#32).ult 1#32))
  refine wp_cond rfl hb rfl rfl rfl fun d st hd => ?_
  have hb : prog.block? d.label = some prog.blocks[7] := by rw [hd]; rfl
  wp_label
  refine wp_index rfl hb rfl rfl rfl rfl ?_
  rw [hI]
  refine wp_out rfl hb rfl rfl i rfl rfl (by simp [toothOutInit]; exact hi) ?_
  refine wp_goto rfl hb rfl rfl fun d st hd => ?_
  have hb : prog.block? d.label = some prog.blocks[8] := by rw [hd]; rfl
  wp_label
  refine .term rfl hb rfl rfl (.halt rfl (.store fun hG => ?_))
  rcases hG with ⟨⟨⟨⟨⟨⟨_, hk⟩, hx0⟩, hy0⟩, hx1⟩, hy1⟩, hrgba⟩
  simp only [nextAcc, hit, kEq, inX, inY, px, py, I0, hIeq, toothPixel]
  rw [hk, hx0, hy0, hx1, hy1, hrgba]
  rfl

theorem tooth_wordMap :
    WordMap entry 1 toothPush toothCmd1 toothOutInit (fun i => some (toothPixel i)) where
  row := ⟨64, rfl⟩
  numbers := by decide
  steady := show Verify.steady prog = true by decide +kernel
  barriers := show fullBarriers prog = true by decide +kernel
  alone := show noCollectives prog = true by decide +kernel
  room i _ hi _ := by simp [toothOutInit]; exact hi
  lane i hi := ⟨79, tooth_lane_wp hi⟩

/-- **`#tooth` Theorem — Unclipped Mutated Shader Violates Trusted System Chrome Integrity**:
    On an inhabited 1-workgroup 32-lane subgroup dispatch with `chromeHeight = 2` and `chromeBannerRgba = 0xFF112233`,
    the mutated unclipped shader `sinter_tile_fine_raster_unclipped_tooth.spv` allows untrusted vat command
    `solidRect (0, 0, 8, 8, 0xFF0000FF)` to overwrite pixel `i = 0` (`py = 0 < 2`) inside the reserved
    trusted system-chrome band (`R.out (outAt 0) = word 0xFF0000FF#32 ≠ word (0xFF112233#32 ||| 0xFF000000#32)`). -/
theorem tooth_unclipped_shader_violates_chrome_integrity (pol : SimtStepPolicy) :
    let D := entry.dispatch 1 32 (mapMem toothPush toothCmd1 toothOutInit)
    CompilesTo words entry ∧
    (∃ R ex, VulkanDispatchExec pol D R ex) ∧
    ∀ (R : D.Runs) (ex : Memory.Exec), VulkanDispatchExec pol D R ex →
      0 / (8#32).toNat < (2#32).toNat ∧
      R.out (outAt 0) = word 0xFF0000FF#32 ∧
      R.out (outAt 0) ≠ word (0xFF112233#32 ||| 0xFF000000#32) := by
  refine ⟨binary, tooth_wordMap.inhabited 32 pol, fun R ex he => ⟨by decide, ?_, ?_⟩⟩
  · exact ((tooth_wordMap.verified 32).2 he).2.2 (by decide) 0 0xFF0000FF#32 (by decide) (by decide +kernel)
  · rw [((tooth_wordMap.verified 32).2 he).2.2 (by decide) 0 0xFF0000FF#32 (by decide) (by decide +kernel)]
    decide

#leanspv_verify_axioms binary
#leanspv_verify_axioms tooth_wordMap
#leanspv_verify_axioms tooth_unclipped_shader_violates_chrome_integrity

end SinterTileFineRasterTooth

end Sinter.Ui.SpvProofs
