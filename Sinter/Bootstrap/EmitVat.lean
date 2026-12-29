/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Vat.CompiledVatKernel
import Sinter.Bootstrap.WitnessText

/-! Emit the two standalone images and the same little-endian input scene
for both native gates. Only the Lean emitter constructs handles and scenes. -/

set_option autoImplicit false

open Sinter.Ir Sinter.Backend Sinter.Cert Sinter.Vat Sinter.Vat.Compiled Sinter.Ui
open Sinter.Object.Elf64Host Sinter.Object.MachO64Host
open Trjitt.FastByteSlab
open Sinter.Bootstrap.WitnessText

/-- Recheck the byte literals against the imported program, independently
of both emitters and without trusting an extra serialized copy of the IR. -/
private def certificate (x : ByteArray) (xw : X64.X64ModWitness)
    (a : ByteArray) (aw : Arm64.Arm64ModWitness) : String :=
  String.intercalate "\n" [
    "/- SPDX-License-Identifier: AGPL-3.0-only -/",
    "import Sinter.Vat.CompiledVatKernel",
    "set_option maxRecDepth 262144",
    "set_option maxHeartbeats 24000000",
    "set_option Elab.async false",
    "namespace Sinter.Vat.Compiled",
    "open Sinter.Ir Sinter.Backend Sinter.Cert",
    "def xCode : ByteArray := " ++ fmtByteArray x,
    "def xWitness : X64.X64ModWitness := " ++ fmtX64Witness xw,
    "def aCode : ByteArray := " ++ fmtByteArray a,
    "def aWitness : Arm64.Arm64ModWitness := " ++ fmtArm64Witness aw,
    "theorem vat_x64_cert : checkNativeModuleX64 vatModule xCode xWitness = true := by decide +kernel",
    "#trjitt_verify_axioms vat_x64_cert",
    "theorem vat_arm64_cert : checkNativeModuleArm64 vatModule aCode aWitness = true := by decide +kernel",
    "#trjitt_verify_axioms vat_arm64_cert",
    "end Sinter.Vat.Compiled", ""]

private def zeros (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0)

private def handle (r : UInt32) (gen : UInt16 := 5) (arena : UInt8 := 3) : UInt64 :=
  CapHandle.pack ⟨arena, rightRead ||| rightWriteLayout, gen, r⟩

private def masks : IO ByteArray := do
  let some b ← pure (MembraneBank.init64.deriveChild 2 1 0)
    | throw (IO.userError "cannot create parent")
  let some child := b.deriveChild 3 2 0
    | throw (IO.userError "cannot create descendant")
  return ByteArray.mk (child.ancMask.toList.flatMap Sinter.Object.Elf64Host.u64Bytes).toArray

/-- 100 trees. The first 24 groups in each tree have 19 leaves each,
the last one has 18. The ring entries name the actual groups they may edit.
Row 1 uses the derived membrane, independently revocable through ancestor 1. -/
private def scene : IO (Array ByteArray) := do
  let n := 50000
  let mut gen := zeros (2*n)
  let mut flags := zeros (4*n)
  let mut parents := zeros (4*n)
  let mut ordinals := zeros (4*n)
  let mut styles := zeros (4*n)
  let mut vats := zeros (256*100)
  for v in [0:100] do
    let base := v * 500
    vats := baWriteU32LE vats (v*256) (v*13).toUInt32
    vats := baWriteU32LE vats (v*256+4) 1
    for g in [0:25] do
      vats := baWriteU64LE vats (v*256+8+g*8) (handle (base+1+20*g).toUInt32)
    for k in [0:500] do
      let r := base + k
      let group := (k-1)/20
      let child := (k-1)%20
      let root := k == 0
      let container := child == 0
      let par := if root then noNodeU32 else if container then base.toUInt32
        else (base + 1 + 20*group).toUInt32
      let ordinal := if container then group else child-1
      let style : FlexStyle := if root then ⟨v%2 == 0, 1, 1, 240, 180⟩
        else if container then ⟨v%2 != 0, 2, 1, 12, 8⟩ else ⟨false, 0, 0, 5, 6⟩
      parents := baWriteU32LE parents (4*r) par
      ordinals := baWriteU32LE ordinals (4*r) ordinal.toUInt32
      styles := baWriteU32LE styles (4*r) style.pack
      gen := baWriteU16LE gen (2*r) 5
      flags := baWriteU32LE flags (4*r) (liveRowBit ||| (if root then dirtyLayoutBit else 0))
  return #[(zeros 32).set! 8 3, gen, flags, (zeros n).set! 1 3, ← masks, zeros (32*n),
    parents, ordinals, styles, zeros (16*n), zeros n, vats]

private def put64 (b : ByteArray) (x : UInt64) : ByteArray :=
  (Sinter.Object.Elf64Host.u64Bytes x).foldl ByteArray.push b

private def writeFixture (file : String) (cols : Array ByteArray) : IO Unit := do
  let mut b := ByteArray.empty
  for x in [handle 1, handle 1 4, handle 1 5 4, handle 50000] do
    b := put64 b x
  for col in cols do
    b := put64 b col.size.toUInt64 ++ col
  IO.FS.writeBinFile file b

private def boxAt (b : ByteArray) (r : Nat) : BoxF32x4 :=
  let i := 16*r
  ⟨baReadU32LE b i, baReadU32LE b (i+4), baReadU32LE b (i+8), baReadU32LE b (i+12)⟩

/-- Independently replay the admitted edit with the linked-sibling layout
specification. This checks cached boxes as well as the two changed rows. -/
private def checkLayout (inputs : Array ByteArray) (post : Array ArenaView) : IO Unit := do
  let rows := [0, 1, 2, 3]
  let styles := (rows.map fun i => baReadU32LE inputs[8]! (4*i)).toArray
  let a : SoaSceneArena := { SoaSceneArena.withCapacity 3 4 with
    parent_u32 := #[noNodeU32, 0, 1, 0]
    first_child_u32 := #[1, 2, noNodeU32, noNodeU32]
    next_sib_u32 := #[noNodeU32, 3, noNodeU32, noNodeU32]
    flags_dirty_u32 := #[liveRowBit, liveRowBit ||| dirtyLayoutBit, liveRowBit,
                         liveRowBit ||| dirtyPaintBit]
    style_u32 := styles.set! 1 { FlexStyle.unpack styles[1]! with pad := 1 }.pack
    box_f32x4 := (rows.map (boxAt inputs[9]!)).toArray }
  let expected := layoutDirtyConeSoa a 32
  for r in rows do
    unless boxAt post[9]!.bytes r == expected.box_f32x4[r]! do
      throw (IO.userError s!"Flexbox mismatch on row {r}")
  for i in [0:3] do
    let y := expected.box_f32x4[i+1]!.yBits
    unless baReadU32LE post[5]!.bytes (32*i+8) == max y 32 do
      throw (IO.userError s!"unsafe y0 in command {i}")

/-- Compare a native step to the evaluator on a small live cone and a hostile
cached paint-only row crossing the chrome band. Store all post-state bytes. -/
private def writeOracle (file : String) (cols : Array ByteArray) : IO Unit := do
  let mut inputs := #[]
  let mut views := #[]
  let sizes := #[32, 8, 16, 4, 512, 128, 16, 16, 16, 64, 4, 256]
  for i in [0:sizes.size] do
    let n := sizes[i]!
    let mut col := cols[i]!.extract 0 n
    -- Row 0 is cached. Phase 25 selects group 1, row 2 inherits.
    -- Row 3 paints from an untrusted cached box with y0 = 0.
    if i == 11 then col := baWriteU32LE col 0 24
    if i == 2 then
      col := baWriteU32LE col 0 liveRowBit
      col := baWriteU32LE col 12 (liveRowBit ||| dirtyPaintBit)
    if i == 6 then col := baWriteU32LE col 12 0
    if i == 9 then col := baWriteU32LE (baWriteU32LE col 56 64) 60 48
    inputs := inputs.push col
    views := views.push ({
        basePtr := 0, maskPow2Minus1 := (n-1).toUInt64,
        byteLen := n.toUInt64, bytes := col ++ zeros 16 } : ArenaView)
  let some (.returned count post _) := evalModule 2048 { vatModule with entryFunc := 3 } [1,4,32] views
    | throw (IO.userError "vat IR oracle failed")
  unless count == 3 && baReadU32LE post[5]!.bytes 72 == 32 &&
      post[10]!.bytes.get! 2 == 1 && post[10]!.bytes.get! 3 == 0 do
    throw (IO.userError "unexpected damage cone or unsafe command")
  checkLayout inputs post
  writeFixture file inputs
  let mut expected := put64 ByteArray.empty count
  for v in post do expected := expected ++ v.bytes.extract 0 v.byteLen.toNat
  IO.FS.writeBinFile (file ++ ".expected") expected

def main (args : List String) : IO UInt32 := do
  let out := args.headD "."
  IO.FS.createDirAll out
  let m := vatModule
  unless checkModuleWf m && checkObserveBounded tickFunc 64 do
    throw (IO.userError "vat module or observation bounds rejected")
  let some (x, xw) := X64.emitModuleX64 m | throw (IO.userError "x64 emission failed")
  let some (a, aw) := Arm64.emitModuleArm64 m | throw (IO.userError "arm64 emission failed")
  let ids := [0, 1, 3]
  let elf : List ElfExport := ids.map fun i =>
    let start := xw.funcs[i]!.entryOff
    let stop := (xw.funcs[i+1]?.map (·.entryOff)).getD x.size
    { name := m.funcs[i]!.name, codeOff := start, size := stop - start }
  let mac : List MachOExport := ids.map fun i =>
    { name := m.funcs[i]!.name, codeOff := aw.funcs[i]!.entryOff }
  let so := writeHostElf64So elf x
  let dylib := writeHostMachO64Dylib "@rpath/libsinter_vat.dylib" mac a
  -- Check the actual text slices, including the internal clamp procedure.
  unless checkStandaloneHostElf64 so &&
      checkNativeModuleX64 m (so.extract 4096 (4096 + x.size)) xw do
    throw (IO.userError "ELF image or native certificate rejected")
  unless checkStandaloneMachO64 dylib &&
      checkNativeModuleArm64 m (dylib.extract defaultCodeStart (defaultCodeStart + a.size)) aw do
    throw (IO.userError "Mach-O image or native certificate rejected")
  unless xw.observeTable.size == 4 && aw.observeTable.size == 4 do
    throw (IO.userError "missing observation records")
  IO.FS.writeFile (out ++ "/VatCert.lean") (certificate x xw a aw)
  let cols ← scene
  writeFixture (out ++ "/vat.scene") cols
  writeFixture (out ++ "/vat.slice") (cols.set! 0 (baWriteU32LE cols[0]! 12 8))
  writeOracle (out ++ "/vat.small") cols
  for (name, bytes) in [("libsinter_vat.so", so), ("libsinter_vat.dylib", dylib)] do
    let file := out ++ "/" ++ name
    IO.FS.writeBinFile file bytes
    unless (← IO.FS.readBinFile file) == bytes do throw (IO.userError "image readback mismatch")
    IO.println s!"CERTIFIED {name} {bytes.size} bytes"
  IO.println s!"x86-64 {x.size} bytes, ARM64 {a.size} bytes, 4 ObservePts, IR oracle passed"
  return 0
