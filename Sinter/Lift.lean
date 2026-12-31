/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Core.IsleCodec
import Sinter.MegaGhidra.Native
import Sinter.MegaGhidra.SbpfDecode
import Trjitt.ElfReloc
import Sinter.MegaGhidra.Pretty

/-! Lift an exact byte window. Container offsets are relative to the code
section. Sinter's sectionless ELF images have a single executable PT_LOAD. -/
set_option autoImplicit false
namespace Sinter.Lift
open Sinter.Core Sinter.Core.Isle Sinter.Ir Sinter.Ir.Slab Sinter.MegaGhidra

private structure Options where
  arch : Option ISA := none
  offset : Option Nat := none
  len : Option Nat := none
  roundtrip : Bool := false

private def options : List String → Options → Option Options
  | [], o => some o
  | "--arch" :: a :: xs, o => do
    guard o.arch.isNone
    let arch ← match a with
      | "arm64" => some ISA.arm64
      | "sbpf" => some ISA.sbpf
      | "x86_64" => some ISA.x64
      | _ => none
    options xs { o with arch := some arch }
  | "--offset" :: n :: xs, o => do
    guard o.offset.isNone
    options xs { o with offset := some (← n.toNat?) }
  | "--len" :: n :: xs, o => do
    guard o.len.isNone
    options xs { o with len := some (← n.toNat?) }
  | "--roundtrip" :: xs, o => do
    guard (!o.roundtrip)
    options xs { o with roundtrip := true }
  | _, _ => none

private def hex (s : String) : Option ByteArray := do
  let s := if s.startsWith "0x" || s.startsWith "0X" then (s.drop 2).toString else s
  let mut bytes := ByteArray.empty
  let mut hi := none
  for c in s.toList do
    if c.isWhitespace then continue
    let v ← if c.isDigit then some (c.toNat - 48)
      else if 'a' ≤ c.toLower && c.toLower ≤ 'f' then some (c.toLower.toNat - 87)
      else none
    match hi with
    | none => hi := some v
    | some h => bytes := bytes.push (16*h + v).toUInt8; hi := none
  guard (hi.isNone && bytes.size > 0)
  return bytes

private def u16 (b : ByteArray) (i : Nat) := (baReadU16LE b i).toNat
private def u32 (b : ByteArray) (i : Nat) := (baReadU32LE b i).toNat
private def u64 (b : ByteArray) (i : Nat) := (baReadU64LE b i).toNat

private def readSlice (b : ByteArray) (off size : Nat) : Option ByteArray := do
  guard (size > 0 && off + size ≤ b.size)
  return b.extract off (off + size)

private def named (b : ByteArray) (pos : Nat) (s : String) :=
  let n := s.toUTF8.size
  pos + n < b.size && b.extract pos (pos + n) == s.toUTF8 && b[pos+n]! == 0

private def elf (b : ByteArray) (hasOffset : Bool) : Option (ISA × ByteArray) := do
  guard (b.size ≥ 64 && b[4]! == 2 && b[5]! == 1 && b[6]! == 1)
  if u16 b 18 == 247 || u16 b 18 == 263 then
    let .ok img := Trjitt.ElfReloc.loadRelocatedElf b | none
    guard (img.eFlags == 3)
    let start := if hasOffset then 0 else 8 * img.entryPc
    return (.sbpf,← readSlice img.text start (img.text.size - start))
  let arch ← match u16 b 18 with
    | 62 => some ISA.x64
    | 183 => some ISA.arm64
    | _ => none
  let sh := u64 b 40
  let stride := u16 b 58
  let count := u16 b 60
  if sh != 0 then
    let id := u16 b 62
    guard (stride ≥ 64 && id < count && sh + stride*count ≤ b.size)
    let hdr := sh + stride*id
    let names ← readSlice b (u64 b (hdr+24)) (u64 b (hdr+32))
    for i in [:count] do
      let h := sh + stride*i
      if named names (u32 b h) ".text" then
        guard (u32 b (h+4) == 1 && u64 b (h+8) &&& 4 != 0)
        return (arch, ← readSlice b (u64 b (h+24)) (u64 b (h+32)))
    none
  else
    let start := u64 b 32
    let width := u16 b 54
    let n := u16 b 56
    guard (count == 0 && width ≥ 56 && start + n*width ≤ b.size)
    let mut found := none
    for i in [:n] do
      let h := start + i*width
      if u32 b h == 1 && u32 b (h+4) &&& 1 != 0 then
        guard found.isNone
        found := some (← readSlice b (u64 b (h+8)) (u64 b (h+32)))
    return (arch, ← found)

private def macho (b : ByteArray) : Option (ISA × ByteArray) := do
  guard (b.size ≥ 32)
  let arch ← match u32 b 4 with
    | 0x0100000c => some ISA.arm64
    | 0x01000007 => some ISA.x64
    | _ => none
  let stop := 32 + u32 b 20
  let mut h := 32
  let mut found := none
  guard (stop ≤ b.size)
  for _ in [:u32 b 16] do
    guard (h+8 ≤ stop)
    let size := u32 b (h+4)
    guard (size ≥ 8 && h+size ≤ stop)
    if u32 b h == 0x19 then
      guard (size ≥ 72)
      let n := u32 b (h+64)
      guard (72+80*n ≤ size)
      for j in [:n] do
        let s := h+72+80*j
        if named b s "__text" && named b (s+16) "__TEXT" then
          guard (found.isNone && (u32 b (s+64) &&& 255) == 0)
          found := some (← readSlice b (u32 b (s+48)) (u64 b (s+40)))
    h := h + size
  guard (h == stop)
  return (arch, ← found)

private def window (b : ByteArray) (o : Options) : Option (ISA × List UInt8) := do
  let (arch,code) ← match u32 b 0 with
    | 0x464c457f => elf b o.offset.isSome
    | 0xfeedfacf => macho b
    | _ => some (o.arch.getD .x64,b)
  guard (o.arch.all (· == arch))
  let off := o.offset.getD 0
  let len := o.len.getD (code.size - off)
  guard (arch != .arm64 || (off % 4 == 0 && len % 4 == 0))
  guard (arch != .sbpf || (off % 8 == 0 && len % 8 == 0))
  return (arch,(← readSlice code off len).data.toList)

/-- The scalar projection stops at the indexed address. Include the memory
    effect explicitly, with distinct data and token registers. -/
def region (d : ExprDAG) : Option SRegion := do
  match d with
  | .heap w disp => return access w disp
  | .indexed w _ _ disp =>
    return .seq (← d.region?) (.effect (if w then .sliceStore .w64 7 0 3 2 6 disp
      else .sliceLoad .w64 true 2 0 3 6 disp))
  | .adjacent w a b =>
    if w then
      return .seq (.effect (.sliceStore .w64 5 0 0 1 4 a.toNat.toUInt32))
        (.effect (.sliceStore .w64 6 0 0 2 5 b.toNat.toUInt32))
    return .seq (.effect (.sliceLoad .w64 true 1 0 0 4 a.toNat.toUInt32))
      (.effect (.sliceLoad .w64 true 2 0 0 4 b.toNat.toUInt32))
  | _ => d.region?

private def render : SRegion → String
  | .step (.set a) => s!"step (set {reprStr (a.expr.slot a.dst)})"
  | .seq a b => s!"seq ({render a}) ({render b})"
  | .branch c y n outs => s!"branch {c} ({render y}) ({render n}) {reprStr outs}"
  | .effect sl => s!"effect ({reprStr sl})"
  | .step (.edge e) => s!"edge {e.target}"
  | .join h a b => s!"join {h} ({render a}) ({render b})"
  | .loop h _ _ b _ => s!"loop {h} ({render b})"
  | .counted l => s!"counted {reprStr l}"
  | .packed p => s!"packed {reprStr p}"
  | .letVal e b => s!"letVal {reprStr (e.slot 0)} ({render b})"
  | .switch .. => "switch"
  | .linear .. => "linear"
  | .cfg => "cfg"

private def assembly (a : Arch) (op : Op) : String :=
  let arm := a == .arm64
  let cc := fun c => match c with
    | CondCode.ult => if arm then "lo" else "b"
    | .eq => if arm then "eq" else "e"
    | .ne => "ne"
  let mem := fun (w : Bool) (d : Nat) =>
    if arm then s!"add x13, x16, x1\n{if w then "str" else "ldr"} x2, [x13, #{d}]"
    else if w then s!"mov [r11+rbx+{d}], r12" else s!"mov r12, [r11+rbx+{d}]"
  match op with
  | .header w => mem w 0
  | .field w => mem w 8
  | .array w =>
    if arm then s!"add x13, x1, x3, lsl #3\n{if w then "str" else "ldr"} x2, [x13, #24]"
    else if w then "mov [rbx+rsi*8+24], r12" else "mov r12, [rbx+rsi*8+24]"
  | .pair w => s!"{if w then "stp" else "ldp"} x2, x3, [x1, #8]"
  | .select c => if arm then s!"cmp x1, x3\ncsel x4, x2, x4, {cc c}"
                  else s!"cmp rax, rcx\ncmov{cc c} rbx, rdx"
  | .branch c => if arm then s!"cmp x1, x3\nb.{cc c} +8" else s!"cmp rax, rcx\nj{cc c} +4"
  | .zeroBranch => if arm then "cbz x1, +8" else "test rax, rax\njz +4"
  | .tagBranch => if arm then "tst x1, #1\nb.ne +8" else "test al, 1\njnz +4"
  | .divide rem =>
    if arm then "movz x2, #0xaaab\nmovk x2, #0xaaaa, lsl #16\nmul x2, x2, x1\nadd x2, xzr, x2, lsr #33" ++
      (if rem then "\nadd x13, x2, x2, lsl #1\nsub x2, x1, x13" else "") ++ "\nrequires x1 < 2^32"
    else (if rem then "mov rcx, rax\n" else "") ++ "mov rdx, 0xaaaaaaaaaaaaaaab\nmul rdx\nshr rdx, 1" ++
      (if rem then "\nlea rdx, [rdx+rdx*2]\nsub rcx, rdx" else "")

private def whole (a : ISA) (bs : List UInt8) (source : Bool) : IO UInt32 := do
  let b := ByteArray.mk bs.toArray
  let g ← match (if a == .sbpf then Sbpf.liftBytes b else Native.lift a b) with
    | .ok g => pure g
    | .error msg => IO.eprintln s!"unrecognized function ({msg})"; return 1
  if source then
    let some code := prettyDecompileLean g | IO.eprintln "unsupported source form"; return 1
    IO.print code
  else
    IO.println s!"{reprStr a} {bs.length} bytes {g.func.blocks.size} blocks"
    IO.println s!"SRegion.{render g.region}"
    if !(escapes (liftFunc g.func)).isEmpty then
      IO.println "dispatch on blkId"
      for i in [:g.func.blocks.size] do
        IO.println s!"block {i} ({render (block g.func i.toUInt16)})"
  return 0

def run (args : List String) (source := false) : IO UInt32 := do
  let input :: rest := args | IO.eprintln "sinterc lift requires a file or hex bytes"; return 2
  let some o := options rest {} | IO.eprintln "invalid lift options"; return 2
  if source && o.roundtrip then IO.eprintln "--roundtrip applies to Isle lift windows"; return 2
  let some bytes ← (try
      if ← System.FilePath.pathExists input then pure (some (← IO.FS.readBinFile input))
      else pure (hex input)
    catch _ => pure (hex input)) | IO.eprintln "cannot read input or parse hex bytes"; return 2
  let some (a,bs) := window bytes o | IO.eprintln "invalid code section, architecture or window"; return 2
  if source || a == .sbpf then
    if o.roundtrip then IO.eprintln "unrecognized Isle window"; return 1
    return ← whole a bs source
  let arch := if a == .arm64 then Arch.arm64 else Arch.x64
  let some dag := inverse arch bs catalogue |
    if o.roundtrip then IO.eprintln "unrecognized Isle window"; return 1
    return ← whole a bs false
  let a := arch
  let some op := recognize dag | return 1
  let some ir := region dag | return 1
  IO.println s!"{if a == .x64 then "x86_64" else "arm64"} {bs.length} bytes\n{assembly a op}"
  IO.println s!"SRegion.{render ir}"
  if o.roundtrip then
    let some code := compile a dag | return 1
    unless code == bs && inverse a code catalogue == some dag do
      IO.eprintln "roundtrip mismatch"
      return 1
    IO.println "roundtrip OK (inverse_compile, byte exact)"
  return 0
end Sinter.Lift
