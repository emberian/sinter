/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.Elf64Host
import Sinter.Object.MachO64Host

/-! File-relative symbol metadata. Function ranges are relative to the
first byte of the supplied text, even when the header shares its mapping.
ELF debug sections can follow the last loadable segment. -/
set_option autoImplicit false
namespace Sinter.Object.DebugSym
open Sinter.Backend

abbrev Symbols := Array (String × UInt64 × UInt64)

/-- Witnesses record external entries, including any heap ABI bridge.
Folding redirects private entries to earlier code. Keep the witness order
for export lookup and give aliases the same complete physical range. -/
def procedures (m : Ir.SinterModule) (offsets : Array Nat) (size : Nat)
    (origin := 0) (mach := false) : Symbols := Id.run do
  let mut ends : Std.HashMap Nat Nat := {}
  let mut stop := size
  for off in offsets.qsort (· > ·) do
    if off < stop then
      ends := ends.insert off stop
      stop := off
  return m.funcs.mapIdx fun i f =>
    let off := offsets[i]!
    let stop := ends.getD off size
    let name := if f.name.isEmpty then s!"proc_{i}" else f.name
    (if mach then "_" ++ name else name, (origin+off).toUInt64, (stop-off).toUInt64)

def align (a n : Nat) := (n + a - 1) / a * a

def u32 (b : ByteArray) (i : Nat) := (CodeBuf.readU32LE b i).toNat
def u64 (b : ByteArray) (i : Nat) := u32 b i + 2^32 * u32 b (i+4)

private def ordered (last : UInt64) : List (String × UInt64 × UInt64) → Bool
  | [] => true
  | (_,x,_)::rest => last ≤ x && ordered x rest

/-- Sort by address before testing intersections. Do all interval arithmetic
in Nat, including the end of the last symbol in the address space. -/
def validRanges (xs : Symbols) (addr size : Nat) : Bool := Id.run do
  if addr + size > 2^64 then return false
  let mut start := 0
  let mut stop := 0
  let ys := xs.toList
  let sorted := if ordered 0 ys then ys else ys.mergeSort (fun a b => a.2.1 ≤ b.2.1)
  for (name, off, len) in sorted do
    if name.isEmpty || name.toList.contains '\x00' || len == 0 then return false
    -- Only exact aliases may intersect.
    let finish := off.toNat + len.toNat
    if off.toNat < stop && (off.toNat != start || finish != stop) then return false
    start := off.toNat
    stop := finish
    if stop > size then return false
  return true

private def tables (mach : Bool) (xs : Symbols) (addr size : Nat)
    (initialNames : ByteArray := ByteArray.empty.push 0) : Option (ByteArray × ByteArray) := do
  guard (validRanges xs addr size && xs.size < 2^32 && initialNames.size < 2^32)
  let mut rows := (CodeBuf.empty (24 * (1+xs.size))).zeros (if mach then 0 else 24)
  let mut names : CodeBuf := {bytes := initialNames}
  -- Instantiations often share a source name. Preserve all symbol
  -- records but let their string indices refer to the same UTF-8 bytes.
  let mut indices : Std.HashMap String UInt32 := {}
  for (name,off,len) in xs do
    let index := indices.getD name names.size.toUInt32
    if index.toNat == names.size then
      indices := indices.insert name index
      names := (names.put name.toUTF8).push8 0
      guard (names.size < 2^32)
    rows := rows.pushU32LE index
    let pc := (addr + off.toNat).toUInt64
    if mach then
      -- N_SECT, section one. Keep private procedures out of dyld exports.
      rows := rows.push2 14 1 |>.pushU16LE 0 |>.pushU64LE pc
    else
      -- STB_GLOBAL | STT_FUNC, default visibility, shndx = .text
      rows := rows.push2 18 0 |>.pushU16LE 1 |>.pushU64LE pc |>.pushU64LE len
  return (rows.bytes, names.bytes)

/-- Names from the input cone, with one-based module declaration
ordinals. Sinter's compacted inputs do not require source text. -/
abbrev Sources := Std.HashMap String (String × Nat)

structure LineRow where
  pc : Nat
  size : Nat
  path : String
  line : Nat
  deriving Inhabited

/-- All operands here are at most 64 bits. The signed form uses
Euclidean division so a negative delta sign-extends. -/
def leb (b : CodeBuf) (value : Int) (signed := false) : CodeBuf := Id.run do
  let mut b := b
  let mut n := value
  for _ in [:10] do
    let lo := (n % 128).toNat.toUInt8
    if (if signed then -64 ≤ n && n < 64 else 0 ≤ n && n < 128) then
      return b.push8 lo
    b := b.push8 (lo ||| 128)
    n := n / 128
  return b

/-- A single DW_TAG_compile_unit with DW_AT_stmt_list (sec_offset),
low_pc (addr), high_pc (data4 offset) and name (string). BFD needs a
compilation unit to discover the line table. Function names live in
the ordinary ELF symbol table, including exact aliases. -/
def debugAbbrev : ByteArray := ⟨#[1,0x11,0, 0x10,0x17, 0x11,1, 0x12,6, 3,8, 0,0,0]⟩

def debugInfo (addr size : Nat) : ByteArray :=
  let b := (CodeBuf.empty 48).pushU32LE 0 |>.pushU16LE 4 |>.pushU32LE 0 |>.push2 8 1
    |>.pushU32LE 0 |>.pushU64LE addr.toUInt64 |>.pushU32LE size.toUInt32
    |>.put "Sinter".toUTF8 |>.push8 0
  (b.patchU32LE 0 (b.size-4).toUInt32).bytes

private def endSequence (b : CodeBuf) (n : Nat) :=
  (leb (b.push8 2) n).push3 0 1 1

/-- DWARF v4. Intern paths, use a single sequence for adjacent ranges
and close the sequence at each gap. The exclusive high PC never leaks
a source row into the following padding. -/
def debugLine (rows : Array LineRow) : Option ByteArray := do
  guard (!rows.isEmpty)
  let mut files : Std.HashMap String Nat := {}
  let mut b := (CodeBuf.empty (64 + 6*rows.size)).pushU32LE 0 |>.pushU16LE 4 |>.pushU32LE 0
    |>.put ⟨#[1,1,1,251,14,13, 0,1,1,1,1,0,0,0,1,0,0,1, 0]⟩
  for r in rows do
    unless files.contains r.path do
      guard (!r.path.isEmpty && !r.path.toList.contains '\x00')
      files := files.insert r.path (files.size+1)
      b := b.put r.path.toUTF8 |>.push4 0 0 0 0
  b := b.push8 0
  b := b.patchU32LE 6 (b.size-10).toUInt32
  let mut file := 1
  let mut line := 1
  let mut span := 0
  let mut stop := 0
  for r in rows do
    guard (stop ≤ r.pc && 0 < r.size && r.pc+r.size < 2^64 && 0 < r.line && r.line < 2^31)
    if span == 0 || stop != r.pc then
      if span != 0 then b := endSequence b span
      b := b.push3 0 9 2 |>.pushU64LE r.pc.toUInt64
      file := 1
      line := 1
    else
      b := leb (b.push8 2) span
    let next ← files[r.path]?
    if file != next then b := leb (b.push8 4) next
    let delta := (r.line : Int) - line
    if -5 ≤ delta && delta ≤ 8 then
      b := b.push8 (delta+18).toNat.toUInt8
    else
      b := (leb (b.push8 3) delta true).push8 1
    file := next
    line := r.line
    span := r.size
    stop := r.pc + r.size
  b := endSequence b span
  guard (b.size < 0xfffffff0)
  return (b.patchU32LE 0 (b.size-4).toUInt32).bytes

def shdr (b : CodeBuf) (name kind flags addr off size link info alignment stride : Nat) :=
  b.pushU32LE name.toUInt32 |>.pushU32LE kind.toUInt32 |>.pushU64LE flags.toUInt64
    |>.pushU64LE addr.toUInt64 |>.pushU64LE off.toUInt64 |>.pushU64LE size.toUInt64
    |>.pushU32LE link.toUInt32 |>.pushU32LE info.toUInt32
    |>.pushU64LE alignment.toUInt64 |>.pushU64LE stride.toUInt64

private def buildElf (xs : Symbols) (img : ByteArray) (off addr size : Nat)
    (host := false) : Option ByteArray := do
  guard (64 ≤ img.size && u32 img 0 == 0x464c457f && u64 img 40 == 0 &&
    64 ≤ off && off + size ≤ img.size)
  let (rows,names) ← tables false xs addr size
  let labels := ("\x00.text\x00.symtab\x00.strtab\x00.shstrtab\x00" ++
    if host then ".hash\x00.dynsym\x00.dynstr\x00.dynamic\x00" else "").toUTF8
  let count : Nat := if host then 9 else 5
  let sy := align 8 img.size
  let st := sy + rows.size
  let sh := st + names.size
  let pos := align 8 (sh + labels.size)
  guard (pos + 64*count < 2^32)
  let b := ({bytes := img} : CodeBuf).patchU32LE 40 pos.toUInt32
    |>.patchU32LE 58 (64 + count.toUInt32 * 65536)
  let b := ({b with bytes := (b.bytes.set! 62 4).set! 63 0} : CodeBuf).padTo sy
    |>.put rows |>.put names |>.put labels |>.padTo pos |>.zeros 64
  let b := shdr b 1 1 6 addr off size 0 0 1 0
  let b := shdr b 7 2 0 0 sy rows.size 3 1 8 24
  let b := shdr b 15 3 0 0 st names.size 0 0 1 0
  let b := shdr b 23 3 0 0 sh labels.size 0 0 1 0
  if !host then return b.bytes
  -- Describe the existing PT_DYNAMIC entries and their tables. No
  -- extra dynamic symbols, loader commands or mapped bytes are needed.
  let dyn := u64 img 240
  guard (dyn + 96 == img.size && u64 img (dyn+8) == 352)
  let str := u64 img (dyn+24)
  let sym := u64 img (dyn+40)
  let len := u64 img (dyn+56)
  let hashSize := 12 + 4 * u32 img 356
  guard (352 + hashSize ≤ sym && sym ≤ str && str + len ≤ off)
  let b := shdr b 33 5 2 352 352 hashSize 6 0 4 4
  let b := shdr b 39 11 2 sym sym (str-sym) 7 1 8 24
  let b := shdr b 47 3 2 str str len 0 0 1 0
  return (shdr b 55 6 3 dyn dyn 96 7 0 8 16).bytes

/-- Re-read the serialized ELF fields, including sh_link and the string
section extents. A section offset is never interpreted as a virtual PC. -/
def elfBounds (b : ByteArray) (n off addr size : Nat) (host := false) : Bool :=
  let count := if host then 9 else 5
  let p := u64 b 40
  let t := p + 64
  let s := p + 128
  let a := p + 192
  let h := p + 256
  u32 b 58 == 64 + count * 65536 && u32 b 60 == count + 4 * 65536 &&
    p % 8 == 0 && p + 64*count == b.size &&
    u32 b (t+4) == 1 && u64 b (t+16) == addr && u64 b (t+24) == off &&
    u64 b (t+32) == size && off + size ≤ u64 b (s+24) &&
    u32 b (s+4) == 2 && u32 b (s+40) == 3 && u32 b (s+44) == 1 &&
    u64 b (s+56) == 24 && u64 b (s+32) == 24*(n+1) &&
    u64 b (s+24) + 24*(n+1) == u64 b (a+24) && u32 b (a+4) == 3 &&
    u64 b (a+24) + u64 b (a+32) == u64 b (h+24) && u32 b (h+4) == 3 &&
    u64 b (h+24) + u64 b (h+32) ≤ p

def emitElf64Symtab (xs : Symbols) (img : ByteArray) (off addr size : Nat) :=
  (buildElf xs img off addr size).filter (elfBounds · xs.size off addr size)

theorem emitElf64Symtab_bounds {xs : Symbols} {img b : ByteArray} {off addr size : Nat}
    (h : emitElf64Symtab xs img off addr size = some b) :
    elfBounds b xs.size off addr size = true ∧ u64 b 40 + 320 = b.size ∧
    u64 b (u64 b 40 + 128 + 24) + 24*(xs.size+1) = u64 b (u64 b 40 + 192 + 24) := by
  have w := (Option.filter_eq_some_iff.mp h).2
  refine ⟨w, ?_⟩
  simp only [elfBounds, Bool.false_eq_true, ↓reduceIte, Nat.reduceMul, Bool.and_eq_true, beq_iff_eq] at w
  grind

theorem elf_entry_extent {xs : Symbols} {img b : ByteArray} {off addr size i : Nat}
    (h : emitElf64Symtab xs img off addr size = some b) (hi : i < xs.size) :
    let sym := u64 b (u64 b 40 + 128 + 24)
    let str := u64 b (u64 b 40 + 192 + 24)
    sym + 24*(i+1) + 24 ≤ str ∧ str ≤ b.size := by
  obtain ⟨ok,_,_⟩ := emitElf64Symtab_bounds h
  simp only [elfBounds, Bool.false_eq_true, ↓reduceIte, Nat.reduceMul, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  dsimp
  omega

structure MachSymbols where
  command : ByteArray
  payload : ByteArray

private def buildMach (xs : Symbols) (start addr size : Nat) : Option MachSymbols := do
  let (rows,names) ← tables true xs addr size
  guard (start % 8 == 0 && start + rows.size + names.size < 2^32)
  let cmd := (CodeBuf.empty 24).pushU32LE MachO64Host.LC_SYMTAB |>.pushU32LE 24
    |>.pushU32LE start.toUInt32 |>.pushU32LE xs.size.toUInt32
    |>.pushU32LE (start + rows.size).toUInt32 |>.pushU32LE names.size.toUInt32
  return ⟨cmd.bytes, rows ++ names⟩

def machBounds (m : MachSymbols) (start n : Nat) : Bool :=
  let c := m.command
  c.size == 24 && u32 c 0 == 2 && u32 c 4 == 24 && u32 c 8 == start &&
    u32 c 12 == n && u32 c 16 == start + 16*n && 0 < u32 c 20 &&
    u32 c 16 + u32 c 20 == start + m.payload.size

def emitMachO64Symtab (xs : Symbols) (start addr size : Nat) :=
  (buildMach xs start addr size).filter (machBounds · start xs.size)

theorem emitMachO64Symtab_bounds {xs : Symbols} {start addr size : Nat} {m : MachSymbols}
    (h : emitMachO64Symtab xs start addr size = some m) :
    m.command.size = 24 ∧ u32 m.command 8 = start ∧ u32 m.command 12 = xs.size ∧
    u32 m.command 16 = start + 16*xs.size ∧
    u32 m.command 16 + u32 m.command 20 = start + m.payload.size := by
  have w := (Option.filter_eq_some_iff.mp h).2
  simp only [machBounds, Bool.and_eq_true, beq_iff_eq] at w
  grind

theorem mach_entry_extent {xs : Symbols} {start addr size i : Nat} {m : MachSymbols}
    (h : emitMachO64Symtab xs start addr size = some m) (hi : i < xs.size) :
    start + 16*i + 16 ≤ u32 m.command 16 ∧ u32 m.command 16 ≤ start + m.payload.size := by
  obtain ⟨_,_,_,w,e⟩ := emitMachO64Symtab_bounds h
  omega

/-- Preserve the dynamic exports and the three PT_LOAD mappings. The
second program header describes the executable text. -/
def hostElf (exports : List Elf64Host.ElfExport) (code : ByteArray) (xs : Symbols)
    (rodata : ByteArray := ByteArray.empty) : Option ByteArray := do
  guard (code.size > 0)
  let img := Elf64Host.writeHostElf64So exports code rodata
  let off := u64 img 128
  let addr := u64 img 136
  (buildElf xs img off addr code.size true).filter (elfBounds · xs.size off addr code.size true)

open MachO64Host in
/-- Keep the existing dylib's export trie and exported nlist entries.
Prepend private entries and retain the original string indices of every
export. LC_DYSYMTAB uses three consecutive spans, locals first. -/
def hostMach (installName : String) (exports : List MachOExport) (code : ByteArray)
    (locals : Symbols) : Option ByteArray := do
  guard (code.size > 0 && code.size % 4 == 0 && exports.length ≤ 255 &&
    exports.all fun e => e.codeOff < code.size && e.codeOff % 4 == 0)
  let start := max defaultCodeStart (32 + 392 + align 8 (25 + installName.utf8ByteSize))
  let text := align arm64PageSize (start + code.size)
  let (old,trie,_) := linkEdit start exports
  guard (trie < 16384)
  let stringsAt := trie + 16*exports.length
  let (rows,names) ← tables true locals start code.size (old.extract stringsAt old.size)
  let count := exports.length + locals.size
  let strSize := align 8 names.size
  let linkSize := trie + 16*count + strSize
  guard (text + linkSize < 2^32)
  let segs := segmentCommands installName start code.size text linkSize
  let dyn := segs.size + 24 + 16 + 24
  let cmds : CodeBuf := {bytes := linkCommands segs count text trie strSize}
  let cmds := cmds.patchU32LE (dyn+12) locals.size.toUInt32
    |>.patchU32LE (dyn+16) locals.size.toUInt32 |>.patchU32LE (dyn+20) exports.length.toUInt32
  let b := (dylibHeader (text+linkSize) cmds.size).put cmds.bytes |>.padTo start
    |>.put code |>.padTo text |>.put (old.extract 0 trie) |>.put rows
    |>.put (old.extract trie stringsAt) |>.put names |>.padTo (text+linkSize)
  return b.bytes

end Sinter.Object.DebugSym
