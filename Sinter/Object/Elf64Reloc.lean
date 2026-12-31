/- SPDX-License-Identifier: AGPL-3.0-only -/
import Sinter.Object.Elf64Host

set_option autoImplicit false

namespace Sinter.Object.Elf64Reloc
open Sinter.Backend Sinter.Object.Elf64Host

/-- Text-relative definitions and the displacement fields of external
    x86-64 rel32 calls or tail jumps. -/
structure Text where
  code : CodeBuf := .empty
  defs : Array (String × Nat) := #[]
  calls : Array (Nat × String) := #[]

def Text.call (t : Text) (sym : String) : Text :=
  {t with code := (t.code.push8 0xe8).pushU32LE 0, calls := t.calls.push (t.code.size + 1, sym)}

private def sectionHeader (b : CodeBuf) (name kind flags off size link info align entsize : Nat) :=
  b.pushU32LE name.toUInt32 |>.pushU32LE kind.toUInt32 |>.pushU64LE flags.toUInt64
    |>.pushU64LE 0 |>.pushU64LE off.toUInt64 |>.pushU64LE size.toUInt64
    |>.pushU32LE link.toUInt32 |>.pushU32LE info.toUInt32
    |>.pushU64LE align.toUInt64 |>.pushU64LE entsize.toUInt64

/-- ELF64 relocatable text with PLT32 calls. The bundled ELF linker binds
    local helpers, leaving Lean runtime symbols to the loading process. -/
def objectFile (t : Text) (exportOnly : Option String := none) : Option ByteArray := do
  guard (t.code.size < 2^31)
  let mut strings := (CodeBuf.empty 512).put "\x00.text\x00.rela.text\x00.symtab\x00.strtab\x00".toUTF8
  let mut syms := (CodeBuf.empty 512).zeros 24
  let mut index : Std.HashMap String Nat := {}
  for (name, off) in t.defs do
    guard (!name.isEmpty && !name.contains '\x00' && !index.contains name && off < t.code.size)
    index := index.insert name (syms.size / 24)
    -- STV_HIDDEN prevents accidental interposition of a private arena entry.
    let visibility := if exportOnly.any (· != name) then 2 else 0
    syms := syms.pushU32LE strings.size.toUInt32 |>.push2 0x12 visibility |>.pushU16LE 1
      |>.pushU64LE off.toUInt64 |>.pushU64LE 0
    strings := (strings.put name.toUTF8).push8 0
  guard (exportOnly.all index.contains)
  let mut rel := CodeBuf.empty (24 * t.calls.size)
  for (off, name) in t.calls do
    guard (!name.isEmpty && !name.contains '\x00' && off + 4 ≤ t.code.size)
    if !index.contains name then
      index := index.insert name (syms.size / 24)
      syms := syms.pushU32LE strings.size.toUInt32 |>.push2 0x10 0 |>.zeros 18
      strings := (strings.put name.toUTF8).push8 0
    rel := rel.pushU64LE off.toUInt64 |>.pushU32LE 4 |>.pushU32LE index[name]!.toUInt32
      |>.pushU64LE (0 - 4)
  guard (strings.size < 2^32 && index.size < 2^32)
  let relOff := alignUp 8 (64 + t.code.size)
  let symOff := relOff + rel.size
  let strOff := symOff + syms.size
  let shOff := alignUp 8 (strOff + strings.size)
  let b := (CodeBuf.empty (shOff + 320)).push4 0x7f 69 76 70 |>.push3 2 1 1 |>.zeros 9
    |>.pushU16LE 1 |>.pushU16LE 62 |>.pushU32LE 1 |>.zeros 16 |>.pushU64LE shOff.toUInt64
    |>.zeros 4 |>.pushU16LE 64 |>.zeros 4 |>.pushU16LE 64 |>.pushU16LE 5 |>.pushU16LE 4
  let b := b.put t.code.bytes |>.padTo relOff |>.put rel.bytes |>.put syms.bytes
    |>.put strings.bytes |>.padTo shOff |>.zeros 64
  let b := sectionHeader b 1 1 6 64 t.code.size 0 0 16 0
  let b := sectionHeader b 7 4 0 relOff rel.size 3 1 8 24
  let b := sectionHeader b 18 2 0 symOff syms.size 4 1 8 24
  return (sectionHeader b 26 3 0 strOff strings.size 0 0 1 0).bytes

end Sinter.Object.Elf64Reloc
